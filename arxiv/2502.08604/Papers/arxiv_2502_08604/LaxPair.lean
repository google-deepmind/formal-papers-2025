module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import PaperLib.Analysis.ODE.LaxPair
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.FieldTheory.Separable

import TauCeti.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-Spin Formulation, Matsuno Lax Pair, and Ohlmann Explicit Formula

Lax-pair and explicit-formula infrastructure for rational solutions of the 1D Half-Wave Maps
equation, formalized under standard Lean axioms following Gaspard Ohlmann, "Scattering of
Rational Solutions to the Half-Wave Maps Equation" (arXiv:2502.08604):
1. Canonical symplectic half-spin factorization of traceless nilpotent $2 \times 2$ complex
   matrices with $\xi = J_2 e$.
2. Global existence and uniqueness for continuous time-dependent linear ODEs on $[0, \infty)$ and
   $\mathbb{R}$ via `TauCeti.Analysis.ODE.Caratheodory`.
3. Half-spin evolution along global rational solutions, Matsuno/Ohlmann matrices $X, S, B, L, U$,
   Lax equations (`Matrix.HasEntryDerivAt` and `Matrix.IsLaxPairAt`), and conjugation formulas.
4. Compact and doubled-matrix explicit formulas for the rational matrix ansatz and its asymptotic
   block-projection reduction.
5. Non-singular spectrum, equivalence with separability of the characteristic polynomial of $L$,
   and reality of all eigenvalues of $L(t)$ via the positive-definite Cauchy Gram matrix.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate
open Finset

/-! ### 1. Half-Spin Factorization of Rank-1 Traceless Nilpotent Matrices -/

private def complexSqrt (z : ℂ) : ℂ := Classical.choose (IsAlgClosed.isSquare z)
private lemma complexSqrt_sq (z : ℂ) : complexSqrt z ^ 2 = z := by
  rw [sq]; exact (Classical.choose_spec (IsAlgClosed.isSquare z)).symm

/-- Column half-spin vector $e(A) \in \mathbb{C}^2$ for a traceless nilpotent $2 \times 2$
complex matrix $A$, normalized so that $e(A)\,(J_2 e(A))^{\mathsf{T}} = A$. -/
def halfSpinCol (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → ℂ :=
  if A 0 1 ≠ 0 then ![complexSqrt (A 0 1), -A 0 0 / complexSqrt (A 0 1)]
  else ![0, complexSqrt (-A 1 0)]
/-- Row half-spin vector $\xi(A) = (-e_1, e_0) = J_2 e(A) \in \mathbb{C}^2$. -/
def halfSpinRow (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → ℂ :=
  ![-(halfSpinCol A 1), halfSpinCol A 0]
theorem halfSpinRow_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    halfSpinRow A = ![-(halfSpinCol A 1), halfSpinCol A 0] := by rfl
/-- The symplectic pairing $\xi = J_2 e$ expressed via `Matrix.skewTwo (-1)`. -/
theorem halfSpinRow_eq_skewTwo_mulVec (A : Matrix (Fin 2) (Fin 2) ℂ) :
    halfSpinRow A = Matrix.skewTwo (-1 : ℂ) *ᵥ halfSpinCol A := by
  ext i; fin_cases i <;> simp [halfSpinRow_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Every traceless $2 \times 2$ complex matrix intertwines $J_2$ with $-A^{\mathsf{T}}$. -/
theorem skewTwo_mul_eq_neg_transpose_mul {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) :
    Matrix.skewTwo (-1 : ℂ) * A = -Aᵀ * Matrix.skewTwo (-1 : ℂ) := by
  have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right <| by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
theorem dotProduct_skewTwo_mulVec_self (e : Fin 2 → ℂ) :
    dotProduct (Matrix.skewTwo (-1 : ℂ) *ᵥ e) e = 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
theorem dotProduct_skewTwo_mulVec_skew (e₁ e₂ : Fin 2 → ℂ) :
    dotProduct (Matrix.skewTwo (-1 : ℂ) *ᵥ e₁) e₂ =
      -dotProduct (Matrix.skewTwo (-1 : ℂ) *ᵥ e₂) e₁ := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
theorem dotProduct_skewTwo_mulVec_sq (e₁ e₂ : Fin 2 → ℂ) :
    dotProduct (Matrix.skewTwo (-1 : ℂ) *ᵥ e₁) e₂ ^ 2 =
      -(Matrix.vecMulVec e₁ (Matrix.skewTwo (-1 : ℂ) *ᵥ e₁) *
        Matrix.vecMulVec e₂ (Matrix.skewTwo (-1 : ℂ) *ᵥ e₂)).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]; ring
theorem dotProduct_halfSpinRow_halfSpinCol (A : Matrix (Fin 2) (Fin 2) ℂ) :
    dotProduct (halfSpinRow A) (halfSpinCol A) = 0 := by
  rw [halfSpinRow_eq_skewTwo_mulVec]; exact dotProduct_skewTwo_mulVec_self _
/-- Every traceless nilpotent $2 \times 2$ complex matrix factors as $e(A)\,\xi(A)^{\mathsf{T}}$. -/
theorem vecMulVec_halfSpinCol_halfSpinRow {A : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : A.trace = 0) (hsq : A ^ 2 = 0) :
    Matrix.vecMulVec (halfSpinCol A) (halfSpinRow A) = A := by
  have hdiag : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h00 : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 0 := by
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hsq 0) 0
  by_cases hb : A 0 1 ≠ 0
  · set r := complexSqrt (A 0 1); have hr2 : r ^ 2 = A 0 1 := complexSqrt_sq (A 0 1)
    have hr : r ≠ 0 := fun h ↦ hb (by rw [← hr2, h, zero_pow two_ne_zero])
    have he : halfSpinCol A = ![r, -A 0 0 / r] := by simp [halfSpinCol, hb, r]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.vecMulVec_apply, halfSpinRow_def, he, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_div, neg_neg]
    · field_simp [hr]
    · linear_combination hr2
    · field_simp [hr]; linear_combination -h00 - A 1 0 * hr2
    · field_simp [hr]; linear_combination -hdiag
  · push Not at hb
    have ha : A 0 0 = 0 := mul_self_eq_zero.mp (by linear_combination h00 - A 1 0 * hb)
    have hd : A 1 1 = 0 := by linear_combination hdiag - ha
    set q := complexSqrt (-A 1 0); have hq2 : q ^ 2 = -A 1 0 := complexSqrt_sq (-A 1 0)
    have he : halfSpinCol A = ![0, q] := by simp [halfSpinCol, hb, q]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.vecMulVec_apply, halfSpinRow_def, he, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, zero_mul, ha, hb, hd]
    linear_combination -hq2
theorem halfSpinCol_ne_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0)
    (hsq : A ^ 2 = 0) (hA : A ≠ 0) : halfSpinCol A ≠ 0 := fun h ↦ by
  apply hA; rw [← vecMulVec_halfSpinCol_halfSpinRow htr hsq, h]
  ext i j; simp [Matrix.vecMulVec_apply]
theorem halfSpinRow_ne_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0)
    (hsq : A ^ 2 = 0) (hA : A ≠ 0) : halfSpinRow A ≠ 0 := fun h ↦ by
  apply hA; rw [← vecMulVec_halfSpinCol_halfSpinRow htr hsq, h]
  ext i j; simp [Matrix.vecMulVec_apply]

/-! ### 2. Global Linear Time-Dependent ODE Solvers -/

/-- Global existence and uniqueness on $[0, \infty)$ for a continuous linear ODE
$y'(t) = M(t) y(t)$ in a Banach space. -/
theorem existsUnique_linear_ode_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : ℝ → E →L[ℝ] E} (hM : ContinuousOn M (Set.Ici 0)) (y₀ : E) :
    ∃ y : ℝ → E, y 0 = y₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (M t (y t)) (Set.Ici 0) t) ∧
      ∀ z : ℝ → E, z 0 = y₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (M t (z t)) (Set.Ici 0) t) →
        Set.EqOn z y (Set.Ici 0) := by
  have hmeas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable M
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) n)) := fun n ↦
    (hM.mono fun _ (ht : _ ∈ Set.Ioo (0 : ℝ) n) ↦ ht.1.le).aestronglyMeasurable measurableSet_Ioo
  have hbdd : ∀ n : ℕ, ∃ K : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) n),
      ‖M t‖ ≤ K := fun n ↦ by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.mono fun _ ht ↦ ht.1)
    exact ⟨K, (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      hK t (Set.Ioo_subset_Icc_self ht)⟩
  have hloc : ∀ n : ℕ, ∃ yn : ℝ → E, ContinuousOn yn (Set.Icc (0 : ℝ) n) ∧ yn 0 = y₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) n, yn t = ODE.picard (fun s v ↦ M s v + 0) 0 y₀ yn t := fun n ↦ by
    obtain ⟨K, hK⟩ := hbdd n
    exact TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard (hmeas n) hK
      MeasureTheory.integrableOn_zero y₀
  choose yn hyn_cont hyn_zero hyn_pic using hloc
  have hagree : ∀ m n : ℕ, m ≤ n → Set.EqOn (yn m) (yn n) (Set.Icc (0 : ℝ) m) := fun m n hmn ↦ by
    obtain ⟨K, hK⟩ := hbdd m
    have hsub : Set.Icc (0 : ℝ) m ⊆ Set.Icc (0 : ℝ) n :=
      Set.Icc_subset_Icc_right (Nat.cast_le.mpr hmn)
    exact TauCeti.eqOn_of_forall_mem_Icc_eq_picard (hmeas m) hK MeasureTheory.integrableOn_zero
      (hyn_cont m) ((hyn_cont n).mono hsub) (hyn_pic m) (fun t ht ↦ hyn_pic n t (hsub ht))
  let y : ℝ → E := fun t ↦ yn (Nat.ceil t + 1) t
  have hy_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) n → y t = yn n t := fun n t ht ↦ by
    have htm : t ∈ Set.Icc (0 : ℝ) ((Nat.ceil t + 1 : ℕ) : ℝ) :=
      ⟨ht.1, (Nat.le_ceil t).trans (by exact_mod_cast Nat.le_succ _)⟩
    rcases le_total (Nat.ceil t + 1) n with h | h
    · exact hagree _ n h htm
    · exact (hagree n _ h ht).symm
  have hy0 : y 0 = y₀ := by rw [hy_eq 0 ⟨le_rfl, by simp⟩, hyn_zero 0]
  have hy_cont : ContinuousOn y (Set.Ici 0) := fun t ht ↦ by
    let n := Nat.ceil t + 1
    have hlt : t < (n : ℝ) := by dsimp only [n]; push_cast; linarith [Nat.le_ceil t]
    have hinter : Set.Icc (0 : ℝ) n ∈ nhdsWithin t (Set.Ici 0) :=
      Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))) fun s hs ↦ ⟨hs.1, hs.2.le⟩
    exact (((hyn_cont n).continuousWithinAt ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
      hinter).congr_of_eventuallyEq (Filter.mem_of_superset hinter fun s hs ↦ hy_eq n hs)
      (hy_eq n ⟨ht, hlt.le⟩)
  have hy_pic : ∀ t ∈ Set.Ici (0 : ℝ), y t = y₀ + ∫ s in (0 : ℝ)..t, M s (y s) := fun t ht ↦ by
    have htn : t ∈ Set.Icc (0 : ℝ) ((Nat.ceil t + 1 : ℕ) : ℝ) :=
      ⟨ht, (Nat.le_ceil t).trans (by exact_mod_cast Nat.le_succ _)⟩
    rw [hy_eq _ htn, hyn_pic _ t htn, ODE.picard_apply]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [add_zero, hy_eq _ (Set.uIcc_subset_Icc ⟨le_rfl, Nat.cast_nonneg _⟩ htn hs)]
  have hg_cont : ContinuousOn (fun s ↦ M s (y s)) (Set.Ici 0) := hM.clm_apply hy_cont
  have hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (M t (y t)) (Set.Ici 0) t := by
    intro t ht
    have hint : IntervalIntegrable (fun s ↦ M s (y s)) MeasureTheory.volume 0 t :=
      (hg_cont.mono fun _ (hs : _ ∈ Set.Icc (0 : ℝ) t) ↦ hs.1).intervalIntegrable_of_Icc ht
    have hmg := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume)
      measurableSet_Ici t
    refine HasDerivWithinAt.congr (f := fun u ↦ y₀ + ∫ s in (0 : ℝ)..u, M s (y s)) ?_
      (fun s hs ↦ hy_pic s hs) (hy_pic t ht)
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simpa only [zero_add] using (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) y₀).fun_add
        (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici 0) (t := Set.Ioi 0) hint
          (hmg.filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
          ((hg_cont.continuousWithinAt Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self))
    · have hnhds : Set.Ici (0 : ℝ) ∈ nhds t :=
        mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hpos⟩
      rw [nhdsWithin_eq_nhds.mpr hnhds] at hmg
      simpa only [zero_add] using ((hasDerivAt_const t y₀).fun_add
        (intervalIntegral.integral_hasDerivAt_right hint hmg
          ((hg_cont.continuousWithinAt ht).continuousAt hnhds))).hasDerivWithinAt
  refine ⟨y, hy0, hy_deriv, fun z hz0 hz_deriv t ht ↦ ?_⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hM.mono fun _ (hs : _ ∈ Set.Icc (0 : ℝ) (t + 1)) ↦ hs.1)
  have hLip : ∀ s ∈ Set.Ico (0 : ℝ) (t + 1), LipschitzOnWith (Real.toNNReal K) (M s) Set.univ :=
    fun s hs ↦ ((M s).lipschitzWith.weaken (NNReal.le_toNNReal_of_coe_le (by
      simpa using hK s (Set.Ico_subset_Icc_self hs)))).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc_right (v := fun s ↦ M s) (s := fun _ ↦ Set.univ) hLip
    (fun s hs ↦ (hz_deriv s hs.1).continuousWithinAt.mono fun _ h ↦ h.1)
    (fun s hs ↦ (hz_deriv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)) (fun _ _ ↦ Set.mem_univ _)
    (hy_cont.mono fun _ h ↦ h.1)
    (fun s hs ↦ (hy_deriv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)) (fun _ _ ↦ Set.mem_univ _)
    (hz0.trans hy0.symm) ⟨ht, by linarith⟩

/-- Global existence and uniqueness on $\mathbb{R}$ for a continuous linear ODE
$y'(t) = M(t) y(t)$ in a Banach space. -/
theorem existsUnique_linear_ode_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : ℝ → E →L[ℝ] E} (hM : Continuous M) (y₀ : E) :
    ∃! y : ℝ → E, y 0 = y₀ ∧ ∀ t : ℝ, HasDerivAt y (M t (y t)) t := by
  obtain ⟨yp, hyp0, hyp_d, -⟩ := existsUnique_linear_ode_Ici hM.continuousOn y₀
  obtain ⟨ym, hym0, hym_d, -⟩ :=
    existsUnique_linear_ode_Ici (hM.comp continuous_neg).neg.continuousOn y₀
  let y : ℝ → E := fun t ↦ if 0 ≤ t then yp t else ym (-t)
  have hy0 : y 0 = y₀ := by simp [y, hyp0]
  have hy_p : ∀ s ∈ Set.Ici (0 : ℝ), y s = yp s := fun s hs ↦ by simp [y, Set.mem_Ici.mp hs]
  have hy_n : ∀ s ∈ Set.Iic (0 : ℝ), y s = ym (-s) := fun s hs ↦ by
    rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hlt
    · simp [y, hyp0, hym0]
    · simp [y, not_le.mpr hlt]
  have hd_n : ∀ t ∈ Set.Iic (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ym (-s)) (M t (ym (-t))) (Set.Iic 0) t := fun t ht ↦
    ((hym_d (-t) (neg_nonneg.mpr (Set.mem_Iic.mp ht))).scomp t (hasDerivWithinAt_neg t (Set.Iic 0))
      fun s hs ↦ neg_nonneg.mpr (Set.mem_Iic.mp hs)).congr_deriv (by simp [neg_neg])
  have hy_d : ∀ t : ℝ, HasDerivAt y (M t (y t)) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · rw [hy_n t hlt.le]
      exact ((hd_n t hlt.le).congr hy_n (hy_n t hlt.le)).hasDerivAt
        (mem_nhds_iff.mpr ⟨Set.Iio 0, Set.Iio_subset_Iic_self, isOpen_Iio, hlt⟩)
    · have hr : HasDerivWithinAt y (M 0 (y 0)) (Set.Ici 0) 0 := by
        rw [hy_p 0 le_rfl]; exact (hyp_d 0 le_rfl).congr hy_p (hy_p 0 le_rfl)
      have hl : HasDerivWithinAt y (M 0 (y 0)) (Set.Iic 0) 0 := by
        rw [hy_n 0 le_rfl]; exact (hd_n 0 le_rfl).congr hy_n (hy_n 0 le_rfl)
      simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
    · have hd : HasDerivWithinAt y (M t (y t)) (Set.Ici 0) t := by
        rw [hy_p t hgt.le]; exact (hyp_d t hgt.le).congr hy_p (hy_p t hgt.le)
      exact hd.hasDerivAt (mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hgt⟩)
  exact ⟨y, ⟨hy0, hy_d⟩, fun z ⟨hz0, hzd⟩ ↦
    Continuous.eq_of_hasDerivAt_clm_apply hM hzd hy_d (hz0.trans hy0.symm)⟩

/-! ### 3. Half-Spin Evolution Along a Global Rational HWM Solution -/

private lemma continuous_clm_of_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗ[ℝ] F →L[ℝ] F) : Continuous f := f.continuous_of_finiteDimensional

private def matMulVecLin : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] ((Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) where
  toFun A := LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ ∑ k : Fin 2, A i k * v k
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc]

private def matCommLin :
    (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] ((Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ)) where
  toFun A := LinearMap.toContinuousLinearMap
    { toFun := fun Z r c ↦ (∑ k : Fin 2, A r k * Z k c) - ∑ k : Fin 2, Z r k * A k c
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp [mul_add, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Fin.sum_univ_two]; ring }
  map_add' _ _ := by ext; simp [add_mul, mul_add, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Fin.sum_univ_two]; ring

private def leftMulLin {N : ℕ} :
    (Fin N → Fin N → ℂ) →ₗ[ℝ] ((Fin N → Fin N → ℂ) →L[ℝ] (Fin N → Fin N → ℂ)) where
  toFun B := LinearMap.toContinuousLinearMap
    { toFun := fun U i j ↦ ∑ k : Fin N, B i k * U k j
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_assoc]

private def negRightMulLin {N : ℕ} :
    (Fin N → Fin N → ℂ) →ₗ[ℝ] ((Fin N → Fin N → ℂ) →L[ℝ] (Fin N → Fin N → ℂ)) where
  toFun B := LinearMap.toContinuousLinearMap
    { toFun := fun V i j ↦ -∑ k : Fin N, V i k * B k j
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_assoc] }
  map_add' _ _ := by
    ext; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

private lemma continuous_spin {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) (j : Fin N) :
    Continuous (fun t ↦ s t j) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hsol.hasDerivAt_spin t j).continuousAt

private lemma continuous_pole {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) (j : Fin N) :
    Continuous (fun t ↦ x t j) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hsol.hasDerivAt_pole t j).continuousAt

private lemma pole_sub_ne_zero {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) {j k : Fin N}
    (hjk : j ≠ k) : x t j - x t k ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hjk ((hsol.constraints t trivial).2.2.1 h)

private def halfSpinKernel {N : ℕ} (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ)
    (j : Fin N) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k ∈ univ.erase j, ((x t j - x t k) ^ 2)⁻¹ • pauliC (s t k)

private lemma continuous_sum_aux {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ k ∈ S, Continuous (f k)) : Continuous (fun t ↦ ∑ k ∈ S, f k t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ k ∈ insert a s, f k t) = fun t ↦ f a t + ∑ k ∈ s, f k t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun k hk ↦ hf k (mem_insert_of_mem hk))

private lemma continuous_halfSpinKernel {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) (j : Fin N) :
    Continuous (fun t ↦ (halfSpinKernel s x j t : Fin 2 → Fin 2 → ℂ)) := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  simp only [halfSpinKernel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let entryLin : (Fin 3 → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun v ↦ pauliC v r c
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul] }
  refine continuous_sum_aux _ _ fun k hk ↦ Continuous.mul ?_
    (entryLin.continuous_of_finiteDimensional.comp (continuous_spin hsol k))
  exact (((continuous_pole hsol j).sub (continuous_pole hsol k)).pow 2).inv₀
    fun t ↦ pow_ne_zero 2 (pole_sub_ne_zero hsol t (ne_of_mem_erase hk).symm)

private lemma trace_halfSpinKernel {N : ℕ} (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ)
    (j : Fin N) (t : ℝ) : (halfSpinKernel s x j t).trace = 0 := by
  simp [halfSpinKernel, Matrix.trace_sum, Matrix.trace_smul]

section HalfSpinAndLax

variable {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}

/-- Column half-spin trajectory $e_j(t) \in \mathbb{C}^2$ solving
$\dot{e}_j = \sum_{k \neq j} (x_j - x_k)^{-2} A_k e_j$ with $e_j(0) = e(A_j(0))$. -/
def halfSpinE (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) : Fin 2 → ℂ :=
  (existsUnique_linear_ode_univ
    ((continuous_clm_of_linear matMulVecLin).comp (continuous_halfSpinKernel hsol j))
    (halfSpinCol (pauliC (s 0 j)))).choose t

/-- Symplectic row half-spin trajectory $\xi_j(t) = J_2 e_j(t) = (-e_{j,1}(t), e_{j,0}(t))$. -/
def halfSpinXi (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) : Fin 2 → ℂ :=
  ![-(halfSpinE hsol t j 1), halfSpinE hsol t j 0]
theorem halfSpinXi_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) :
    halfSpinXi hsol t j = ![-(halfSpinE hsol t j 1), halfSpinE hsol t j 0] := by rfl
theorem halfSpinXi_eq_skewTwo_mulVec (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) :
    halfSpinXi hsol t j = Matrix.skewTwo (-1 : ℂ) *ᵥ halfSpinE hsol t j := by
  ext i; fin_cases i <;> simp [halfSpinXi_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem halfSpinE_zero (hsol : IsRationalHWMSolution N m₀ s x) (j : Fin N) :
    halfSpinE hsol 0 j = halfSpinCol (pauliC (s 0 j)) :=
  (existsUnique_linear_ode_univ
    ((continuous_clm_of_linear matMulVecLin).comp (continuous_halfSpinKernel hsol j))
    (halfSpinCol (pauliC (s 0 j)))).choose_spec.1.1
theorem halfSpinXi_zero (hsol : IsRationalHWMSolution N m₀ s x) (j : Fin N) :
    halfSpinXi hsol 0 j = halfSpinRow (pauliC (s 0 j)) := by
  simp [halfSpinXi_def, halfSpinRow_def, halfSpinE_zero]

theorem hasDerivAt_halfSpinE (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) :
    HasDerivAt (fun τ ↦ halfSpinE hsol τ j)
      (∑ k ∈ univ.erase j, ((x t j - x t k) ^ 2)⁻¹ •
        (pauliC (s t k) *ᵥ halfSpinE hsol t j)) t := by
  have hd := (existsUnique_linear_ode_univ
    ((continuous_clm_of_linear matMulVecLin).comp (continuous_halfSpinKernel hsol j))
    (halfSpinCol (pauliC (s 0 j)))).choose_spec.1.2 t
  refine hd.congr_deriv ?_
  ext i; change (∑ r : Fin 2, halfSpinKernel s x j t i r * halfSpinE hsol t j r) = _
  rw [show (∑ r : Fin 2, halfSpinKernel s x j t i r * halfSpinE hsol t j r) =
      (halfSpinKernel s x j t *ᵥ halfSpinE hsol t j) i from rfl,
    halfSpinKernel, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

theorem hasDerivAt_halfSpinXi (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) :
    HasDerivAt (fun τ ↦ halfSpinXi hsol τ j)
      (-∑ k ∈ univ.erase j,
        ((x t j - x t k) ^ 2)⁻¹ • ((pauliC (s t k))ᵀ *ᵥ halfSpinXi hsol t j)) t := by
  have hde := hasDerivAt_halfSpinE hsol t j
  have hKe : (∑ k ∈ univ.erase j, ((x t j - x t k) ^ 2)⁻¹ •
      (pauliC (s t k) *ᵥ halfSpinE hsol t j)) =
      halfSpinKernel s x j t *ᵥ halfSpinE hsol t j := by
    simp [halfSpinKernel, Matrix.sum_mulVec, Matrix.smul_mulVec]
  rw [hKe] at hde
  have hmul : HasDerivAt (fun τ ↦ Matrix.skewTwo (-1 : ℂ) *ᵥ halfSpinE hsol τ j)
      (Matrix.skewTwo (-1 : ℂ) *ᵥ (halfSpinKernel s x j t *ᵥ halfSpinE hsol t j)) t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have h0 := (hasDerivAt_pi.mp hde) 0; have h1 := (hasDerivAt_pi.mp hde) 1
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.fun_neg
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hEq : (fun τ ↦ halfSpinXi hsol τ j) =
      fun τ ↦ Matrix.skewTwo (-1 : ℂ) *ᵥ halfSpinE hsol τ j :=
    funext fun τ ↦ halfSpinXi_eq_skewTwo_mulVec hsol τ j
  rw [hEq]; refine hmul.congr_deriv ?_
  rw [Matrix.mulVec_mulVec, skewTwo_mul_eq_neg_transpose_mul (trace_halfSpinKernel s x j t),
    ← Matrix.mulVec_mulVec, ← halfSpinXi_eq_skewTwo_mulVec, Matrix.neg_mulVec,
    show (halfSpinKernel s x j t)ᵀ =
        ∑ k ∈ univ.erase j, ((x t j - x t k) ^ 2)⁻¹ • (pauliC (s t k))ᵀ by
      simp [halfSpinKernel, Matrix.transpose_sum, Matrix.transpose_smul],
    Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

/-- The half-spin factorization $e_j(t)\,\xi_j(t)^{\mathsf{T}} = A_j(t)$ holds for all
$t \in \mathbb{R}$. -/
theorem halfSpinE_mul_halfSpinXi (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) :
    Matrix.vecMulVec (halfSpinE hsol t j) (halfSpinXi hsol t j) = pauliC (s t j) := by
  let Y₁ : ℝ → Fin 2 → Fin 2 → ℂ :=
    fun τ ↦ Matrix.vecMulVec (halfSpinE hsol τ j) (halfSpinXi hsol τ j)
  let Y₂ : ℝ → Fin 2 → Fin 2 → ℂ := fun τ ↦ pauliC (s τ j)
  have h0 : Y₁ 0 = Y₂ 0 := by
    change Matrix.vecMulVec (halfSpinE hsol 0 j) (halfSpinXi hsol 0 j) = pauliC (s 0 j)
    rw [halfSpinE_zero, halfSpinXi_zero]
    exact vecMulVec_halfSpinCol_halfSpinRow (trace_pauliC _)
      ((pauliC_sq_eq_zero_iff _).mpr ((hsol.constraints 0 trivial).2.2.2.1 j))
  have hd1 : ∀ τ, HasDerivAt Y₁ (matCommLin (halfSpinKernel s x j τ) (Y₁ τ)) τ := fun τ ↦ by
    have hde := hasDerivAt_pi.mp (hasDerivAt_halfSpinE hsol τ j)
    have hdxi := hasDerivAt_pi.mp (hasDerivAt_halfSpinXi hsol τ j)
    refine hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun c ↦ ((hde r).mul (hdxi c)).congr_deriv ?_
    have hK : (∑ k ∈ univ.erase j, ((x τ j - x τ k) ^ 2)⁻¹ •
        (pauliC (s τ k) *ᵥ halfSpinE hsol τ j)) = halfSpinKernel s x j τ *ᵥ halfSpinE hsol τ j := by
      simp [halfSpinKernel, Matrix.sum_mulVec, Matrix.smul_mulVec]
    have hKT : (-∑ k ∈ univ.erase j, ((x τ j - x τ k) ^ 2)⁻¹ •
        ((pauliC (s τ k))ᵀ *ᵥ halfSpinXi hsol τ j)) =
        -((halfSpinKernel s x j τ)ᵀ *ᵥ halfSpinXi hsol τ j) := by
      simp [halfSpinKernel, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mulVec,
        Matrix.smul_mulVec]
    rw [hK, hKT]
    change (halfSpinKernel s x j τ *ᵥ halfSpinE hsol τ j) r * halfSpinXi hsol τ j c +
        halfSpinE hsol τ j r * (-((halfSpinKernel s x j τ)ᵀ *ᵥ halfSpinXi hsol τ j)) c =
      (∑ k : Fin 2, halfSpinKernel s x j τ r k * Y₁ τ k c) -
        ∑ k : Fin 2, Y₁ τ r k * halfSpinKernel s x j τ k c
    simp only [Y₁, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_two, Pi.neg_apply]; ring
  have hd2 : ∀ τ, HasDerivAt Y₂ (matCommLin (halfSpinKernel s x j τ) (Y₂ τ)) τ := fun τ ↦ by
    have hds := hasDerivAt_pi.mp (hsol.hasDerivAt_spin τ j)
    have hA : ∀ r c, HasDerivAt (fun u ↦ pauliC (s u j) r c)
        (pauliC (spinODERhs (s τ) (x τ) j) r c) τ := fun r c ↦ by
      fin_cases r <;> fin_cases c <;>
        (simp only [pauliC_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
         first | exact hds 2 | exact (hds 0).sub ((hds 1).const_mul Complex.I)
               | exact (hds 0).add ((hds 1).const_mul Complex.I) | exact (hds 2).neg)
    have hmat : pauliC (spinODERhs (s τ) (x τ) j) =
        halfSpinKernel s x j τ * pauliC (s τ j) - pauliC (s τ j) * halfSpinKernel s x j τ := by
      rw [pauliC_spinODERhs, halfSpinKernel, Matrix.sum_mul, Matrix.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_neg, neg_sub]
    refine hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun c ↦ (hA r c).congr_deriv ?_
    rw [hmat]; rfl
  exact congr_fun (Continuous.eq_of_hasDerivAt_clm_apply
    ((continuous_clm_of_linear matCommLin).comp (continuous_halfSpinKernel hsol j)) hd1 hd2 h0) t

theorem halfSpinE_ne_zero (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) :
    halfSpinE hsol t j ≠ 0 := fun h ↦ by
  apply hsol.spin_ne_zero t trivial j; apply pauliC_injective
  rw [← halfSpinE_mul_halfSpinXi hsol t j, h, map_zero]
  ext r c; simp [Matrix.vecMulVec_apply]
theorem halfSpinXi_ne_zero (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) :
    halfSpinXi hsol t j ≠ 0 := fun h ↦ by
  apply hsol.spin_ne_zero t trivial j; apply pauliC_injective
  rw [← halfSpinE_mul_halfSpinXi hsol t j, h, map_zero]
  ext r c; simp [Matrix.vecMulVec_apply]
theorem halfSpinXi_dot_self (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j : Fin N) :
    dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t j) = 0 := by
  rw [halfSpinXi_eq_skewTwo_mulVec]; exact dotProduct_skewTwo_mulVec_self _
theorem halfSpinXi_dot_skew (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j k : Fin N) :
    dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) =
      -dotProduct (halfSpinXi hsol t k) (halfSpinE hsol t j) := by
  rw [halfSpinXi_eq_skewTwo_mulVec, halfSpinXi_eq_skewTwo_mulVec]
  exact dotProduct_skewTwo_mulVec_skew _ _
theorem halfSpinXi_dot_sq (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j k : Fin N) :
    dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) ^ 2 =
      -2 * dotProduct (s t j) (s t k) := by
  rw [halfSpinXi_eq_skewTwo_mulVec, dotProduct_skewTwo_mulVec_sq,
    ← halfSpinXi_eq_skewTwo_mulVec, ← halfSpinXi_eq_skewTwo_mulVec,
    halfSpinE_mul_halfSpinXi, halfSpinE_mul_halfSpinXi, trace_pauliC_mul]; ring

/-! ### 4. Matsuno / Ohlmann Matrices `X, S, B, L, U`, Lax Equations & Conjugation -/

/-- Diagonal pole-position matrix $X(t) = \mathrm{diag}(x_1(t), \dots, x_N(t))$. -/
def laxX (x : ℝ → Fin N → ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (x t)
theorem laxX_def (x : ℝ → Fin N → ℂ) (t : ℝ) : laxX x t = Matrix.diagonal (x t) := by rfl
/-- Skew-symmetric half-spin pairing matrix $S_{jk}(t) = -(1 - \delta_{jk})\xi_j(t)\cdot e_k(t)$.
-/
def laxS (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ if j = k then 0 else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k)
theorem laxS_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxS hsol t = Matrix.of fun j k ↦
      if j = k then 0 else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) := by rfl
@[simp] theorem laxS_apply (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j k : Fin N) :
    laxS hsol t j k =
      if j = k then 0 else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) := by rfl
theorem laxS_eq_neg_dotProduct (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j k : Fin N) :
    laxS hsol t j k = -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) := by
  by_cases hjk : j = k
  · subst hjk; simp only [laxS_apply, ↓reduceIte, halfSpinXi_dot_self, neg_zero]
  · simp [hjk]
theorem laxS_transpose (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (laxS hsol t)ᵀ = -laxS hsol t := by
  ext j k; simp only [Matrix.transpose_apply, Matrix.neg_apply, laxS_eq_neg_dotProduct]
  rw [halfSpinXi_dot_skew hsol t k j, neg_neg]
theorem laxS_sq (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j k : Fin N) :
    laxS hsol t j k ^ 2 = -2 * dotProduct (s t j) (s t k) := by
  rw [laxS_eq_neg_dotProduct, neg_sq, halfSpinXi_dot_sq]
/-- Lax partner matrix $B_{jk}(t) = -(1 - \delta_{jk})\frac{\xi_j(t)\cdot e_k(t)}{(x_j - x_k)^2}$.
-/
def laxB (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    if j = k then 0 else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) /
      (x t j - x t k) ^ 2
theorem laxB_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxB hsol t = Matrix.of fun j k ↦
      if j = k then 0 else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) /
        (x t j - x t k) ^ 2 := by rfl
@[simp] theorem laxB_apply (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j k : Fin N) :
    laxB hsol t j k =
      if j = k then 0 else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) /
        (x t j - x t k) ^ 2 := by rfl
theorem laxB_transpose (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (laxB hsol t)ᵀ = -laxB hsol t := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp
  · simp only [Matrix.transpose_apply, Matrix.neg_apply, laxB_apply, hjk, Ne.symm hjk, ↓reduceIte]
    rw [halfSpinXi_dot_skew hsol t k j, show (x t k - x t j) ^ 2 = (x t j - x t k) ^ 2 by ring]
    ring
/-- Matsuno–Ohlmann Lax matrix
$L_{jk}(t) = \delta_{jk}\dot{x}_j(t) - (1 - \delta_{jk})\frac{\xi_j(t)\cdot e_k(t)}{x_j - x_k}$.
-/
def laxL (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    if j = k then poleVelocity m₀ (s t) (x t) j
    else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) / (x t j - x t k)
theorem laxL_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxL hsol t = Matrix.of fun j k ↦
      if j = k then poleVelocity m₀ (s t) (x t) j
      else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) / (x t j - x t k) := by rfl
@[simp] theorem laxL_apply (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) (j k : Fin N) :
    laxL hsol t j k =
      if j = k then poleVelocity m₀ (s t) (x t) j
      else -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k) / (x t j - x t k) := by rfl
theorem laxL_transpose (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (laxL hsol t)ᵀ = laxL hsol t := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp
  · simp only [Matrix.transpose_apply, laxL_apply, hjk, Ne.symm hjk, ↓reduceIte]
    rw [halfSpinXi_dot_skew hsol t k j, show x t k - x t j = -(x t j - x t k) by ring,
      neg_neg, div_neg, neg_div]
theorem trace_laxL (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (laxL hsol t).trace = ∑ j : Fin N, poleVelocity m₀ (s t) (x t) j := by simp [Matrix.trace]
/-- Compact $2 \times N$ column half-spin matrix $\mathbf{E}(t)$ with entries $e_{j,a}(t)$. -/
def halfSpinMatE (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Matrix (Fin 2) (Fin N) ℂ :=
  Matrix.of fun a j ↦ halfSpinE hsol t j a
theorem halfSpinMatE_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    halfSpinMatE hsol t = Matrix.of fun a j ↦ halfSpinE hsol t j a := by rfl
@[simp] theorem halfSpinMatE_apply (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    (a : Fin 2) (j : Fin N) : halfSpinMatE hsol t a j = halfSpinE hsol t j a := by rfl
/-- Compact $N \times 2$ row half-spin matrix $\mathbf{\Xi}(t)$ with entries $\xi_{j,b}(t)$. -/
def halfSpinMatXi (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Matrix (Fin N) (Fin 2) ℂ :=
  Matrix.of fun j b ↦ halfSpinXi hsol t j b
theorem halfSpinMatXi_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    halfSpinMatXi hsol t = Matrix.of fun j b ↦ halfSpinXi hsol t j b := by rfl
@[simp] theorem halfSpinMatXi_apply (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    (j : Fin N) (b : Fin 2) : halfSpinMatXi hsol t j b = halfSpinXi hsol t j b := by rfl
theorem laxS_eq_neg_mul_halfSpinMat (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxS hsol t = -(halfSpinMatXi hsol t * halfSpinMatE hsol t) := by
  ext j k; rw [laxS_eq_neg_dotProduct]; simp [Matrix.mul_apply, dotProduct]

theorem hasEntryDerivAt_halfSpinMatE (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.HasEntryDerivAt (halfSpinMatE hsol) (-(halfSpinMatE hsol t * laxB hsol t)) t := by
  rw [Matrix.hasEntryDerivAt_iff]; intro a j
  refine ((hasDerivAt_pi.mp (hasDerivAt_halfSpinE hsol t j)) a).congr_deriv ?_
  rw [Matrix.neg_apply, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (mem_univ j)]
  simp only [halfSpinMatE_apply, laxB_apply, ↓reduceIte, mul_zero, zero_add,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := ne_of_mem_erase hk
  simp only [hkj, ↓reduceIte, ← halfSpinE_mul_halfSpinXi hsol t k, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Fin.sum_univ_two]
  rw [show (x t k - x t j) ^ 2 = (x t j - x t k) ^ 2 by ring]; ring

theorem hasEntryDerivAt_halfSpinMatXi (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.HasEntryDerivAt (halfSpinMatXi hsol) (laxB hsol t * halfSpinMatXi hsol t) t := by
  rw [Matrix.hasEntryDerivAt_iff]; intro j b
  refine ((hasDerivAt_pi.mp (hasDerivAt_halfSpinXi hsol t j)) b).congr_deriv ?_
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (mem_univ j)]
  simp only [laxB_apply, ↓reduceIte, zero_mul, zero_add, Pi.neg_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hjk : j ≠ k := (ne_of_mem_erase hk).symm
  simp only [hjk, ↓reduceIte, halfSpinMatXi_apply, ← halfSpinE_mul_halfSpinXi hsol t k,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  ring

private lemma continuous_laxB (hsol : IsRationalHWMSolution N m₀ s x) :
    Continuous (fun t ↦ (laxB hsol t : Fin N → Fin N → ℂ)) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp only [laxB_apply, ↓reduceIte]; exact continuous_const
  · simp only [laxB_apply, hjk, ↓reduceIte]
    have hE : Continuous (fun t ↦ halfSpinE hsol t k) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_halfSpinE hsol t k).continuousAt
    have hXi : Continuous (fun t ↦ halfSpinXi hsol t j) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_halfSpinXi hsol t j).continuousAt
    have hdot : Continuous (fun t ↦ dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t k)) := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact (((continuous_apply 0).comp hXi).mul ((continuous_apply 0).comp hE)).add
        (((continuous_apply 1).comp hXi).mul ((continuous_apply 1).comp hE))
    exact hdot.neg.div (((continuous_pole hsol j).sub (continuous_pole hsol k)).pow 2)
      fun t ↦ pow_ne_zero 2 (pole_sub_ne_zero hsol t hjk)

private def idFn (N : ℕ) : Fin N → Fin N → ℂ := fun i j ↦ if i = j then 1 else 0
/-- Evolution matrix $U(t)$ solving $\dot{U}(t) = B(t) U(t)$ with $U(0) = I_N$. -/
def laxU (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of ((existsUnique_linear_ode_univ
    ((continuous_clm_of_linear leftMulLin).comp (continuous_laxB hsol)) (idFn N)).choose t)
private def laxV (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of ((existsUnique_linear_ode_univ
    ((continuous_clm_of_linear negRightMulLin).comp (continuous_laxB hsol)) (idFn N)).choose t)
theorem laxU_zero (hsol : IsRationalHWMSolution N m₀ s x) : laxU hsol 0 = 1 := by
  have h := (existsUnique_linear_ode_univ
    ((continuous_clm_of_linear leftMulLin).comp (continuous_laxB hsol))
    (idFn N)).choose_spec.1.1
  ext i j; simp [laxU, h, idFn, Matrix.one_apply]
private lemma laxV_zero (hsol : IsRationalHWMSolution N m₀ s x) : laxV hsol 0 = 1 := by
  have h := (existsUnique_linear_ode_univ
    ((continuous_clm_of_linear negRightMulLin).comp (continuous_laxB hsol))
    (idFn N)).choose_spec.1.1
  ext i j; simp [laxV, h, idFn, Matrix.one_apply]
theorem hasEntryDerivAt_laxU (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.HasEntryDerivAt (laxU hsol) (laxB hsol t * laxU hsol t) t := by
  rw [Matrix.hasEntryDerivAt_iff]; intro i j
  have hd := (existsUnique_linear_ode_univ
    ((continuous_clm_of_linear leftMulLin).comp (continuous_laxB hsol))
    (idFn N)).choose_spec.1.2 t
  exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) i)) j
private lemma hasEntryDerivAt_laxV (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.HasEntryDerivAt (laxV hsol) (-(laxV hsol t * laxB hsol t)) t := by
  rw [Matrix.hasEntryDerivAt_iff]; intro i j
  have hd := (existsUnique_linear_ode_univ
    ((continuous_clm_of_linear negRightMulLin).comp (continuous_laxB hsol))
    (idFn N)).choose_spec.1.2 t
  exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) i)) j
private lemma eq_of_hasEntryDerivAt_zero {m n : Type*} {F : ℝ → Matrix m n ℂ}
    (hF : ∀ t : ℝ, Matrix.HasEntryDerivAt F 0 t) (t : ℝ) : F t = F 0 := by
  ext i j
  exact is_const_of_deriv_eq_zero (fun τ ↦ ((hF τ).apply i j).differentiableAt)
    (fun τ ↦ ((hF τ).apply i j).deriv) t 0
private lemma laxV_mul_laxU (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxV hsol t * laxU hsol t = 1 := by
  have hconst := eq_of_hasEntryDerivAt_zero (F := fun τ ↦ laxV hsol τ * laxU hsol τ) (fun τ ↦ by
    refine ((hasEntryDerivAt_laxV hsol τ).mul (hasEntryDerivAt_laxU hsol τ)).congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]) t
  rwa [laxV_zero, laxU_zero, Matrix.one_mul] at hconst
theorem isUnit_laxU (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    IsUnit (laxU hsol t) :=
  isUnit_iff_exists.mpr ⟨laxV hsol t, mul_eq_one_comm.mp (laxV_mul_laxU hsol t),
    laxV_mul_laxU hsol t⟩
private lemma laxU_inv_eq_laxV (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (laxU hsol t)⁻¹ = laxV hsol t := Matrix.inv_eq_left_inv (laxV_mul_laxU hsol t)
theorem hasEntryDerivAt_laxU_inv (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.HasEntryDerivAt (fun τ ↦ (laxU hsol τ)⁻¹)
      (-((laxU hsol t)⁻¹ * laxB hsol t)) t := by
  simp_rw [laxU_inv_eq_laxV hsol]; exact hasEntryDerivAt_laxV hsol t

/-- Lax equation $\dot{S}(t) = B(t) S(t) - S(t) B(t)$. -/
theorem hasEntryDerivAt_laxS (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.HasEntryDerivAt (laxS hsol)
      (laxB hsol t * laxS hsol t - laxS hsol t * laxB hsol t) t := by
  rw [show laxS hsol = fun τ ↦ -(halfSpinMatXi hsol τ * halfSpinMatE hsol τ) from
    funext (laxS_eq_neg_mul_halfSpinMat hsol)]
  refine ((hasEntryDerivAt_halfSpinMatXi hsol t).mul
    (hasEntryDerivAt_halfSpinMatE hsol t)).neg.congr_deriv ?_
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add, neg_neg, sub_eq_add_neg]

theorem isLaxPairAt_laxS (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.IsLaxPairAt (laxS hsol) (fun τ ↦ -laxB hsol τ) t := by
  rw [Matrix.isLaxPairAt_iff, Matrix.adCommutator_apply, Matrix.mul_neg, Matrix.neg_mul,
    sub_neg_eq_add, neg_add_eq_sub]
  exact hasEntryDerivAt_laxS hsol t

/-- Lax equation $\dot{L}(t) = B(t) L(t) - L(t) B(t)$ for the Matsuno–Ohlmann matrix $L(t)$. -/
theorem hasEntryDerivAt_laxL (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.HasEntryDerivAt (laxL hsol)
      (laxB hsol t * laxL hsol t - laxL hsol t * laxB hsol t) t := by
  rw [Matrix.hasEntryDerivAt_iff]; intro j k
  by_cases hjk : j = k
  · subst hjk
    have hd : HasDerivAt (fun τ ↦ laxL hsol τ j j)
        (-4 * ∑ m ∈ univ.erase j, dotProduct (s t j) (s t m) / (x t j - x t m) ^ 3) t := by
      simpa only [laxL_apply, ↓reduceIte] using hsol.hasDerivAt_poleVelocity t j
    refine hd.congr_deriv ?_
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (mem_univ j), laxB_apply]
    simp only [↓reduceIte, zero_mul, mul_zero, sub_self, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hjm : j ≠ m := (ne_of_mem_erase hm).symm
    have hS : laxS hsol t j m = -dotProduct (halfSpinXi hsol t j) (halfSpinE hsol t m) :=
      laxS_eq_neg_dotProduct hsol t j m
    have hS2 : laxS hsol t j m ^ 2 = -2 * dotProduct (s t j) (s t m) := laxS_sq hsol t j m
    have hSmj : -dotProduct (halfSpinXi hsol t m) (halfSpinE hsol t j) = -laxS hsol t j m := by
      rw [hS, halfSpinXi_dot_skew hsol t m j]
    simp only [laxB_apply, laxL_apply, hjm, hjm.symm, ↓reduceIte, ← hS, hSmj,
      show x t m - x t j = -(x t j - x t m) by ring]
    have hx0 : x t j - x t m ≠ 0 := pole_sub_ne_zero hsol t hjm
    field_simp [hx0]; linear_combination -2 * hS2
  · have hS_hd := (hasEntryDerivAt_laxS hsol t).apply j k
    have hx_hd := (hsol.hasDerivAt_pole t j).fun_sub (hsol.hasDerivAt_pole t k)
    have hne : x t j - x t k ≠ 0 := pole_sub_ne_zero hsol t hjk
    have hfun : (fun τ ↦ laxL hsol τ j k) = fun τ ↦ laxS hsol τ j k / (x τ j - x τ k) :=
      funext fun τ ↦ by simp [laxL_apply, laxS_apply, hjk]
    rw [hfun]; refine (hS_hd.fun_div hx_hd hne).congr_deriv ?_
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    let U := (univ.erase j).erase k
    have hk_in : k ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hjk, mem_univ k⟩
    have hsplit : ∀ f : Fin N → ℂ, ∑ m : Fin N, f m = f j + f k + ∑ m ∈ U, f m := fun f ↦ by
      rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ _ hk_in, add_assoc]
    rw [hsplit (fun m ↦ laxB hsol t j m * laxS hsol t m k - laxS hsol t j m * laxB hsol t m k),
      hsplit (fun m ↦ laxB hsol t j m * laxL hsol t m k - laxL hsol t j m * laxB hsol t m k)]
    have hdiagS : (laxB hsol t j j * laxS hsol t j k - laxS hsol t j j * laxB hsol t j k) +
        (laxB hsol t j k * laxS hsol t k k - laxS hsol t j k * laxB hsol t k k) = 0 := by
      simp [laxB_apply, laxS_apply]
    have hdiagL : (laxB hsol t j j * laxL hsol t j k - laxL hsol t j j * laxB hsol t j k) +
        (laxB hsol t j k * laxL hsol t k k - laxL hsol t j k * laxB hsol t k k) =
        -(laxS hsol t j k * (poleVelocity m₀ (s t) (x t) j - poleVelocity m₀ (s t) (x t) k)) /
          (x t j - x t k) ^ 2 := by
      simp only [laxB_apply, laxL_apply, hjk, ↓reduceIte, zero_mul, mul_zero, zero_sub, sub_zero,
        ← laxS_eq_neg_dotProduct]
      field_simp [hne]; ring
    rw [hdiagS, zero_add, hdiagL, sub_div,
      show (∑ m ∈ U, (laxB hsol t j m * laxS hsol t m k - laxS hsol t j m * laxB hsol t m k)) *
          (x t j - x t k) / (x t j - x t k) ^ 2 =
          (∑ m ∈ U, (laxB hsol t j m * laxS hsol t m k - laxS hsol t j m * laxB hsol t m k)) /
            (x t j - x t k) by field_simp [hne],
      show (∑ m ∈ U, (laxB hsol t j m * laxS hsol t m k - laxS hsol t j m * laxB hsol t m k)) /
          (x t j - x t k) = ∑ m ∈ U,
            (laxB hsol t j m * laxL hsol t m k - laxL hsol t j m * laxB hsol t m k) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≠ k := ne_of_mem_erase hm
        have hmj : m ≠ j := ne_of_mem_erase (mem_of_mem_erase hm)
        have h1 : x t j - x t m ≠ 0 := pole_sub_ne_zero hsol t hmj.symm
        have h2 : x t m - x t k ≠ 0 := pole_sub_ne_zero hsol t hmk
        simp only [laxB_apply, laxL_apply, hmj.symm, hmk, ↓reduceIte, ← laxS_eq_neg_dotProduct]
        field_simp [hne, h1, h2]; ring]
    ring

theorem isLaxPairAt_laxL (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.IsLaxPairAt (laxL hsol) (fun τ ↦ -laxB hsol τ) t := by
  rw [Matrix.isLaxPairAt_iff, Matrix.adCommutator_apply, Matrix.mul_neg, Matrix.neg_mul,
    sub_neg_eq_add, neg_add_eq_sub]
  exact hasEntryDerivAt_laxL hsol t

/-- Evolution equation $\dot{X}(t) = L(t) + B(t) X(t) - X(t) B(t)$ for the pole matrix $X(t)$. -/
theorem hasEntryDerivAt_laxX (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix.HasEntryDerivAt (laxX x)
      (laxL hsol t + (laxB hsol t * laxX x t - laxX x t * laxB hsol t)) t := by
  rw [Matrix.hasEntryDerivAt_iff]; intro j k
  by_cases hjk : j = k
  · subst hjk
    have hd : HasDerivAt (fun τ ↦ laxX x τ j j) (poleVelocity m₀ (s t) (x t) j) t := by
      simpa only [laxX_def, Matrix.diagonal_apply_eq] using hsol.hasDerivAt_pole t j
    refine hd.congr_deriv ?_
    simp [laxX_def, laxL_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · have hd : HasDerivAt (fun τ ↦ laxX x τ j k) 0 t := by
      simpa only [laxX_def, Matrix.diagonal_apply_ne _ hjk] using hasDerivAt_const t (0 : ℂ)
    refine hd.congr_deriv ?_
    have hne : x t j - x t k ≠ 0 := pole_sub_ne_zero hsol t hjk
    simp only [Matrix.add_apply, Matrix.sub_apply, laxX_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul, laxL_apply, laxB_apply, hjk, ↓reduceIte]
    field_simp [hne]; ring

private lemma laxU_mul_laxV (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxU hsol t * laxV hsol t = 1 := mul_eq_one_comm.mp (laxV_mul_laxU hsol t)

theorem halfSpinMatE_eq (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    halfSpinMatE hsol t = halfSpinMatE hsol 0 * (laxU hsol t)⁻¹ := by
  have h := eq_of_hasEntryDerivAt_zero (F := fun τ ↦ halfSpinMatE hsol τ * laxU hsol τ) (fun τ ↦
    ((hasEntryDerivAt_halfSpinMatE hsol τ).mul (hasEntryDerivAt_laxU hsol τ)).congr_deriv
      (by rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])) t
  rw [laxU_zero, Matrix.mul_one] at h
  rw [laxU_inv_eq_laxV, ← h, Matrix.mul_assoc, laxU_mul_laxV, Matrix.mul_one]

theorem halfSpinMatXi_eq (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    halfSpinMatXi hsol t = laxU hsol t * halfSpinMatXi hsol 0 := by
  have h := eq_of_hasEntryDerivAt_zero (F := fun τ ↦ laxV hsol τ * halfSpinMatXi hsol τ) (fun τ ↦
    ((hasEntryDerivAt_laxV hsol τ).mul (hasEntryDerivAt_halfSpinMatXi hsol τ)).congr_deriv
      (by rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])) t
  rw [laxV_zero, Matrix.one_mul] at h
  rw [← h, ← Matrix.mul_assoc, laxU_mul_laxV, Matrix.one_mul]

/-- Conjugation formula $L(t) = U(t) L(0) U(t)^{-1}$. -/
theorem laxL_eq_conj (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxL hsol t = laxU hsol t * laxL hsol 0 * (laxU hsol t)⁻¹ := by
  have h := eq_of_hasEntryDerivAt_zero (F := fun τ ↦ laxV hsol τ * laxL hsol τ * laxU hsol τ)
    (fun τ ↦ (((hasEntryDerivAt_laxV hsol τ).mul (hasEntryDerivAt_laxL hsol τ)).mul
      (hasEntryDerivAt_laxU hsol τ)).congr_deriv (by
        simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
        abel)) t
  rw [laxV_zero, laxU_zero, Matrix.one_mul, Matrix.mul_one] at h
  rw [laxU_inv_eq_laxV, ← h]; simp only [← Matrix.mul_assoc, laxU_mul_laxV, Matrix.one_mul]
  rw [Matrix.mul_assoc, laxU_mul_laxV, Matrix.mul_one]

/-- Conjugation formula $S(t) = U(t) S(0) U(t)^{-1}$. -/
theorem laxS_eq_conj (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxS hsol t = laxU hsol t * laxS hsol 0 * (laxU hsol t)⁻¹ := by
  rw [laxS_eq_neg_mul_halfSpinMat, laxS_eq_neg_mul_halfSpinMat, halfSpinMatXi_eq, halfSpinMatE_eq]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Linear-in-time conjugation formula $X(t) = U(t) (X(0) + t L(0)) U(t)^{-1}$. -/
theorem laxX_eq_conj (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    laxX x t = laxU hsol t * (laxX x 0 + (t : ℂ) • laxL hsol 0) * (laxU hsol t)⁻¹ := by
  have hVU_L : ∀ τ, laxV hsol τ * laxL hsol τ * laxU hsol τ = laxL hsol 0 := fun τ ↦ by
    rw [laxL_eq_conj hsol τ, laxU_inv_eq_laxV]
    simp only [← Matrix.mul_assoc, laxV_mul_laxU, Matrix.one_mul]
    rw [Matrix.mul_assoc, laxV_mul_laxU, Matrix.mul_one]
  have hlin : ∀ τ : ℝ, Matrix.HasEntryDerivAt (fun u : ℝ ↦ (u : ℂ) • laxL hsol 0)
      (laxL hsol 0) τ := fun τ ↦ Matrix.hasEntryDerivAt_iff.mpr fun i j ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) τ := Complex.ofRealCLM.hasDerivAt
    simpa only [Matrix.smul_apply, smul_eq_mul, one_mul] using h1.mul_const (laxL hsol 0 i j)
  have h := eq_of_hasEntryDerivAt_zero
    (F := fun τ ↦ laxV hsol τ * laxX x τ * laxU hsol τ - (τ : ℂ) • laxL hsol 0) (fun τ ↦
      ((((hasEntryDerivAt_laxV hsol τ).mul (hasEntryDerivAt_laxX hsol τ)).mul
        (hasEntryDerivAt_laxU hsol τ)).sub (hlin τ)).congr_deriv (by
          rw [← hVU_L τ]
          simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc]; abel)) t
  simp only [laxV_zero, laxU_zero, Matrix.one_mul, Matrix.mul_one, Complex.ofReal_zero, zero_smul,
    sub_zero] at h
  rw [laxU_inv_eq_laxV, ← eq_add_of_sub_eq h]
  simp only [← Matrix.mul_assoc, laxU_mul_laxV, Matrix.one_mul]
  rw [Matrix.mul_assoc, laxU_mul_laxV, Matrix.mul_one]

/-- Isospectrality of $L(t)$: the characteristic polynomial of $L(t)$ is time-independent. -/
theorem charpoly_laxL_eq (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (laxL hsol t).charpoly = (laxL hsol 0).charpoly := by
  obtain ⟨u, hu⟩ := isUnit_laxU hsol t
  rw [laxL_eq_conj hsol t, ← hu]; exact Matrix.charpoly_units_conj u (laxL hsol 0)

/-- The poles $x_1(t), \dots, x_N(t)$ are the eigenvalues of $X(0) + t L(0)$. -/
theorem charpoly_laxX_eq (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    (laxX x t).charpoly = (laxX x 0 + (t : ℂ) • laxL hsol 0).charpoly := by
  obtain ⟨u, hu⟩ := isUnit_laxU hsol t
  rw [laxX_eq_conj hsol t, ← hu]
  exact Matrix.charpoly_units_conj u (laxX x 0 + (t : ℂ) • laxL hsol 0)

/-! ### 5. Compact and Doubled-Matrix Ohlmann Explicit Formulas -/

private lemma inv_conj_matrix {M U : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnit U) :
    (U * M * U⁻¹)⁻¹ = U * M⁻¹ * U⁻¹ := by
  have hUd := (Matrix.isUnit_iff_isUnit_det U).mp hU
  by_cases hM : IsUnit M
  · refine Matrix.inv_eq_right_inv ?_
    calc (U * M * U⁻¹) * (U * M⁻¹ * U⁻¹)
        = U * (M * (U⁻¹ * U) * M⁻¹) * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hUd, Matrix.mul_one,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.mul_one,
          Matrix.mul_nonsing_inv _ hUd]
  · have hnot : ¬ IsUnit (U * M * U⁻¹) := fun h ↦ hM <| by
      have h1 : U⁻¹ * (U * M * U⁻¹) * U = M := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUd, Matrix.one_mul]
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUd, Matrix.mul_one]
      rw [← h1]; exact (((Matrix.isUnit_iff_isUnit_det U⁻¹).mpr (by
        rw [Matrix.det_nonsing_inv]; exact hUd.ringInverse)).mul h).mul hU
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hnot),
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det M).mpr hM),
      Matrix.mul_zero, Matrix.zero_mul]

/-- Compact Ohlmann explicit formula for the negative-frequency rational matrix sum. -/
theorem ratSolMatrixNeg_eq_halfSpin_inv (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    {z : ℂ} (hz : ∀ j, z ≠ x t j) :
    ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) z =
      halfSpinMatE hsol 0 *
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) - (laxX x 0 + (t : ℂ) • laxL hsol 0))⁻¹ *
        halfSpinMatXi hsol 0 := by
  have hUd := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_laxU hsol t)
  have hinv_diag : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - laxX x t)⁻¹ =
      Matrix.diagonal (fun j ↦ (z - x t j)⁻¹) := by
    rw [show z • (1 : Matrix (Fin N) (Fin N) ℂ) - laxX x t = Matrix.diagonal (fun j ↦ z - x t j) by
      ext j k; by_cases hjk : j = k <;> simp [laxX_def, hjk]]
    refine Matrix.inv_eq_right_inv ?_
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hz j))]
    · simp [hjk]
  have hconj : z • (1 : Matrix (Fin N) (Fin N) ℂ) - laxX x t =
      laxU hsol t * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - (laxX x 0 + (t : ℂ) • laxL hsol 0)) *
        (laxU hsol t)⁻¹ := by
    rw [laxX_eq_conj hsol t, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_nonsing_inv _ hUd]
  have hstep : ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) z =
      halfSpinMatE hsol t * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - laxX x t)⁻¹ *
        halfSpinMatXi hsol t := by
    rw [hinv_diag]; ext a b; rw [ratSolMatrixNeg_def, Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      halfSpinMatE_apply, halfSpinMatXi_apply, ← halfSpinE_mul_halfSpinXi hsol t,
      Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hstep, hconj, inv_conj_matrix (isUnit_laxU hsol t), halfSpinMatE_eq hsol t,
    halfSpinMatXi_eq hsol t]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (laxU hsol t)⁻¹, Matrix.nonsing_inv_mul _ hUd, Matrix.one_mul,
    ← Matrix.mul_assoc (laxU hsol t)⁻¹, Matrix.nonsing_inv_mul _ hUd, Matrix.one_mul]

/-- Signed compact Ohlmann explicit formula with $X(0) + t L(0) - z I_N$. -/
theorem ratSolMatrixNeg_eq_neg_halfSpin_inv (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    {z : ℂ} (hz : ∀ j, z ≠ x t j) :
    ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) z =
      -(halfSpinMatE hsol 0 *
        (laxX x 0 + (t : ℂ) • laxL hsol 0 - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
        halfSpinMatXi hsol 0) := by
  rw [ratSolMatrixNeg_eq_halfSpin_inv hsol t hz]
  set M := laxX x 0 + (t : ℂ) • laxL hsol 0 - z • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hinv_neg : (-M)⁻¹ = -M⁻¹ := by
    by_cases hM : IsUnit M
    · refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
    · have hnot : ¬ IsUnit (-M) := fun h ↦ hM (by simpa using h.neg)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det (-M)).mpr hnot),
        Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det M).mpr hM),
        neg_zero]
  rw [show z • (1 : Matrix (Fin N) (Fin N) ℂ) - (laxX x 0 + (t : ℂ) • laxL hsol 0) = -M by simp [M],
    hinv_neg, Matrix.mul_neg, Matrix.neg_mul]

/-- Half-spin diagonal-matrix factorization $E_j(t) H F_j(t) = A_j(t)$. -/
theorem diagHalfSpin_mul_H_mul_diagHalfSpin (hsol : IsRationalHWMSolution N m₀ s x)
    (t : ℝ) (j : Fin N) :
    Matrix.diagonal (halfSpinE hsol t j) * !![(1 : ℂ), 1; 1, 1] *
      Matrix.diagonal (halfSpinXi hsol t j) = pauliC (s t j) := by
  rw [← halfSpinE_mul_halfSpinXi hsol t j]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]

/-- Doubled $2N \times 2N$ matrix $[M] = M \otimes I_2$ with $(i, j)$ block $M_{ij} I_2$. -/
def doubledMatrix (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then M p.1 q.1 else 0
theorem doubledMatrix_def (M : Matrix (Fin N) (Fin N) ℂ) :
    doubledMatrix M = Matrix.of fun p q ↦ if p.2 = q.2 then M p.1 q.1 else 0 := by rfl
@[simp] theorem doubledMatrix_apply (M : Matrix (Fin N) (Fin N) ℂ) (p q : Fin N × Fin 2) :
    doubledMatrix M p q = if p.2 = q.2 then M p.1 q.1 else 0 := by rfl
theorem doubledMatrix_zero : doubledMatrix (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by ext p q; simp
theorem doubledMatrix_one : doubledMatrix (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [Matrix.one_apply, hij, hab]
theorem doubledMatrix_add (A B : Matrix (Fin N) (Fin N) ℂ) :
    doubledMatrix (A + B) = doubledMatrix A + doubledMatrix B := by
  ext p q; by_cases h : p.2 = q.2 <;> simp [h]
theorem doubledMatrix_sub (A B : Matrix (Fin N) (Fin N) ℂ) :
    doubledMatrix (A - B) = doubledMatrix A - doubledMatrix B := by
  ext p q; by_cases h : p.2 = q.2 <;> simp [h]
theorem doubledMatrix_smul (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    doubledMatrix (c • A) = c • doubledMatrix A := by
  ext p q; by_cases h : p.2 = q.2 <;> simp [h]
theorem doubledMatrix_mul (A B : Matrix (Fin N) (Fin N) ℂ) :
    doubledMatrix (A * B) = doubledMatrix A * doubledMatrix B := by
  ext ⟨i, a⟩ ⟨j, b⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab; simp only [doubledMatrix_apply, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca.symm]) (fun h ↦ (h (mem_univ a)).elim)]
    simp
  · simp only [doubledMatrix_apply, hab, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hac : a = c
    · subst hac; simp [hab]
    · simp [hac]
theorem isUnit_doubledMatrix_iff (M : Matrix (Fin N) (Fin N) ℂ) :
    IsUnit (doubledMatrix M) ↔ IsUnit M := by
  constructor
  · intro h; obtain ⟨B, hMB, -⟩ := isUnit_iff_exists.mp h
    let C : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ B (i, 0) (j, 0)
    have hMC : M * C = 1 := by
      ext i j; have h0 := congr_fun (congr_fun hMB (i, 0)) (j, 0)
      rw [Matrix.mul_apply, Fintype.sum_prod_type,
        show (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) (i, 0) (j, 0) =
          (1 : Matrix (Fin N) (Fin N) ℂ) i j by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]] at h0
      rw [← h0, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (0 : Fin 2) (fun c _ hc ↦ by simp [doubledMatrix_apply, hc.symm])
        (fun h ↦ (h (mem_univ 0)).elim)]; simp [C]
    exact isUnit_iff_exists.mpr ⟨C, hMC, mul_eq_one_comm.mp hMC⟩
  · intro h; obtain ⟨C, hMC, hCM⟩ := isUnit_iff_exists.mp h
    exact isUnit_iff_exists.mpr ⟨doubledMatrix C,
      by rw [← doubledMatrix_mul, hMC, doubledMatrix_one],
      by rw [← doubledMatrix_mul, hCM, doubledMatrix_one]⟩
theorem doubledMatrix_inv (M : Matrix (Fin N) (Fin N) ℂ) :
    (doubledMatrix M)⁻¹ = doubledMatrix M⁻¹ := by
  by_cases hM : IsUnit M
  · refine Matrix.inv_eq_right_inv ?_
    rw [← doubledMatrix_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      doubledMatrix_one]
  · have hDM : ¬ IsUnit (doubledMatrix M) := by rwa [isUnit_doubledMatrix_iff]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hDM),
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det M).mpr hM),
      doubledMatrix_zero]

/-- Block-diagonal $2N \times 2N$ half-spin matrix $\mathcal{E}(t) = \mathrm{Diag}(E_1,\dots,E_N)$.
-/
def blockDiagE (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 then halfSpinE hsol t p.1 p.2 else 0
theorem blockDiagE_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    blockDiagE hsol t =
      Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 then halfSpinE hsol t p.1 p.2 else 0 := by rfl
@[simp] theorem blockDiagE_apply (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    (p q : Fin N × Fin 2) :
    blockDiagE hsol t p q =
      if p.1 = q.1 ∧ p.2 = q.2 then halfSpinE hsol t p.1 p.2 else 0 := by rfl
/-- Block-diagonal $2N \times 2N$ half-spin matrix $\mathcal{F}(t) = \mathrm{Diag}(F_1,\dots,F_N)$.
-/
def blockDiagF (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 then halfSpinXi hsol t p.1 p.2 else 0
theorem blockDiagF_def (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    blockDiagF hsol t =
      Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 then halfSpinXi hsol t p.1 p.2 else 0 := by rfl
@[simp] theorem blockDiagF_apply (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    (p q : Fin N × Fin 2) :
    blockDiagF hsol t p q =
      if p.1 = q.1 ∧ p.2 = q.2 then halfSpinXi hsol t p.1 p.2 else 0 := by rfl
/-- Block-diagonal all-ones $2N \times 2N$ matrix $\mathcal{H} = \mathrm{Diag}(H,\dots,H)$. -/
def blockDiagH (N : ℕ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then 1 else 0
theorem blockDiagH_def (N : ℕ) :
    blockDiagH N = Matrix.of fun p q ↦ if p.1 = q.1 then 1 else 0 := by rfl
@[simp] theorem blockDiagH_apply (N : ℕ) (p q : Fin N × Fin 2) :
    blockDiagH N p q = if p.1 = q.1 then 1 else 0 := by rfl
/-- Vertical stack $T \in \mathbb{C}^{2N \times 2}$ of $N$ copies of the $2 \times 2$ identity. -/
def stackIdT (N : ℕ) : Matrix (Fin N × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p b ↦ if p.2 = b then 1 else 0
theorem stackIdT_def (N : ℕ) :
    stackIdT N = Matrix.of fun p b ↦ if p.2 = b then 1 else 0 := by rfl
@[simp] theorem stackIdT_apply (N : ℕ) (p : Fin N × Fin 2) (b : Fin 2) :
    stackIdT N p b = if p.2 = b then 1 else 0 := by rfl
/-- Rank-1 diagonal projection matrix $E_{jj} \in \mathbb{C}^{N \times N}$ onto coordinate $j$. -/
def singleUnit (j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c ↦ if r = j ∧ c = j then 1 else 0
theorem singleUnit_def (j : Fin N) :
    singleUnit j = Matrix.of fun r c ↦ if r = j ∧ c = j then 1 else 0 := by rfl
@[simp] theorem singleUnit_apply (j r c : Fin N) :
    singleUnit j r c = if r = j ∧ c = j then 1 else 0 := by rfl
/-- $2N \times 2N$ block projection $[E_{jj}]$ with $I_2$ in the $(j, j)$ block and $0$ elsewhere.
-/
def blockProj (j : Fin N) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  doubledMatrix (singleUnit j)
theorem blockProj_def (j : Fin N) : blockProj j = doubledMatrix (singleUnit j) := by rfl
@[simp] theorem blockProj_apply (j : Fin N) (p q : Fin N × Fin 2) :
    blockProj j p q = if p.1 = j ∧ q.1 = j ∧ p.2 = q.2 then 1 else 0 := by
  by_cases h1 : p.1 = j <;> by_cases h2 : q.1 = j <;> by_cases h3 : p.2 = q.2 <;>
    simp [blockProj_def, h1, h2, h3]

/-- Master reduction relating Ohlmann's doubled-matrix sandwich to the compact $2 \times N$
half-spin sandwich. -/
theorem doubled_sandwich_eq (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    (stackIdT N)ᵀ * blockDiagE hsol t * blockDiagH N * doubledMatrix M *
        blockDiagF hsol t * stackIdT N =
      halfSpinMatE hsol t * M * halfSpinMatXi hsol t := by
  have hleft : (stackIdT N)ᵀ * blockDiagE hsol t * blockDiagH N =
      Matrix.of fun a (q : Fin N × Fin 2) ↦ halfSpinE hsol t q.1 a := by
    ext a ⟨j, d⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun k _ hkj ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hkj])
        (fun h ↦ (h (mem_univ j)).elim)]
    simp only [blockDiagH_apply, ↓reduceIte, mul_one, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.transpose_apply, stackIdT_apply, blockDiagE_apply]
    rw [Finset.sum_eq_single a (fun c _ hca ↦ Finset.sum_eq_zero fun m _ ↦
        Finset.sum_eq_zero fun e _ ↦ by by_cases h1 : m = j ∧ e = c <;> simp [h1, hca])
        (fun h ↦ (h (mem_univ a)).elim),
      Finset.sum_eq_single j (fun m _ hmj ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hmj])
        (fun h ↦ (h (mem_univ j)).elim),
      Finset.sum_eq_single a (fun e _ hea ↦ by simp [hea]) (fun h ↦ (h (mem_univ a)).elim)]
    simp
  have hright : blockDiagF hsol t * stackIdT N =
      Matrix.of fun (p : Fin N × Fin 2) b ↦ if p.2 = b then halfSpinXi hsol t p.1 b else 0 := by
    ext ⟨k, c⟩ b; rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single k (fun m _ hmk ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hmk.symm])
        (fun h ↦ (h (mem_univ k)).elim),
      Finset.sum_eq_single c (fun d _ hdc ↦ by simp [hdc.symm]) (fun h ↦ (h (mem_univ c)).elim)]
    by_cases hcb : c = b <;> simp [hcb]
  rw [Matrix.mul_assoc ((stackIdT N)ᵀ * blockDiagE hsol t * blockDiagH N * doubledMatrix M),
    hleft, hright]; ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, doubledMatrix_apply,
    halfSpinMatE_apply, halfSpinMatXi_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [hcb]) (fun h ↦ (h (mem_univ b)).elim)]
  simp only [↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single b (fun d _ hdb ↦ by simp [hdb]) (fun h ↦ (h (mem_univ b)).elim)]; simp

/-- Ohlmann's doubled-matrix explicit formula for rational solutions of the Half-Wave Maps
equation. -/
theorem doubled_explicit_formula (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    {z : ℂ} (hz : ∀ j, z ≠ x t j) :
    -((stackIdT N)ᵀ * blockDiagE hsol 0 * blockDiagH N *
        (doubledMatrix (laxX x 0 + (t : ℂ) • laxL hsol 0 -
          z • (1 : Matrix (Fin N) (Fin N) ℂ)))⁻¹ *
        blockDiagF hsol 0 * stackIdT N) =
      ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) z := by
  rw [doubledMatrix_inv, doubled_sandwich_eq, ratSolMatrixNeg_eq_neg_halfSpin_inv hsol t hz]

/-- Algebraic reduction of Ohlmann's doubled-matrix asymptotic spin expression to the compact
half-spin formula. -/
theorem doubled_asymptotic_spin_eq (hsol : IsRationalHWMSolution N m₀ s x)
    (P : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
    (stackIdT N)ᵀ * blockDiagE hsol 0 * blockDiagH N * doubledMatrix P * blockProj j *
        (doubledMatrix P)⁻¹ * blockDiagF hsol 0 * stackIdT N =
      halfSpinMatE hsol 0 * (P * singleUnit j * P⁻¹) * halfSpinMatXi hsol 0 := by
  rw [blockProj_def, doubledMatrix_inv, ← doubled_sandwich_eq hsol 0 (P * singleUnit j * P⁻¹),
    doubledMatrix_mul, doubledMatrix_mul]
  simp only [Matrix.mul_assoc]

/-! ### 6. Non-Singular Spectrum and Reality of Eigenvalues -/

/-- A global rational HWM solution has non-singular spectrum if $L(0)$ is diagonalizable with
pairwise distinct eigenvalues. -/
def HasNonSingularSpectrum (hsol : IsRationalHWMSolution N m₀ s x) : Prop :=
  ∃ (v : Fin N → ℂ) (P : Matrix (Fin N) (Fin N) ℂ),
    IsUnit P ∧ Function.Injective v ∧ laxL hsol 0 = P * Matrix.diagonal v * P⁻¹
theorem hasNonSingularSpectrum_def (hsol : IsRationalHWMSolution N m₀ s x) :
    HasNonSingularSpectrum hsol ↔ ∃ (v : Fin N → ℂ) (P : Matrix (Fin N) (Fin N) ℂ),
      IsUnit P ∧ Function.Injective v ∧ laxL hsol 0 = P * Matrix.diagonal v * P⁻¹ := by rfl

private lemma exists_eigenvector_of_isRoot_charpoly {M : Matrix (Fin N) (Fin N) ℂ} {lam : ℂ}
    (hlam : M.charpoly.IsRoot lam) : ∃ w : Fin N → ℂ, w ≠ 0 ∧ M *ᵥ w = lam • w := by
  have hnot : ¬ IsUnit (Matrix.scalar (Fin N) lam - M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.eval_charpoly]; rw [hlam]; exact not_isUnit_zero
  have hninj : ¬ Function.Injective (Matrix.scalar (Fin N) lam - M).mulVec :=
    mt (Matrix.mulVec_injective_iff_isUnit (A := Matrix.scalar (Fin N) lam - M)).mp hnot
  rw [Function.Injective] at hninj; push Not at hninj
  obtain ⟨w₁, w₂, heq, hne⟩ := hninj
  refine ⟨w₁ - w₂, sub_ne_zero.mpr hne, ?_⟩
  have h0 : (Matrix.scalar (Fin N) lam - M) *ᵥ (w₁ - w₂) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  ext r; have hr := congr_fun h0 r
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hr ⊢
  linear_combination -hr

private lemma charpoly_separable_iff_exists_diag_injective (M : Matrix (Fin N) (Fin N) ℂ) :
    M.charpoly.Separable ↔ ∃ (v : Fin N → ℂ) (P : Matrix (Fin N) (Fin N) ℂ),
      IsUnit P ∧ Function.Injective v ∧ M = P * Matrix.diagonal v * P⁻¹ := by
  classical
  constructor
  · intro hsep
    have hsplit : M.charpoly.Splits := by
      simpa only [Polynomial.map_id] using IsAlgClosed.splits_domain (f := RingHom.id ℂ) M.charpoly
    have hcard : M.charpoly.roots.toFinset.card = N := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        ← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    let e : Fin N ≃ M.charpoly.roots.toFinset :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let v : Fin N → ℂ := fun i ↦ (e i : ℂ)
    have hv_inj : Function.Injective v := Subtype.val_injective.comp e.injective
    choose w hw_ne hw_eig using fun i ↦ exists_eigenvector_of_isRoot_charpoly (M := M)
      ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp
        (Multiset.mem_toFinset.mp (e i).2))
    have hlin : LinearIndependent ℂ w :=
      Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin M) v hv_inj w
        fun i ↦ ⟨Module.End.mem_eigenspace_iff.mpr (hw_eig i), hw_ne i⟩
    let P : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun r j ↦ w j r
    have hP : IsUnit P := (Matrix.mulVec_injective_iff_isUnit (A := P)).mp fun c₁ c₂ h ↦ by
      have h0 : ∑ j : Fin N, (c₁ j - c₂ j) • w j = 0 := by
        ext r
        have hr := congr_fun (show P *ᵥ (c₁ - c₂) = 0 by rw [Matrix.mulVec_sub, h, sub_self]) r
        simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
        rw [← hr]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact funext fun j ↦
        sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin (fun i ↦ c₁ i - c₂ i) h0 j)
    have hMP : M * P = P * Matrix.diagonal v := by
      ext r j; have hr := congr_fun (hw_eig j) r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hr
      rw [Matrix.mul_diagonal, Matrix.mul_apply]; simp only [P, Matrix.of_apply]; rw [hr, mul_comm]
    refine ⟨v, P, hP, hv_inj, ?_⟩
    rw [← hMP, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.mul_one]
  · rintro ⟨v, P, ⟨u, rfl⟩, hv, hM⟩
    rw [hM, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal,
      Polynomial.separable_prod_X_sub_C_iff]
    exact hv

/-- Non-singular spectrum is equivalent to separability of the characteristic polynomial of $L(0)$.
-/
theorem hasNonSingularSpectrum_iff_charpoly_separable (hsol : IsRationalHWMSolution N m₀ s x) :
    HasNonSingularSpectrum hsol ↔ (laxL hsol 0).charpoly.Separable :=
  (charpoly_separable_iff_exists_diag_injective (laxL hsol 0)).symm
/-- Non-singular spectrum is equivalent to separability of the characteristic polynomial of $L(t)$
at any time $t \in \mathbb{R}$. -/
theorem hasNonSingularSpectrum_iff_charpoly_separable_at (hsol : IsRationalHWMSolution N m₀ s x)
    (t : ℝ) : HasNonSingularSpectrum hsol ↔ (laxL hsol t).charpoly.Separable := by
  rw [hasNonSingularSpectrum_iff_charpoly_separable, charpoly_laxL_eq hsol t]
/-- Non-singular spectrum is equivalent to $L(t)$ being diagonalizable with distinct eigenvalues
at any time $t \in \mathbb{R}$. -/
theorem hasNonSingularSpectrum_iff_exists_diag_at (hsol : IsRationalHWMSolution N m₀ s x)
    (t : ℝ) :
    HasNonSingularSpectrum hsol ↔ ∃ (v : Fin N → ℂ) (P : Matrix (Fin N) (Fin N) ℂ),
      IsUnit P ∧ Function.Injective v ∧ laxL hsol t = P * Matrix.diagonal v * P⁻¹ := by
  rw [hasNonSingularSpectrum_iff_charpoly_separable_at hsol t,
    charpoly_separable_iff_exists_diag_injective]
/-- The sum of eigenvalues of $L(0)$ is real. -/
theorem sum_eigenvalues_im_eq_zero (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℂ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P)
    (hL : laxL hsol 0 = P * Matrix.diagonal v * P⁻¹) : (∑ j : Fin N, v j).im = 0 := by
  have htr : ∑ j : Fin N, v j = ∑ j : Fin N, poleVelocity m₀ (s 0) (x 0) j := by
    rw [← trace_laxL hsol 0, hL, Matrix.trace_mul_cycle,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]
    simp [Matrix.trace]
  rw [htr]
  exact sum_poleVelocity_im_eq_zero (hsol.constraints 0 trivial) (hsol.spin_ne_zero 0 trivial)

private lemma cauchy_hermitian_pos_aux : ∀ {n : ℕ} {p : Fin n → ℂ}, (∀ j, 0 < (p j).im) →
    Function.Injective p → ∀ d : Fin n → ℂ,
    0 ≤ (∑ j, ∑ k, conj (d j) * (Complex.I / (p k - conj (p j))) * d k).re ∧
    ((∑ j, ∑ k, conj (d j) * (Complex.I / (p k - conj (p j))) * d k).re = 0 → d = 0)
  | 0, _, _, _, d => ⟨by simp, fun _ ↦ Subsingleton.elim d 0⟩
  | n + 1, p, him, hinj, d => by
    have hne_conj : ∀ j k, p j ≠ conj (p k) := fun j k h ↦ by
      have := congr_arg Complex.im h; simp at this; linarith [him j, him k]
    let y : ℝ := (p 0).im; have hy : 0 < y := him 0
    let b k := (p k - p 0) / (p k - conj (p 0))
    let S := ∑ k, d k * (Complex.I / (p k - conj (p 0)))
    let K := ∑ j, ∑ k, conj (d j) * (Complex.I / (p k - conj (p j))) * d k
    let Q := ∑ j : Fin n, ∑ k : Fin n, conj (b j.succ * d j.succ) *
      (Complex.I / (p k.succ - conj (p j.succ))) * (b k.succ * d k.succ)
    have hsplit : K = ((2 * y * ‖S‖ ^ 2 : ℝ) : ℂ) + Q := by
      rw [Complex.ofReal_mul, show ((2 * y : ℝ) : ℂ) = -Complex.I * (p 0 - conj (p 0)) by
          apply Complex.ext <;> simp [y]; ring, Complex.ofReal_pow, ← Complex.conj_mul',
        show Q = ∑ j, ∑ k, conj (b j * d j) * (Complex.I / (p k - conj (p j))) * (b k * d k) by
          simp only [Q, Fin.sum_univ_succ, b, sub_self, zero_div, zero_mul, map_zero, zero_add,
            mul_zero, sum_const_zero]]
      simp only [S, map_sum, mul_sum, sum_mul]; rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ by
        rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
        have := sub_ne_zero.mpr (hne_conj k j); have := sub_ne_zero.mpr (hne_conj 0 j)
        have := sub_ne_zero.mpr (hne_conj k 0); have := sub_ne_zero.mpr (hne_conj 0 j).symm
        simp only [b, map_mul, map_div₀, Complex.conj_I, map_sub, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; field_simp; ring_nf; simp only [Complex.I_sq]; ring
    obtain ⟨hQnn, hQ0⟩ := cauchy_hermitian_pos_aux (fun j ↦ him j.succ)
      (fun _ _ h ↦ Fin.succ_injective _ (hinj h)) (fun j ↦ b j.succ * d j.succ)
    have hre : K.re = 2 * y * ‖S‖ ^ 2 + Q.re := by rw [hsplit, Complex.add_re, Complex.ofReal_re]
    refine ⟨by change 0 ≤ K.re; rw [hre]; nlinarith [sq_nonneg ‖S‖], fun h0 ↦ ?_⟩
    change K.re = 0 at h0; rw [hre] at h0
    have hS0 : S = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖S‖]))
    have hdsucc : ∀ k : Fin n, d k.succ = 0 := fun k ↦ (mul_eq_zero.mp
      (congr_fun (hQ0 (by nlinarith [sq_nonneg ‖S‖])) k)).resolve_left <| div_ne_zero
      (sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero k (hinj h)) (sub_ne_zero.mpr (hne_conj k.succ 0))
    refine funext (Fin.cases ?_ hdsucc)
    simp only [S, Fin.sum_univ_succ, hdsucc, zero_mul, sum_const_zero, add_zero] at hS0
    exact (mul_eq_zero.mp hS0).resolve_right
      (div_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (hne_conj 0 0)))

private lemma hermitian_quadForm_im_zero {M : Matrix (Fin N) (Fin N) ℂ} (hM : Mᴴ = M)
    (c : Fin N → ℂ) : (dotProduct (star c) (M *ᵥ c)).im = 0 := by
  have hconj : conj (dotProduct (star c) (M *ᵥ c)) = dotProduct (star c) (M *ᵥ c) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hjk := congr_fun (congr_fun hM k) j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hjk; rw [hjk]; ring
  have := congr_arg Complex.im hconj; simp only [Complex.conj_im] at this; linarith

/-- Every eigenvalue of $L(t)$ is real, via the strictly positive-definite Cauchy Gram matrix $G$
satisfying $G^{\dagger} = G$ and $(G L)^{\dagger} = G L$. -/
theorem laxL_isRoot_charpoly_im_eq_zero (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    {lam : ℂ} (hlam : (laxL hsol t).charpoly.IsRoot lam) : lam.im = 0 := by
  obtain ⟨-, him, hinj, hss, hsb⟩ := hsol.constraints t trivial
  have hne_conj : ∀ j k, x t j ≠ conj (x t k) := fun j k h ↦ by
    have := congr_arg Complex.im h; simp at this; linarith [him j, him k]
  let u := halfSpinE hsol t; let w := halfSpinXi hsol t
  let A j := pauliC (s t j); let B j := matrixFieldAt m₀ A (x t) j
  let v j := poleVelocity m₀ (s t) (x t) j; let L := laxL hsol t
  let κ j k := Complex.I / (x t k - conj (x t j))
  have hA_eq : ∀ j, A j = Matrix.vecMulVec (u j) (w j) :=
    fun j ↦ (halfSpinE_mul_halfSpinXi hsol t j).symm
  have hAmulVec : ∀ (m : Fin N) (z : Fin 2 → ℂ), A m *ᵥ z = (dotProduct (w m) z) • u m :=
    fun m z ↦ funext fun r ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA_eq m, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul]; ring
  have hBu : ∀ k, B k *ᵥ u k = -(v k • u k) := fun k ↦ by
    have hBA : B k * A k = -(v k • A k) := by
      rw [poleVelocity_smul_pauliC_eq_mul (hss k) (hsol.spin_ne_zero t trivial k) (hsb k)]
      exact eq_neg_of_add_eq_zero_right <| by
        change pauliC (s t k) * matrixFieldAt m₀ (fun j ↦ pauliC (s t j)) (x t) k +
          matrixFieldAt m₀ (fun j ↦ pauliC (s t j)) (x t) k * pauliC (s t k) = 0
        rw [← pauliC_spinFieldAt, show pauliC (s t k) * pauliC (spinFieldAt m₀ (s t) (x t) k) +
            pauliC (spinFieldAt m₀ (s t) (x t) k) * pauliC (s t k) =
            (2 * dotProduct (s t k) (spinFieldAt m₀ (s t) (x t) k)) • 1 by
          rw [pauliC_mul_pauliC, pauliC_mul_pauliC, dotProduct_comm _ (s t k),
            ← cross_anticomm (s t k), map_neg, smul_neg]
          ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
          ring, hsb k, mul_zero, zero_smul]
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 2, w k c₀ ≠ 0 := by
      by_contra h; push Not at h; exact halfSpinXi_ne_zero hsol t k (funext h)
    ext r; have hrc := congr_fun (congr_fun hBA r) c₀
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, Fin.sum_univ_two,
      smul_eq_mul, hA_eq k, Matrix.vecMulVec_apply] at hrc
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]; exact mul_right_cancel₀ hc₀ (by linear_combination hrc)
  let G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k ↦ κ j k * dotProduct (star (u j)) (u k)
  have hcoeff : ∀ j k, conj (κ k j) = κ j k := fun j k ↦ by
    simp only [κ, map_div₀, Complex.conj_I, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [show conj (x t j) - x t k = -(x t k - conj (x t j)) by ring, div_neg, neg_div, neg_neg]
  have hG_herm : Gᴴ = G := Matrix.ext fun j k ↦ by
    simp only [Matrix.conjTranspose_apply, G, Matrix.of_apply, Complex.star_def, map_mul, hcoeff]
    congr 1; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hGL_herm : (G * L)ᴴ = G * L := by
    have hGL_entry : ∀ j k : Fin N, (G * L) j k = κ j k * dotProduct (star (u j))
        ((-TauCeti.pauli m₀ - ∑ m : Fin N, ((x t k - conj (x t m))⁻¹) • (A m)ᴴ -
          ∑ m : Fin N, ((conj (x t j) - x t m)⁻¹) • A m) *ᵥ u k) := fun j k ↦ by
      rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ k),
        show G j k * L k k = κ j k * dotProduct (star (u j)) (-(B k *ᵥ u k)) by
          simp only [G, L, laxL_apply, Matrix.of_apply, ↓reduceIte, hBu k, neg_neg, dotProduct_smul,
            smul_eq_mul]; ring,
        show ∑ m ∈ univ.erase k, G j m * L m k = κ j k * dotProduct (star (u j))
            (((∑ m ∈ univ.erase k, ((x t k - x t m)⁻¹) • A m) -
              ∑ m : Fin N, ((conj (x t j) - x t m)⁻¹) • A m) *ᵥ u k) by
          rw [Matrix.sub_mulVec, show (∑ m : Fin N, ((conj (x t j) - x t m)⁻¹) • A m) *ᵥ u k =
              (∑ m ∈ univ.erase k, ((conj (x t j) - x t m)⁻¹) • A m) *ᵥ u k by
            rw [← add_sum_erase _ _ (mem_univ k), Matrix.add_mulVec, Matrix.smul_mulVec, hAmulVec,
              halfSpinXi_dot_self hsol t k, zero_smul, smul_zero, zero_add],
            ← Matrix.sub_mulVec, ← sum_sub_distrib, Matrix.sum_mulVec, dotProduct_sum, mul_sum]
          refine sum_congr rfl fun m hm ↦ ?_; have hmk := ne_of_mem_erase hm
          have := sub_ne_zero.mpr (hne_conj m j); have := sub_ne_zero.mpr (hne_conj k j)
          have := sub_ne_zero.mpr (hne_conj m j).symm
          have : x t k - x t m ≠ 0 := sub_ne_zero.mpr fun h ↦ hmk (hinj h).symm
          have : x t m - x t k ≠ 0 := sub_ne_zero.mpr fun h ↦ hmk (hinj h)
          simp only [G, L, κ, Matrix.of_apply, laxL_apply, hmk, ↓reduceIte, Matrix.sub_mulVec,
            Matrix.smul_mulVec, hAmulVec m (u k), dotProduct_sub, dotProduct_smul, smul_eq_mul]
          field_simp; ring,
        ← mul_add, ← dotProduct_add, ← Matrix.neg_mulVec, ← Matrix.add_mulVec]
      congr 2; congr 1; simp only [B, matrixFieldAt_def]; abel
    ext j k; rw [Matrix.conjTranspose_apply, Complex.star_def, hGL_entry k j, hGL_entry j k,
      map_mul, hcoeff, show ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2 → ℂ),
        conj (dotProduct (star a) (M *ᵥ b)) = dotProduct (star b) (Mᴴ *ᵥ a) from fun M a b ↦ by
        simp [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring]
    congr 2; congr 1
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli m₀).eq,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_inv₀, map_sub,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; abel
  obtain ⟨c, hc_ne, hLc⟩ := exists_eigenvector_of_isRoot_charpoly hlam
  have hG_re_pos : 0 < (dotProduct (star c) (G *ᵥ c)).re := by
    have hsum : dotProduct (star c) (G *ᵥ c) =
        ∑ r : Fin 2, ∑ j, ∑ k, conj (c j * u j r) * κ j k * (c k * u k r) := by
      simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Pi.star_apply, Complex.star_def,
        mul_sum, Fin.sum_univ_two, map_mul]
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ by
        rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by ring
    obtain ⟨h0nn, h0z⟩ := cauchy_hermitian_pos_aux him hinj (fun k ↦ c k * u k 0)
    obtain ⟨h1nn, h1z⟩ := cauchy_hermitian_pos_aux him hinj (fun k ↦ c k * u k 1)
    have hnn : 0 ≤ (dotProduct (star c) (G *ᵥ c)).re := by
      rw [hsum, Fin.sum_univ_two, Complex.add_re]; linarith
    refine lt_of_le_of_ne hnn fun h0 ↦ hc_ne (funext fun k ↦ ?_)
    have hre0 : (∑ j, ∑ k, conj (c j * u j 0) * κ j k * (c k * u k 0)).re +
        (∑ j, ∑ k, conj (c j * u j 1) * κ j k * (c k * u k 1)).re = 0 := by
      rw [hsum, Fin.sum_univ_two, Complex.add_re] at h0; exact h0.symm
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin 2, u k r₀ ≠ 0 := by
      by_contra h; push Not at h; exact halfSpinE_ne_zero hsol t k (funext h)
    refine (mul_eq_zero.mp ?_).resolve_right hr₀
    fin_cases r₀
    · exact congr_fun (h0z (by linarith)) k
    · exact congr_fun (h1z (by linarith)) k
  have hGL_im := hermitian_quadForm_im_zero hGL_herm c
  rw [show dotProduct (star c) ((G * L) *ᵥ c) = lam * dotProduct (star c) (G *ᵥ c) by
    rw [← Matrix.mulVec_mulVec, hLc, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul],
    Complex.mul_im, hermitian_quadForm_im_zero hG_herm c, mul_zero, zero_add] at hGL_im
  exact (mul_eq_zero.mp hGL_im).resolve_right hG_re_pos.ne'

/-- Reality of eigenvalues: whenever $L(0) = P \mathrm{diag}(v) P^{-1}$ with $P$ invertible,
every eigenvalue $v_j$ is real. -/
theorem nonSingularSpectrum_eigenvalues_real (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℂ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P)
    (hL : laxL hsol 0 = P * Matrix.diagonal v * P⁻¹) : ∀ j : Fin N, (v j).im = 0 := by
  intro j; apply laxL_isRoot_charpoly_im_eq_zero hsol 0
  obtain ⟨u, hu⟩ := hP
  rw [hL, ← hu, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal, Polynomial.IsRoot.def,
    Polynomial.eval_prod]
  exact Finset.prod_eq_zero (mem_univ j) (by simp)

end HalfSpinAndLax

end Papers.arxiv_2502_08604
