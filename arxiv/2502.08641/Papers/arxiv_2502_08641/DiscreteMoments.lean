module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.SpectralDiff

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Discrete Wannier Moments and Quadrature Convergence (Section 7)

This file formalizes the spectral-differentiation quadrature formulas for the Wannier center and
second moment (`rmk:var`) and their uniform exponential convergence on `N × N` grids for
real-analytic $\Lambda^*$-periodic eigenvector assignments from Section 7 of Hanwen Zhang,
*"Constructing optimal Wannier functions via potential theory: isolated single band for matrix
models"* (`arXiv:2502.08641v3`):

* `discreteDerivX`, `discreteDerivY`: discrete Cartesian derivatives via spectral partials and
  chain rule.
* `discreteWannierCenter`, `discreteWannierSecondMoment`: 2D trapezoidal quadrature approximations
  of `wannierCenterIntegral` and `wannierSecondMomentIntegral`.
* `discreteMoments_exp_convergence`: exponential convergence of discrete Wannier center and
  second moment as `N → ∞` over even grid sizes.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-- Discrete Cartesian derivative `∂_{k_x} \tilde{u}` via chain rule (`rmk:var`, line 2234). -/
def discreteDerivX {n : Type*} (L : Lattice2D) (N : ℕ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) (i : n) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    (L.a₁ 0 * spectralPartial1 N (fun p ↦ uGrid p i) j +
      L.a₂ 0 * spectralPartial2 N (fun p ↦ uGrid p i) j)

theorem discreteDerivX_def {n : Type*} (L : Lattice2D) (N : ℕ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) (i : n) :
    discreteDerivX L N uGrid j i = (1 / (2 * Real.pi) : ℂ) *
      (L.a₁ 0 * spectralPartial1 N (fun p ↦ uGrid p i) j +
        L.a₂ 0 * spectralPartial2 N (fun p ↦ uGrid p i) j) := by
  rw [discreteDerivX]

/-- Discrete Cartesian derivative `∂_{k_y} \tilde{u}` via chain rule (`rmk:var`, line 2235). -/
def discreteDerivY {n : Type*} (L : Lattice2D) (N : ℕ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) (i : n) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    (L.a₁ 1 * spectralPartial1 N (fun p ↦ uGrid p i) j +
      L.a₂ 1 * spectralPartial2 N (fun p ↦ uGrid p i) j)

theorem discreteDerivY_def {n : Type*} (L : Lattice2D) (N : ℕ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) (i : n) :
    discreteDerivY L N uGrid j i = (1 / (2 * Real.pi) : ℂ) *
      (L.a₁ 1 * spectralPartial1 N (fun p ↦ uGrid p i) j +
        L.a₂ 1 * spectralPartial2 N (fun p ↦ uGrid p i) j) := by
  rw [discreteDerivY]

/-- Discrete trapezoidal quadrature approximation of the Wannier center `⟨R⟩` (`rmk:var`, lines
2241–2242). -/
def discreteWannierCenter {n : Type*} [Fintype n] (L : Lattice2D) (N : ℕ)
    (uGrid : ℤ × ℤ → n → ℂ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (N : ℝ) ^ 2) • WithLp.toLp 2
    ![(Complex.I * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        star (uGrid (j₁, j₂)) ⬝ᵥ discreteDerivX L N uGrid (j₁, j₂)).re,
      (Complex.I * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        star (uGrid (j₁, j₂)) ⬝ᵥ discreteDerivY L N uGrid (j₁, j₂)).re]

theorem discreteWannierCenter_def {n : Type*} [Fintype n] (L : Lattice2D) (N : ℕ)
    (uGrid : ℤ × ℤ → n → ℂ) :
    discreteWannierCenter L N uGrid = (1 / (N : ℝ) ^ 2) • WithLp.toLp 2
      ![(Complex.I * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
          star (uGrid (j₁, j₂)) ⬝ᵥ discreteDerivX L N uGrid (j₁, j₂)).re,
        (Complex.I * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
          star (uGrid (j₁, j₂)) ⬝ᵥ discreteDerivY L N uGrid (j₁, j₂)).re] := by
  rw [discreteWannierCenter]

/-- Discrete trapezoidal quadrature approximation of the Wannier second moment `⟨‖R‖²⟩`
(`rmk:var`, line 2247). -/
def discreteWannierSecondMoment {n : Type*} [Fintype n] (L : Lattice2D) (N : ℕ)
    (uGrid : ℤ × ℤ → n → ℂ) : ℝ :=
  (1 / (N : ℝ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
    ((star (discreteDerivX L N uGrid (j₁, j₂)) ⬝ᵥ discreteDerivX L N uGrid (j₁, j₂)).re +
     (star (discreteDerivY L N uGrid (j₁, j₂)) ⬝ᵥ discreteDerivY L N uGrid (j₁, j₂)).re)

theorem discreteWannierSecondMoment_def {n : Type*} [Fintype n] (L : Lattice2D) (N : ℕ)
    (uGrid : ℤ × ℤ → n → ℂ) :
    discreteWannierSecondMoment L N uGrid = (1 / (N : ℝ) ^ 2) *
      ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        ((star (discreteDerivX L N uGrid (j₁, j₂)) ⬝ᵥ discreteDerivX L N uGrid (j₁, j₂)).re +
         (star (discreteDerivY L N uGrid (j₁, j₂)) ⬝ᵥ discreteDerivY L N uGrid (j₁, j₂)).re) := by
  rw [discreteWannierSecondMoment]

private lemma kDerivXY_eq_kappaDeriv {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ)
    (k : EuclideanSpace ℝ (Fin 2)) (i : n) :
    kDerivX u k i = ((L.a₁ 0 / (2 * Real.pi)) : ℂ) * kappaDeriv1 L (fun x ↦ u x i) k +
        ((L.a₂ 0 / (2 * Real.pi)) : ℂ) * kappaDeriv2 L (fun x ↦ u x i) k ∧
    kDerivY u k i = ((L.a₁ 1 / (2 * Real.pi)) : ℂ) * kappaDeriv1 L (fun x ↦ u x i) k +
        ((L.a₂ 1 / (2 * Real.pi)) : ℂ) * kappaDeriv2 L (fun x ↦ u x i) k := by
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ u k v i = fderiv ℝ (fun x ↦ u x i) k v := fun v ↦ by
    have hpi := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).hasFDerivAt.comp
      k (hu k trivial).differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (fun (L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) ↦ L' v) hpi).symm
  have hbasis : ∀ c : Fin 2, EuclideanSpace.single c (1 : ℝ) =
      (L.a₁ c / (2 * Real.pi)) • L.b₁ + (L.a₂ c / (2 * Real.pi)) • L.b₂ := fun c ↦ by
    have h0 := L.kEquiv.apply_symm_apply (EuclideanSpace.single c (1 : ℝ))
    rw [L.kEquiv_symm_apply, L.kEquiv_apply] at h0
    have hi : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, EuclideanSpace.single c (1 : ℝ)⟫ = v c :=
      fun v ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases c <;> simp [RCLike.inner_apply]
    ext j
    rw [← h0]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rw [Fourier.kDerivX_def, hcomp, hbasis 0, map_add, map_smul, map_smul,
      ← Fourier.kappaDeriv1_def, ← Fourier.kappaDeriv2_def, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  · rw [Fourier.kDerivY_def, hcomp, hbasis 1, map_add, map_smul, map_smul,
      ← Fourier.kappaDeriv1_def, ← Fourier.kappaDeriv2_def, Complex.real_smul, Complex.real_smul]
    push_cast; ring

private lemma combine_exp_bounds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, ∃ C > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ N : ℕ, 0 < N → Even N → f i N < C * Real.exp (-a * N)) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ i ∈ s, ∀ N : ℕ, 0 < N → Even N → f i N < C * Real.exp (-a * N) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 1, one_pos, fun i hi ↦ by simp at hi⟩
  | insert j s hj ih =>
    obtain ⟨C₁, hC₁, a₁, ha₁, h₁⟩ := hf j (Finset.mem_insert_self j s)
    obtain ⟨C₂, hC₂, a₂, ha₂, h₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), min a₁ a₂, lt_min ha₁ ha₂,
      fun i hi N hN hNeven ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact lt_of_lt_of_le (h₁ N hN hNeven) (mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (by nlinarith [min_le_left a₁ a₂]))
        (Real.exp_pos _).le (by positivity))
    · exact lt_of_lt_of_le (h₂ i his N hN hNeven) (mul_le_mul (le_max_right _ _)
        (Real.exp_le_exp.mpr (by nlinarith [min_le_right a₁ a₂]))
        (Real.exp_pos _).le (by positivity))

private lemma exists_bound_of_isReciprocalPeriodic {E : Type*} [NormedAddCommGroup E]
    (L : Lattice2D) {g : EuclideanSpace ℝ (Fin 2) → E} (hg : Continuous g)
    (hper : L.IsReciprocalPeriodic g) : ∃ M ≥ (0 : ℝ), ∀ k, ‖g k‖ ≤ M := by
  obtain ⟨M, hM⟩ := L.isCompact_recCell.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun k ↦ ?_⟩
  let κ : Fin 2 → ℝ := L.kEquiv.symm k
  let m : Fin 2 → ℤ := fun i ↦ ⌊κ i + 1 / 2⌋
  have hk_shift : k - L.recVec m = L.kEquiv (fun i ↦ κ i - m i) := by
    conv_lhs => rw [← L.kEquiv.apply_symm_apply k, ← L.kEquiv_int_eq_recVec]
    rw [← map_sub]
    rfl
  have hk_mem : k - L.recVec m ∈ L.recCell := by
    rw [hk_shift, L.recCell_def]
    refine ⟨fun i ↦ κ i - m i, fun i _ ↦ ?_, rfl⟩
    have hfl := Int.floor_le (κ i + 1 / 2)
    have hlt := Int.lt_floor_add_one (κ i + 1 / 2)
    exact ⟨by linarith, by linarith⟩
  have hgk : g k = g (k - L.recVec m) := by
    simpa [sub_add_cancel] using hper (k - L.recVec m) m
  rw [hgk]
  exact (hM _ hk_mem).trans (le_max_left _ _)

private lemma kappaMap_analyticOnNhd (L : Lattice2D) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ L.kEquiv ![p.1, p.2]) Set.univ := by
  let clm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight L.b₁ +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight L.b₂
  have heq : (fun p : ℝ × ℝ ↦ L.kEquiv ![p.1, p.2]) = clm := funext fun p ↦ by
    rw [L.kEquiv_apply]; simp [clm, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]; exact fun p _ ↦ clm.analyticAt p

private lemma analytic_dotProduct_kappa {n : Type*} [Fintype n] (L : Lattice2D)
    {f g : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦
      star (f (L.kEquiv ![p.1, p.2])) ⬝ᵥ g (L.kEquiv ![p.1, p.2])) Set.univ := by
  have hk := kappaMap_analyticOnNhd L
  have hfk : AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ f (L.kEquiv ![q.1, q.2])) Set.univ :=
    hf.comp hk (Set.mapsTo_univ _ _)
  have hgk : AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ g (L.kEquiv ![q.1, q.2])) Set.univ :=
    hg.comp hk (Set.mapsTo_univ _ _)
  intro p _
  have hterm : ∀ i : n, AnalyticAt ℝ (fun q : ℝ × ℝ ↦
      Complex.conjCLE (f (L.kEquiv ![q.1, q.2]) i) * g (L.kEquiv ![q.1, q.2]) i) p := fun i ↦
    ((Complex.conjCLE.analyticAt _).comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp
        (hfk p trivial))).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp
        (hgk p trivial))
  simpa [dotProduct] using Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ hterm i

private lemma periodic_kappa1 {n : Type*} (L : Lattice2D)
    {f g : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hf : L.IsReciprocalPeriodic f)
    (hg : L.IsReciprocalPeriodic g) (op : (n → ℂ) → (n → ℂ) → ℂ) (κ₂ : ℝ) :
    Function.Periodic (fun κ₁ ↦ op (f (L.kEquiv ![κ₁, κ₂])) (g (L.kEquiv ![κ₁, κ₂]))) 1 := by
  intro κ₁
  have hpt : L.kEquiv ![κ₁ + 1, κ₂] = L.kEquiv ![κ₁, κ₂] + L.recVec ![1, 0] := by
    rw [← L.kEquiv_int_eq_recVec, ← map_add]
    congr 1; ext i; fin_cases i <;> simp
  dsimp only; rw [hpt, hf _ ![1, 0], hg _ ![1, 0]]

private lemma periodic_kappa2 {n : Type*} (L : Lattice2D)
    {f g : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hf : L.IsReciprocalPeriodic f)
    (hg : L.IsReciprocalPeriodic g) (op : (n → ℂ) → (n → ℂ) → ℂ) (κ₁ : ℝ) :
    Function.Periodic (fun κ₂ ↦ op (f (L.kEquiv ![κ₁, κ₂])) (g (L.kEquiv ![κ₁, κ₂]))) 1 := by
  intro κ₂
  have hpt : L.kEquiv ![κ₁, κ₂ + 1] = L.kEquiv ![κ₁, κ₂] + L.recVec ![0, 1] := by
    rw [← L.kEquiv_int_eq_recVec, ← map_add]
    congr 1; ext i; fin_cases i <;> simp
  dsimp only; rw [hpt, hf _ ![0, 1], hg _ ![0, 1]]

private lemma trapz2D_unit_eq_sum {N : ℕ} (hNeven : Even N) (F : ℤ → ℤ → ℂ)
    (f : ℝ × ℝ → ℂ) (hf : ∀ j₁ j₂ : ℤ, f ((j₁ : ℝ) / N, (j₂ : ℝ) / N) = F j₁ j₂) :
    trapezoidalIntegralCentered2D 1 1 N N f =
      (1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N, F j₁ j₂ := by
  rw [trapezoidalIntegralCentered2D_def]
  simp only [trapezoidalIntegralCentered1D_def, ← gridIndex_eq_centered_of_even hNeven,
    Complex.ofReal_one, one_div]
  calc ((N : ℂ)⁻¹) * ∑ j₁ ∈ gridIndex N,
          ((N : ℂ)⁻¹) * ∑ j₂ ∈ gridIndex N, f ((j₁ : ℝ) / N, (j₂ : ℝ) / N)
      = ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
          ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N, F j₁ j₂ := by
        simp_rw [← Finset.mul_sum, hf]; ring
    _ = ((N : ℂ) ^ 2)⁻¹ * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N, F j₁ j₂ := by
        rw [sq, mul_inv]

private lemma continuous_sum_univ {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {f : ι → E → ℂ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hs : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hs Finset.univ

private lemma kDerivX_analyticOnNhd {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_ana : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (kDerivX u) Set.univ := by
  have h := (ContinuousLinearMap.apply ℝ (n → ℂ)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).comp_analyticOnNhd hu_ana.fderiv
  have heq : kDerivX u = (ContinuousLinearMap.apply ℝ (n → ℂ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) ∘ fderiv ℝ u :=
    funext fun k ↦ Fourier.kDerivX_def u k
  rw [heq]; exact h

private lemma kDerivY_analyticOnNhd {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_ana : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (kDerivY u) Set.univ := by
  have h := (ContinuousLinearMap.apply ℝ (n → ℂ)
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).comp_analyticOnNhd hu_ana.fderiv
  have heq : kDerivY u = (ContinuousLinearMap.apply ℝ (n → ℂ)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) ∘ fderiv ℝ u :=
    funext fun k ↦ Fourier.kDerivY_def u k
  rw [heq]; exact h

private lemma kDerivX_isReciprocalPeriodic {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_per : L.IsReciprocalPeriodic u) :
    L.IsReciprocalPeriodic (kDerivX u) := fun k m ↦
  hu_per.fderiv_apply (EuclideanSpace.single 0 (1 : ℝ)) k m

private lemma kDerivY_isReciprocalPeriodic {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_per : L.IsReciprocalPeriodic u) :
    L.IsReciprocalPeriodic (kDerivY u) := fun k m ↦
  hu_per.fderiv_apply (EuclideanSpace.single 1 (1 : ℝ)) k m

private lemma discreteDeriv_comp_exp_convergence {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_ana : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) (i : n) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      (∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N,
        ‖discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) i -
            kDerivX u (gridPoints L N j₁ j₂) i‖ < C * Real.exp (-a * N)) ∧
      (∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N,
        ‖discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) i -
            kDerivY u (gridPoints L N j₁ j₂) i‖ < C * Real.exp (-a * N)) := by
  have hui_ana : AnalyticOnNhd ℝ (fun k ↦ u k i) Set.univ := fun k _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt (u k)).comp
      (hu_ana k trivial)
  have hui_per : L.IsReciprocalPeriodic (fun k ↦ u k i) := fun k m ↦ congr_fun (hu_per k m) i
  obtain ⟨C₁, hC₁, a₁, ha₁, hp1⟩ := spectralPartial1_exp_convergence L hui_ana hui_per
  obtain ⟨C₂, hC₂, a₂, ha₂, hp2⟩ := spectralPartial2_exp_convergence L hui_ana hui_per
  let M : ℝ := (|L.a₁ 0| + |L.a₂ 0| + |L.a₁ 1| + |L.a₂ 1| + 1) / (2 * Real.pi)
  refine ⟨M * (C₁ + C₂), by positivity, min a₁ a₂, lt_min ha₁ ha₂, fun N hN hNeven ↦ ?_⟩
  have hsgrid : (fun p ↦ u (gridPoints L N p.1 p.2) i) = sampleGrid L N (fun k ↦ u k i) := by
    ext p; simp [sampleGrid_def, gridPoints_def, gridKappa_def]
  have ha_le1 : Real.exp (-a₁ * N) ≤ Real.exp (-(min a₁ a₂) * N) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left a₁ a₂])
  have ha_le2 : Real.exp (-a₂ * N) ≤ Real.exp (-(min a₁ a₂) * N) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right a₁ a₂])
  have hbound : ∀ (c₁ c₂ : ℝ) (j₁ j₂ : ℤ),
      |c₁| + 1 ≤ |L.a₁ 0| + |L.a₂ 0| + |L.a₁ 1| + |L.a₂ 1| + 1 →
      |c₂| + 1 ≤ |L.a₁ 0| + |L.a₂ 0| + |L.a₁ 1| + |L.a₂ 1| + 1 →
      j₁ ∈ gridIndex N → j₂ ∈ gridIndex N →
      ‖(1 / (2 * Real.pi) : ℂ) * ((c₁ : ℂ) * spectralPartial1 N (sampleGrid L N
          (fun k ↦ u k i)) (j₁, j₂) + (c₂ : ℂ) * spectralPartial2 N (sampleGrid L N
          (fun k ↦ u k i)) (j₁, j₂)) -
        (((c₁ : ℂ) / (2 * Real.pi)) * kappaDeriv1 L (fun x ↦ u x i) (gridPoints L N j₁ j₂) +
          ((c₂ : ℂ) / (2 * Real.pi)) * kappaDeriv2 L (fun x ↦ u x i) (gridPoints L N j₁ j₂))‖ <
        M * (C₁ + C₂) * Real.exp (-(min a₁ a₂) * N) := by
    intro c₁ c₂ j₁ j₂ hle1 hle2 hj₁ hj₂
    have hpt : L.kEquiv ![(j₁ : ℝ) / N, (j₂ : ℝ) / N] = gridPoints L N j₁ j₂ := by
      simp [gridPoints_def, gridKappa_def]
    have hs1 := hp1 N hN hNeven j₁ hj₁ j₂ hj₂
    have hs2 := hp2 N hN hNeven j₁ hj₁ j₂ hj₂
    rw [hpt] at hs1 hs2
    rw [show (1 / (2 * Real.pi) : ℂ) * ((c₁ : ℂ) * spectralPartial1 N (sampleGrid L N
          (fun k ↦ u k i)) (j₁, j₂) + (c₂ : ℂ) * spectralPartial2 N (sampleGrid L N
          (fun k ↦ u k i)) (j₁, j₂)) -
        (((c₁ : ℂ) / (2 * Real.pi)) * kappaDeriv1 L (fun x ↦ u x i) (gridPoints L N j₁ j₂) +
          ((c₂ : ℂ) / (2 * Real.pi)) * kappaDeriv2 L (fun x ↦ u x i) (gridPoints L N j₁ j₂)) =
        (1 / (2 * Real.pi) : ℂ) * ((c₁ : ℂ) * (spectralPartial1 N (sampleGrid L N
            (fun k ↦ u k i)) (j₁, j₂) -
          kappaDeriv1 L (fun x ↦ u x i) (gridPoints L N j₁ j₂)) +
        (c₂ : ℂ) * (spectralPartial2 N (sampleGrid L N (fun k ↦ u k i)) (j₁, j₂) -
          kappaDeriv2 L (fun x ↦ u x i) (gridPoints L N j₁ j₂))) by ring]
    rw [norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / (2 * Real.pi)) * ‖(c₁ : ℂ) * (spectralPartial1 N (sampleGrid L N
            (fun k ↦ u k i)) (j₁, j₂) -
          kappaDeriv1 L (fun x ↦ u x i) (gridPoints L N j₁ j₂)) +
        (c₂ : ℂ) * (spectralPartial2 N (sampleGrid L N (fun k ↦ u k i)) (j₁, j₂) -
          kappaDeriv2 L (fun x ↦ u x i) (gridPoints L N j₁ j₂))‖
        ≤ (1 / (2 * Real.pi)) * (|c₁| * ‖spectralPartial1 N (sampleGrid L N
            (fun k ↦ u k i)) (j₁, j₂) -
          kappaDeriv1 L (fun x ↦ u x i) (gridPoints L N j₁ j₂)‖ +
          |c₂| * ‖spectralPartial2 N (sampleGrid L N (fun k ↦ u k i)) (j₁, j₂) -
            kappaDeriv2 L (fun x ↦ u x i) (gridPoints L N j₁ j₂)‖) := by
          gcongr; refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rfl
      _ < (1 / (2 * Real.pi)) * ((|c₁| + 1) * (C₁ * Real.exp (-a₁ * N)) +
            (|c₂| + 1) * (C₂ * Real.exp (-a₂ * N))) := by
          have hc1_pos : (0 : ℝ) < |c₁| + 1 := by positivity
          have hc2_pos : (0 : ℝ) < |c₂| + 1 := by positivity
          have ht1 : |c₁| * ‖spectralPartial1 N (sampleGrid L N (fun k ↦ u k i)) (j₁, j₂) -
              kappaDeriv1 L (fun x ↦ u x i) (gridPoints L N j₁ j₂)‖ <
              (|c₁| + 1) * (C₁ * Real.exp (-a₁ * N)) :=
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left hs1 hc1_pos)
          have ht2' : |c₂| * ‖spectralPartial2 N (sampleGrid L N (fun k ↦ u k i)) (j₁, j₂) -
              kappaDeriv2 L (fun x ↦ u x i) (gridPoints L N j₁ j₂)‖ <
              (|c₂| + 1) * (C₂ * Real.exp (-a₂ * N)) :=
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left hs2 hc2_pos)
          exact mul_lt_mul_of_pos_left (add_lt_add ht1 ht2') (by positivity)
      _ ≤ (1 / (2 * Real.pi)) *
            ((|L.a₁ 0| + |L.a₂ 0| + |L.a₁ 1| + |L.a₂ 1| + 1) *
                (C₁ * Real.exp (-(min a₁ a₂) * N)) +
              (|L.a₁ 0| + |L.a₂ 0| + |L.a₁ 1| + |L.a₂ 1| + 1) *
                (C₂ * Real.exp (-(min a₁ a₂) * N))) := by
          gcongr
      _ = M * (C₁ + C₂) * Real.exp (-(min a₁ a₂) * N) := by
          dsimp only [M]; ring
  refine ⟨fun j₁ hj₁ j₂ hj₂ ↦ ?_, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
  · rw [discreteDerivX_def, (kDerivXY_eq_kappaDeriv L hu_ana (gridPoints L N j₁ j₂) i).1, hsgrid]
    exact hbound (L.a₁ 0) (L.a₂ 0) j₁ j₂
      (by linarith [abs_nonneg (L.a₂ 0), abs_nonneg (L.a₁ 1), abs_nonneg (L.a₂ 1)])
      (by linarith [abs_nonneg (L.a₁ 0), abs_nonneg (L.a₁ 1), abs_nonneg (L.a₂ 1)]) hj₁ hj₂
  · rw [discreteDerivY_def, (kDerivXY_eq_kappaDeriv L hu_ana (gridPoints L N j₁ j₂) i).2, hsgrid]
    exact hbound (L.a₁ 1) (L.a₂ 1) j₁ j₂
      (by linarith [abs_nonneg (L.a₁ 0), abs_nonneg (L.a₂ 0), abs_nonneg (L.a₂ 1)])
      (by linarith [abs_nonneg (L.a₁ 0), abs_nonneg (L.a₂ 0), abs_nonneg (L.a₁ 1)]) hj₁ hj₂

private lemma discreteDeriv_unif_exp_convergence {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_ana : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      ∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N, ∀ i : n,
        ‖discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) i -
            kDerivX u (gridPoints L N j₁ j₂) i‖ +
        ‖discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) i -
            kDerivY u (gridPoints L N j₁ j₂) i‖ < C * Real.exp (-a * N) := by
  let errFin (i : n) (N : ℕ) : ℝ :=
    NNReal.toReal ((gridIndex N ×ˢ gridIndex N).sup (fun p ↦ Real.toNNReal (
      ‖discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) p i -
          kDerivX u (gridPoints L N p.1 p.2) i‖ +
      ‖discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) p i -
          kDerivY u (gridPoints L N p.1 p.2) i‖)))
  have hcomp_sup : ∀ i ∈ (Finset.univ : Finset n), ∃ C > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ N : ℕ, 0 < N → Even N → errFin i N < C * Real.exp (-a * N) := by
    intro i _
    obtain ⟨C, hC, a, ha, hi⟩ := discreteDeriv_comp_exp_convergence L hu_ana hu_per i
    refine ⟨2 * C + 1, by positivity, a, ha, fun N hN hNeven ↦ ?_⟩
    have hle : errFin i N ≤ (2 * C) * Real.exp (-a * N) := by
      dsimp only [errFin]
      rw [← Real.coe_toNNReal ((2 * C) * Real.exp (-a * N)) (by positivity)]
      exact NNReal.coe_le_coe.mpr <| Finset.sup_le fun p hp ↦ Real.toNNReal_le_toNNReal <| by
        rcases Finset.mem_product.mp hp with ⟨hj₁, hj₂⟩
        obtain ⟨hx, hy⟩ := hi N hN hNeven
        linarith [hx p.1 hj₁ p.2 hj₂, hy p.1 hj₁ p.2 hj₂]
    exact lt_of_le_of_lt hle (by nlinarith [Real.exp_pos (-a * N)])
  obtain ⟨Cd, hCd, ad, had, hCd_bound⟩ :=
    combine_exp_bounds (Finset.univ : Finset n) hcomp_sup
  refine ⟨Cd, hCd, ad, had, fun N hN hNeven j₁ hj₁ j₂ hj₂ i ↦ ?_⟩
  have hb := hCd_bound i (Finset.mem_univ i) N hN hNeven
  let g_err : ℤ × ℤ → NNReal := fun p ↦ Real.toNNReal (
    ‖discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) p i -
        kDerivX u (gridPoints L N p.1 p.2) i‖ +
    ‖discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) p i -
        kDerivY u (gridPoints L N p.1 p.2) i‖)
  have hpt_nn : g_err (j₁, j₂) ≤ (gridIndex N ×ˢ gridIndex N).sup g_err :=
    Finset.le_sup (Finset.mem_product.mpr ⟨hj₁, hj₂⟩)
  have hpt : ‖discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) i -
          kDerivX u (gridPoints L N j₁ j₂) i‖ +
      ‖discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) i -
          kDerivY u (gridPoints L N j₁ j₂) i‖ ≤ errFin i N := by
    have hcoe := NNReal.coe_le_coe.mpr hpt_nn
    simpa [g_err, errFin, Real.coe_toNNReal _ (by positivity)] using hcoe
  exact lt_of_le_of_lt hpt hb

private lemma integral_recCell_dot_eq {n : Type*} [Fintype n] (L : Lattice2D)
    {u v : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : Continuous u) (hv : Continuous v) :
    (L.cellArea / (2 * Real.pi) ^ 2) * (Complex.I * ∫ k in L.recCell,
        star (u k) ⬝ᵥ v k).re =
      (Complex.I * ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        star (u (L.kEquiv ![κ₁, κ₂])) ⬝ᵥ v (L.kEquiv ![κ₁, κ₂])).re := by
  have hca : L.cellArea ≠ 0 := L.cellArea_pos.ne'
  have hcanc : (L.cellArea / (2 * Real.pi) ^ 2) * ((2 * Real.pi) ^ 2 / L.cellArea) = 1 := by
    field_simp [hca, Real.pi_ne_zero]
  have hdot_cont : Continuous (fun k ↦ star (u k) ⬝ᵥ v k) := by
    change Continuous (fun k ↦ ∑ i : n, star (u k i) * v k i)
    exact continuous_sum_univ fun i ↦
      ((continuous_apply i).comp hu).star.mul ((continuous_apply i).comp hv)
  rw [Fourier.integral_recCell_eq L hdot_cont.continuousOn, real_smul,
    ← mul_assoc Complex.I ((_ : ℝ) : ℂ), mul_comm Complex.I ((_ : ℝ) : ℂ),
    mul_assoc ((_ : ℝ) : ℂ) Complex.I, Complex.re_ofReal_mul, ← mul_assoc, hcanc, one_mul]

private lemma re_div_sq_mul_I (N : ℕ) (S : ℂ) :
    (1 / (N : ℝ) ^ 2) * (Complex.I * S).re = (Complex.I * ((1 / (N : ℂ) ^ 2) * S)).re := by
  have hc : (1 / (N : ℂ) ^ 2) = ((1 / (N : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [mul_left_comm Complex.I (1 / (N : ℂ) ^ 2) S, hc, Complex.re_ofReal_mul]

private lemma discreteWannierCenter_exp_convergence {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_ana : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      ‖discreteWannierCenter L N (fun j ↦ u (gridPoints L N j.1 j.2)) -
          wannierCenterIntegral L u‖ < C * Real.exp (-a * N) := by
  have hkdx_ana := kDerivX_analyticOnNhd hu_ana
  have hkdy_ana := kDerivY_analyticOnNhd hu_ana
  have hkdx_per := kDerivX_isReciprocalPeriodic L hu_per
  have hkdy_per := kDerivY_isReciprocalPeriodic L hu_per
  obtain ⟨Cd, hCd, ad, had, hd_unif⟩ := discreteDeriv_unif_exp_convergence L hu_ana hu_per
  obtain ⟨Mu, hMu, hMu_b⟩ := exists_bound_of_isReciprocalPeriodic L hu_ana.continuous hu_per
  have hMu_comp : ∀ k i, ‖u k i‖ ≤ Mu := fun k i ↦ (norm_le_pi_norm (u k) i).trans (hMu_b k)
  let fX : ℝ × ℝ → ℂ := fun p ↦ star (u (L.kEquiv ![p.1, p.2])) ⬝ᵥ kDerivX u (L.kEquiv ![p.1, p.2])
  let fY : ℝ × ℝ → ℂ := fun p ↦ star (u (L.kEquiv ![p.1, p.2])) ⬝ᵥ kDerivY u (L.kEquiv ![p.1, p.2])
  have hfX_ana : AnalyticOnNhd ℝ fX Set.univ := analytic_dotProduct_kappa L hu_ana hkdx_ana
  have hfY_ana : AnalyticOnNhd ℝ fY Set.univ := analytic_dotProduct_kappa L hu_ana hkdy_ana
  have hfX_per1 : ∀ κ₂, Function.Periodic (fun κ₁ ↦ fX (κ₁, κ₂)) 1 :=
    periodic_kappa1 L hu_per hkdx_per (fun a b ↦ star a ⬝ᵥ b)
  have hfX_per2 : ∀ κ₁, Function.Periodic (fun κ₂ ↦ fX (κ₁, κ₂)) 1 :=
    periodic_kappa2 L hu_per hkdx_per (fun a b ↦ star a ⬝ᵥ b)
  have hfY_per1 : ∀ κ₂, Function.Periodic (fun κ₁ ↦ fY (κ₁, κ₂)) 1 :=
    periodic_kappa1 L hu_per hkdy_per (fun a b ↦ star a ⬝ᵥ b)
  have hfY_per2 : ∀ κ₁, Function.Periodic (fun κ₂ ↦ fY (κ₁, κ₂)) 1 :=
    periodic_kappa2 L hu_per hkdy_per (fun a b ↦ star a ⬝ᵥ b)
  obtain ⟨Cx, hCx, ax, hax, htx⟩ :=
    trapezoidalIntegralCentered2D_unit_exp_convergence hfX_ana hfX_per1 hfX_per2
  obtain ⟨Cy, hCy, ay, hay, hty⟩ :=
    trapezoidalIntegralCentered2D_unit_exp_convergence hfY_ana hfY_per1 hfY_per2
  have hint_x := integral_recCell_dot_eq L hu_ana.continuous hkdx_ana.continuous
  have hint_y := integral_recCell_dot_eq L hu_ana.continuous hkdy_ana.continuous
  let C1_tot : ℝ := 2 * (Fintype.card n : ℝ) * Mu * Cd + Cx + Cy + 1
  let a1_tot : ℝ := min ad (min ax ay)
  refine ⟨C1_tot, by positivity, a1_tot, lt_min had (lt_min hax hay), fun N hN hNeven ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : ((gridIndex N).card : ℝ) = N := by exact_mod_cast card_gridIndex_of_even hNeven
  have hquad_err : ∀ (g : EuclideanSpace ℝ (Fin 2) → n → ℂ)
      (dgN : ℤ × ℤ → n → ℂ) (f : ℝ × ℝ → ℂ),
      (∀ j₁ j₂ : ℤ, f ((j₁ : ℝ) / N, (j₂ : ℝ) / N) =
        star (u (gridPoints L N j₁ j₂)) ⬝ᵥ g (gridPoints L N j₁ j₂)) →
      (∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N, ∀ i : n,
        ‖dgN (j₁, j₂) i - g (gridPoints L N j₁ j₂) i‖ ≤ Cd * Real.exp (-ad * N)) →
      ‖(1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
          star (u (gridPoints L N j₁ j₂)) ⬝ᵥ dgN (j₁, j₂) -
        trapezoidalIntegralCentered2D 1 1 N N f‖ ≤
        (Fintype.card n : ℝ) * Mu * Cd * Real.exp (-ad * N) := by
    intro g dgN f hfeq hdg
    have hpt : ∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N,
        ‖star (u (gridPoints L N j₁ j₂)) ⬝ᵥ dgN (j₁, j₂) -
          f ((j₁ : ℝ) / N, (j₂ : ℝ) / N)‖ ≤
          (Fintype.card n : ℝ) * Mu * (Cd * Real.exp (-ad * N)) := fun j₁ hj₁ j₂ hj₂ ↦ by
      rw [hfeq j₁ j₂, ← dotProduct_sub]
      calc ‖star (u (gridPoints L N j₁ j₂)) ⬝ᵥ _‖
          ≤ ∑ i : n, ‖star (u (gridPoints L N j₁ j₂) i) *
              (dgN (j₁, j₂) i - g (gridPoints L N j₁ j₂) i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : n, Mu * (Cd * Real.exp (-ad * N)) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, norm_star]
            exact mul_le_mul (hMu_comp _ i) (hdg j₁ hj₁ j₂ hj₂ i) (norm_nonneg _) hMu
        _ = (Fintype.card n : ℝ) * Mu * (Cd * Real.exp (-ad * N)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [trapz2D_unit_eq_sum hNeven (fun j₁ j₂ ↦ f ((j₁ : ℝ) / N, (j₂ : ℝ) / N)) f
      (fun _ _ ↦ rfl), ← mul_sub]
    simp_rw [← Finset.sum_sub_distrib]
    rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    have hle : ‖∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        (star (u (gridPoints L N j₁ j₂)) ⬝ᵥ dgN (j₁, j₂) -
          f ((j₁ : ℝ) / N, (j₂ : ℝ) / N))‖ ≤
        (N : ℝ) ^ 2 * ((Fintype.card n : ℝ) * Mu * (Cd * Real.exp (-ad * N))) := by
      calc ‖∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N, _‖
          ≤ ∑ j₁ ∈ gridIndex N, ‖∑ j₂ ∈ gridIndex N, _‖ := norm_sum_le _ _
        _ ≤ ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N, ‖_‖ :=
            Finset.sum_le_sum fun j₁ _ ↦ norm_sum_le _ _
        _ ≤ ∑ _j₁ ∈ gridIndex N, ∑ _j₂ ∈ gridIndex N,
            ((Fintype.card n : ℝ) * Mu * (Cd * Real.exp (-ad * N))) :=
            Finset.sum_le_sum fun j₁ hj₁ ↦ Finset.sum_le_sum fun j₂ hj₂ ↦ hpt j₁ hj₁ j₂ hj₂
        _ = (N : ℝ) ^ 2 * ((Fintype.card n : ℝ) * Mu * (Cd * Real.exp (-ad * N))) := by
            simp [Finset.sum_const, nsmul_eq_mul, hcard, sq, mul_assoc]
    calc (1 / (N : ℝ) ^ 2) * ‖_‖
        ≤ (1 / (N : ℝ) ^ 2) *
            ((N : ℝ) ^ 2 * ((Fintype.card n : ℝ) * Mu * (Cd * Real.exp (-ad * N)))) := by gcongr
      _ = (Fintype.card n : ℝ) * Mu * Cd * Real.exp (-ad * N) := by field_simp [hNpos.ne']
  have hsum_x := hquad_err (kDerivX u)
    (discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2))) fX
    (fun j₁ j₂ ↦ by simp [fX, gridPoints_def, gridKappa_def])
    (fun j₁ hj₁ j₂ hj₂ i ↦ by
      have hb := hd_unif N hN hNeven j₁ hj₁ j₂ hj₂ i
      linarith [norm_nonneg (discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2))
        (j₁, j₂) i - kDerivY u (gridPoints L N j₁ j₂) i)])
  have hsum_y := hquad_err (kDerivY u)
    (discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2))) fY
    (fun j₁ j₂ ↦ by simp [fY, gridPoints_def, gridKappa_def])
    (fun j₁ hj₁ j₂ hj₂ i ↦ by
      have hb := hd_unif N hN hNeven j₁ hj₁ j₂ hj₂ i
      linarith [norm_nonneg (discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2))
        (j₁, j₂) i - kDerivX u (gridPoints L N j₁ j₂) i)])
  have hcomp0 : |(discreteWannierCenter L N (fun j ↦ u (gridPoints L N j.1 j.2)) -
      wannierCenterIntegral L u) 0| <
      ((Fintype.card n : ℝ) * Mu * Cd + Cx) * Real.exp (-a1_tot * N) := by
    simp only [PiLp.sub_apply, discreteWannierCenter_def, wannierCenterIntegral_def,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, re_div_sq_mul_I, hint_x, ← Complex.sub_re,
      ← mul_sub]
    have hre : |(Complex.I * (((1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
          star (u (gridPoints L N j₁ j₂)) ⬝ᵥ
            discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) -
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), fX (κ₁, κ₂))).re| ≤
        ‖_‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_I, one_mul] at hre
    have htr := norm_sub_le_norm_sub_add_norm_sub
      ((1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        star (u (gridPoints L N j₁ j₂)) ⬝ᵥ
          discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂))
      (trapezoidalIntegralCentered2D 1 1 N N fX)
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), fX (κ₁, κ₂))
    have htx' := htx N hN
    have had_le : Real.exp (-ad * N) ≤ Real.exp (-a1_tot * N) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left ad (min ax ay)])
    have hax_le : Real.exp (-ax * N) ≤ Real.exp (-a1_tot * N) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right ad (min ax ay), min_le_left ax ay])
    calc |(_ : ℝ)| ≤ ‖_‖ + ‖_‖ := hre.trans htr
      _ < (Fintype.card n : ℝ) * Mu * Cd * Real.exp (-ad * N) + Cx * Real.exp (-ax * N) :=
          add_lt_add_of_le_of_lt hsum_x htx'
      _ ≤ (Fintype.card n : ℝ) * Mu * Cd * Real.exp (-a1_tot * N) +
            Cx * Real.exp (-a1_tot * N) := by gcongr
      _ = _ := by ring
  have hcomp1 : |(discreteWannierCenter L N (fun j ↦ u (gridPoints L N j.1 j.2)) -
      wannierCenterIntegral L u) 1| <
      ((Fintype.card n : ℝ) * Mu * Cd + Cy) * Real.exp (-a1_tot * N) := by
    simp only [PiLp.sub_apply, discreteWannierCenter_def, wannierCenterIntegral_def,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, re_div_sq_mul_I,
      hint_y, ← Complex.sub_re, ← mul_sub]
    have hre : |(Complex.I * (((1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
          star (u (gridPoints L N j₁ j₂)) ⬝ᵥ
            discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) -
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), fY (κ₁, κ₂))).re| ≤
        ‖_‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_I, one_mul] at hre
    have htr := norm_sub_le_norm_sub_add_norm_sub
      ((1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        star (u (gridPoints L N j₁ j₂)) ⬝ᵥ
          discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂))
      (trapezoidalIntegralCentered2D 1 1 N N fY)
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), fY (κ₁, κ₂))
    have hty' := hty N hN
    have had_le : Real.exp (-ad * N) ≤ Real.exp (-a1_tot * N) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left ad (min ax ay)])
    have hay_le : Real.exp (-ay * N) ≤ Real.exp (-a1_tot * N) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right ad (min ax ay), min_le_right ax ay])
    calc |(_ : ℝ)| ≤ ‖_‖ + ‖_‖ := hre.trans htr
      _ < (Fintype.card n : ℝ) * Mu * Cd * Real.exp (-ad * N) + Cy * Real.exp (-ay * N) :=
          add_lt_add_of_le_of_lt hsum_y hty'
      _ ≤ (Fintype.card n : ℝ) * Mu * Cd * Real.exp (-a1_tot * N) +
            Cy * Real.exp (-a1_tot * N) := by gcongr
      _ = _ := by ring
  let d := discreteWannierCenter L N (fun j ↦ u (gridPoints L N j.1 j.2)) -
    wannierCenterIntegral L u
  have hnorm_le : ‖d‖ ≤ |d 0| + |d 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc |d 0| ^ 2 + |d 1| ^ 2
        ≤ |d 0| ^ 2 + |d 1| ^ 2 + 2 * |d 0| * |d 1| := le_add_of_nonneg_right (by positivity)
      _ = (|d 0| + |d 1|) ^ 2 := by ring
  have hexp_pos : 0 < Real.exp (-a1_tot * N) := Real.exp_pos _
  calc ‖d‖ ≤ |d 0| + |d 1| := hnorm_le
    _ < ((Fintype.card n : ℝ) * Mu * Cd + Cx) * Real.exp (-a1_tot * N) +
          ((Fintype.card n : ℝ) * Mu * Cd + Cy) * Real.exp (-a1_tot * N) :=
        add_lt_add hcomp0 hcomp1
    _ < C1_tot * Real.exp (-a1_tot * N) := by dsimp [C1_tot]; linarith

private lemma discreteWannierSecondMoment_exp_convergence {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_ana : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      |discreteWannierSecondMoment L N (fun j ↦ u (gridPoints L N j.1 j.2)) -
          wannierSecondMomentIntegral L u| < C * Real.exp (-a * N) := by
  have hkdx_ana := kDerivX_analyticOnNhd hu_ana
  have hkdy_ana := kDerivY_analyticOnNhd hu_ana
  have hkdx_per := kDerivX_isReciprocalPeriodic L hu_per
  have hkdy_per := kDerivY_isReciprocalPeriodic L hu_per
  obtain ⟨Cd, hCd, ad, had, hd_unif⟩ := discreteDeriv_unif_exp_convergence L hu_ana hu_per
  obtain ⟨Mx, hMx, hMx_b⟩ := exists_bound_of_isReciprocalPeriodic L hkdx_ana.continuous hkdx_per
  obtain ⟨My, hMy, hMy_b⟩ := exists_bound_of_isReciprocalPeriodic L hkdy_ana.continuous hkdy_per
  have hMx_comp : ∀ k i, ‖kDerivX u k i‖ ≤ Mx :=
    fun k i ↦ (norm_le_pi_norm (kDerivX u k) i).trans (hMx_b k)
  have hMy_comp : ∀ k i, ‖kDerivY u k i‖ ≤ My :=
    fun k i ↦ (norm_le_pi_norm (kDerivY u k) i).trans (hMy_b k)
  let f2 : ℝ × ℝ → ℂ := fun p ↦
    star (kDerivX u (L.kEquiv ![p.1, p.2])) ⬝ᵥ kDerivX u (L.kEquiv ![p.1, p.2]) +
    star (kDerivY u (L.kEquiv ![p.1, p.2])) ⬝ᵥ kDerivY u (L.kEquiv ![p.1, p.2])
  have hf2_ana : AnalyticOnNhd ℝ f2 Set.univ :=
    (analytic_dotProduct_kappa L hkdx_ana hkdx_ana).add
      (analytic_dotProduct_kappa L hkdy_ana hkdy_ana)
  have hf2_per1 : ∀ κ₂, Function.Periodic (fun κ₁ ↦ f2 (κ₁, κ₂)) 1 := fun κ₂ κ₁ ↦
    congrArg₂ (· + ·) (periodic_kappa1 L hkdx_per hkdx_per (fun a b ↦ star a ⬝ᵥ b) κ₂ κ₁)
      (periodic_kappa1 L hkdy_per hkdy_per (fun a b ↦ star a ⬝ᵥ b) κ₂ κ₁)
  have hf2_per2 : ∀ κ₁, Function.Periodic (fun κ₂ ↦ f2 (κ₁, κ₂)) 1 := fun κ₁ κ₂ ↦
    congrArg₂ (· + ·) (periodic_kappa2 L hkdx_per hkdx_per (fun a b ↦ star a ⬝ᵥ b) κ₁ κ₂)
      (periodic_kappa2 L hkdy_per hkdy_per (fun a b ↦ star a ⬝ᵥ b) κ₁ κ₂)
  obtain ⟨C2, hC2, a2, ha2, ht2⟩ :=
    trapezoidalIntegralCentered2D_unit_exp_convergence hf2_ana hf2_per1 hf2_per2
  have hca : L.cellArea ≠ 0 := L.cellArea_pos.ne'
  have hcanc : (L.cellArea / (2 * Real.pi) ^ 2) * ((2 * Real.pi) ^ 2 / L.cellArea) = 1 := by
    field_simp [hca, Real.pi_ne_zero]
  have hint_2 : wannierSecondMomentIntegral L u = (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
      ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f2 (κ₁, κ₂)).re := by
    have hf2_cont : Continuous (fun k ↦
        star (kDerivX u k) ⬝ᵥ kDerivX u k + star (kDerivY u k) ⬝ᵥ kDerivY u k) := by
      change Continuous (fun k ↦
        (∑ i : n, star (kDerivX u k i) * kDerivX u k i) +
        (∑ i : n, star (kDerivY u k i) * kDerivY u k i))
      exact (continuous_sum_univ fun i ↦ ((continuous_apply i).comp hkdx_ana.continuous).star.mul
          ((continuous_apply i).comp hkdx_ana.continuous)).add
        (continuous_sum_univ fun i ↦ ((continuous_apply i).comp hkdy_ana.continuous).star.mul
          ((continuous_apply i).comp hkdy_ana.continuous))
    have hint_re : ∫ k in L.recCell,
        ((star (kDerivX u k) ⬝ᵥ kDerivX u k).re + (star (kDerivY u k) ⬝ᵥ kDerivY u k).re) =
        (∫ k in L.recCell,
          (star (kDerivX u k) ⬝ᵥ kDerivX u k + star (kDerivY u k) ⬝ᵥ kDerivY u k)).re := by
      simpa using Complex.reCLM.integral_comp_comm
        (hf2_cont.continuousOn.integrableOn_compact L.isCompact_recCell)
    rw [wannierSecondMomentIntegral_def, hint_re,
      Fourier.integral_recCell_eq L hf2_cont.continuousOn, real_smul, Complex.re_ofReal_mul,
      ← mul_assoc, hcanc, one_mul]
  let C2_tot : ℝ := (Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) * Cd + C2 + 1
  let a2_tot : ℝ := min ad a2
  refine ⟨C2_tot, by positivity, a2_tot, lt_min had ha2, fun N hN hNeven ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : ((gridIndex N).card : ℝ) = N := by exact_mod_cast card_gridIndex_of_even hNeven
  have hexp_le1 : Real.exp (-ad * N) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2_pt : ∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N,
      ‖(star (discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
          discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) +
        star (discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
          discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) -
        f2 ((j₁ : ℝ) / N, (j₂ : ℝ) / N)‖ ≤
        (Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) * (Cd * Real.exp (-ad * N)) := by
    intro j₁ hj₁ j₂ hj₂
    let dxN := discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)
    let dyN := discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)
    let kx := kDerivX u (gridPoints L N j₁ j₂)
    let ky := kDerivY u (gridPoints L N j₁ j₂)
    have hf2eq : f2 ((j₁ : ℝ) / N, (j₂ : ℝ) / N) = star kx ⬝ᵥ kx + star ky ⬝ᵥ ky := by
      simp [f2, gridPoints_def, gridKappa_def, kx, ky]
    rw [hf2eq]
    have hid : ∀ a b : n → ℂ, star a ⬝ᵥ a - star b ⬝ᵥ b =
        star (a - b) ⬝ᵥ a + star b ⬝ᵥ (a - b) := fun a b ↦ by
      simp [star_sub, sub_dotProduct, dotProduct_sub]
    have hterm_b : ∀ (a b : n → ℂ) (M : ℝ), 0 ≤ M → (∀ i, ‖b i‖ ≤ M) →
        (∀ i, ‖a i - b i‖ ≤ Cd * Real.exp (-ad * N)) →
        ‖star a ⬝ᵥ a - star b ⬝ᵥ b‖ ≤
          (Fintype.card n : ℝ) * (2 * M + Cd) * (Cd * Real.exp (-ad * N)) := by
      intro a b M hM hb hab
      rw [hid]
      have ha_le : ∀ i, ‖a i‖ ≤ M + Cd := fun i ↦ by
        have h1 : ‖a i‖ ≤ ‖a i - b i‖ + ‖b i‖ := by
          calc ‖a i‖ = ‖(a i - b i) + b i‖ := by rw [sub_add_cancel]
            _ ≤ ‖a i - b i‖ + ‖b i‖ := norm_add_le _ _
        have h2 : Cd * Real.exp (-ad * N) ≤ Cd := mul_le_of_le_one_right hCd.le hexp_le1
        linarith [hab i, hb i]
      have h1 : ‖star (a - b) ⬝ᵥ a‖ ≤
          (Fintype.card n : ℝ) * (M + Cd) * (Cd * Real.exp (-ad * N)) := by
        calc ‖star (a - b) ⬝ᵥ a‖ ≤ ∑ i : n, ‖star ((a - b) i) * a i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : n, (Cd * Real.exp (-ad * N)) * (M + Cd) := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul, norm_star]
              exact mul_le_mul (hab i) (ha_le i) (norm_nonneg _) (by positivity)
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have h2 : ‖star b ⬝ᵥ (a - b)‖ ≤ (Fintype.card n : ℝ) * M * (Cd * Real.exp (-ad * N)) := by
        calc ‖star b ⬝ᵥ (a - b)‖ ≤ ∑ i : n, ‖star (b i) * (a i - b i)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : n, M * (Cd * Real.exp (-ad * N)) := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul, norm_star]
              exact mul_le_mul (hb i) (hab i) (norm_nonneg _) hM
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      calc ‖star (a - b) ⬝ᵥ a + star b ⬝ᵥ (a - b)‖
          ≤ ‖star (a - b) ⬝ᵥ a‖ + ‖star b ⬝ᵥ (a - b)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hx_ab : ∀ i, ‖dxN i - kx i‖ ≤ Cd * Real.exp (-ad * N) := fun i ↦ by
      have hb := hd_unif N hN hNeven j₁ hj₁ j₂ hj₂ i
      linarith [norm_nonneg (dyN i - ky i)]
    have hy_ab : ∀ i, ‖dyN i - ky i‖ ≤ Cd * Real.exp (-ad * N) := fun i ↦ by
      have hb := hd_unif N hN hNeven j₁ hj₁ j₂ hj₂ i
      linarith [norm_nonneg (dxN i - kx i)]
    have hx_b := hterm_b dxN kx Mx hMx (fun i ↦ hMx_comp _ i) hx_ab
    have hy_b := hterm_b dyN ky My hMy (fun i ↦ hMy_comp _ i) hy_ab
    rw [show (star dxN ⬝ᵥ dxN + star dyN ⬝ᵥ dyN) - (star kx ⬝ᵥ kx + star ky ⬝ᵥ ky) =
        (star dxN ⬝ᵥ dxN - star kx ⬝ᵥ kx) + (star dyN ⬝ᵥ dyN - star ky ⬝ᵥ ky) by ring]
    calc ‖(star dxN ⬝ᵥ dxN - star kx ⬝ᵥ kx) + (star dyN ⬝ᵥ dyN - star ky ⬝ᵥ ky)‖
        ≤ ‖star dxN ⬝ᵥ dxN - star kx ⬝ᵥ kx‖ + ‖star dyN ⬝ᵥ dyN - star ky ⬝ᵥ ky‖ :=
          norm_add_le _ _
      _ ≤ (Fintype.card n : ℝ) * (2 * Mx + Cd) * (Cd * Real.exp (-ad * N)) +
            (Fintype.card n : ℝ) * (2 * My + Cd) * (Cd * Real.exp (-ad * N)) :=
          add_le_add hx_b hy_b
      _ = (Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) * (Cd * Real.exp (-ad * N)) := by ring
  have hsum_2 : ‖(1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        (star (discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
            discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) +
          star (discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
            discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) -
      trapezoidalIntegralCentered2D 1 1 N N f2‖ ≤
      (Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) * Cd * Real.exp (-ad * N) := by
    rw [trapz2D_unit_eq_sum hNeven (fun j₁ j₂ ↦ f2 ((j₁ : ℝ) / N, (j₂ : ℝ) / N)) f2
      (fun _ _ ↦ rfl), ← mul_sub]
    simp_rw [← Finset.sum_sub_distrib]
    rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    have hle : ‖∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        ((star (discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
            discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) +
          star (discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
            discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) -
        f2 ((j₁ : ℝ) / N, (j₂ : ℝ) / N))‖ ≤
        (N : ℝ) ^ 2 * ((Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) *
          (Cd * Real.exp (-ad * N))) := by
      calc ‖∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N, _‖
          ≤ ∑ j₁ ∈ gridIndex N, ‖∑ j₂ ∈ gridIndex N, _‖ := norm_sum_le _ _
        _ ≤ ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N, ‖_‖ :=
            Finset.sum_le_sum fun j₁ _ ↦ norm_sum_le _ _
        _ ≤ ∑ _j₁ ∈ gridIndex N, ∑ _j₂ ∈ gridIndex N,
            ((Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) * (Cd * Real.exp (-ad * N))) :=
            Finset.sum_le_sum fun j₁ hj₁ ↦ Finset.sum_le_sum fun j₂ hj₂ ↦ h2_pt j₁ hj₁ j₂ hj₂
        _ = (N : ℝ) ^ 2 * ((Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) *
            (Cd * Real.exp (-ad * N))) := by
            simp [Finset.sum_const, nsmul_eq_mul, hcard, sq, mul_assoc]
    calc (1 / (N : ℝ) ^ 2) * ‖_‖ ≤ (1 / (N : ℝ) ^ 2) *
          ((N : ℝ) ^ 2 * ((Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) *
            (Cd * Real.exp (-ad * N)))) := by gcongr
      _ = (Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) * Cd * Real.exp (-ad * N) := by
          field_simp [hNpos.ne']
  have hd_re : discreteWannierSecondMoment L N (fun j ↦ u (gridPoints L N j.1 j.2)) =
      ((1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        (star (discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
            discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) +
          star (discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
            discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂))).re := by
    have hc : (1 / (N : ℂ) ^ 2) = ((1 / (N : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [discreteWannierSecondMoment_def, hc, Complex.re_ofReal_mul]
    congr 1; simp [Complex.re_sum]
  rw [hd_re, hint_2, ← Complex.sub_re]
  have htr := norm_sub_le_norm_sub_add_norm_sub
    ((1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
      (star (discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
          discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) +
        star (discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
          discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)))
    (trapezoidalIntegralCentered2D 1 1 N N f2)
    (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f2 (κ₁, κ₂))
  have ht2' := ht2 N hN
  have had_le : Real.exp (-ad * N) ≤ Real.exp (-a2_tot * N) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left ad a2])
  have ha2_le : Real.exp (-a2 * N) ≤ Real.exp (-a2_tot * N) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right ad a2])
  have hexp_pos : 0 < Real.exp (-a2_tot * N) := Real.exp_pos _
  calc |(_ : ℝ)| ≤ ‖((1 / (N : ℂ) ^ 2) * ∑ j₁ ∈ gridIndex N, ∑ j₂ ∈ gridIndex N,
        (star (discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
            discreteDerivX L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂) +
          star (discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂)) ⬝ᵥ
            discreteDerivY L N (fun j ↦ u (gridPoints L N j.1 j.2)) (j₁, j₂))) -
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f2 (κ₁, κ₂)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖_‖ + ‖_‖ := htr
    _ < (Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) * Cd * Real.exp (-ad * N) +
          C2 * Real.exp (-a2 * N) := add_lt_add_of_le_of_lt hsum_2 ht2'
    _ ≤ (Fintype.card n : ℝ) * (2 * (Mx + My) + 2 * Cd) * Cd * Real.exp (-a2_tot * N) +
          C2 * Real.exp (-a2_tot * N) := by gcongr
    _ < C2_tot * Real.exp (-a2_tot * N) := by dsimp [C2_tot]; linarith

/-- Exponential convergence of discrete quadrature moments (`rmk:var`) to `wannierCenterIntegral`
and `wannierSecondMomentIntegral`. -/
theorem discreteMoments_exp_convergence {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_ana : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) :
    (∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      ‖discreteWannierCenter L N (fun j ↦ u (gridPoints L N j.1 j.2)) -
          wannierCenterIntegral L u‖ < C * Real.exp (-a * N)) ∧
    (∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      |discreteWannierSecondMoment L N (fun j ↦ u (gridPoints L N j.1 j.2)) -
          wannierSecondMomentIntegral L u| < C * Real.exp (-a * N)) :=
  ⟨discreteWannierCenter_exp_convergence L hu_ana hu_per,
    discreteWannierSecondMoment_exp_convergence L hu_ana hu_per⟩

end Papers.arxiv_2502_08641
