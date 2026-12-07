module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaron Kent-Dobias, "Structure of solutions
   to continuous constraint satisfaction problems through the statistics of wedged and inscribed
   spheres", arXiv:2510.12926 (v2), https://arxiv.org/abs/2510.12926. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Papers.arxiv_2510_12926.Defs

/-!
# Replica Method, Stability Equations, and Inscribed-Sphere Maximization (Section 4)

This module formalizes the replica calculation, stability equations, and inscribed-sphere
maximization from Section 4 of Jaron Kent-Dobias,
*"Structure of solutions to continuous constraint satisfaction problems through the statistics of
wedged and inscribed spheres"* (`arXiv:2510.12926v2`, Eqs. 26–41), under standard Lean axioms
(see `Papers.arxiv_2510_12926.AppendixCalculations` for Appendix A, Eqs. 42–60):

* **Gaussian PDF/CDF calculus & convolution (Section 4.1, Eqs. 27–28)**: positivity for `0 < Σ`,
  symmetry `Γ_Σ(-h) = 1 - Γ_Σ(h)`, derivative `Γ_Σ'(h) = γ_Σ(h)`, and the Heaviside/Dirac
  convolution identity `∫ dt γ_{1-q}(h - t) [θ(t) + ρ δ(t)] = Γ_{1-q}(h) + ρ γ_{1-q}(h)`.
* **Replica symmetric (RS) action & instabilities (Section 4.1, Eqs. 29–34)**: exact determinant
  `det Q = (1 + (n - 1) q₀)(1 - q₀)^{n-1}` (`det_rsOverlapMatrix`), analytic continuation
  derivative `∂_n|_{n=0} (1/2) log det Q` (`hasDerivAt_rsLogDet`), RS action `rsAction`,
  de Almeida–Thouless instability (`deAlmeidaThoulessLHS`, `deAlmeidaThoulessRHS`), breaking
  point `rsbBreakingPoint`, and `qDotAtBreakingPoint`.
* **1RSB action & Gardner instability (Section 4.1, Eqs. 35–38)**: `oneRsbIntegrand`,
  `oneRsbAction`, `gardnerInstabilityLHS`/`gardnerInstabilityRHS`, algebraic reduction at
  `q₁ = q₀` (`oneRsbAction_algebraic_eq`), and the right-hand limit `q₁ → q₀⁺`
  (`tendsto_oneRsbIntegrand_nhdsGT`).
* **Inscribed sphere maximization & topological dichotomy (Sections 4.2–4.3, Eqs. 39–41)**:
  plateau (`κ ≤ κ₀`) vs. antitone (`κ ≥ κ₀`) regimes for `inscribedAction`, exponential excess
  `s₀ κ < inscribedAction s₀ κ` for `κ < κ₀`, and the exact max-margin formulas
  `annealedMaxMargin_alpha_eq` (Eq. 40) and `annealedMaxMargin_entropy_eq` (Eq. 41).

## Source correspondence

* `inscribed_spheres.tex`, Section 4.1–4.3, Eqs. (26)–(41).
-/

public section

namespace Papers.arxiv_2510_12926

/-! ### 1. Gaussian PDF & CDF calculus and convolution (Section 4.1, Eqs. 27–28) -/

/-- The centered Gaussian density `γ_Σ(h)` is strictly positive when `0 < Σ`. -/
theorem gaussianDensity_pos {variance : ℝ} (hv : 0 < variance) (h : ℝ) :
    0 < gaussianDensity variance h := by
  rw [gaussianDensity_def]
  have hpi : 0 < 2 * Real.pi * variance := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

/-- The centered Gaussian CDF `Γ_Σ(h)` is strictly positive when `0 < Σ`. -/
theorem gaussianCdf_pos {variance : ℝ} (_hv : 0 < variance) (h : ℝ) :
    0 < gaussianCdf variance h := by
  rw [gaussianCdf_def]
  exact mul_pos (by norm_num) (TauCeti.Real.erfc_pos _)

/-- The centered Gaussian CDF `Γ_Σ(h)` is strictly less than `1` when `0 < Σ`. -/
theorem gaussianCdf_lt_one {variance : ℝ} (_hv : 0 < variance) (h : ℝ) :
    gaussianCdf variance h < 1 := by
  rw [gaussianCdf_def]
  have hlt : TauCeti.Real.erfc (-h / Real.sqrt (2 * variance)) < 2 :=
    TauCeti.Real.erfc_lt_two _
  linarith

/-- Reflection symmetry of the centered Gaussian CDF: `Γ_Σ(-h) = 1 - Γ_Σ(h)` for `0 < Σ`. -/
theorem gaussianCdf_neg {variance : ℝ} (_hv : 0 < variance) (h : ℝ) :
    gaussianCdf variance (-h) = 1 - gaussianCdf variance h := by
  rw [gaussianCdf_def, gaussianCdf_def]
  have harg : -(-h) / Real.sqrt (2 * variance) = -(-h / Real.sqrt (2 * variance)) := by ring
  rw [harg, TauCeti.Real.erfc_neg]
  ring

/-- Derivative of the centered Gaussian CDF: `d/dh Γ_Σ(h) = γ_Σ(h)` for `0 < Σ` (Eq. 28). -/
theorem hasDerivAt_gaussianCdf {variance : ℝ} (hv : 0 < variance) (h : ℝ) :
    HasDerivAt (gaussianCdf variance) (gaussianDensity variance h) h := by
  set s := Real.sqrt (2 * variance)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 2 * variance := Real.sq_sqrt (by positivity)
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / s) (-1 / s) h := by
    simpa [neg_div] using ((hasDerivAt_id h).neg.div_const s)
  have herfc := (TauCeti.Real.hasDerivAt_erfc (-h / s)).comp h hlin
  have hscaled := herfc.const_mul (1 / 2 : ℝ)
  have hfun : HasDerivAt (gaussianCdf variance)
      ((1 / 2 : ℝ) * (-(2 / Real.sqrt Real.pi * Real.exp (-(-h / s) ^ 2)) * (-1 / s))) h := by
    refine hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [gaussianCdf_def]
  convert hfun using 1
  rw [gaussianDensity_def]
  have hsqrt : Real.sqrt (2 * Real.pi * variance) = Real.sqrt Real.pi * s := by
    have hmul : 2 * Real.pi * variance = Real.pi * (2 * variance) := by ring
    rw [hmul, Real.sqrt_mul (le_of_lt Real.pi_pos)]
  have hexp : -(h ^ 2) / (2 * variance) = -((-h / s) ^ 2) := by
    rw [← hs_sq]
    field_simp [hs_ne]
  rw [hsqrt, hexp]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp [hpi_ne, hs_ne]

/-- Differentiability of `gaussianCdf variance` for `0 < variance`. -/
theorem differentiable_gaussianCdf {variance : ℝ} (hv : 0 < variance) :
    Differentiable ℝ (gaussianCdf variance) :=
  fun h ↦ (hasDerivAt_gaussianCdf hv h).differentiableAt

/-- Continuity of `gaussianCdf variance` for `0 < variance`. -/
theorem continuous_gaussianCdf {variance : ℝ} (hv : 0 < variance) :
    Continuous (gaussianCdf variance) :=
  (differentiable_gaussianCdf hv).continuous

/-- Heaviside convolution identity for the centered Gaussian density (Section 4.1, Eq. 27):
`∫ t, γ_Σ(h - t) · 1_{[0, ∞)}(t) = Γ_Σ(h)`. -/
theorem integral_gaussianDensity_mul_indicator {variance : ℝ} (hv : 0 < variance) (h : ℝ) :
    (∫ t : ℝ, gaussianDensity variance (h - t) * Set.indicator (Set.Ici 0) 1 t) =
      gaussianCdf variance h := by
  have hind : (fun t : ℝ ↦ gaussianDensity variance (h - t) * Set.indicator (Set.Ici 0) 1 t) =
      Set.indicator (Set.Ici 0) (fun t : ℝ ↦ gaussianDensity variance (h - t)) := by
    ext t
    by_cases ht : t ∈ Set.Ici (0 : ℝ) <;> simp [ht]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  set F : ℝ → ℝ := fun t ↦ -gaussianCdf variance (h - t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (gaussianDensity variance (h - t)) t := by
    intro t _
    have hsub : HasDerivAt (fun x : ℝ ↦ h - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub h
    have hc : HasDerivAt F (-(gaussianDensity variance (h - t) * (-1))) t :=
      ((hasDerivAt_gaussianCdf hv (h - t)).comp t hsub).neg
    convert hc using 1
    ring
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ gaussianDensity variance (h - t) :=
    fun t _ ↦ le_of_lt (gaussianDensity_pos hv _)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ h - t) Filter.atTop Filter.atBot := by
      have hshift : Filter.Tendsto (fun t : ℝ ↦ t + (-h)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-h) Filter.tendsto_id
      have hneg := Filter.tendsto_neg_atTop_atBot.comp hshift
      refine hneg.congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    have hs_pos : 0 < Real.sqrt (2 * variance) := Real.sqrt_pos.mpr (by positivity)
    have h2 : Filter.Tendsto (fun t : ℝ ↦ -(h - t) / Real.sqrt (2 * variance))
        Filter.atTop Filter.atTop :=
      (Filter.tendsto_neg_atBot_atTop.comp h1).atTop_div_const hs_pos
    have h3 : Filter.Tendsto (fun t : ℝ ↦ gaussianCdf variance (h - t)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto
          (fun t : ℝ ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (-(h - t) / Real.sqrt (2 * variance)))
          Filter.atTop (nhds ((1 / 2 : ℝ) * 0)) :=
        (TauCeti.Real.tendsto_erfc_atTop.comp h2).const_mul (1 / 2 : ℝ)
      simpa [gaussianCdf_def] using h0
    simpa [F] using h3.neg
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint]
  simp [F]

/-- Full Dirac-delta and Heaviside convolution identity (Section 4.1, Eq. 27):
`∫ t, γ_{1-q}(h - t) θ(t) + ρ γ_{1-q}(h) = Γ_{1-q}(h) + ρ γ_{1-q}(h)`. -/
theorem gaussian_heaviside_dirac_convolution {q : ℝ} (hq : q < 1) (ρ h : ℝ) :
    (∫ t : ℝ, gaussianDensity (1 - q) (h - t) * Set.indicator (Set.Ici 0) 1 t) +
        ρ * gaussianDensity (1 - q) h =
      gaussianCdf (1 - q) h + ρ * gaussianDensity (1 - q) h := by
  rw [integral_gaussianDensity_mul_indicator (sub_pos.mpr hq) h]

/-! ### 2. Replica symmetric (RS) overlap determinant, action, and instabilities (Eqs. 29–34) -/

/-- Replica symmetric `n × n` overlap matrix `Q_{ab} = δ_{ab} + (1 - δ_{ab}) q₀`
(Section 4.1, Eq. 29). -/
def rsOverlapMatrix (n : ℕ) (q₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ if a = b then 1 else q₀

@[simp]
theorem rsOverlapMatrix_apply (n : ℕ) (q₀ : ℝ) (a b : Fin n) :
    rsOverlapMatrix n q₀ a b = if a = b then 1 else q₀ := by
  unfold rsOverlapMatrix; rfl

/-- Exact determinant of the `(m + 1) × (m + 1)` replica symmetric overlap matrix:
`det Q = (1 + m q₀) (1 - q₀)^m`. -/
theorem det_rsOverlapMatrix_succ (m : ℕ) (q₀ : ℝ) :
    (rsOverlapMatrix (m + 1) q₀).det = (1 + (m : ℝ) * q₀) * (1 - q₀) ^ m := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := rsOverlapMatrix (m + 1) q₀
  have hsymm : ∀ a b : Fin (m + 1), M a b = M b a := by
    intro a b
    simp only [M, rsOverlapMatrix_apply, eq_comm]
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    M.updateCol 0 (fun i ↦ ∑ k : Fin (m + 1), M i k)
  have hdet1 : M₁.det = M.det := by
    have hrow : (M.updateRow 0 ((1 : ℝ) • M 0 +
        ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 : ℝ) • M k)).det =
          (1 : ℝ) • M.det :=
      Matrix.det_updateRow_sum_aux M (Finset.univ.erase 0) (Finset.notMem_erase 0 _)
        (fun _ ↦ 1) 1
    have htrans : M₁.transpose =
        M.updateRow 0 ((1 : ℝ) • M 0 +
          ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 : ℝ) • M k) := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.updateCol_apply, Matrix.updateRow_apply, M₁]
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Finset.sum_apply]
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ M j k) (Finset.mem_univ 0), hsymm 0 j]
        exact congrArg (M j 0 + ·) (Finset.sum_congr rfl fun k _ ↦ hsymm j k)
      · simp [hi, hsymm j i]
    rw [← Matrix.det_transpose M₁, htrans, hrow, one_smul]
  have hcol0 : ∀ i : Fin (m + 1), M₁ i 0 = 1 + (m : ℝ) * q₀ := by
    intro i
    simp only [M₁, M, Matrix.updateCol_self, rsOverlapMatrix_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∀ k ∈ Finset.univ.erase i, (if i = k then (1 : ℝ) else q₀) = q₀ := by
      intro k hk
      simp [ne_comm.mp (Finset.ne_of_mem_erase hk)]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  let stepMat : Finset (Fin m) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun s i j ↦
      if h : i = 0 then M₁ 0 j
      else if i.pred h ∈ s then M₁ i j - M₁ 0 j else M₁ i j
  have hstep : ∀ s : Finset (Fin m), (stepMat s).det = M₁.det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hempty : stepMat ∅ = M₁ := by
        ext i j
        dsimp only [stepMat]
        split_ifs with h1 h2
        · subst h1; rfl
        · exact False.elim (Finset.notMem_empty _ h2)
        · rfl
      rw [hempty]
    | @insert a s ha ih =>
      have hne : a.succ ≠ 0 := Fin.succ_ne_zero a
      have hupd : (stepMat s).updateRow a.succ
          (stepMat s a.succ + (-1 : ℝ) • stepMat s 0) = stepMat (insert a s) := by
        ext i j
        simp only [Matrix.updateRow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = a.succ
        · subst hi
          simp [stepMat, hne, ha, sub_eq_add_neg]
        · have hipred : ∀ h : i ≠ 0, i.pred h ≠ a := fun h hp ↦ hi (by simp [← hp])
          by_cases hi0 : i = 0
          · subst hi0
            simp [stepMat, hi]
          · simp [stepMat, hi, hi0, hipred hi0]
      rw [← hupd, Matrix.det_updateRow_add_smul_self (stepMat s) hne (-1), ih]
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := stepMat Finset.univ
  have hdet2 : M₂.det = M₁.det := hstep Finset.univ
  rw [← hdet1, ← hdet2, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hzero : ∀ i : Fin m, M₂ i.succ 0 = 0 := by
    intro i
    dsimp only [M₂, stepMat]
    simp [Fin.succ_ne_zero, hcol0]
  have h00 : M₂ 0 0 = 1 + (m : ℝ) * q₀ := by
    dsimp only [M₂, stepMat]
    simp [hcol0]
  have hsub : M₂.submatrix Fin.succ Fin.succ =
      (1 - q₀) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    change M₂ i.succ j.succ = ((1 - q₀) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j
    dsimp only [M₂, stepMat]
    by_cases hij : i = j
    · subst hij
      simp [M₁, M, Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm]
    · simp [M₁, M, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, hij]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, h00, hsub,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hzero, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- Exact determinant of the `n × n` replica symmetric overlap matrix for `1 ≤ n`:
`det Q = (1 + (n - 1) q₀) (1 - q₀)^{n-1}`. -/
theorem det_rsOverlapMatrix {n : ℕ} (hn : 1 ≤ n) (q₀ : ℝ) :
    (rsOverlapMatrix n q₀).det = (1 + ((n : ℝ) - 1) * q₀) * (1 - q₀) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [det_rsOverlapMatrix_succ]
  push_cast
  ring

/-- Analytic continuation `(1 / 2) log det Q` in replica number `n : ℝ` (Section 4.1, Eq. 30). -/
noncomputable def rsLogDet (q₀ n : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (1 + (n - 1) * q₀) + (n - 1) * Real.log (1 - q₀))

theorem rsLogDet_def (q₀ n : ℝ) :
    rsLogDet q₀ n =
      (1 / 2 : ℝ) * (Real.log (1 + (n - 1) * q₀) + (n - 1) * Real.log (1 - q₀)) := by
  unfold rsLogDet; rfl

/-- Replica limit `∂_n|_{n=0} (1 / 2) log det Q = (1 / 2) (q₀ / (1 - q₀) + log (1 - q₀))`
for `q₀ < 1` (Section 4.1, Eq. 30). -/
theorem hasDerivAt_rsLogDet {q₀ : ℝ} (hq : q₀ < 1) :
    HasDerivAt (rsLogDet q₀) ((1 / 2 : ℝ) * (q₀ / (1 - q₀) + Real.log (1 - q₀))) 0 := by
  have h1 : HasDerivAt (fun n : ℝ ↦ 1 + (n - 1) * q₀) q₀ 0 := by
    have hsub : HasDerivAt (fun n : ℝ ↦ n - 1) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)
    simpa using (hsub.mul_const q₀).const_add (1 : ℝ)
  have hne : 1 + ((0 : ℝ) - 1) * q₀ ≠ 0 := by linarith
  have hlog : HasDerivAt (fun n : ℝ ↦ Real.log (1 + (n - 1) * q₀))
      (q₀ / (1 + ((0 : ℝ) - 1) * q₀)) 0 :=
    h1.log hne
  have h2 : HasDerivAt (fun n : ℝ ↦ (n - 1) * Real.log (1 - q₀)) (Real.log (1 - q₀)) 0 := by
    have hsub : HasDerivAt (fun n : ℝ ↦ n - 1) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)
    simpa using hsub.mul_const (Real.log (1 - q₀))
  have htot := (hlog.add h2).const_mul (1 / 2 : ℝ)
  have hfun : HasDerivAt (rsLogDet q₀)
      ((1 / 2 : ℝ) * (q₀ / (1 + ((0 : ℝ) - 1) * q₀) + Real.log (1 - q₀))) 0 := by
    refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun n ↦ ?_)
    simp [rsLogDet_def]
  convert hfun using 2
  ring

/-- Replica symmetric local free-energy integrand `f_RS(h | q, ρ) = log(Γ_{1-q}(h) + ρ γ_{1-q}(h))`
(Section 4.1, Eq. 31). -/
noncomputable def rsIntegrand (q ρ h : ℝ) : ℝ :=
  Real.log (gaussianCdf (1 - q) h + ρ * gaussianDensity (1 - q) h)

theorem rsIntegrand_def (q ρ h : ℝ) :
    rsIntegrand q ρ h = Real.log (gaussianCdf (1 - q) h + ρ * gaussianDensity (1 - q) h) := by
  unfold rsIntegrand; rfl

/-- Domain positivity for `rsIntegrand`: whenever `q < 1` and `0 ≤ ρ`, the argument
`Γ_{1-q}(h) + ρ γ_{1-q}(h)` of the logarithm is strictly positive for all `h : ℝ`. -/
theorem rsIntegrand_arg_pos {q ρ : ℝ} (hq : q < 1) (hρ : 0 ≤ ρ) (h : ℝ) :
    0 < gaussianCdf (1 - q) h + ρ * gaussianDensity (1 - q) h := by
  have hv : 0 < 1 - q := sub_pos.mpr hq
  have hcdf : 0 < gaussianCdf (1 - q) h := gaussianCdf_pos hv h
  have hpdf : 0 ≤ ρ * gaussianDensity (1 - q) h :=
    mul_nonneg hρ (le_of_lt (gaussianDensity_pos hv h))
  linarith

/-- Replica symmetric effective action `S_0^RS(q₀, ρ)` for the average log count of wedged points
(Section 4.1, Eq. 30). -/
noncomputable def rsAction (α κ q₀ ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (q₀ / (1 - q₀) + Real.log (1 - q₀) - Real.log (ρ ^ 2 / (2 * Real.pi))) +
    α * ∫ h : ℝ, gaussianDensity q₀ (h + κ) * rsIntegrand q₀ ρ h

theorem rsAction_def (α κ q₀ ρ : ℝ) :
    rsAction α κ q₀ ρ =
      (1 / 2 : ℝ) * (q₀ / (1 - q₀) + Real.log (1 - q₀) - Real.log (ρ ^ 2 / (2 * Real.pi))) +
        α * ∫ h : ℝ, gaussianDensity q₀ (h + κ) * rsIntegrand q₀ ρ h := by
  unfold rsAction; rfl

/-- Left-hand side `(1 - q₀)^{-2}` of the de Almeida–Thouless instability condition
(Section 4.1, Eq. 32). -/
noncomputable def deAlmeidaThoulessLHS (q₀ : ℝ) : ℝ :=
  1 / (1 - q₀) ^ 2

theorem deAlmeidaThoulessLHS_def (q₀ : ℝ) :
    deAlmeidaThoulessLHS q₀ = 1 / (1 - q₀) ^ 2 := by
  unfold deAlmeidaThoulessLHS; rfl

/-- Right-hand side `α ∫ dh γ_{q₀}(h + κ) f_RS''(h | q₀, ρ)²` of the de Almeida–Thouless
instability condition (Section 4.1, Eq. 32). -/
noncomputable def deAlmeidaThoulessRHS (α κ q₀ ρ : ℝ) : ℝ :=
  α * ∫ h : ℝ, gaussianDensity q₀ (h + κ) * (iteratedDeriv 2 (rsIntegrand q₀ ρ) h) ^ 2

theorem deAlmeidaThoulessRHS_def (α κ q₀ ρ : ℝ) :
    deAlmeidaThoulessRHS α κ q₀ ρ =
      α * ∫ h : ℝ, gaussianDensity q₀ (h + κ) * (iteratedDeriv 2 (rsIntegrand q₀ ρ) h) ^ 2 := by
  unfold deAlmeidaThoulessRHS; rfl

/-- The de Almeida–Thouless instability condition `1 / (1 - q₀)² = α ∫ dh γ_{q₀}(h + κ) f_RS''²`
(Section 4.1, Eq. 32). -/
def deAlmeidaThoulessCondition (α κ q₀ ρ : ℝ) : Prop :=
  deAlmeidaThoulessLHS q₀ = deAlmeidaThoulessRHS α κ q₀ ρ

theorem deAlmeidaThoulessCondition_iff (α κ q₀ ρ : ℝ) :
    deAlmeidaThoulessCondition α κ q₀ ρ ↔
      deAlmeidaThoulessLHS q₀ = deAlmeidaThoulessRHS α κ q₀ ρ := by
  unfold deAlmeidaThoulessCondition; rfl

/-- Replica symmetry breaking parameter `m` at the continuous instability (Section 4.1, Eq. 33). -/
noncomputable def rsbBreakingPoint (κ q₀ ρ : ℝ) : ℝ :=
  ((1 - q₀) / 2) *
    (∫ h : ℝ, gaussianDensity q₀ (h + κ) * (iteratedDeriv 3 (rsIntegrand q₀ ρ) h) ^ 2) /
    (∫ h : ℝ, gaussianDensity q₀ (h + κ) * (iteratedDeriv 2 (rsIntegrand q₀ ρ) h) ^ 2 *
      (1 + (1 - q₀) * iteratedDeriv 2 (rsIntegrand q₀ ρ) h))

theorem rsbBreakingPoint_def (κ q₀ ρ : ℝ) :
    rsbBreakingPoint κ q₀ ρ =
      ((1 - q₀) / 2) *
        (∫ h : ℝ, gaussianDensity q₀ (h + κ) * (iteratedDeriv 3 (rsIntegrand q₀ ρ) h) ^ 2) /
        (∫ h : ℝ, gaussianDensity q₀ (h + κ) * (iteratedDeriv 2 (rsIntegrand q₀ ρ) h) ^ 2 *
          (1 + (1 - q₀) * iteratedDeriv 2 (rsIntegrand q₀ ρ) h)) := by
  unfold rsbBreakingPoint; rfl

/-- Slope `q̇(m)` of the Parisi overlap function at the breaking point `m`, distinguishing
1RSB (`q̇(m) < 0`) from fRSB (`q̇(m) > 0`) transitions (Section 4.1, Eq. 34). -/
noncomputable def qDotAtBreakingPoint (α κ q₀ ρ m : ℝ) : ℝ :=
  -(1 / (1 - q₀) ^ 3) *
    (3 * m ^ 2 / (1 - q₀) ^ 4 -
      (α / 2) * ∫ h : ℝ, gaussianDensity q₀ (h + κ) *
        ((iteratedDeriv 4 (rsIntegrand q₀ ρ) h) ^ 2 -
          12 * m * iteratedDeriv 2 (rsIntegrand q₀ ρ) h *
            (iteratedDeriv 3 (rsIntegrand q₀ ρ) h) ^ 2 +
          6 * m ^ 2 * (iteratedDeriv 2 (rsIntegrand q₀ ρ) h) ^ 4))⁻¹

theorem qDotAtBreakingPoint_def (α κ q₀ ρ m : ℝ) :
    qDotAtBreakingPoint α κ q₀ ρ m =
      -(1 / (1 - q₀) ^ 3) *
        (3 * m ^ 2 / (1 - q₀) ^ 4 -
          (α / 2) * ∫ h : ℝ, gaussianDensity q₀ (h + κ) *
            ((iteratedDeriv 4 (rsIntegrand q₀ ρ) h) ^ 2 -
              12 * m * iteratedDeriv 2 (rsIntegrand q₀ ρ) h *
                (iteratedDeriv 3 (rsIntegrand q₀ ρ) h) ^ 2 +
              6 * m ^ 2 * (iteratedDeriv 2 (rsIntegrand q₀ ρ) h) ^ 4))⁻¹ := by
  unfold qDotAtBreakingPoint; rfl

/-! ### 3. 1RSB action & Gardner instability (Section 4.1, Eqs. 35–38) -/

/-- One-step replica symmetry breaking (1RSB) local free-energy integrand
`f_1RSB(h | q₀, q₁, m, ρ) = (1 / m) log ∫ du γ_{q₁ - q₀}(h - u) exp(m f_RS(u | q₁, ρ))`
(Section 4.1, Eq. 37). -/
noncomputable def oneRsbIntegrand (q₀ q₁ m ρ h : ℝ) : ℝ :=
  (1 / m) * Real.log
    (∫ u : ℝ, gaussianDensity (q₁ - q₀) (h - u) * Real.exp (m * rsIntegrand q₁ ρ u))

theorem oneRsbIntegrand_def (q₀ q₁ m ρ h : ℝ) :
    oneRsbIntegrand q₀ q₁ m ρ h =
      (1 / m) * Real.log
        (∫ u : ℝ, gaussianDensity (q₁ - q₀) (h - u) * Real.exp (m * rsIntegrand q₁ ρ u)) := by
  unfold oneRsbIntegrand; rfl

/-- One-step replica symmetry breaking (1RSB) effective action `S_0^1RSB(q₀, q₁, m, ρ)`
(Section 4.1, Eq. 36). -/
noncomputable def oneRsbAction (α κ q₀ q₁ m ρ : ℝ) : ℝ :=
  α * (∫ h : ℝ, gaussianDensity q₀ (h + κ) * oneRsbIntegrand q₀ q₁ m ρ h) +
    (1 / 2 : ℝ) *
      (((m - 1) / m) * Real.log (1 - q₁) +
        (1 / m) * Real.log (1 + m * (q₁ - q₀) - q₁) +
        q₀ / (1 + m * (q₁ - q₀) - q₁) -
        Real.log (ρ ^ 2 / (2 * Real.pi)))

theorem oneRsbAction_def (α κ q₀ q₁ m ρ : ℝ) :
    oneRsbAction α κ q₀ q₁ m ρ =
      α * (∫ h : ℝ, gaussianDensity q₀ (h + κ) * oneRsbIntegrand q₀ q₁ m ρ h) +
        (1 / 2 : ℝ) *
          (((m - 1) / m) * Real.log (1 - q₁) +
            (1 / m) * Real.log (1 + m * (q₁ - q₀) - q₁) +
            q₀ / (1 + m * (q₁ - q₀) - q₁) -
            Real.log (ρ ^ 2 / (2 * Real.pi))) := by
  unfold oneRsbAction; rfl

/-- Left-hand side `(1 - q₁)^{-2}` of the Gardner instability condition (Section 4.1, Eq. 38). -/
noncomputable def gardnerInstabilityLHS (q₁ : ℝ) : ℝ :=
  1 / (1 - q₁) ^ 2

theorem gardnerInstabilityLHS_def (q₁ : ℝ) :
    gardnerInstabilityLHS q₁ = 1 / (1 - q₁) ^ 2 := by
  unfold gardnerInstabilityLHS; rfl

/-- Right-hand side of the Gardner instability condition for a 1RSB-to-fRSB transition
(Section 4.1, Eq. 38). -/
noncomputable def gardnerInstabilityRHS (α κ q₀ q₁ m ρ : ℝ) : ℝ :=
  α * ∫ h : ℝ, ∫ u : ℝ,
    gaussianDensity q₀ (h + κ) * gaussianDensity (q₁ - q₀) (h - u) *
      Real.exp (m * (rsIntegrand q₁ ρ u - oneRsbIntegrand q₀ q₁ m ρ h)) *
      (iteratedDeriv 2 (rsIntegrand q₁ ρ) u) ^ 2

theorem gardnerInstabilityRHS_def (α κ q₀ q₁ m ρ : ℝ) :
    gardnerInstabilityRHS α κ q₀ q₁ m ρ =
      α * ∫ h : ℝ, ∫ u : ℝ,
        gaussianDensity q₀ (h + κ) * gaussianDensity (q₁ - q₀) (h - u) *
          Real.exp (m * (rsIntegrand q₁ ρ u - oneRsbIntegrand q₀ q₁ m ρ h)) *
          (iteratedDeriv 2 (rsIntegrand q₁ ρ) u) ^ 2 := by
  unfold gardnerInstabilityRHS; rfl

/-- Gardner instability condition separating 1RSB from fRSB phases (Section 4.1, Eq. 38). -/
def gardnerInstabilityCondition (α κ q₀ q₁ m ρ : ℝ) : Prop :=
  gardnerInstabilityLHS q₁ = gardnerInstabilityRHS α κ q₀ q₁ m ρ

theorem gardnerInstabilityCondition_iff (α κ q₀ q₁ m ρ : ℝ) :
    gardnerInstabilityCondition α κ q₀ q₁ m ρ ↔
      gardnerInstabilityLHS q₁ = gardnerInstabilityRHS α κ q₀ q₁ m ρ := by
  unfold gardnerInstabilityCondition; rfl

/-- Exact algebraic reduction of the 1RSB geometric prefactor at `q₁ = q₀` for any `m ≠ 0`:
the `m`-dependence cancels identically, matching the RS geometric term in Eq. 30. -/
theorem oneRsbAction_algebraic_eq (q₀ m ρ : ℝ) (hm : m ≠ 0) :
    (1 / 2 : ℝ) *
        (((m - 1) / m) * Real.log (1 - q₀) +
          (1 / m) * Real.log (1 + m * (q₀ - q₀) - q₀) +
          q₀ / (1 + m * (q₀ - q₀) - q₀) -
          Real.log (ρ ^ 2 / (2 * Real.pi))) =
      (1 / 2 : ℝ) * (q₀ / (1 - q₀) + Real.log (1 - q₀) - Real.log (ρ ^ 2 / (2 * Real.pi))) := by
  have h1 : 1 + m * (q₀ - q₀) - q₀ = 1 - q₀ := by ring
  have h2 : (m - 1) / m + 1 / m = 1 := by
    field_simp [hm]
    ring
  rw [h1]
  calc
    (1 / 2 : ℝ) * (((m - 1) / m) * Real.log (1 - q₀) + (1 / m) * Real.log (1 - q₀) +
        q₀ / (1 - q₀) - Real.log (ρ ^ 2 / (2 * Real.pi)))
      = (1 / 2 : ℝ) * (((m - 1) / m + 1 / m) * Real.log (1 - q₀) +
          q₀ / (1 - q₀) - Real.log (ρ ^ 2 / (2 * Real.pi))) := by ring
    _ = (1 / 2 : ℝ) * (q₀ / (1 - q₀) + Real.log (1 - q₀) -
          Real.log (ρ ^ 2 / (2 * Real.pi))) := by
      rw [h2]
      ring

/-- At `m = 1`, `exp(f_1RSB)` reduces to the direct Gaussian convolution of `exp(f_RS)`
(Section 4.1, Eq. 37). -/
theorem oneRsbIntegrand_at_one (q₀ q₁ ρ h : ℝ) :
    oneRsbIntegrand q₀ q₁ 1 ρ h =
      Real.log (∫ u : ℝ, gaussianDensity (q₁ - q₀) (h - u) *
        Real.exp (rsIntegrand q₁ ρ u)) := by
  simp [oneRsbIntegrand_def]

private lemma erfc_ge_exp_neg_abs_add_one_sq (x : ℝ) :
    (min 1 (2 / Real.sqrt Real.pi)) * Real.exp (-(|x| + 1) ^ 2) ≤ TauCeti.Real.erfc x := by
  by_cases hx : x ≤ 0
  · have hpos : 0 ≤ (|x| + 1) ^ 2 := sq_nonneg _
    have hexp : Real.exp (-(|x| + 1) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmin : min 1 (2 / Real.sqrt Real.pi) ≤ 1 := min_le_left _ _
    have hmin_nn : 0 ≤ min 1 (2 / Real.sqrt Real.pi) := le_min zero_le_one (by positivity)
    have herfc0 : (1 : ℝ) ≤ TauCeti.Real.erfc x := by
      rw [← TauCeti.Real.erfc_zero]
      exact TauCeti.Real.strictAnti_erfc.antitone hx
    calc
      min 1 (2 / Real.sqrt Real.pi) * Real.exp (-(|x| + 1) ^ 2)
        ≤ 1 * 1 := mul_le_mul hmin hexp (Real.exp_nonneg _) zero_le_one
      _ = 1 := mul_one _
      _ ≤ TauCeti.Real.erfc x := herfc0
  · push Not at hx
    rw [abs_of_pos hx]
    have hcont : Continuous (fun t : ℝ ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
      fun_prop
    have hftc : (∫ t in x..(x + 1), (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2))) =
        TauCeti.Real.erfc x - TauCeti.Real.erfc (x + 1) := by
      have hderiv : ∀ t ∈ Set.uIcc x (x + 1),
          HasDerivAt (fun s : ℝ ↦ -TauCeti.Real.erfc s)
            (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) t := by
        intro t _
        exact (TauCeti.Real.hasDerivAt_erfc t).neg.congr_deriv (neg_neg _)
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable x (x + 1))
      linarith
    have hmin : min 1 (2 / Real.sqrt Real.pi) ≤ 2 / Real.sqrt Real.pi := min_le_right _ _
    have hmin_nn : 0 ≤ min 1 (2 / Real.sqrt Real.pi) := le_min zero_le_one (by positivity)
    have hmono : (∫ _ in x..(x + 1),
          min 1 (2 / Real.sqrt Real.pi) * Real.exp (-(x + 1) ^ 2)) ≤
        ∫ t in x..(x + 1), (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hcont.intervalIntegrable x (x + 1)) fun t ht ↦ ?_
      have htsq : t ^ 2 ≤ (x + 1) ^ 2 := by nlinarith [ht.1, ht.2]
      have hexp : Real.exp (-(x + 1) ^ 2) ≤ Real.exp (-t ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul hmin hexp (Real.exp_nonneg _) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul, hftc] at hmono
    have herfc1 : 0 < TauCeti.Real.erfc (x + 1) := TauCeti.Real.erfc_pos (x + 1)
    linarith

private lemma integral_gaussianDensity_mul_eq {v h : ℝ} (hv : 0 < v) (g : ℝ → ℝ) :
    (∫ u : ℝ, gaussianDensity v (h - u) * g u) =
      ∫ z : ℝ, gaussianDensity 1 z * g (h - Real.sqrt v * z) := by
  have hsub : (∫ y : ℝ, gaussianDensity v (h - y) * g (h - (h - y))) =
      ∫ y : ℝ, gaussianDensity v y * g (h - y) :=
    MeasureTheory.integral_sub_left_eq_self
      (fun y : ℝ ↦ gaussianDensity v y * g (h - y)) MeasureTheory.volume h
  simp only [sub_sub_cancel] at hsub
  rw [hsub]
  set s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hs_sq : s ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ ↦ gaussianDensity v y * g (h - y)) s
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hcomp
  have hmul : s * (∫ z : ℝ, gaussianDensity v (s * z) * g (h - s * z)) =
      ∫ y : ℝ, gaussianDensity v y * g (h - y) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  rw [← hmul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← mul_assoc]
  congr 1
  rw [gaussianDensity_def, gaussianDensity_def]
  have hsqrt : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi * 1) * s := by
    have hprod : 2 * Real.pi * v = (2 * Real.pi * 1) * s ^ 2 := by
      rw [hs_sq]
      ring
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hs)]
  have hexp : -((s * z) ^ 2) / (2 * v) = -(z ^ 2) / (2 * 1) := by
    have hsz : (s * z) ^ 2 = v * z ^ 2 := by
      calc
        (s * z) ^ 2 = s ^ 2 * z ^ 2 := by ring
        _ = v * z ^ 2 := by rw [hs_sq]
    rw [hsz]
    have hv_ne : v ≠ 0 := ne_of_gt hv
    field_simp [hv_ne]
  rw [hsqrt, hexp]
  have h2pi_ne : Real.sqrt (2 * Real.pi * 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [h2pi_ne, hs_ne]

/-- Right-hand limit `q₁ → q₀⁺` of the 1RSB local free-energy integrand: for `q₀ < 1`, `0 ≤ ρ`,
and `m ≠ 0`, `f_1RSB(h | q₀, q₁, m, ρ) → f_RS(h | q₀, ρ)` as `q₁ → q₀⁺` (Section 4.1, Eq. 37). -/
theorem tendsto_oneRsbIntegrand_nhdsGT {q₀ m ρ : ℝ} (hq₀ : q₀ < 1) (hρ : 0 ≤ ρ)
    (hm : m ≠ 0) (h : ℝ) :
    Filter.Tendsto (fun q₁ : ℝ ↦ oneRsbIntegrand q₀ q₁ m ρ h)
      (nhdsWithin q₀ (Set.Ioi q₀)) (nhds (rsIntegrand q₀ ρ h)) := by
  have h1q₀ : 0 < 1 - q₀ := sub_pos.mpr hq₀
  set δ := (1 - q₀) / (8 * |m| + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 - q₀ := by
    rw [div_lt_iff₀ (by positivity)]
    have habs : 0 ≤ |m| := abs_nonneg m
    nlinarith
  set q_hi := q₀ + δ
  have hq_hi_lt : q_hi < 1 := by dsimp only [q_hi]; linarith
  have hv_hi : 0 < 1 - q_hi := sub_pos.mpr hq_hi_lt
  set M_hi : ℝ := 1 + ρ * (Real.sqrt (2 * Real.pi * (1 - q_hi)))⁻¹
  have hM_hi_pos : 0 < M_hi := by positivity
  set c_erfc : ℝ := (1 / 2 : ℝ) * min 1 (2 / Real.sqrt Real.pi)
  have hc_erfc_pos : 0 < c_erfc := by
    have hmin_pos : 0 < min 1 (2 / Real.sqrt Real.pi) := lt_min zero_lt_one (by positivity)
    positivity
  set C₁ : ℝ := 2 * h ^ 2 / (1 - q_hi) + 2
  set K_dom : ℝ := max (M_hi ^ m) ((c_erfc⁻¹ * Real.exp C₁) ^ (-m))
  have hK_dom_nonneg : 0 ≤ K_dom := le_max_of_le_left (Real.rpow_nonneg (le_of_lt hM_hi_pos) m)
  let F : ℝ → ℝ → ℝ := fun q₁ z ↦
    gaussianDensity 1 z * Real.exp (m * rsIntegrand q₁ ρ (h - Real.sqrt (q₁ - q₀) * z))
  let f : ℝ → ℝ := fun z ↦
    gaussianDensity 1 z * Real.exp (m * rsIntegrand q₀ ρ h)
  let bound : ℝ → ℝ := fun z ↦
    (Real.sqrt (2 * Real.pi))⁻¹ * K_dom * Real.exp (-(1 / 4 : ℝ) * z ^ 2)
  have hIoo_mem : Set.Ioo q₀ q_hi ∈ nhdsWithin q₀ (Set.Ioi q₀) :=
    inter_mem_nhdsWithin (Set.Ioi q₀) (Iio_mem_nhds (by linarith))
  have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hF_meas : ∀ᶠ q₁ in nhdsWithin q₀ (Set.Ioi q₀),
      MeasureTheory.AEStronglyMeasurable (F q₁) MeasureTheory.volume := by
    filter_upwards [hIoo_mem] with q₁ hq₁
    have hv1 : 0 < 1 - q₁ := by linarith [hq₁.2]
    refine Continuous.aestronglyMeasurable ?_
    have hcont_inner : Continuous (fun z : ℝ ↦
        gaussianCdf (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z) +
          ρ * gaussianDensity (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z)) := by
      have harg : Continuous (fun z : ℝ ↦ h - Real.sqrt (q₁ - q₀) * z) := by fun_prop
      have hpdf : Continuous (gaussianDensity (1 - q₁)) := by
        have heq : gaussianDensity (1 - q₁) = fun y : ℝ ↦
            (Real.sqrt (2 * Real.pi * (1 - q₁)))⁻¹ * Real.exp (-(y ^ 2) / (2 * (1 - q₁))) := by
          ext y; exact gaussianDensity_def (1 - q₁) y
        rw [heq]
        fun_prop
      exact ((continuous_gaussianCdf hv1).comp harg).add (continuous_const.mul (hpdf.comp harg))
    have hpos_inner : ∀ z : ℝ,
        gaussianCdf (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z) +
          ρ * gaussianDensity (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z) ≠ 0 :=
      fun z ↦ ne_of_gt (rsIntegrand_arg_pos (by linarith [hq₁.2]) hρ _)
    have hcont_g1 : Continuous (gaussianDensity 1) := by
      have heq : gaussianDensity 1 = fun y : ℝ ↦
          (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(y ^ 2) / (2 * 1)) := by
        ext y; exact gaussianDensity_def 1 y
      rw [heq]
      fun_prop
    exact hcont_g1.mul (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuousOn_log.comp_continuous hcont_inner hpos_inner)))
  have h_bound : ∀ᶠ q₁ in nhdsWithin q₀ (Set.Ioi q₀),
      ∀ᵐ z ∂MeasureTheory.volume, ‖F q₁ z‖ ≤ bound z := by
    filter_upwards [hIoo_mem] with q₁ hq₁
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hq₁_gt : q₀ < q₁ := hq₁.1
    have hq₁_lt : q₁ < q_hi := hq₁.2
    have hv1 : 0 < 1 - q₁ := by linarith
    set u := h - Real.sqrt (q₁ - q₀) * z
    set A := gaussianCdf (1 - q₁) u + ρ * gaussianDensity (1 - q₁) u
    have hA_pos : 0 < A := rsIntegrand_arg_pos (by linarith) hρ u
    have hA_le : A ≤ M_hi := by
      have hcdf_le : gaussianCdf (1 - q₁) u ≤ 1 := le_of_lt (gaussianCdf_lt_one hv1 u)
      have hpdf_le : gaussianDensity (1 - q₁) u ≤
          (Real.sqrt (2 * Real.pi * (1 - q_hi)))⁻¹ := by
        rw [gaussianDensity_def]
        have hexp_le : Real.exp (-(u ^ 2) / (2 * (1 - q₁))) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hnum : -(u ^ 2) ≤ 0 := by nlinarith [sq_nonneg u]
          exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
        have hsqrt_le : Real.sqrt (2 * Real.pi * (1 - q_hi)) ≤
            Real.sqrt (2 * Real.pi * (1 - q₁)) :=
          Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
        have hinv_le : (Real.sqrt (2 * Real.pi * (1 - q₁)))⁻¹ ≤
            (Real.sqrt (2 * Real.pi * (1 - q_hi)))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
        calc
          (Real.sqrt (2 * Real.pi * (1 - q₁)))⁻¹ * Real.exp (-(u ^ 2) / (2 * (1 - q₁)))
            ≤ (Real.sqrt (2 * Real.pi * (1 - q₁)))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = (Real.sqrt (2 * Real.pi * (1 - q₁)))⁻¹ := mul_one _
          _ ≤ (Real.sqrt (2 * Real.pi * (1 - q_hi)))⁻¹ := hinv_le
      have hmul_le : ρ * gaussianDensity (1 - q₁) u ≤
          ρ * (Real.sqrt (2 * Real.pi * (1 - q_hi)))⁻¹ :=
        mul_le_mul_of_nonneg_left hpdf_le hρ
      dsimp only [A, M_hi]
      linarith
    have hA_ge : c_erfc * Real.exp (-C₁ - (1 / (4 * |m|)) * z ^ 2) ≤ A := by
      have hpdf_nn : 0 ≤ ρ * gaussianDensity (1 - q₁) u :=
        mul_nonneg hρ (le_of_lt (gaussianDensity_pos hv1 u))
      set x := -u / Real.sqrt (2 * (1 - q₁))
      have herfc_lb : min 1 (2 / Real.sqrt Real.pi) * Real.exp (-(|x| + 1) ^ 2) ≤
          TauCeti.Real.erfc x :=
        erfc_ge_exp_neg_abs_add_one_sq x
      have hx_sq : (|x| + 1) ^ 2 ≤ 2 * x ^ 2 + 2 := by
        have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
        nlinarith [sq_nonneg (|x| - 1)]
      have hsqrt_sq : Real.sqrt (2 * (1 - q₁)) ^ 2 = 2 * (1 - q₁) :=
        Real.sq_sqrt (by positivity)
      have h2x_sq : 2 * x ^ 2 = u ^ 2 / (1 - q₁) := by
        dsimp only [x]
        rw [div_pow, neg_sq, hsqrt_sq]
        have hv1_ne : 1 - q₁ ≠ 0 := ne_of_gt hv1
        field_simp [hv1_ne]
      have hu_sq : u ^ 2 ≤ 2 * (h ^ 2 + (q₁ - q₀) * z ^ 2) := by
        dsimp only [u]
        have hs_sq : Real.sqrt (q₁ - q₀) ^ 2 = q₁ - q₀ := Real.sq_sqrt (by linarith)
        have hsub_sq : (h - Real.sqrt (q₁ - q₀) * z) ^ 2 ≤
            2 * (h ^ 2 + (Real.sqrt (q₁ - q₀) * z) ^ 2) := by
          nlinarith [sq_nonneg (h + Real.sqrt (q₁ - q₀) * z)]
        calc
          (h - Real.sqrt (q₁ - q₀) * z) ^ 2 ≤ 2 * (h ^ 2 + (Real.sqrt (q₁ - q₀) * z) ^ 2) :=
            hsub_sq
          _ = 2 * (h ^ 2 + Real.sqrt (q₁ - q₀) ^ 2 * z ^ 2) := by ring
          _ = 2 * (h ^ 2 + (q₁ - q₀) * z ^ 2) := by rw [hs_sq]
      have hv1_ge : 1 - q_hi ≤ 1 - q₁ := by linarith
      have hdiv_v1 : u ^ 2 / (1 - q₁) ≤ 2 * (h ^ 2 + (q₁ - q₀) * z ^ 2) / (1 - q_hi) := by
        calc
          u ^ 2 / (1 - q₁) ≤ u ^ 2 / (1 - q_hi) :=
            div_le_div_of_nonneg_left (sq_nonneg u) hv_hi hv1_ge
          _ ≤ 2 * (h ^ 2 + (q₁ - q₀) * z ^ 2) / (1 - q_hi) :=
            div_le_div_of_nonneg_right hu_sq (le_of_lt hv_hi)
      have hratio_le : 8 * |m| * ((q₁ - q₀) / (1 - q_hi)) ≤ 1 := by
        have h1qhi_eq : 1 - q_hi = (1 - q₀) * (8 * |m| + 1) / (8 * |m| + 2) := by
          dsimp only [q_hi, δ]
          have hden : 8 * |m| + 2 ≠ 0 := by positivity
          field_simp [hden]
          ring
        have hq_diff : q₁ - q₀ ≤ δ := by linarith
        have h1 : (q₁ - q₀) / (1 - q_hi) ≤ 1 / (8 * |m| + 1) := by
          rw [h1qhi_eq]
          have hden1 : 8 * |m| + 1 ≠ 0 := by positivity
          have hden2 : 8 * |m| + 2 ≠ 0 := by positivity
          have h1q₀_ne : 1 - q₀ ≠ 0 := ne_of_gt h1q₀
          calc
            (q₁ - q₀) / ((1 - q₀) * (8 * |m| + 1) / (8 * |m| + 2))
              ≤ ((1 - q₀) / (8 * |m| + 2)) / ((1 - q₀) * (8 * |m| + 1) / (8 * |m| + 2)) :=
                div_le_div_of_nonneg_right hq_diff (by positivity)
            _ = 1 / (8 * |m| + 1) := by
                field_simp [hden1, hden2, h1q₀_ne]
        calc
          8 * |m| * ((q₁ - q₀) / (1 - q_hi)) ≤ 8 * |m| * (1 / (8 * |m| + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]
            linarith
      have hexp_bound : (|x| + 1) ^ 2 ≤ C₁ + (1 / (4 * |m|)) * z ^ 2 := by
        have habs_pos : 0 < |m| := abs_pos.mpr hm
        have h4m : 0 < 4 * |m| := by positivity
        have hstep2 : 2 * (h ^ 2 + (q₁ - q₀) * z ^ 2) / (1 - q_hi) + 2 =
            C₁ + (2 * ((q₁ - q₀) / (1 - q_hi))) * z ^ 2 := by
          dsimp only [C₁]
          ring
        have hcoeff : 2 * ((q₁ - q₀) / (1 - q_hi)) ≤ 1 / (4 * |m|) := by
          rw [le_div_iff₀ h4m]
          calc
            (2 * ((q₁ - q₀) / (1 - q_hi))) * (4 * |m|) =
                8 * |m| * ((q₁ - q₀) / (1 - q_hi)) := by ring
            _ ≤ 1 := hratio_le
        have hz_term : (2 * ((q₁ - q₀) / (1 - q_hi))) * z ^ 2 ≤ (1 / (4 * |m|)) * z ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg z)
        linarith
      have hdiv_abs : -C₁ - (1 / (4 * |m|)) * z ^ 2 ≤ -(|x| + 1) ^ 2 := by
        linarith
      calc
        c_erfc * Real.exp (-C₁ - (1 / (4 * |m|)) * z ^ 2)
          = (1 / 2 : ℝ) * (min 1 (2 / Real.sqrt Real.pi) *
              Real.exp (-C₁ - (1 / (4 * |m|)) * z ^ 2)) := by
            dsimp only [c_erfc]; ring
        _ ≤ (1 / 2 : ℝ) * (min 1 (2 / Real.sqrt Real.pi) * Real.exp (-(|x| + 1) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv_abs)
              (le_min zero_le_one (by positivity))
        _ ≤ (1 / 2 : ℝ) * TauCeti.Real.erfc x :=
            mul_le_mul_of_nonneg_left herfc_lb (by norm_num)
        _ = gaussianCdf (1 - q₁) u := by rw [gaussianCdf_def]
        _ ≤ A := by dsimp only [A]; linarith
    have hexp_dom : Real.exp (m * rsIntegrand q₁ ρ u) ≤
        K_dom * Real.exp ((1 / 4 : ℝ) * z ^ 2) := by
      have hlog_eq : Real.exp (m * rsIntegrand q₁ ρ u) = A ^ m := by
        rw [rsIntegrand_def, Real.rpow_def_of_pos hA_pos, mul_comm]
      rw [hlog_eq]
      by_cases hm_nonneg : 0 ≤ m
      · have h1 : A ^ m ≤ M_hi ^ m := Real.rpow_le_rpow (le_of_lt hA_pos) hA_le hm_nonneg
        have h2 : M_hi ^ m ≤ K_dom := le_max_left _ _
        have h3 : (1 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * z ^ 2) :=
          Real.one_le_exp (by positivity)
        calc
          A ^ m ≤ K_dom := le_trans h1 h2
          _ = K_dom * 1 := (mul_one _).symm
          _ ≤ K_dom * Real.exp ((1 / 4 : ℝ) * z ^ 2) :=
              mul_le_mul_of_nonneg_left h3 hK_dom_nonneg
      · push Not at hm_nonneg
        have hbase_pos : 0 < c_erfc * Real.exp (-C₁ - (1 / (4 * |m|)) * z ^ 2) := by
          positivity
        have h1 : A ^ m ≤ (c_erfc * Real.exp (-C₁ - (1 / (4 * |m|)) * z ^ 2)) ^ m :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hA_ge (le_of_lt hm_nonneg)
        have h2 : (c_erfc * Real.exp (-C₁ - (1 / (4 * |m|)) * z ^ 2)) ^ m =
            (c_erfc⁻¹ * Real.exp C₁) ^ (-m) * Real.exp ((1 / 4 : ℝ) * z ^ 2) := by
          rw [Real.mul_rpow (le_of_lt hc_erfc_pos) (Real.exp_nonneg _), ← Real.exp_mul,
            Real.mul_rpow (inv_nonneg.mpr (le_of_lt hc_erfc_pos)) (Real.exp_nonneg _),
            ← Real.exp_mul, Real.inv_rpow (le_of_lt hc_erfc_pos),
            Real.rpow_neg (le_of_lt hc_erfc_pos), inv_inv]
          have habs_neg : |m| = -m := abs_of_neg hm_nonneg
          have hne_m : m ≠ 0 := hm
          have hexp_simp : (-C₁ - (1 / (4 * |m|)) * z ^ 2) * m =
              C₁ * (-m) + (1 / 4 : ℝ) * z ^ 2 := by
            rw [habs_neg]
            calc
              (-C₁ - 1 / (4 * -m) * z ^ 2) * m
                = -C₁ * m - (m / -m) * (1 / 4 : ℝ) * z ^ 2 := by ring
              _ = -C₁ * m - (-1) * (1 / 4 : ℝ) * z ^ 2 := by
                  rw [div_neg, div_self hne_m]
              _ = C₁ * -m + 1 / 4 * z ^ 2 := by ring
          rw [hexp_simp, Real.exp_add]
          ring
        have h3 : (c_erfc⁻¹ * Real.exp C₁) ^ (-m) ≤ K_dom := le_max_right _ _
        calc
          A ^ m ≤ (c_erfc⁻¹ * Real.exp C₁) ^ (-m) * Real.exp ((1 / 4 : ℝ) * z ^ 2) := by
            linarith [h1, h2]
          _ ≤ K_dom * Real.exp ((1 / 4 : ℝ) * z ^ 2) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    have hF_nonneg : 0 ≤ F q₁ z :=
      mul_nonneg (le_of_lt (gaussianDensity_pos zero_lt_one z)) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hF_nonneg]
    dsimp only [F, bound]
    have hg1_eq : gaussianDensity 1 z =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
      rw [gaussianDensity_def, mul_one]
      congr 2
      ring
    calc
      gaussianDensity 1 z * Real.exp (m * rsIntegrand q₁ ρ u)
        ≤ gaussianDensity 1 z * (K_dom * Real.exp ((1 / 4 : ℝ) * z ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_dom (le_of_lt (gaussianDensity_pos zero_lt_one z))
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * K_dom *
            (Real.exp (-(1 / 2 : ℝ) * z ^ 2) * Real.exp ((1 / 4 : ℝ) * z ^ 2)) := by
          rw [hg1_eq]
          ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * K_dom * Real.exp (-(1 / 4 : ℝ) * z ^ 2) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have h_lim : ∀ᵐ z ∂MeasureTheory.volume,
      Filter.Tendsto (fun q₁ : ℝ ↦ F q₁ z) (nhdsWithin q₀ (Set.Ioi q₀)) (nhds (f z)) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hcont_on : ContinuousOn (fun q₁ : ℝ ↦ F q₁ z) (Set.Icc q₀ q_hi) := by
      have hu_cont : ContinuousOn (fun q₁ : ℝ ↦ h - Real.sqrt (q₁ - q₀) * z) (Set.Icc q₀ q_hi) := by
        refine Continuous.continuousOn ?_
        fun_prop
      have hcdf_cont : ContinuousOn
          (fun q₁ : ℝ ↦ gaussianCdf (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z))
          (Set.Icc q₀ q_hi) := by
        simp_rw [gaussianCdf_def]
        have herfc_arg : ContinuousOn
            (fun q₁ : ℝ ↦ -(h - Real.sqrt (q₁ - q₀) * z) / Real.sqrt (2 * (1 - q₁)))
            (Set.Icc q₀ q_hi) := by
          refine ContinuousOn.div (hu_cont.neg) (Continuous.continuousOn (by fun_prop)) ?_
          intro q₁ hq₁
          have hv1 : 0 < 1 - q₁ := by linarith [hq₁.2]
          exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        exact continuousOn_const.mul (TauCeti.Real.continuous_erfc.comp_continuousOn herfc_arg)
      have hpdf_cont : ContinuousOn
          (fun q₁ : ℝ ↦ gaussianDensity (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z))
          (Set.Icc q₀ q_hi) := by
        simp_rw [gaussianDensity_def]
        have hden : ContinuousOn (fun q₁ : ℝ ↦ (Real.sqrt (2 * Real.pi * (1 - q₁)))⁻¹)
            (Set.Icc q₀ q_hi) := by
          refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) ?_
          intro q₁ hq₁
          have hv1 : 0 < 1 - q₁ := by linarith [hq₁.2]
          exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        have hexp_arg : ContinuousOn
            (fun q₁ : ℝ ↦ -((h - Real.sqrt (q₁ - q₀) * z) ^ 2) / (2 * (1 - q₁)))
            (Set.Icc q₀ q_hi) := by
          refine ContinuousOn.div ((hu_cont.pow 2).neg) (Continuous.continuousOn (by fun_prop)) ?_
          intro q₁ hq₁
          have hv1 : 0 < 1 - q₁ := by linarith [hq₁.2]
          linarith
        exact hden.mul (Real.continuous_exp.comp_continuousOn hexp_arg)
      have harg_cont : ContinuousOn
          (fun q₁ : ℝ ↦
            gaussianCdf (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z) +
              ρ * gaussianDensity (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z))
          (Set.Icc q₀ q_hi) :=
        hcdf_cont.add (continuousOn_const.mul hpdf_cont)
      have harg_ne : ∀ q₁ ∈ Set.Icc q₀ q_hi,
          gaussianCdf (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z) +
            ρ * gaussianDensity (1 - q₁) (h - Real.sqrt (q₁ - q₀) * z) ≠ 0 := by
        intro q₁ hq₁
        exact ne_of_gt (rsIntegrand_arg_pos (by linarith [hq₁.2]) hρ _)
      have hlog_cont : ContinuousOn
          (fun q₁ : ℝ ↦ rsIntegrand q₁ ρ (h - Real.sqrt (q₁ - q₀) * z))
          (Set.Icc q₀ q_hi) :=
        Real.continuousOn_log.comp harg_cont harg_ne
      exact continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog_cont))
    have hcont_at : ContinuousWithinAt (fun q₁ : ℝ ↦ F q₁ z) (Set.Icc q₀ q_hi) q₀ :=
      hcont_on q₀ ⟨le_rfl, by linarith⟩
    have hval0 : F q₀ z = f z := by
      simp [F, f]
    rw [← hval0]
    have hsub_nhds : nhdsWithin q₀ (Set.Ioi q₀) ≤ nhdsWithin q₀ (Set.Icc q₀ q_hi) := by
      have hmem : Set.Iio q_hi ∈ nhdsWithin q₀ (Set.Ioi q₀) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : q₀ < q_hi))
      rw [← nhdsWithin_inter_of_mem hmem]
      exact nhdsWithin_mono q₀ (fun x ⟨hx1, hx2⟩ ↦ ⟨le_of_lt hx2, le_of_lt hx1⟩)
    exact hcont_at.tendsto.mono_left hsub_nhds
  have hint_tend : Filter.Tendsto (fun q₁ : ℝ ↦ ∫ z : ℝ, F q₁ z)
      (nhdsWithin q₀ (Set.Ioi q₀)) (nhds (∫ z : ℝ, f z)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
      hbound_int h_lim
  have hf_int : (∫ z : ℝ, f z) = Real.exp (m * rsIntegrand q₀ ρ h) := by
    dsimp only [f]
    rw [MeasureTheory.integral_mul_const]
    have hg1_int : (∫ z : ℝ, gaussianDensity 1 z) = 1 := by
      have heq : (fun z : ℝ ↦ gaussianDensity 1 z) =
          fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 z := by
        ext z
        exact gaussianDensity_eq_gaussianPDFReal zero_lt_one z
      rw [heq]
      exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hg1_int, one_mul]
  rw [hf_int] at hint_tend
  have hlog_tend : Filter.Tendsto (fun q₁ : ℝ ↦ (1 / m) * Real.log (∫ z : ℝ, F q₁ z))
      (nhdsWithin q₀ (Set.Ioi q₀))
      (nhds ((1 / m) * Real.log (Real.exp (m * rsIntegrand q₀ ρ h)))) :=
    (hint_tend.log (ne_of_gt (Real.exp_pos _))).const_mul (1 / m)
  have htarget : (1 / m) * Real.log (Real.exp (m * rsIntegrand q₀ ρ h)) = rsIntegrand q₀ ρ h := by
    rw [Real.log_exp]
    field_simp [hm]
  rw [htarget] at hlog_tend
  refine hlog_tend.congr' ?_
  filter_upwards [hIoo_mem] with q₁ hq₁
  rw [oneRsbIntegrand_def, integral_gaussianDensity_mul_eq (sub_pos.mpr hq₁.1)]

/-! ### 4. Inscribed spheres `κ₀(α)` maximization & regime dichotomy (Eqs. 39–41) -/

/-- Leading-order average log count of inscribed spheres at margin `κ` obtained by maximizing
wedged-point entropy over `κ' ≥ κ` (Section 4.2, Eq. 39):
`\overline{\log \#_insc(κ)} = \sup_{κ' ≥ κ} \overline{\log \#_0(κ')}`. -/
noncomputable def inscribedAction (s₀ : ℝ → ℝ) (κ : ℝ) : ℝ :=
  sSup (s₀ '' Set.Ici κ)

theorem inscribedAction_def (s₀ : ℝ → ℝ) (κ : ℝ) :
    inscribedAction s₀ κ = sSup (s₀ '' Set.Ici κ) := by
  unfold inscribedAction; rfl

/-- Constant-plateau regime `κ ≤ κ₀` for inscribed spheres (Sections 4.2–4.3): if `s₀` attains its
global maximum at `κ₀`, then `inscribedAction s₀ κ = s₀ κ₀` for all `κ ≤ κ₀`. -/
theorem inscribedAction_regime_le {s₀ : ℝ → ℝ} {κ₀ κ : ℝ}
    (hmax : ∀ κ' : ℝ, s₀ κ' ≤ s₀ κ₀) (hκ : κ ≤ κ₀) :
    inscribedAction s₀ κ = s₀ κ₀ := by
  rw [inscribedAction_def]
  have hne : (s₀ '' Set.Ici κ).Nonempty := ⟨s₀ κ, ⟨κ, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hbdd : BddAbove (s₀ '' Set.Ici κ) := ⟨s₀ κ₀, fun _ ⟨κ', _, h'⟩ ↦ h' ▸ hmax κ'⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro _ ⟨κ', _, rfl⟩
    exact hmax κ'
  · exact le_csSup hbdd ⟨κ₀, Set.mem_Ici.mpr hκ, rfl⟩

/-- Exponential excess of inscribed spheres over wedged points in the nontrivial-homology regime
`κ < κ₀` (Section 4.3): whenever `s₀ κ < s₀ κ₀` and `κ ≤ κ₀`, `s₀ κ < inscribedAction s₀ κ`. -/
theorem inscribedAction_strict_excess_of_lt {s₀ : ℝ → ℝ} {κ₀ κ : ℝ}
    (hmax : ∀ κ' : ℝ, s₀ κ' ≤ s₀ κ₀) (hκ : κ ≤ κ₀) (hlt : s₀ κ < s₀ κ₀) :
    s₀ κ < inscribedAction s₀ κ := by
  rw [inscribedAction_regime_le hmax hκ]
  exact hlt

/-- Equal-entropy regime `κ ≥ κ₀` for inscribed spheres (Sections 4.2–4.3): if `s₀` is antitone
on `[κ₀, ∞)`, then `inscribedAction s₀ κ = s₀ κ` for all `κ ≥ κ₀`. -/
theorem inscribedAction_regime_ge {s₀ : ℝ → ℝ} {κ₀ κ : ℝ}
    (hant : AntitoneOn s₀ (Set.Ici κ₀)) (hκ : κ₀ ≤ κ) :
    inscribedAction s₀ κ = s₀ κ := by
  rw [inscribedAction_def]
  have hne : (s₀ '' Set.Ici κ).Nonempty := ⟨s₀ κ, ⟨κ, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hbdd : BddAbove (s₀ '' Set.Ici κ) :=
    ⟨s₀ κ, fun _ ⟨κ', hκ', h'⟩ ↦ h' ▸ hant hκ (le_trans hκ hκ') hκ'⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro _ ⟨κ', hκ', rfl⟩
    exact hant hκ (le_trans hκ hκ') hκ'
  · exact le_csSup hbdd ⟨κ, Set.mem_Ici.mpr le_rfl, rfl⟩

/-- Annealed entropy `(1 / N) \log \overline{\#_0}` of wedged points in the spherical perceptron
(Appendix A.3, Eq. 58). -/
noncomputable def annealedEntropy (α κ : ℝ) : ℝ :=
  α * Real.log α - (α - 1) * Real.log (α - 1) - (1 / 2 : ℝ) * κ ^ 2 +
    (α - 1) * Real.log (gaussianCdf 1 (-κ))

theorem annealedEntropy_def (α κ : ℝ) :
    annealedEntropy α κ =
      α * Real.log α - (α - 1) * Real.log (α - 1) - (1 / 2 : ℝ) * κ ^ 2 +
        (α - 1) * Real.log (gaussianCdf 1 (-κ)) := by
  unfold annealedEntropy; rfl

/-- Derivative of the annealed entropy with respect to the margin `κ` for `1 < α`. -/
theorem hasDerivAt_annealedEntropy {α : ℝ} (κ : ℝ) :
    HasDerivAt (annealedEntropy α)
      (-κ - (α - 1) * (gaussianDensity 1 (-κ) / gaussianCdf 1 (-κ))) κ := by
  have h1 : HasDerivAt (fun x : ℝ ↦
      α * Real.log α - (α - 1) * Real.log (α - 1) - (1 / 2 : ℝ) * x ^ 2) (-κ) κ := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * κ) κ := by
      simpa using hasDerivAt_pow 2 κ
    have hmul := hsq.const_mul (1 / 2 : ℝ)
    have hsub := hmul.const_sub (α * Real.log α - (α - 1) * Real.log (α - 1))
    convert hsub using 1
    ring
  have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) κ := (hasDerivAt_id κ).neg
  have hcdf : HasDerivAt (fun x : ℝ ↦ gaussianCdf 1 (-x))
      (gaussianDensity 1 (-κ) * (-1)) κ :=
    (hasDerivAt_gaussianCdf zero_lt_one (-κ)).comp κ hneg
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (gaussianCdf 1 (-x)))
      ((gaussianDensity 1 (-κ) * (-1)) / gaussianCdf 1 (-κ)) κ :=
    hcdf.log (ne_of_gt (gaussianCdf_pos zero_lt_one (-κ)))
  have h2 := hlog.const_mul (α - 1)
  have htot := h1.add h2
  have hfun : HasDerivAt (annealedEntropy α)
      (-κ + (α - 1) * ((gaussianDensity 1 (-κ) * (-1)) / gaussianCdf 1 (-κ))) κ := by
    refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [annealedEntropy_def]
  convert hfun using 1
  ring

/-- Exact load–margin relation along the maximum-count curve `κ₀(α)` in the spherical perceptron
(Section 4.2, Eq. 40): at any critical point `κ₀` of `annealedEntropy α` for `1 < α`, we have
`κ₀ < 0` and `α = 1 - κ₀ Γ_1(-κ₀) / γ_1(-κ₀)`. -/
theorem annealedMaxMargin_alpha_eq {α κ₀ : ℝ} (hα : 1 < α)
    (hcrit : -κ₀ - (α - 1) * (gaussianDensity 1 (-κ₀) / gaussianCdf 1 (-κ₀)) = 0) :
    κ₀ < 0 ∧ α = 1 - κ₀ * (gaussianCdf 1 (-κ₀) / gaussianDensity 1 (-κ₀)) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hγ : 0 < gaussianDensity 1 (-κ₀) := gaussianDensity_pos zero_lt_one (-κ₀)
  have hΓ : 0 < gaussianCdf 1 (-κ₀) := gaussianCdf_pos zero_lt_one (-κ₀)
  have hneg_κ : -κ₀ = (α - 1) * (gaussianDensity 1 (-κ₀) / gaussianCdf 1 (-κ₀)) := by
    linarith
  have hκ_neg : κ₀ < 0 := by
    have hpos : 0 < -κ₀ := by
      rw [hneg_κ]
      positivity
    linarith
  refine ⟨hκ_neg, ?_⟩
  have hγ_ne : gaussianDensity 1 (-κ₀) ≠ 0 := ne_of_gt hγ
  have hΓ_ne : gaussianCdf 1 (-κ₀) ≠ 0 := ne_of_gt hΓ
  have hα_sub : α - 1 = -κ₀ * (gaussianCdf 1 (-κ₀) / gaussianDensity 1 (-κ₀)) := by
    calc
      α - 1 = ((α - 1) * (gaussianDensity 1 (-κ₀) / gaussianCdf 1 (-κ₀))) *
          (gaussianCdf 1 (-κ₀) / gaussianDensity 1 (-κ₀)) := by
        field_simp [hγ_ne, hΓ_ne]
      _ = -κ₀ * (gaussianCdf 1 (-κ₀) / gaussianDensity 1 (-κ₀)) := by rw [← hneg_κ]
  linarith

/-- Exact inscribed-sphere entropy along the maximum-count line `κ₀(α)` (Section 4.2, Eq. 41):
`(1 / N) \overline{\log \#_insc(κ₀)}` equals
`-(1 / 2) κ₀² + log α + (α - 1) log(Γ_1(-κ₀) - κ₀⁻¹ γ_1(-κ₀))`. -/
theorem annealedMaxMargin_entropy_eq {α κ₀ : ℝ} (hα : 1 < α)
    (hcrit : -κ₀ - (α - 1) * (gaussianDensity 1 (-κ₀) / gaussianCdf 1 (-κ₀)) = 0) :
    annealedEntropy α κ₀ =
      -(1 / 2 : ℝ) * κ₀ ^ 2 + Real.log α +
        (α - 1) * Real.log (gaussianCdf 1 (-κ₀) - κ₀⁻¹ * gaussianDensity 1 (-κ₀)) := by
  obtain ⟨hκ_neg, _⟩ := annealedMaxMargin_alpha_eq hα hcrit
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hα1_ne : α - 1 ≠ 0 := ne_of_gt hα1_pos
  have hκ_ne : κ₀ ≠ 0 := ne_of_lt hκ_neg
  have hγ_pos : 0 < gaussianDensity 1 (-κ₀) := gaussianDensity_pos zero_lt_one (-κ₀)
  have hΓ_pos : 0 < gaussianCdf 1 (-κ₀) := gaussianCdf_pos zero_lt_one (-κ₀)
  have hΓ_ne : gaussianCdf 1 (-κ₀) ≠ 0 := ne_of_gt hΓ_pos
  have hrel : -κ₀ * gaussianCdf 1 (-κ₀) = (α - 1) * gaussianDensity 1 (-κ₀) := by
    have h0 : -κ₀ = (α - 1) * (gaussianDensity 1 (-κ₀) / gaussianCdf 1 (-κ₀)) := by linarith
    calc
      -κ₀ * gaussianCdf 1 (-κ₀)
        = ((α - 1) * (gaussianDensity 1 (-κ₀) / gaussianCdf 1 (-κ₀))) *
            gaussianCdf 1 (-κ₀) := by rw [← h0]
      _ = (α - 1) * gaussianDensity 1 (-κ₀) := by field_simp [hΓ_ne]
  have harg : gaussianCdf 1 (-κ₀) - κ₀⁻¹ * gaussianDensity 1 (-κ₀) =
      gaussianCdf 1 (-κ₀) * α / (α - 1) := by
    have hinv : -κ₀⁻¹ * gaussianDensity 1 (-κ₀) = gaussianCdf 1 (-κ₀) / (α - 1) := by
      have hmul : (-κ₀) * (-κ₀⁻¹ * gaussianDensity 1 (-κ₀)) =
          (-κ₀) * (gaussianCdf 1 (-κ₀) / (α - 1)) := by
        have h1 : (-κ₀) * (-κ₀⁻¹ * gaussianDensity 1 (-κ₀)) = gaussianDensity 1 (-κ₀) := by
          field_simp [hκ_ne]
        have h2 : (-κ₀) * (gaussianCdf 1 (-κ₀) / (α - 1)) =
            (-κ₀ * gaussianCdf 1 (-κ₀)) / (α - 1) := by ring
        rw [h1, h2, hrel]
        field_simp [hα1_ne]
      exact mul_left_cancel₀ (neg_ne_zero.mpr hκ_ne) hmul
    calc
      gaussianCdf 1 (-κ₀) - κ₀⁻¹ * gaussianDensity 1 (-κ₀)
        = gaussianCdf 1 (-κ₀) + (-κ₀⁻¹ * gaussianDensity 1 (-κ₀)) := by ring
      _ = gaussianCdf 1 (-κ₀) + gaussianCdf 1 (-κ₀) / (α - 1) := by rw [hinv]
      _ = gaussianCdf 1 (-κ₀) * α / (α - 1) := by
        field_simp [hα1_ne]
        ring
  rw [harg, Real.log_div (ne_of_gt (mul_pos hΓ_pos hα_pos)) hα1_ne,
    Real.log_mul hΓ_ne (ne_of_gt hα_pos), annealedEntropy_def]
  ring

attribute [nolint defsWithUnderscore]
  rsOverlapMatrix rsLogDet rsIntegrand rsAction deAlmeidaThoulessLHS deAlmeidaThoulessRHS
  deAlmeidaThoulessCondition rsbBreakingPoint qDotAtBreakingPoint oneRsbIntegrand oneRsbAction
  gardnerInstabilityLHS gardnerInstabilityRHS gardnerInstabilityCondition
  inscribedAction annealedEntropy

end Papers.arxiv_2510_12926
