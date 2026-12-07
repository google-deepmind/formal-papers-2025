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

public import Papers.arxiv_2502_08641.Stage12Chern

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases

/-!
# Stage 3 Divergence Elimination and Time-Reversal Realty (Sections 6.3 and 6.4)

This file formalizes the remaining steps of Section 6 of Hanwen Zhang, *"Constructing optimal
Wannier functions via potential theory: isolated single band for matrix models"*
(`arXiv:2502.08641v3`):

* Stage 3 (`sec:stage3`, `eq:solva`, `eq:psisol`, `eq:gtstage3`): `stage3Assignment` and
  `stage3Assignment_spec`, eliminating the divergence of the Berry connection of
  `stage2Assignment` via `optimalWannierGauge` to produce an optimal global real-analytic
  $\Lambda^*$-periodic Bloch frame with exponential Fourier decay when `firstChernNumber M = 0`.
* Time-reversal realty (`sec:real`, `lem:realv`, `lem:even`, `thm:real`, `eq:utrs`, `eq:dbttrs`):
  existence of a real normalized eigenvector `v₀` at the corner `L.kEquiv ![-1/2, -1/2]`
  (`exists_real_unit_eigenvector_at_corner`), TRS invariance of `stage1LineAssignment`
  (`stage1LineAssignment_trs`), evenness of `stage2Factor` and `stage2PhaseLift`
  (`stage2Factor_trs`, `stage2PhaseLift_even`), and TRS conjugation symmetry and real Wannier
  functions for both `stage2Assignment` (`stage2Assignment_trs`) and `stage3Assignment`
  (`stage3Assignment_trs`, `exists_real_optimal_wannier_frame_of_hasTRS`).
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Private Calculus, Symmetry, and Fourier Helpers -/

section Helpers

private lemma kEquiv_symm_pair (L : Lattice2D) (k : EuclideanSpace ℝ (Fin 2)) :
    L.kEquiv ![L.kEquiv.symm k 0, L.kEquiv.symm k 1] = k := by
  have hvec : ![L.kEquiv.symm k 0, L.kEquiv.symm k 1] = L.kEquiv.symm k := by
    ext i; fin_cases i <;> rfl
  rw [hvec, L.kEquiv.apply_symm_apply]

private lemma kEquiv_neg (L : Lattice2D) (κ₁ κ₂ : ℝ) :
    -L.kEquiv ![κ₁, κ₂] = L.kEquiv ![-κ₁, -κ₂] := by
  rw [← map_neg]; congr 1; ext i; fin_cases i <;> rfl

private lemma kEquiv_neg_half_eq_shift (L : Lattice2D) (κ₁ : ℝ) :
    -(L.kEquiv ![-κ₁, -1 / 2]) = L.kEquiv ![κ₁, -1 / 2] + L.recVec ![0, 1] := by
  rw [kEquiv_neg, neg_neg, ← L.kEquiv_int_eq_recVec, ← map_add]
  congr 1; ext i; fin_cases i <;> norm_num

private lemma analyticOnNhd_berryConnection_dir {n : Type*} [Fintype n]
    {u d : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ)
    (hd : AnalyticOnNhd ℝ d Set.univ) :
    AnalyticOnNhd ℝ (fun y ↦ (Complex.I * (star (u y) ⬝ᵥ d y)).re) Set.univ := fun k hk ↦ by
  have hsum : (fun y ↦ star (u y) ⬝ᵥ d y) =
      fun y ↦ ∑ i : n, Complex.conjCLE (u y i) * d y i := by ext y; simp [dotProduct]
  have hdot : AnalyticAt ℝ (fun y ↦ star (u y) ⬝ᵥ d y) k := by
    rw [hsum]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp
          (hu k hk))).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp
          (hd k hk))
  exact (Complex.reCLM.analyticAt _).comp (analyticAt_const.mul hdot)

private lemma analyticOnNhd_berryConnectionX {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (berryConnectionX u) Set.univ :=
  (show berryConnectionX u = fun y ↦ (Complex.I * (star (u y) ⬝ᵥ kDerivX u y)).re from
    funext fun y ↦ berryConnectionX_def u y) ▸
    analyticOnNhd_berryConnection_dir hu (analyticOnNhd_kDerivX hu)

private lemma analyticOnNhd_berryConnectionY {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (berryConnectionY u) Set.univ :=
  (show berryConnectionY u = fun y ↦ (Complex.I * (star (u y) ⬝ᵥ kDerivY u y)).re from
    funext fun y ↦ berryConnectionY_def u y) ▸
    analyticOnNhd_berryConnection_dir hu (analyticOnNhd_kDerivY hu)

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {k v : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun t : ℝ ↦ f (k + t • v)) (fderiv ℝ f k v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ k + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add k
  have h0 : k + (0 : ℝ) • v = k := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f k) (k + (0 : ℝ) • v) := by
    rw [h0]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hline

private lemma fderiv_star_trs {n : Type*} [Finite n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : Differentiable ℝ u)
    (htrs : ∀ k, star (u k) = u (-k)) (k v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ u (-k) v = -star (fderiv ℝ u k v) := by
  let : Fintype n := Fintype.ofFinite n
  have hL : HasDerivAt (fun t : ℝ ↦ u (-(k + t • v))) (-fderiv ℝ u (-k) v) 0 := by
    have heq : (fun t : ℝ ↦ u (-(k + t • v))) = fun t : ℝ ↦ u (-k + t • (-v)) :=
      funext fun t ↦ by congr 1; module
    rw [heq]
    exact (hasDerivAt_line (hu (-k))).congr_deriv (by rw [map_neg])
  have hR : HasDerivAt (fun t : ℝ ↦ star (u (k + t • v))) (star (fderiv ℝ u k v)) 0 :=
    (hasDerivAt_line (hu k)).star
  have heq_fun : (fun t : ℝ ↦ u (-(k + t • v))) = fun t : ℝ ↦ star (u (k + t • v)) :=
    funext fun t ↦ (htrs (k + t • v)).symm
  have huq := (heq_fun ▸ hL).unique hR
  have hneg := congrArg Neg.neg huq
  simpa using hneg

private lemma fderiv_even_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Differentiable ℝ f)
    (heven : ∀ k, f (-k) = f k) (k v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ f (-k) v = -fderiv ℝ f k v := by
  have hL : HasDerivAt (fun t : ℝ ↦ f (-(k + t • v))) (-fderiv ℝ f (-k) v) 0 := by
    have heq : (fun t : ℝ ↦ f (-(k + t • v))) = fun t : ℝ ↦ f (-k + t • (-v)) :=
      funext fun t ↦ by congr 1; module
    rw [heq]
    exact (hasDerivAt_line (hf (-k))).congr_deriv (by rw [map_neg])
  have heq_fun : (fun t : ℝ ↦ f (-(k + t • v))) = fun t : ℝ ↦ f (k + t • v) :=
    funext fun t ↦ heven (k + t • v)
  have huq := (heq_fun ▸ hL).unique (hasDerivAt_line (hf k))
  have hneg := congrArg Neg.neg huq
  simpa using hneg

private lemma neg_dotProduct_star {n : Type*} [Fintype n] (u v : n → ℂ) :
    (Complex.I * (u ⬝ᵥ (-star v))).re = (Complex.I * (star u ⬝ᵥ v)).re := by
  have hdot : u ⬝ᵥ (-star v) = -star (star u ⬝ᵥ v) := by
    simp only [dotProduct, Pi.neg_apply, Pi.star_apply, mul_neg, Finset.sum_neg_distrib,
      star_sum, star_mul', star_star, mul_comm]
  rw [hdot, mul_neg, Complex.neg_re]
  have hz : ∀ z : ℂ, -(Complex.I * star z).re = (Complex.I * z).re := fun z ↦ by
    simp [Complex.mul_re]
  exact hz _

private lemma fourierCoeff_im_eq_zero_of_neg_eq_star (L : Lattice2D)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf_cont : Continuous f)
    (htrs : ∀ k, star (f k) = f (-k)) (m : Fin 2 → ℤ) :
    (L.fourierCoeff f m).im = 0 := by
  rw [Lattice2D.fourierCoeff_def]
  have hpref : (L.cellArea / (2 * Real.pi) ^ 2 : ℂ) =
      (((L.cellArea / (2 * Real.pi) ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
  rw [hpref, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun k ↦ Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * f k
  have hg_cont : Continuous g :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul hf_cont
  have hg_im_cont : Continuous fun k ↦ (g k).im := Complex.continuous_im.comp hg_cont
  have hg_int : IntegrableOn g L.recCell :=
    hg_cont.continuousOn.integrableOn_compact L.isCompact_recCell
  have him_eq : (∫ k in L.recCell, g k).im = ∫ k in L.recCell, (g k).im :=
    (Complex.imCLM.integral_comp_comm hg_int).symm
  have hg_neg : ∀ k : EuclideanSpace ℝ (Fin 2), (g (-k)).im = -(g k).im := fun k ↦ by
    have hstar : g (-k) = star (g k) := by
      dsimp only [g]
      rw [inner_neg_right, ofReal_neg, ← htrs k, star_mul', Complex.star_def, ← Complex.exp_conj]
      simp [mul_comm]
    rw [hstar, Complex.star_def, Complex.conj_im]
  have hint_zero : ∫ k in L.recCell, (g k).im = 0 := by
    have h1 := integral_recCell_eq L hg_im_cont.continuousOn
    have hneg : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
          (g (L.kEquiv ![κ₁, κ₂])).im) =
        -(∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
          (g (L.kEquiv ![κ₁, κ₂])).im) := by
      have hc1 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        fun κ₁ ↦ ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), (g (L.kEquiv ![κ₁, κ₂])).im
      have hba : (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
      have hab : (-(-1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
      rw [hba, hab] at hc1
      have hc2 : ∀ κ₁ : ℝ, (∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), (g (L.kEquiv ![-κ₁, κ₂])).im) =
          -∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), (g (L.kEquiv ![κ₁, κ₂])).im := fun κ₁ ↦ by
        have h2 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
          fun κ₂ ↦ (g (L.kEquiv ![-κ₁, κ₂])).im
        rw [hba, hab] at h2
        have heq_in : (fun κ₂ ↦ (g (L.kEquiv ![-κ₁, -κ₂])).im) =
            fun κ₂ ↦ -(g (L.kEquiv ![κ₁, κ₂])).im := funext fun κ₂ ↦ by
          rw [← kEquiv_neg, hg_neg]
        rw [← h2, heq_in, intervalIntegral.integral_neg]
      simp_rw [hc2, intervalIntegral.integral_neg] at hc1
      exact hc1.symm
    have hinner0 : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        (g (L.kEquiv ![κ₁, κ₂])).im) = 0 := by linarith
    rw [hinner0, smul_zero] at h1
    exact h1
  rw [him_eq, hint_zero, mul_zero]

private lemma wannierFunction_im_eq_zero_of_uCoeff_real {n : Type*} [Fintype n]
    (L : Lattice2D) {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu_real : ∀ i m, (uCoeff L u i m).im = 0)
    (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ) (R : Fin 2 → ℤ) (r : EuclideanSpace ℝ (Fin 2)) :
    (wannierFunction L u φ R r).im = 0 := by
  rw [wannierFunction_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let f : (Fin 2 → ℤ) → ℝ := fun m ↦ (uCoeff L u i m).re * φ i (r - L.vec R + L.vec m)
  have hterm : (fun m : Fin 2 → ℤ ↦ uCoeff L u i m * (φ i (r - L.vec R + L.vec m) : ℂ)) =
      fun m ↦ ((f m : ℝ) : ℂ) := funext fun m ↦ by
    have hu : uCoeff L u i m = ((uCoeff L u i m).re : ℂ) := Complex.ext rfl (hu_real i m)
    rw [hu]; dsimp only [f]; push_cast; rfl
  rw [hterm]
  by_cases hs : Summable f
  · have hsum : (∑' m : Fin 2 → ℤ, ((f m : ℝ) : ℂ)) = ((∑' m : Fin 2 → ℤ, f m : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasSum hs.hasSum).tsum_eq
    rw [hsum, Complex.ofReal_im]
  · have hns : ¬ Summable (fun m : Fin 2 → ℤ ↦ ((f m : ℝ) : ℂ)) := fun h ↦
      hs ((Complex.reCLM.hasSum h.hasSum).summable.congr fun _ ↦ rfl)
    rw [tsum_eq_zero_of_not_summable hns, Complex.zero_im]

private lemma fourierCoeff_ofReal_neg_eq_self_of_even (L : Lattice2D)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cont : Continuous f)
    (heven : ∀ k, f (-k) = f k) (m : Fin 2 → ℤ) :
    L.fourierCoeff (fun k ↦ (f k : ℂ)) (-m) = L.fourierCoeff (fun k ↦ (f k : ℂ)) m := by
  rw [Lattice2D.fourierCoeff_def, Lattice2D.fourierCoeff_def]
  congr 1
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun k ↦ Complex.exp (-Complex.I * ⟪L.vec (-m), k⟫) * (f k : ℂ)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun k ↦ Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * (f k : ℂ)
  have hg₁_cont : Continuous g₁ :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
      (Complex.continuous_ofReal.comp hf_cont)
  have hg₂_cont : Continuous g₂ :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
      (Complex.continuous_ofReal.comp hf_cont)
  rw [integral_recCell_eq L hg₁_cont.continuousOn, integral_recCell_eq L hg₂_cont.continuousOn]
  congr 1
  have hc1 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    fun κ₁ ↦ ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), g₁ (L.kEquiv ![κ₁, κ₂])
  have hba : (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
  have hab : (-(-1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hba, hab] at hc1
  rw [← hc1]
  refine intervalIntegral.integral_congr fun κ₁ _ ↦ ?_
  have hc2 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    fun κ₂ ↦ g₁ (L.kEquiv ![-κ₁, κ₂])
  rw [hba, hab] at hc2
  rw [← hc2]
  refine intervalIntegral.integral_congr fun κ₂ _ ↦ ?_
  dsimp only [g₁, g₂]
  rw [← kEquiv_neg, L.vec_neg, inner_neg_left, inner_neg_right, neg_neg, heven]

end Helpers

/-! ### 2. Stage 3 Divergence Elimination and Optimal Wannier Gauge (`sec:stage3`) -/

section Stage3

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Stage 3 optimal Wannier gauge (`eq:gtstage3`): applies the curl-free Helmholtz--Hodge gauge
transformation to `stage2Assignment M v₀`. -/
def stage3Assignment (v₀ : n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : n → ℂ :=
  optimalWannierGauge L (stage2Assignment M v₀) k

theorem stage3Assignment_def (v₀ : n → ℂ) :
    stage3Assignment M v₀ = optimalWannierGauge L (stage2Assignment M v₀) := by
  ext k i; rw [stage3Assignment]

@[simp]
theorem stage3Assignment_apply (v₀ : n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    stage3Assignment M v₀ k = optimalWannierGauge L (stage2Assignment M v₀) k := by
  rw [stage3Assignment]

/-- Stage 3 specification (`sec:stage3`, `eq:solva`, `eq:divlessc3`, `eq:center`, `eq:var2`):
assuming `firstChernNumber M = 0`, `div2D (berryConnection (stage2Assignment M v₀))` has zero
mean over `L.recCell` (ensuring solvability of Poisson's equation `Δψ = -div A`), and
`stage3Assignment M v₀` is a global real-analytic $\Lambda^*$-periodic Bloch frame with
divergence-free Berry connection, minimal Wannier variance, and exponential Fourier decay. -/
theorem stage3Assignment_spec {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) (hC : firstChernNumber M = 0) :
    let u₂ := stage2Assignment M v₀
    let ψ := helmholtzCurlFreePotential L (berryConnection u₂)
    let Φ := helmholtzDivFreePotential L (berryConnection u₂)
    let h := helmholtzHarmonicPart L (berryConnection u₂)
    let u₃ := stage3Assignment M v₀
    (∫ k in L.recCell, div2D (berryConnection u₂) k = 0) ∧
      (∀ k, laplacian2D ψ k = -div2D (berryConnection u₂) k) ∧
      IsPeriodicAnalyticBlochFrame M u₃ ∧
      ((∀ k, berryConnection u₃ k = perpGrad2D Φ k + h) ∧
        (∀ k, div2D (berryConnection u₃) k = 0)) ∧
      wannierCenter L u₃ = h ∧
      wannierVariance L u₃ = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
        ((star (kDerivX M.projector k *ᵥ u₃ k) ⬝ᵥ (kDerivX M.projector k *ᵥ u₃ k)).re +
          (star (kDerivY M.projector k *ᵥ u₃ k) ⬝ᵥ (kDerivY M.projector k *ᵥ u₃ k)).re +
          ‖grad2D Φ k‖ ^ 2) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M v →
        wannierVariance L u₃ ≤ wannierVariance L v ∧
          (wannierVariance L u₃ = wannierVariance L v ↔
            ∀ k, div2D (berryConnection v) k = 0)) ∧
      (∀ i : n, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m : Fin 2 → ℤ,
        ‖uCoeff L u₃ i m‖ ≤ C * Real.exp (-α * ‖L.vec m‖)) := by
  have hpab₂ := ((stage2Assignment_spec M hv₀_eig hv₀_norm).2.2.2.2.2.2 hC).1
  obtain ⟨hu₂_an, hu₂_per, _⟩ := (isPeriodicAnalyticBlochFrame_iff M _).mp hpab₂
  have hsolva : ∫ k in L.recCell, div2D (berryConnection (stage2Assignment M v₀)) k = 0 := by
    have hAx_an : AnalyticOnNhd ℝ (berryConnectionX (stage2Assignment M v₀)) Set.univ :=
      analyticOnNhd_berryConnectionX hu₂_an
    have hAy_an : AnalyticOnNhd ℝ (berryConnectionY (stage2Assignment M v₀)) Set.univ :=
      analyticOnNhd_berryConnectionY hu₂_an
    have hAx_per : L.IsReciprocalPeriodic (berryConnectionX (stage2Assignment M v₀)) :=
      fun k m ↦ by
        rw [berryConnectionX_def, berryConnectionX_def, hu₂_per k m, hu₂_per.kDerivX k m]
    have hAy_per : L.IsReciprocalPeriodic (berryConnectionY (stage2Assignment M v₀)) :=
      fun k m ↦ by
        rw [berryConnectionY_def, berryConnectionY_def, hu₂_per k m, hu₂_per.kDerivY k m]
    have h0 : (fun x ↦ berryConnection (stage2Assignment M v₀) x 0) =
        berryConnectionX (stage2Assignment M v₀) :=
      funext fun x ↦ berryConnection_apply_zero _ x
    have h1 : (fun x ↦ berryConnection (stage2Assignment M v₀) x 1) =
        berryConnectionY (stage2Assignment M v₀) :=
      funext fun x ↦ berryConnection_apply_one _ x
    have hix : IntegrableOn (kDerivX (berryConnectionX (stage2Assignment M v₀))) L.recCell :=
      (analyticOnNhd_kDerivX hAx_an).continuous.continuousOn.integrableOn_compact
        L.isCompact_recCell
    have hiy : IntegrableOn (kDerivY (berryConnectionY (stage2Assignment M v₀))) L.recCell :=
      (analyticOnNhd_kDerivY hAy_an).continuous.continuousOn.integrableOn_compact
        L.isCompact_recCell
    have hdiv_fun : div2D (berryConnection (stage2Assignment M v₀)) = fun k ↦
        kDerivX (berryConnectionX (stage2Assignment M v₀)) k +
          kDerivY (berryConnectionY (stage2Assignment M v₀)) k := funext fun k ↦ by
      rw [div2D_def, h0, h1]
    rw [hdiv_fun, integral_add hix hiy,
      integral_recCell_kDerivX_eq_zero L (hAx_an.contDiff (n := 1)) hAx_per,
      integral_recCell_kDerivY_eq_zero L (hAy_an.contDiff (n := 1)) hAy_per, add_zero]
  have hopt := optimalWannierGauge_spec M hpab₂
  rw [← stage3Assignment_def M v₀] at hopt
  obtain ⟨hu₃_an, hu₃_per, _⟩ := (isPeriodicAnalyticBlochFrame_iff M _).mp hopt.2.1
  exact ⟨hsolva, hopt.1, hopt.2.1, hopt.2.2.1, hopt.2.2.2.1, hopt.2.2.2.2.1, hopt.2.2.2.2.2,
    uCoeff_exp_decay hu₃_an hu₃_per⟩

end Stage3

/-! ### 3. Time-Reversal Realty for Stage 1, Stage 2, and Stage 3 (`sec:real`) -/

section TimeReversal

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Existence of a real unit-norm eigenvector `v₀` at the corner `k⁰ = L.kEquiv ![-1/2, -1/2]`
under time-reversal symmetry (`lem:realv`, `eq:init0`, `eq:equiv`). -/
theorem exists_real_unit_eigenvector_at_corner (htrs : HasTRS M.H) :
    ∃ v₀ : n → ℂ,
      M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
        (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀ ∧
      star v₀ ⬝ᵥ v₀ = 1 ∧ star v₀ = v₀ := by
  let k₀ : EuclideanSpace ℝ (Fin 2) := L.kEquiv ![-1 / 2, -1 / 2]
  have hk_neg : -k₀ = k₀ + L.recVec ![1, 1] := by
    dsimp only [k₀]
    rw [kEquiv_neg, ← L.kEquiv_int_eq_recVec, ← map_add]
    congr 1; ext i; fin_cases i <;> norm_num
  have hH_conj : matConj (M.H k₀) = M.H k₀ := by
    rw [(hasTRS_iff M.H).mp htrs k₀, hk_neg, M.H_periodic]
  obtain ⟨w, hw_eig, hw_norm⟩ := exists_unit_eigenvector M k₀
  have hw_star_eig : M.H k₀ *ᵥ star w = (M.E k₀ : ℂ) • star w := by
    calc M.H k₀ *ᵥ star w
        = matConj (M.H k₀) *ᵥ star w := by rw [hH_conj]
      _ = star (M.H k₀ *ᵥ w) := matConj_mulVec_star (M.H k₀) w
      _ = star ((M.E k₀ : ℂ) • w) := by rw [hw_eig]
      _ = (M.E k₀ : ℂ) • star w := by simp
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
  obtain ⟨c, hc⟩ := (M.E_simple k₀).2 w (star w) hw_eig hw_star_eig hw_ne
  have hw_star_norm : star (star w) ⬝ᵥ star w = 1 := by
    calc star (star w) ⬝ᵥ star w = w ⬝ᵥ star w := by rw [star_star]
      _ = star w ⬝ᵥ w := by simp only [dotProduct, Pi.star_apply]; congr 1; ext i; ring
      _ = 1 := hw_norm
  have hcc : star c * c = 1 := by
    have h1 : star (c • w) ⬝ᵥ (c • w) = (star c * c) * (star w ⬝ᵥ w) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hc, hw_star_norm, hw_norm, mul_one] at h1
    exact h1.symm
  have hc_norm : ‖c‖ = 1 := by
    have hsq : ‖c‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [Complex.mul_re, sq] using congrArg Complex.re hcc
    nlinarith [norm_nonneg c]
  have hc_exp : c = Complex.exp (Complex.I * (c.arg : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  let a : ℂ := Complex.exp (Complex.I * ((c.arg / 2 : ℝ) : ℂ))
  refine ⟨a • w, by rw [Matrix.mulVec_smul, hw_eig, smul_comm], ?_, ?_⟩
  · have ha_unit : star a * a = 1 := by
      dsimp only [a]; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_add_cancel,
        Complex.exp_zero]
    have h1 : star (a • w) ⬝ᵥ (a • w) = (star a * a) * (star w ⬝ᵥ w) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ha_unit, hw_norm, mul_one]
  · have ha_conj : star a * c = a := by
      dsimp only [a]
      rw [Complex.star_def, ← Complex.exp_conj]
      nth_rw 2 [hc_exp]
      rw [← Complex.exp_add]
      congr 1
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [star_smul, hc, smul_smul, ha_conj]

/-- Under time-reversal symmetry and a real initial vector `v₀`, `stage1LineAssignment M v₀`
satisfies `\overline{\tilde{u}(k(κ₁, -1/2))} = \tilde{u}(k(-κ₁, -1/2))` (`eq:dvk1r`,
`eq:dvk1r0`, `eq:g0trs`). -/
theorem stage1LineAssignment_trs (htrs : HasTRS M.H) {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) (hv₀_real : star v₀ = v₀) (κ₁ : ℝ) :
    star (stage1LineAssignment M v₀ (-κ₁)) = stage1LineAssignment M v₀ κ₁ := by
  obtain ⟨_, _, _, _, _, hs1_per, _⟩ := stage1LineAssignment_spec M hv₀_eig hv₀_norm
  let w₁ : ℝ → n → ℂ := fun t ↦ star (stage1LineAssignment M v₀ (-t))
  have hw0 : w₁ (-1 / 2) = v₀ := by
    dsimp only [w₁]
    rw [show -(-1 / 2 : ℝ) = -1 / 2 + ((1 : ℤ) : ℝ) by norm_num, hs1_per (-1 / 2) 1,
      stage1LineAssignment_init, hv₀_real]
  have hwd : ∀ t : ℝ, HasDerivAt w₁
      (kappaDeriv1 L M.projector (L.kEquiv ![t, -1 / 2]) *ᵥ w₁ t -
        (Complex.I * (stage1Phase M v₀ : ℂ)) • w₁ t) t := fun t ↦ by
    have hd := ((stage1LineAssignment_hasDerivAt M v₀ (-t)).scomp t
      (hasDerivAt_id' t).neg).star
    have hP : matConj (kappaDeriv1 L M.projector (L.kEquiv ![-t, -1 / 2])) =
        -kappaDeriv1 L M.projector (L.kEquiv ![t, -1 / 2]) := by
      have hper := M.projector_periodic.fderiv_apply L.b₁ (L.kEquiv ![t, -1 / 2]) ![0, 1]
      dsimp only at hper
      rw [kappaDeriv1_projector_trs M htrs, kEquiv_neg_half_eq_shift, kappaDeriv1_def,
        kappaDeriv1_def, hper]
    refine hd.congr_deriv ?_
    rw [neg_one_smul, star_neg, star_sub, ← matConj_mulVec_star, hP,
      neg_mulVec, neg_sub, sub_neg_eq_add, star_smul, Complex.star_def, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ext i
    change (-Complex.I * (stage1Phase M v₀ : ℂ)) * w₁ t i +
        (kappaDeriv1 L M.projector (L.kEquiv ![t, -1 / 2]) *ᵥ w₁ t) i =
      (kappaDeriv1 L M.projector (L.kEquiv ![t, -1 / 2]) *ᵥ w₁ t) i -
        (Complex.I * (stage1Phase M v₀ : ℂ)) * w₁ t i
    ring
  exact stage1LineAssignment_unique M v₀ hw0 hwd κ₁

private lemma stage1RawCurve_smul (c : ℂ) (v : n → ℂ) (κ₁ : ℝ) :
    stage1RawCurve M (c • v) κ₁ = c • stage1RawCurve M v κ₁ := by
  refine (stage1RawCurve_unique M (c • v) (w := fun t ↦ c • stage1RawCurve M v t)
    (by rw [stage1RawCurve_init]) (fun t ↦ ?_) κ₁).symm
  have hd := (stage1RawCurve_hasDerivAt M v t).const_smul c
  rwa [← Matrix.mulVec_smul] at hd

private lemma stage1Phase_smul_unit {c : ℂ} (hc : star c * c = 1) (v : n → ℂ) :
    stage1Phase M (c • v) = stage1Phase M v := by
  rw [stage1Phase_def, stage1Phase_def, stage1RawCurve_smul, stage1RawCurve_smul,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc,
    one_mul]

private lemma stage1LineAssignment_smul_unit {c : ℂ} (hc : star c * c = 1)
    (v : n → ℂ) (κ₁ : ℝ) :
    stage1LineAssignment M (c • v) κ₁ = c • stage1LineAssignment M v κ₁ := by
  rw [stage1LineAssignment_apply, stage1LineAssignment_apply, stage1Phase_smul_unit M hc v,
    stage1RawCurve_smul, smul_comm]

private lemma stage2RawKappa_smul_unit {c : ℂ} (hc : star c * c = 1)
    (v : n → ℂ) (κ₁ κ₂ : ℝ) :
    stage2RawKappa M (c • v) (κ₁, κ₂) = c • stage2RawKappa M v (κ₁, κ₂) := by
  refine (stage2RawKappa_unique M (c • v) κ₁ (w := fun τ ↦ c • stage2RawKappa M v (κ₁, τ))
    (by rw [stage2RawKappa_init, stage1LineAssignment_smul_unit M hc]) (fun τ ↦ ?_) κ₂).symm
  have hd := (stage2RawKappa_hasDerivAt M v κ₁ τ).const_smul c
  rwa [← Matrix.mulVec_smul] at hd

private lemma stage2Factor_smul_unit {c : ℂ} (hc : star c * c = 1) (v : n → ℂ) (κ₁ : ℝ) :
    stage2Factor M (c • v) κ₁ = stage2Factor M v κ₁ := by
  rw [stage2Factor_apply, stage2Factor_apply, stage2RawKappa_smul_unit M hc,
    stage2RawKappa_smul_unit M hc, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, hc, one_mul]

private lemma stage2Factor_trs_of_real (htrs : HasTRS M.H) {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) (hv₀_real : star v₀ = v₀) (κ₁ : ℝ) :
    stage2Factor M v₀ (-κ₁) = stage2Factor M v₀ κ₁ := by
  obtain ⟨_, _, _, hs1_norm, _, _, _⟩ := stage1LineAssignment_spec M hv₀_eig hv₀_norm
  obtain ⟨_, _, hz_unit, hz_diff⟩ := stage2Factor_spec M hv₀_eig hv₀_norm
  let y : ℝ → n → ℂ := fun τ ↦ star (stage2RawKappa M v₀ (-κ₁, -τ))
  have hy_der : ∀ τ : ℝ, HasDerivAt y
      (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) *ᵥ y τ) τ := fun τ ↦ by
    have hd := ((stage2RawKappa_hasDerivAt M v₀ (-κ₁) (-τ)).scomp τ
      (hasDerivAt_id' τ).neg).star
    have hP : matConj (kappaDeriv2 L M.projector (L.kEquiv ![-κ₁, -τ])) =
        -kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) := by
      rw [kappaDeriv2_projector_trs M htrs, kEquiv_neg]; simp
    refine hd.congr_deriv ?_
    rw [neg_one_smul, star_neg, ← matConj_mulVec_star, hP, neg_mulVec, neg_neg]
  let w : ℝ → n → ℂ := fun τ ↦ stage2Factor M v₀ κ₁ • y τ
  have hw_init : w (1 / 2) = stage2RawKappa M v₀ (κ₁, 1 / 2) := by
    dsimp only [w, y]
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num, stage2RawKappa_init,
      stage1LineAssignment_trs M htrs hv₀_eig hv₀_norm hv₀_real κ₁,
      ← stage2RawKappa_init M v₀ κ₁, ← hz_diff κ₁]
  have hP2_an : AnalyticOnNhd ℝ (kappaDeriv2 L M.projector) Set.univ := by
    have heq : kappaDeriv2 L M.projector = fun k ↦ fderiv ℝ M.projector k L.b₂ :=
      funext fun k ↦ kappaDeriv2_def L M.projector k
    rw [heq]; exact analyticOnNhd_fderiv_apply M.projector_analyticOnNhd L.b₂
  have hline_cont : Continuous (fun t : ℝ ↦ L.kEquiv ![κ₁, t]) := by
    have heq : (fun t : ℝ ↦ L.kEquiv ![κ₁, t]) = fun t ↦ κ₁ • L.b₁ + t • L.b₂ :=
      funext fun t ↦ by simp [L.kEquiv_apply]
    rw [heq]; fun_prop
  have hQ_cont : ContinuousOn (fun τ : ℝ ↦ kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]))
      Set.univ := (hP2_an.continuous.comp hline_cont).continuousOn
  have hsol_eq : w (-1 / 2) = stage2RawKappa M v₀ (κ₁, -1 / 2) :=
    ODE.eqOn_of_hasDerivAt_linearODE convex_univ (Set.mem_univ (1 / 2 : ℝ)) hQ_cont hw_init
      (fun τ _ ↦ by
        have h := (hy_der τ).const_smul (stage2Factor M v₀ κ₁)
        rw [← Matrix.mulVec_smul] at h; exact h)
      (fun τ _ ↦ stage2RawKappa_hasDerivAt M v₀ κ₁ τ) (Set.mem_univ (-1 / 2 : ℝ))
  dsimp only [w, y] at hsol_eq
  rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, hz_diff (-κ₁), stage2RawKappa_init,
    stage2RawKappa_init, star_smul, stage1LineAssignment_trs M htrs hv₀_eig hv₀_norm hv₀_real κ₁,
    smul_smul] at hsol_eq
  have hdot := congrArg (fun v ↦ star (stage1LineAssignment M v₀ κ₁) ⬝ᵥ v) hsol_eq
  rw [dotProduct_smul, hs1_norm κ₁, smul_eq_mul, mul_one] at hdot
  have hmul := congrArg (fun c : ℂ ↦ c * stage2Factor M v₀ (-κ₁)) hdot
  rw [one_mul, mul_assoc, (hz_unit (-κ₁)).1, mul_one] at hmul
  exact hmul.symm

/-- Under time-reversal symmetry, the Stage 2 holonomy factor `stage2Factor M v₀` is even
(`stage2Factor M v₀ (-κ₁) = stage2Factor M v₀ κ₁`) for any normalized eigenvector `v₀` at the
corner `L.kEquiv ![-1/2, -1/2]`. -/
theorem stage2Factor_trs (htrs : HasTRS M.H) {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) (κ₁ : ℝ) :
    stage2Factor M v₀ (-κ₁) = stage2Factor M v₀ κ₁ := by
  obtain ⟨v_real, hv_eig, hv_norm, hv_real⟩ := exists_real_unit_eigenvector_at_corner M htrs
  have hv_ne : v_real ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  obtain ⟨c, hc⟩ := (M.E_simple (L.kEquiv ![-1 / 2, -1 / 2])).2 v_real v₀ hv_eig hv₀_eig hv_ne
  have hcc : star c * c = 1 := by
    have h1 : star (c • v_real) ⬝ᵥ (c • v_real) =
        (star c * c) * (star v_real ⬝ᵥ v_real) := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rw [← hc, hv₀_norm, hv_norm, mul_one] at h1
    exact h1.symm
  rw [hc, stage2Factor_smul_unit M hcc, stage2Factor_smul_unit M hcc]
  exact stage2Factor_trs_of_real M htrs hv_eig hv_norm hv_real κ₁

/-- Evenness of the Stage 2 continuous phase lift (`lem:even`): under time-reversal symmetry,
`stage2PhaseLift M v₀ (-κ₁) = stage2PhaseLift M v₀ κ₁` for any normalized eigenvector `v₀` at the
corner `L.kEquiv ![-1/2, -1/2]`. -/
theorem stage2PhaseLift_even (htrs : HasTRS M.H) {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) (κ₁ : ℝ) :
    stage2PhaseLift M v₀ (-κ₁) = stage2PhaseLift M v₀ κ₁ := by
  obtain ⟨hz_an, _, _, _⟩ := stage2Factor_spec M hv₀_eig hv₀_norm
  obtain ⟨_, hφ_der, _, _, _⟩ := stage2PhaseLift_spec M hv₀_eig hv₀_norm
  have hz_even : (fun t ↦ stage2Factor M v₀ (-t)) = stage2Factor M v₀ :=
    funext (stage2Factor_trs M htrs hv₀_eig hv₀_norm)
  have hdz_odd : ∀ t : ℝ, deriv (stage2Factor M v₀) (-t) = -deriv (stage2Factor M v₀) t :=
    fun t ↦ by
      have hd1 : HasDerivAt (fun s ↦ stage2Factor M v₀ (-s))
          (-deriv (stage2Factor M v₀) (-t)) t := by
        have h := ((hz_an (-t) trivial).differentiableAt.hasDerivAt).scomp t
          (hasDerivAt_id' t).neg
        simpa [Function.comp_def] using h
      rw [hz_even] at hd1
      have huniq := hd1.unique (hz_an t trivial).differentiableAt.hasDerivAt
      exact neg_eq_iff_eq_neg.mp huniq
  let g : ℝ → ℝ := fun t ↦ stage2PhaseLift M v₀ (-t) - stage2PhaseLift M v₀ t
  have hg_der : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ stage2PhaseLift M v₀ (-s))
        (-((deriv (stage2Factor M v₀) (-t) /
          (Complex.I * stage2Factor M v₀ (-t))).re)) t := by
      have h := (hφ_der (-t)).scomp t (hasDerivAt_id' t).neg
      simpa [Function.comp_def] using h
    have hd_sub := hd1.sub (hφ_der t)
    have hz0 : -((deriv (stage2Factor M v₀) (-t) /
        (Complex.I * stage2Factor M v₀ (-t))).re) -
        (deriv (stage2Factor M v₀) t / (Complex.I * stage2Factor M v₀ t)).re = 0 := by
      rw [hdz_odd t, stage2Factor_trs M htrs hv₀_eig hv₀_norm t, neg_div,
        Complex.neg_re, neg_neg, sub_self]
    rwa [hz0] at hd_sub
  have h0 : g κ₁ = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_der t).differentiableAt)
      (fun t ↦ (hg_der t).deriv) κ₁ 0
  have hg0 : g 0 = 0 := by simp [g]
  exact sub_eq_zero.mp (h0.trans hg0)

/-- Time-reversal realty theorem for Stage 2 (`thm:real`, `eq:utrs`, `eq:utrs2`, `eq:utrs22`):
under time-reversal symmetry and a real initial eigenvector `v₀`, `stage2Assignment M v₀`
satisfies `\overline{\tilde{u}(k)} = \tilde{u}(-k)`, its Fourier coefficients `uCoeff` are
real, and the corresponding Wannier function is real-valued. -/
theorem stage2Assignment_trs (htrs : HasTRS M.H) {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) (hv₀_real : star v₀ = v₀) :
    (∀ k : EuclideanSpace ℝ (Fin 2),
        star (stage2Assignment M v₀ k) = stage2Assignment M v₀ (-k)) ∧
      (∀ κ₁ κ₂ : ℝ,
        star (stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂])) =
          stage2Assignment M v₀ (L.kEquiv ![-κ₁, -κ₂])) ∧
      (∀ (i : n) (m : Fin 2 → ℤ), (uCoeff L (stage2Assignment M v₀) i m).im = 0) ∧
      (∀ (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ) (R : Fin 2 → ℤ)
          (r : EuclideanSpace ℝ (Fin 2)),
        (wannierFunction L (stage2Assignment M v₀) φ R r).im = 0) := by
  obtain ⟨hu₂_an, _, _, _, _, hu₂_per₂, _⟩ := stage2Assignment_spec M hv₀_eig hv₀_norm
  have hκ : ∀ κ₁ κ₂ : ℝ,
      star (stage2Assignment M v₀ (L.kEquiv ![-κ₁, -κ₂])) =
        stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂]) := fun κ₁ κ₂ ↦ by
    let w₂ : ℝ → n → ℂ := fun τ ↦ star (stage2Assignment M v₀ (L.kEquiv ![-κ₁, -τ]))
    have hw0 : w₂ (-1 / 2) = stage1LineAssignment M v₀ κ₁ := by
      dsimp only [w₂]
      rw [show -(-1 / 2 : ℝ) = -1 / 2 + ((1 : ℤ) : ℝ) by norm_num, hu₂_per₂ (-κ₁) (-1 / 2) 1,
        stage2Assignment_init, stage1LineAssignment_trs M htrs hv₀_eig hv₀_norm hv₀_real κ₁]
    have hwd : ∀ τ : ℝ, HasDerivAt w₂
        (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) *ᵥ w₂ τ -
          (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) • w₂ τ) τ := fun τ ↦ by
      have hd := ((stage2Assignment_hasDerivAt_snd M v₀ (-κ₁) (-τ)).scomp τ
        (hasDerivAt_id' τ).neg).star
      have hP : matConj (kappaDeriv2 L M.projector (L.kEquiv ![-κ₁, -τ])) =
          -kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) := by
        rw [kappaDeriv2_projector_trs M htrs, kEquiv_neg]; simp
      refine hd.congr_deriv ?_
      rw [neg_one_smul, star_neg, star_sub, ← matConj_mulVec_star, hP,
        neg_mulVec, neg_sub, sub_neg_eq_add, star_smul, Complex.star_def,
        stage2PhaseLift_even M htrs hv₀_eig hv₀_norm κ₁, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      ext i
      change (-Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) * w₂ τ i +
          (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) *ᵥ w₂ τ) i =
        (kappaDeriv2 L M.projector (L.kEquiv ![κ₁, τ]) *ᵥ w₂ τ) i -
          (Complex.I * (stage2PhaseLift M v₀ κ₁ : ℂ)) * w₂ τ i
      ring
    exact stage2Assignment_kappa2_unique M v₀ κ₁ hw0 hwd κ₂
  have hk_sym : ∀ k : EuclideanSpace ℝ (Fin 2),
      star (stage2Assignment M v₀ k) = stage2Assignment M v₀ (-k) := fun k ↦ by
    let κ₁ := L.kEquiv.symm k 0; let κ₂ := L.kEquiv.symm k 1
    have hk_eq : L.kEquiv ![κ₁, κ₂] = k := kEquiv_symm_pair L k
    have hneg : L.kEquiv ![-κ₁, -κ₂] = -k := by rw [← kEquiv_neg, hk_eq]
    have h1 := hκ (-κ₁) (-κ₂)
    simpa only [neg_neg, hk_eq, hneg] using h1
  have hκ_sym : ∀ κ₁ κ₂ : ℝ,
      star (stage2Assignment M v₀ (L.kEquiv ![κ₁, κ₂])) =
        stage2Assignment M v₀ (L.kEquiv ![-κ₁, -κ₂]) := fun κ₁ κ₂ ↦ by
    rw [hk_sym, kEquiv_neg]
  have huCoeff_real : ∀ (i : n) (m : Fin 2 → ℤ),
      (uCoeff L (stage2Assignment M v₀) i m).im = 0 := fun i m ↦ by
    rw [uCoeff_def]
    refine fourierCoeff_im_eq_zero_of_neg_eq_star L ?_ (fun k ↦ congrFun (hk_sym k) i) m
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).continuous).comp
      hu₂_an.continuous
  exact ⟨hk_sym, hκ_sym, huCoeff_real, fun φ R r ↦
    wannierFunction_im_eq_zero_of_uCoeff_real L huCoeff_real φ R r⟩

/-- Time-reversal realty theorem for Stage 3 (`eq:ggreal`, `eq:psitrs`, `eq:dbttrs`): under
time-reversal symmetry and a real initial eigenvector `v₀`, the Berry connection of
`stage2Assignment M v₀` is even, its divergence `g` and Helmholtz scalar potential `ψ` are odd,
`stage3Assignment M v₀` satisfies `\overline{\dbtilde{u}(k)} = \dbtilde{u}(-k)`, and its
Fourier coefficients and Wannier function are real. -/
theorem stage3Assignment_trs (htrs : HasTRS M.H) {v₀ : n → ℂ}
    (hv₀_eig : M.H (L.kEquiv ![-1 / 2, -1 / 2]) *ᵥ v₀ =
      (M.E (L.kEquiv ![-1 / 2, -1 / 2]) : ℂ) • v₀)
    (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1) (hv₀_real : star v₀ = v₀) :
    let u₂ := stage2Assignment M v₀
    let ψ := helmholtzCurlFreePotential L (berryConnection u₂)
    let u₃ := stage3Assignment M v₀
    (∀ k : EuclideanSpace ℝ (Fin 2), berryConnection u₂ (-k) = berryConnection u₂ k) ∧
      (∀ k : EuclideanSpace ℝ (Fin 2), div2D (berryConnection u₂) (-k) =
        -div2D (berryConnection u₂) k) ∧
      (∀ k : EuclideanSpace ℝ (Fin 2), ψ (-k) = -ψ k) ∧
      (∀ k : EuclideanSpace ℝ (Fin 2), star (u₃ k) = u₃ (-k)) ∧
      (∀ (i : n) (m : Fin 2 → ℤ), (uCoeff L u₃ i m).im = 0) ∧
      (∀ (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ) (R : Fin 2 → ℤ)
          (r : EuclideanSpace ℝ (Fin 2)),
        (wannierFunction L u₃ φ R r).im = 0) := by
  have hC : firstChernNumber M = 0 := (firstChernNumber_trs_eq_zero M htrs).2.2
  obtain ⟨hu₂_an, _, _⟩ :=
    (isPeriodicAnalyticBlochFrame_iff M _).mp
      ((stage2Assignment_spec M hv₀_eig hv₀_norm).2.2.2.2.2.2 hC).1
  obtain ⟨hk_sym₂, _, _, _⟩ := stage2Assignment_trs M htrs hv₀_eig hv₀_norm hv₀_real
  have hbc_even : ∀ k, berryConnection (stage2Assignment M v₀) (-k) =
      berryConnection (stage2Assignment M v₀) k := fun k ↦ by
    have hfd := fderiv_star_trs (fun x ↦ (hu₂_an x trivial).differentiableAt) hk_sym₂ k
    ext j; fin_cases j
    · change berryConnection (stage2Assignment M v₀) (-k) 0 =
        berryConnection (stage2Assignment M v₀) k 0
      rw [berryConnection_apply_zero, berryConnection_apply_zero, berryConnectionX_def,
        berryConnectionX_def, kDerivX_def, kDerivX_def, ← hk_sym₂ k, star_star,
        hfd (EuclideanSpace.single 0 1)]
      exact neg_dotProduct_star _ _
    · change berryConnection (stage2Assignment M v₀) (-k) 1 =
        berryConnection (stage2Assignment M v₀) k 1
      rw [berryConnection_apply_one, berryConnection_apply_one, berryConnectionY_def,
        berryConnectionY_def, kDerivY_def, kDerivY_def, ← hk_sym₂ k, star_star,
        hfd (EuclideanSpace.single 1 1)]
      exact neg_dotProduct_star _ _
  have hAx_an := analyticOnNhd_berryConnectionX hu₂_an
  have hAy_an := analyticOnNhd_berryConnectionY hu₂_an
  have hdiv_odd : ∀ k, div2D (berryConnection (stage2Assignment M v₀)) (-k) =
      -div2D (berryConnection (stage2Assignment M v₀)) k := fun k ↦ by
    have hev0 : ∀ x, berryConnection (stage2Assignment M v₀) (-x) 0 =
        berryConnection (stage2Assignment M v₀) x 0 := fun x ↦ congrArg (· 0) (hbc_even x)
    have hev1 : ∀ x, berryConnection (stage2Assignment M v₀) (-x) 1 =
        berryConnection (stage2Assignment M v₀) x 1 := fun x ↦ congrArg (· 1) (hbc_even x)
    have hA0_diff : Differentiable ℝ (fun x ↦ berryConnection (stage2Assignment M v₀) x 0) := by
      have heq : (fun x ↦ berryConnection (stage2Assignment M v₀) x 0) =
          berryConnectionX (stage2Assignment M v₀) :=
        funext fun x ↦ berryConnection_apply_zero _ x
      rw [heq]; exact fun x ↦ (hAx_an x trivial).differentiableAt
    have hA1_diff : Differentiable ℝ (fun x ↦ berryConnection (stage2Assignment M v₀) x 1) := by
      have heq : (fun x ↦ berryConnection (stage2Assignment M v₀) x 1) =
          berryConnectionY (stage2Assignment M v₀) :=
        funext fun x ↦ berryConnection_apply_one _ x
      rw [heq]; exact fun x ↦ (hAy_an x trivial).differentiableAt
    have hd0 : fderiv ℝ (fun x ↦ berryConnection (stage2Assignment M v₀) x 0) (-k)
          (EuclideanSpace.single 0 1) =
        -fderiv ℝ (fun x ↦ berryConnection (stage2Assignment M v₀) x 0) k
          (EuclideanSpace.single 0 1) :=
      fderiv_even_real hA0_diff hev0 k (EuclideanSpace.single 0 1)
    have hd1 : fderiv ℝ (fun x ↦ berryConnection (stage2Assignment M v₀) x 1) (-k)
          (EuclideanSpace.single 1 1) =
        -fderiv ℝ (fun x ↦ berryConnection (stage2Assignment M v₀) x 1) k
          (EuclideanSpace.single 1 1) :=
      fderiv_even_real hA1_diff hev1 k (EuclideanSpace.single 1 1)
    rw [div2D_def, div2D_def, kDerivX_def, kDerivX_def, kDerivY_def, kDerivY_def, hd0, hd1]; ring
  have hψ_odd : ∀ k,
      helmholtzCurlFreePotential L (berryConnection (stage2Assignment M v₀)) (-k) =
        -helmholtzCurlFreePotential L (berryConnection (stage2Assignment M v₀)) k := fun k ↦ by
    let F := berryConnection (stage2Assignment M v₀)
    have hF0_even : ∀ m : Fin 2 → ℤ, L.fourierCoeff (fun x ↦ (F x 0 : ℂ)) (-m) =
        L.fourierCoeff (fun x ↦ (F x 0 : ℂ)) m :=
      fourierCoeff_ofReal_neg_eq_self_of_even L
        (by simpa [F, show (fun x ↦ berryConnection (stage2Assignment M v₀) x 0) =
          berryConnectionX (stage2Assignment M v₀) from
            funext fun x ↦ berryConnection_apply_zero _ x] using hAx_an.continuous)
        fun x ↦ congrArg (· 0) (hbc_even x)
    have hF1_even : ∀ m : Fin 2 → ℤ, L.fourierCoeff (fun x ↦ (F x 1 : ℂ)) (-m) =
        L.fourierCoeff (fun x ↦ (F x 1 : ℂ)) m :=
      fourierCoeff_ofReal_neg_eq_self_of_even L
        (by simpa [F, show (fun x ↦ berryConnection (stage2Assignment M v₀) x 1) =
          berryConnectionY (stage2Assignment M v₀) from
            funext fun x ↦ berryConnection_apply_one _ x] using hAy_an.continuous)
        fun x ↦ congrArg (· 1) (hbc_even x)
    rw [helmholtzCurlFreePotential_def, helmholtzCurlFreePotential_def]
    let term : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) → ℂ := fun m y ↦
      if m = 0 then (0 : ℂ)
      else ((Complex.I * ((L.vec m 0 : ℂ) * L.fourierCoeff (fun x ↦ (F x 0 : ℂ)) m +
          (L.vec m 1 : ℂ) * L.fourierCoeff (fun x ↦ (F x 1 : ℂ)) m)) / ((‖L.vec m‖ : ℂ) ^ 2)) *
        Complex.exp (Complex.I * ⟪L.vec m, y⟫)
    have hterm_neg : ∀ m : Fin 2 → ℤ, term (-m) (-k) = -term m k := fun m ↦ by
      dsimp only [term]
      by_cases hm : m = 0
      · simp [hm]
      · have hmn : -m ≠ 0 := neg_ne_zero.mpr hm
        rw [ite_eq_right (fun h ↦ hmn h), ite_eq_right (fun h ↦ hm h), L.vec_neg, norm_neg,
          inner_neg_left, inner_neg_right, neg_neg, hF0_even m, hF1_even m]
        simp only [PiLp.neg_apply, Complex.ofReal_neg]
        ring
    change (∑' m : Fin 2 → ℤ, term m (-k)).re = -(∑' m : Fin 2 → ℤ, term m k).re
    rw [← (Equiv.neg (Fin 2 → ℤ)).tsum_eq (fun m ↦ term m (-k))]
    simp only [Equiv.neg_apply, hterm_neg, tsum_neg, Complex.neg_re]
  have hk_sym₃ : ∀ k : EuclideanSpace ℝ (Fin 2),
      star (stage3Assignment M v₀ k) = stage3Assignment M v₀ (-k) := fun k ↦ by
    rw [stage3Assignment_apply, stage3Assignment_apply, optimalWannierGauge_def,
      gaugeTransform_def, gaugeTransform_def, hψ_odd k, ← hk_sym₂ k, star_smul]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp
  obtain ⟨hu₃_an, _, _⟩ :=
    (isPeriodicAnalyticBlochFrame_iff M _).mp
      (stage3Assignment_spec M hv₀_eig hv₀_norm hC).2.2.1
  have huCoeff_real₃ : ∀ (i : n) (m : Fin 2 → ℤ),
      (uCoeff L (stage3Assignment M v₀) i m).im = 0 := fun i m ↦ by
    rw [uCoeff_def]
    refine fourierCoeff_im_eq_zero_of_neg_eq_star L ?_ (fun k ↦ congrFun (hk_sym₃ k) i) m
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).continuous).comp
      hu₃_an.continuous
  exact ⟨hbc_even, hdiv_odd, hψ_odd, hk_sym₃, huCoeff_real₃, fun φ R r ↦
    wannierFunction_im_eq_zero_of_uCoeff_real L huCoeff_real₃ φ R r⟩

/-- Existence of an optimal real-analytic $\Lambda^*$-periodic Bloch frame with exponential
Fourier decay and real-valued Wannier functions under time-reversal symmetry (`sec:real`,
`thm:opt`, `thm:real`). -/
theorem exists_real_optimal_wannier_frame_of_hasTRS (htrs : HasTRS M.H) :
    ∃ u_opt : EuclideanSpace ℝ (Fin 2) → n → ℂ,
      IsPeriodicAnalyticBlochFrame M u_opt ∧
      (∀ k, div2D (berryConnection u_opt) k = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M v →
        wannierVariance L u_opt ≤ wannierVariance L v ∧
          (wannierVariance L u_opt = wannierVariance L v ↔
            ∀ k, div2D (berryConnection v) k = 0)) ∧
      (∀ i : n, ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m : Fin 2 → ℤ,
        ‖uCoeff L u_opt i m‖ ≤ C * Real.exp (-α * ‖L.vec m‖)) ∧
      (∀ k : EuclideanSpace ℝ (Fin 2), star (u_opt k) = u_opt (-k)) ∧
      (∀ (i : n) (m : Fin 2 → ℤ), (uCoeff L u_opt i m).im = 0) ∧
      (∀ (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ) (R : Fin 2 → ℤ)
          (r : EuclideanSpace ℝ (Fin 2)),
        (wannierFunction L u_opt φ R r).im = 0) := by
  obtain ⟨v₀, hv₀_eig, hv₀_norm, hv₀_real⟩ := exists_real_unit_eigenvector_at_corner M htrs
  have hC := (firstChernNumber_trs_eq_zero M htrs).2.2
  have h3 := stage3Assignment_spec M hv₀_eig hv₀_norm hC
  have h3_trs := stage3Assignment_trs M htrs hv₀_eig hv₀_norm hv₀_real
  exact ⟨stage3Assignment M v₀, h3.2.2.1, h3.2.2.2.1.2, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2,
    h3_trs.2.2.2.1, h3_trs.2.2.2.2.1, h3_trs.2.2.2.2.2⟩

end TimeReversal

end Papers.arxiv_2502_08641
