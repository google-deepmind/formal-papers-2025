module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, S. Nirmala Jenifer, Timoteo
   Carletti, "Turing patterns on adaptive networks", arXiv:2509.10124 (v2),
   https://arxiv.org/abs/2509.10124v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10124.TuringInstability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Brusselator Model on Adaptive Networks and Heterogeneous-Diffusion Effective Laplacians

This module formalizes Sections 3 and 4 and
Appendix A of *Turing patterns on adaptive networks*
(`arXiv:2509.10124v2`) under standard Lean axioms:

1. **Brusselator reaction kinetics and homogeneous equilibrium**:
   `brusselatorF`, `brusselatorG`, `brusselator_equilibrium`, and
   `brusselator_stationary_homogeneous_trajectory`.
2. **Brusselator Jacobian, Fréchet derivative, Hurwitz stability, and Turing instability**:
   `brusselatorJ0`, `hasFDerivAt_brusselator`, `hasFDerivAt_brusselator_adaptiveSystem`,
   `brusselatorJ0_isHurwitzStable_iff` (`0 < c ∧ b < c + 1`),
   `brusselator_isContinuousTuringUnstable_iff`, and
   `brusselator_activator_inhibitor_of_isContinuousTuringUnstable`.
3. **Complete-graph Laplacian spectrum (`K_n`)**:
   `unweightedLaplacian_completeGraph_eigenvalue_eq_zero_or_neg_card`,
   `exists_eigenvalue_completeGraph_eq_neg_card`, and
   `isHurwitzStable_reactionDiffBlock_completeGraph`.
4. **Concrete Brusselator network benchmarks (`MainDocument.tex:286, 309, 351–357, 364, 424`)**:
   `brusselator_k20_unstable_at_half`, `brusselator_k20_stable_at_small_weight`,
   `brusselator_k2_stable_at_half`, `brusselator_k9_adaptation_induced`, and
   `brusselator_k52_quadratic_adaptation_induced`.
5. **Spatially heterogeneous diffusion (Section 4, lines 383–394)**:
   `effectiveLaplacian`, `effectiveLaplacian_mulVec_eq`, `effectiveLaplacian_not_symm_of_adj`,
   and `effectiveLaplacian_ne_of_adj`.

## Source correspondence

- `MainDocument.tex` Section 3, Eq. (15),
  lines 276–372, Figures 4–8.
- `MainDocument.tex` Section 4, lines 383–394.
- `MainDocument.tex` Appendix A, line 424, Figure 9.

## Formalization Notes

None for the definitions and theorems in this module.
-/

namespace Papers.arxiv_2509_10124

open scoped BigOperators
open Matrix

public section

section BrusselatorKinetics

/-- Brusselator activator reaction kinetics `f(u, v) = 1 - (b + 1) u + c u^2 v`. -/
def brusselatorF (b c u v : ℝ) : ℝ :=
  1 - (b + 1) * u + c * u ^ 2 * v

theorem brusselatorF_def (b c u v : ℝ) :
    brusselatorF b c u v = 1 - (b + 1) * u + c * u ^ 2 * v := by
  unfold brusselatorF
  rfl

@[simp]
theorem brusselatorF_apply (b c u v : ℝ) :
    brusselatorF b c u v = 1 - (b + 1) * u + c * u ^ 2 * v :=
  brusselatorF_def b c u v

/-- Brusselator inhibitor reaction kinetics `g(u, v) = b u - c u^2 v`. -/
def brusselatorG (b c u v : ℝ) : ℝ :=
  b * u - c * u ^ 2 * v

theorem brusselatorG_def (b c u v : ℝ) :
    brusselatorG b c u v = b * u - c * u ^ 2 * v := by
  unfold brusselatorG
  rfl

@[simp]
theorem brusselatorG_apply (b c u v : ℝ) :
    brusselatorG b c u v = b * u - c * u ^ 2 * v :=
  brusselatorG_def b c u v

/-- For `c ≠ 0`, `(u*, v*) = (1, b / c)` is a reaction equilibrium of the Brusselator
(`MainDocument.tex:284`). -/
theorem brusselator_equilibrium {b c : ℝ} (hc : c ≠ 0) :
    brusselatorF b c 1 (b / c) = 0 ∧ brusselatorG b c 1 (b / c) = 0 := by
  rw [brusselatorF_apply, brusselatorG_apply]
  field_simp [hc]
  constructor <;> ring

/-- Stationary homogeneous trajectory `u_i(t) = 1`, `v_i(t) = b / c`, `w_{ij}(t) = w₁*` of the
adaptive Brusselator reaction-diffusion system. -/
theorem brusselator_stationary_homogeneous_trajectory {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (b c D_u D_v AStar w₁Star : ℝ) (k : ℝ → ℝ)
    (hc : c ≠ 0) (hk : k w₁Star = 0) :
    IsAdaptiveRDTrajectory G (brusselatorF b c) (brusselatorG b c)
      D_u D_v 1 (b / c) AStar k
      (fun _ _ ↦ 1) (fun _ _ ↦ b / c) (fun _ _ _ ↦ w₁Star) :=
  stationary_homogeneous_trajectory G (brusselatorF b c) (brusselatorG b c)
    D_u D_v 1 (b / c) AStar w₁Star k
    (brusselator_equilibrium hc).1 (brusselator_equilibrium hc).2 hk

end BrusselatorKinetics

section BrusselatorStability

/-- Jacobian matrix `J₀ = [[b - 1, c], [-b, -c]]` of the Brusselator reaction kinetics at the
homogeneous equilibrium `(u*, v*) = (1, b / c)`. -/
def brusselatorJ0 (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b - 1, c], ![-b, -c]]

theorem brusselatorJ0_def (b c : ℝ) :
    brusselatorJ0 b c = Matrix.of ![![b - 1, c], ![-b, -c]] := by
  unfold brusselatorJ0
  rfl

@[simp]
theorem brusselatorJ0_zero_zero (b c : ℝ) : brusselatorJ0 b c 0 0 = b - 1 := by
  rw [brusselatorJ0_def]
  rfl

@[simp]
theorem brusselatorJ0_zero_one (b c : ℝ) : brusselatorJ0 b c 0 1 = c := by
  rw [brusselatorJ0_def]
  rfl

@[simp]
theorem brusselatorJ0_one_zero (b c : ℝ) : brusselatorJ0 b c 1 0 = -b := by
  rw [brusselatorJ0_def]
  rfl

@[simp]
theorem brusselatorJ0_one_one (b c : ℝ) : brusselatorJ0 b c 1 1 = -c := by
  rw [brusselatorJ0_def]
  rfl

/-- Trace `tr(J₀) = b - 1 - c` of the Brusselator equilibrium Jacobian. -/
theorem brusselatorJ0_trace (b c : ℝ) : (brusselatorJ0 b c).trace = b - 1 - c := by
  simp [Matrix.trace_fin_two]
  ring

/-- Determinant `det(J₀) = c` of the Brusselator equilibrium Jacobian. -/
theorem brusselatorJ0_det (b c : ℝ) : (brusselatorJ0 b c).det = c := by
  simp [Matrix.det_fin_two]
  ring

private lemma hasFDerivAt_brusselator_sq_mul (b c : ℝ) :
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ (p 0) ^ 2 * p 1)
      (((1 : ℝ) ^ 2) • p1 + (b / c) • ((1 : ℝ) • p0 + (1 : ℝ) • p0)) ![1, b / c] := by
  intro p0 p1
  have hd0 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ p 0) p0 ![1, b / c] := p0.hasFDerivAt
  have hd0sq : HasFDerivAt (fun p : Fin 2 → ℝ ↦ (p 0) ^ 2)
      ((1 : ℝ) • p0 + (1 : ℝ) • p0) ![1, b / c] := by
    simp_rw [sq]
    exact hd0.fun_mul hd0
  have hd1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ p 1) p1 ![1, b / c] := p1.hasFDerivAt
  exact hd0sq.fun_mul hd1

/-- **Exact Fréchet derivative of the Brusselator reaction field** at `(1, b / c)` for `c ≠ 0`. -/
theorem hasFDerivAt_brusselator (b c : ℝ) (hc : c ≠ 0) :
    HasFDerivAt
      (fun p : Fin 2 → ℝ ↦ ![brusselatorF b c (p 0) (p 1), brusselatorG b c (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap (brusselatorJ0 b c).mulVecLin) ![1, b / c] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let dsq : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ((1 : ℝ) ^ 2) • p1 + (b / c) • ((1 : ℝ) • p0 + (1 : ℝ) • p0)
  let df0 : (Fin 2 → ℝ) →L[ℝ] ℝ := (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - (b + 1) • p0 + c • dsq
  let df1 : (Fin 2 → ℝ) →L[ℝ] ℝ := b • p0 - c • dsq
  have hsq : HasFDerivAt (fun p : Fin 2 → ℝ ↦ (p 0) ^ 2 * p 1) dsq ![1, b / c] :=
    hasFDerivAt_brusselator_sq_mul b c
  have hpi : HasFDerivAt
      (fun p : Fin 2 → ℝ ↦ ![brusselatorF b c (p 0) (p 1), brusselatorG b c (p 0) (p 1)])
      (ContinuousLinearMap.pi ![df0, df1]) ![1, b / c] := by
    refine hasFDerivAt_pi.mpr fun a ↦ ?_
    fin_cases a
    · simp only [Fin.zero_eta]
      have hfn :
          (fun p : Fin 2 → ℝ ↦ ![brusselatorF b c (p 0) (p 1), brusselatorG b c (p 0) (p 1)] 0) =
          fun p : Fin 2 → ℝ ↦ 1 - (b + 1) * p 0 + c * ((p 0) ^ 2 * p 1) := by
        ext p
        simp [brusselatorF_apply, mul_assoc]
      rw [hfn]
      exact ((hasFDerivAt_const 1 ![1, b / c]).fun_sub (p0.hasFDerivAt.const_mul (b + 1))).fun_add
        (hsq.const_mul c)
    · simp only [Fin.mk_one]
      have hfn :
          (fun p : Fin 2 → ℝ ↦ ![brusselatorF b c (p 0) (p 1), brusselatorG b c (p 0) (p 1)] 1) =
          fun p : Fin 2 → ℝ ↦ b * p 0 - c * ((p 0) ^ 2 * p 1) := by
        ext p
        simp [brusselatorG_apply, mul_assoc]
      rw [hfn]
      exact (p0.hasFDerivAt.const_mul b).fun_sub (hsq.const_mul c)
  refine hpi.congr_fderiv ?_
  ext dp a
  fin_cases a
  · simp [df0, dsq, p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hc]
    ring
  · simp [df1, dsq, p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hc]
    ring

/-- **Full coupled Fréchet derivative of the adaptive Brusselator system** at the homogeneous
equilibrium `(1, b / c, w₁*)`. -/
theorem hasFDerivAt_brusselator_adaptiveSystem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (b c D_u D_v AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hc : c ≠ 0) (hkderiv : HasDerivAt k dwk w₁Star) :
    HasFDerivAt
      (adaptiveSystemRHS G (brusselatorF b c) (brusselatorG b c) D_u D_v 1 (b / c) AStar k)
      (LinearMap.toContinuousLinearMap
        (linearizedSystemMatrix G (brusselatorJ0 b c) w₁Star D_u D_v AStar dwk).mulVecLin)
      (homogEquilibriumState 1 (b / c) w₁Star) :=
  hasFDerivAt_adaptiveSystem G (brusselatorF b c) (brusselatorG b c) (brusselatorJ0 b c)
    D_u D_v 1 (b / c) AStar w₁Star dwk k (hasFDerivAt_brusselator b c hc) hkderiv

private lemma modeMatrix_zero_eq_self (J₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    modeMatrix J₀ 1 0 0 0 = J₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [modeMatrix_apply]

/-- **Hurwitz stability of the Brusselator reaction equilibrium**: `brusselatorJ0 b c` is Hurwitz
stable if and only if `0 < c` and `b < c + 1` (`MainDocument.tex:284`). -/
theorem brusselatorJ0_isHurwitzStable_iff {b c : ℝ} :
    (brusselatorJ0 b c).IsHurwitzStable ↔ 0 < c ∧ b < c + 1 := by
  have hm : modeMatrix (brusselatorJ0 b c) 1 0 0 0 = brusselatorJ0 b c :=
    modeMatrix_zero_eq_self (brusselatorJ0 b c)
  have htr_eq : modeTrace (brusselatorJ0 b c) 1 0 0 0 = b - 1 - c := by
    simp [modeTrace_apply, brusselatorJ0_trace]
  have hdet_eq : modeDet (brusselatorJ0 b c) 1 0 0 0 = c := by
    simp [modeDet_apply, brusselatorJ0_det]
  refine ⟨fun hst ↦ ?_, fun ⟨hc, hbc⟩ ↦ ?_⟩
  · have hst' : (modeMatrix (brusselatorJ0 b c) 1 0 0 0).IsHurwitzStable := hm.symm ▸ hst
    have hroots := Matrix.isHurwitzStable_iff.mp hst'
    have hplus : (charRootPlus (brusselatorJ0 b c) 1 0 0 0).re < 0 :=
      hroots _ ((aeval_modeMatrix_charpoly_eq_zero_iff _ _ _ _ _ _).mpr (Or.inl rfl))
    have hminus : (charRootMinus (brusselatorJ0 b c) 1 0 0 0).re < 0 :=
      hroots _ ((aeval_modeMatrix_charpoly_eq_zero_iff _ _ _ _ _ _).mpr (Or.inr rfl))
    have htr_neg : modeTrace (brusselatorJ0 b c) 1 0 0 0 < 0 := by
      have hsum : (charRootPlus (brusselatorJ0 b c) 1 0 0 0).re +
          (charRootMinus (brusselatorJ0 b c) 1 0 0 0).re =
          modeTrace (brusselatorJ0 b c) 1 0 0 0 := by
        simp [charRootPlus_re, charRootMinus_re]
        ring
      linarith
    have hdet_pos : 0 < modeDet (brusselatorJ0 b c) 1 0 0 0 :=
      (modeMatrix_isHurwitzStable_iff_modeDet_pos htr_neg).mp hst'
    exact ⟨hdet_eq ▸ hdet_pos, by linarith⟩
  · have htr_neg : modeTrace (brusselatorJ0 b c) 1 0 0 0 < 0 := by linarith
    have hdet_pos : 0 < modeDet (brusselatorJ0 b c) 1 0 0 0 := by linarith
    exact hm ▸ (modeMatrix_isHurwitzStable_iff_modeDet_pos htr_neg).mpr hdet_pos

/-- **Continuous Turing instability condition for the Brusselator**:
for `D_u > 0` and `D_v > 0`, `IsContinuousTuringUnstable (brusselatorJ0 b c) D_u D_v` holds if and
only if `0 < D_v (b - 1) - D_u c` and `4 c D_u D_v < (D_v (b - 1) - D_u c)^2`. -/
theorem brusselator_isContinuousTuringUnstable_iff {b c D_u D_v : ℝ}
    (hDu : 0 < D_u) (hDv : 0 < D_v) :
    IsContinuousTuringUnstable (brusselatorJ0 b c) D_u D_v ↔
      0 < D_v * (b - 1) - D_u * c ∧ 4 * c * D_u * D_v < (D_v * (b - 1) - D_u * c) ^ 2 := by
  rw [isContinuousTuringUnstable_def]
  simp only [brusselatorJ0_det, brusselatorJ0_zero_zero, brusselatorJ0_one_one]
  have hlin : D_u * -c + D_v * (b - 1) = D_v * (b - 1) - D_u * c := by ring
  rw [hlin, and_comm, sub_neg, lt_div_iff₀ (by positivity : 0 < 4 * D_u * D_v)]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linarith

/-- **Activator–inhibitor regime for a Hurwitz-stable Brusselator**: under `0 < c`, `b < c + 1`,
`0 < D_u`, `0 < D_v`, and `IsContinuousTuringUnstable`, `u` is an activator (`1 < b`), `v` is an
inhibitor (`-c < 0`), and `1 < c / (b - 1) < D_v / D_u` (`MainDocument.tex:262–266, 284`). -/
theorem brusselator_activator_inhibitor_of_isContinuousTuringUnstable {b c D_u D_v : ℝ}
    (hc : 0 < c) (hbc : b < c + 1) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable (brusselatorJ0 b c) D_u D_v) :
    1 < b ∧ (brusselatorJ0 b c) 1 1 < 0 ∧ 1 < c / (b - 1) ∧ c / (b - 1) < D_v / D_u := by
  obtain ⟨hlin, _⟩ := (brusselator_isContinuousTuringUnstable_iff hDu hDv).mp hT
  have hb1 : 1 < b := by nlinarith
  have htr : (brusselatorJ0 b c).trace < 0 := by
    rw [brusselatorJ0_trace]
    linarith
  have hgm := gierer_meinhardt_diffusion_ratio htr hDu
    (by simp; linarith : 0 < (brusselatorJ0 b c) 0 0)
    (by simp; linarith : 0 < D_u * (brusselatorJ0 b c) 1 1 + D_v * (brusselatorJ0 b c) 0 0)
  simp only [brusselatorJ0_one_one, brusselatorJ0_zero_zero, neg_neg] at hgm
  exact ⟨hb1, by simp [hc], hgm.1, hgm.2⟩

end BrusselatorStability

section CompleteGraphSpectrum

/-- Minimal-polynomial annihilation identity `L (L + n I) = 0` for the unweighted Laplacian
`L = unweightedLaplacian (⊤ : SimpleGraph (Fin n))` of the complete graph `K_n`. -/
theorem unweightedLaplacian_completeGraph_mul_self_add_card {n : ℕ} :
    unweightedLaplacian (⊤ : SimpleGraph (Fin n)) *
      (unweightedLaplacian (⊤ : SimpleGraph (Fin n)) +
        (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  have hJ : unweightedLaplacian (⊤ : SimpleGraph (Fin n)) +
      (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.of fun _ _ : Fin n ↦ (1 : ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hn1 : 1 ≤ n := Nat.succ_le_of_lt i.pos
      simp only [Matrix.add_apply, unweightedLaplacian_apply, ↓reduceIte,
        SimpleGraph.complete_graph_degree, Fintype.card_fin, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
      rw [Nat.cast_sub hn1]
      push_cast
      ring
    · simp [unweightedLaplacian_apply, hij]
  rw [hJ]
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, sum_row_unweightedLaplacian,
    Matrix.zero_apply]

/-- **Two-value Laplacian spectrum of `K_n`**: every eigenvalue `Λ^(α)` of
`unweightedLaplacian (⊤ : SimpleGraph (Fin n))` equals `0` or `-n`. -/
theorem unweightedLaplacian_completeGraph_eigenvalue_eq_zero_or_neg_card {n : ℕ} (α : Fin n) :
    (unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin n))).eigenvalues α = 0 ∨
      (unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin n))).eigenvalues α = -(n : ℝ) := by
  let hL := unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin n))
  let φ : Fin n → ℝ := ⇑(hL.eigenvectorBasis α)
  have hφ_ne : φ ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hL.eigenvectorBasis.orthonormal.ne_zero α)
  have hLφ : unweightedLaplacian (⊤ : SimpleGraph (Fin n)) *ᵥ φ = hL.eigenvalues α • φ :=
    hL.mulVec_eigenvectorBasis α
  have hann : (unweightedLaplacian (⊤ : SimpleGraph (Fin n)) *
      (unweightedLaplacian (⊤ : SimpleGraph (Fin n)) +
        (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ φ = 0 := by
    rw [unweightedLaplacian_completeGraph_mul_self_add_card, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, hLφ, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← add_smul, Matrix.mulVec_smul, hLφ, smul_smul] at hann
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hφ_ne
  have hprod : (hL.eigenvalues α + (n : ℝ)) * hL.eigenvalues α = 0 :=
    mul_eq_zero.mp (congrFun hann i₀) |>.elim (fun h ↦ by simp [h]) (fun h ↦ absurd h hi₀)
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  · exact Or.inl h2

/-- **Nonzero Laplacian eigenvalue `-n` of `K_n`**: for `n ≥ 2`, `unweightedLaplacian K_n`
admits at least one mode `α : Fin n` with eigenvalue `-n`. -/
theorem exists_eigenvalue_completeGraph_eq_neg_card {n : ℕ} (hn : 2 ≤ n) :
    ∃ α : Fin n,
      (unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin n))).eigenvalues α = -(n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let hL := unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin n))
  have hcard : (Finset.univ.filter fun α : Fin n ↦ hL.eigenvalues α = 0).card = 1 :=
    card_unweightedLaplacian_eigenvalue_eq_zero_of_connected (⊤ : SimpleGraph (Fin n))
      SimpleGraph.connected_top
  have hlt : (Finset.univ.filter fun α : Fin n ↦ hL.eigenvalues α = 0).card <
      (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨α, _, hα_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα_ne
  exact ⟨α, (unweightedLaplacian_completeGraph_eigenvalue_eq_zero_or_neg_card α).resolve_left hα_ne⟩

/-- **Complete-graph Hurwitz stability criterion**: `reactionDiffBlock` on `K_n` is Hurwitz
stable whenever `J₀.trace < 0`, `w₁* > 0`, `D_u > 0`, `D_v > 0`, and `modeDet` is strictly positive
at both eigenvalues `0` and `-n`. -/
theorem isHurwitzStable_reactionDiffBlock_completeGraph {n : ℕ}
    {J₀ : Matrix (Fin 2) (Fin 2) ℝ} {w₁Star D_u D_v : ℝ}
    (htr : J₀.trace < 0) (hw : 0 < w₁Star) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (h0 : 0 < modeDet J₀ w₁Star D_u D_v 0) (hn : 0 < modeDet J₀ w₁Star D_u D_v (-(n : ℝ))) :
    (reactionDiffBlock (⊤ : SimpleGraph (Fin n)) J₀ w₁Star D_u D_v).IsHurwitzStable := by
  rw [isHurwitzStable_reactionDiffBlock_iff]
  intro α
  have htr_x : modeTrace J₀ w₁Star D_u D_v
      ((unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin n))).eigenvalues α) < 0 :=
    modeTrace_neg_of_nonpos htr hw hDu hDv
      (unweightedLaplacian_eigenvalue_nonpos (⊤ : SimpleGraph (Fin n)) α)
  rw [modeMatrix_isHurwitzStable_iff_modeDet_pos htr_x]
  rcases unweightedLaplacian_completeGraph_eigenvalue_eq_zero_or_neg_card α with hx0 | hxn
  · rwa [hx0]
  · rwa [hxn]

end CompleteGraphSpectrum

section ConcreteBenchmarks

/-- **Section 3 primary benchmark (`MainDocument.tex:286`, Fig. 4)**: on `K_{20}` with `b = 4`,
`c = 6.5`, `D_u = 0.07`, `D_v = 0.7`, and `w₁* = 1/2`, the reaction equilibrium is Hurwitz stable,
continuous Turing instability holds, `-20 ∈ (Λ_-, Λ_+)`, and `linearizedSystemMatrix` has a
strictly positive real eigenvalue. -/
theorem brusselator_k20_unstable_at_half (AStar dwk : ℝ) :
    (brusselatorJ0 4 6.5).IsHurwitzStable ∧
    IsContinuousTuringUnstable (brusselatorJ0 4 6.5) 0.07 0.7 ∧
    -(20 : ℝ) ∈ Set.Ioo
      (unstableBandLower (brusselatorJ0 4 6.5) (1 / 2) 0.07 0.7)
      (unstableBandUpper (brusselatorJ0 4 6.5) (1 / 2) 0.07 0.7) ∧
    ∃ (lam : ℝ) (z : (Fin 20 × Fin 2) ⊕ (Fin 20 × Fin 20) → ℝ),
      0 < lam ∧ z ≠ 0 ∧
      linearizedSystemMatrix (⊤ : SimpleGraph (Fin 20)) (brusselatorJ0 4 6.5)
        (1 / 2) 0.07 0.7 AStar dwk *ᵥ z = lam • z := by
  have hstab : (brusselatorJ0 4 6.5).IsHurwitzStable :=
    brusselatorJ0_isHurwitzStable_iff.mpr (by norm_num)
  have hT : IsContinuousTuringUnstable (brusselatorJ0 4 6.5) 0.07 0.7 :=
    (brusselator_isContinuousTuringUnstable_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  have hdet : modeDet (brusselatorJ0 4 6.5) (1 / 2) 0.07 0.7 (-(20 : ℝ)) < 0 := by
    simp [modeDet_apply, brusselatorJ0_det]
    norm_num
  have hmem : -(20 : ℝ) ∈ Set.Ioo
      (unstableBandLower (brusselatorJ0 4 6.5) (1 / 2) 0.07 0.7)
      (unstableBandUpper (brusselatorJ0 4 6.5) (1 / 2) 0.07 0.7) :=
    (modeDet_neg_iff_mem_Ioo_unstableBand (by norm_num) (by norm_num) (by norm_num) hT).mp hdet
  obtain ⟨α, hα⟩ := exists_eigenvalue_completeGraph_eq_neg_card (n := 20) (by omega)
  have heig : ∃ α : Fin 20,
      (unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin 20))).eigenvalues α ∈
        Set.Ioo
          (unstableBandLower (brusselatorJ0 4 6.5) (1 / 2) 0.07 0.7)
          (unstableBandUpper (brusselatorJ0 4 6.5) (1 / 2) 0.07 0.7) := by
    refine ⟨α, ?_⟩
    rw [hα]
    exact hmem
  exact ⟨hstab, hT, hmem,
    exists_pos_eigenvalue_of_eigenvalue_mem_unstableBand
      (⊤ : SimpleGraph (Fin 20)) (brusselatorJ0 4 6.5) (1 / 2) 0.07 0.7 AStar dwk
      (by norm_num) (by norm_num) (by norm_num) hT heig⟩

/-- **Small-weight stabilization (`MainDocument.tex:309`, Fig. 5)**: on `K_{20}` with `b = 4`,
`c = 6.5`, `D_u = 0.07`, `D_v = 0.7`, shrinking the uniform weight to `w₀ = 0.05` moves `-20`
outside the unstable band and restores Hurwitz stability of `reactionDiffBlock`. -/
theorem brusselator_k20_stable_at_small_weight :
    (reactionDiffBlock (⊤ : SimpleGraph (Fin 20))
      (brusselatorJ0 4 6.5) 0.05 0.07 0.7).IsHurwitzStable := by
  refine isHurwitzStable_reactionDiffBlock_completeGraph
    (by simp [brusselatorJ0_trace]; norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · simp [modeDet_apply, brusselatorJ0_det]
    norm_num
  · simp [modeDet_apply, brusselatorJ0_det]
    norm_num

/-- **Two-node cluster stabilization (`MainDocument.tex:351–357`, Fig. 7)**: on `K_2` with `b = 4`,
`c = 6.5`, `D_u = 0.07`, `D_v = 1.7`, and `w₁* = 1/2`, `reactionDiffBlock` is Hurwitz stable,
confirming that a 2-node component cannot statically sustain Turing instability. -/
theorem brusselator_k2_stable_at_half :
    (reactionDiffBlock (⊤ : SimpleGraph (Fin 2))
      (brusselatorJ0 4 6.5) (1 / 2) 0.07 1.7).IsHurwitzStable := by
  refine isHurwitzStable_reactionDiffBlock_completeGraph
    (by simp [brusselatorJ0_trace]; norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · simp [modeDet_apply, brusselatorJ0_det]
    norm_num
  · simp [modeDet_apply, brusselatorJ0_det]
    norm_num

/-- **Cubic adaptation-induced Turing instability (`MainDocument.tex:364`, Fig. 8)**: on `K_9`
with `b = 4`, `c = 6.8`, `D_u = 0.07`, `D_v = 0.7`, the static network at `w₁* = 1/2` is Hurwitz
stable, whereas increasing weights to `w₂* = 1` brings `-9` inside `(Λ_-, Λ_+)`. -/
theorem brusselator_k9_adaptation_induced :
    (reactionDiffBlock (⊤ : SimpleGraph (Fin 9))
      (brusselatorJ0 4 6.8) (1 / 2) 0.07 0.7).IsHurwitzStable ∧
    -(9 : ℝ) ∈ Set.Ioo
      (unstableBandLower (brusselatorJ0 4 6.8) 1 0.07 0.7)
      (unstableBandUpper (brusselatorJ0 4 6.8) 1 0.07 0.7) := by
  refine ⟨?_, ?_⟩
  · refine isHurwitzStable_reactionDiffBlock_completeGraph
      (by simp [brusselatorJ0_trace]; norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · simp [modeDet_apply, brusselatorJ0_det]
      norm_num
    · simp [modeDet_apply, brusselatorJ0_det]
      norm_num
  · have hT : IsContinuousTuringUnstable (brusselatorJ0 4 6.8) 0.07 0.7 :=
      (brusselator_isContinuousTuringUnstable_iff (by norm_num) (by norm_num)).mpr (by norm_num)
    have hdet : modeDet (brusselatorJ0 4 6.8) 1 0.07 0.7 (-(9 : ℝ)) < 0 := by
      simp [modeDet_apply, brusselatorJ0_det]
      norm_num
    exact (modeDet_neg_iff_mem_Ioo_unstableBand (by norm_num) (by norm_num) (by norm_num) hT).mp
      hdet

/-- **Quadratic adaptation-induced Turing instability (`Appendix A`, `MainDocument.tex:424`,
Fig. 9)**: on `K_{52}` with `b = 4`, `c = 7.8`, `D_u = 0.07`, `D_v = 0.7`, the static network at
`w₁* = 1/2` is Hurwitz stable, whereas decreasing weights to `w₀ = 0.38` brings `-52` inside
`(Λ_-, Λ_+)`. -/
theorem brusselator_k52_quadratic_adaptation_induced :
    (reactionDiffBlock (⊤ : SimpleGraph (Fin 52))
      (brusselatorJ0 4 7.8) (1 / 2) 0.07 0.7).IsHurwitzStable ∧
    -(52 : ℝ) ∈ Set.Ioo
      (unstableBandLower (brusselatorJ0 4 7.8) 0.38 0.07 0.7)
      (unstableBandUpper (brusselatorJ0 4 7.8) 0.38 0.07 0.7) := by
  refine ⟨?_, ?_⟩
  · refine isHurwitzStable_reactionDiffBlock_completeGraph
      (by simp [brusselatorJ0_trace]; norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · simp [modeDet_apply, brusselatorJ0_det]
      norm_num
    · simp [modeDet_apply, brusselatorJ0_det]
      norm_num
  · have hT : IsContinuousTuringUnstable (brusselatorJ0 4 7.8) 0.07 0.7 :=
      (brusselator_isContinuousTuringUnstable_iff (by norm_num) (by norm_num)).mpr (by norm_num)
    have hdet : modeDet (brusselatorJ0 4 7.8) 0.38 0.07 0.7 (-(52 : ℝ)) < 0 := by
      simp [modeDet_apply, brusselatorJ0_det]
      norm_num
    exact (modeDet_neg_iff_mem_Ioo_unstableBand (by norm_num) (by norm_num) (by norm_num) hT).mp
      hdet

end ConcreteBenchmarks

section HeterogeneousDiffusion

variable {V : Type*}

/-- Effective species-specific Laplacian `ℒ̂^{(s)}_{ij} = D_{s,i} ℒ_{ij}` obtained by absorbing
node-dependent diffusion coefficients `D : V → ℝ` into the weighted Laplacian
(`Section 4`, `MainDocument.tex:391–393`). -/
noncomputable def effectiveLaplacian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → ℝ) (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ D i * weightedLaplacian G w i j

theorem effectiveLaplacian_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → ℝ) (w : V → V → ℝ) :
    effectiveLaplacian G D w = Matrix.of fun i j ↦ D i * weightedLaplacian G w i j := by
  unfold effectiveLaplacian
  rfl

@[simp]
theorem effectiveLaplacian_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → ℝ) (w : V → V → ℝ) (i j : V) :
    effectiveLaplacian G D w i j = D i * weightedLaplacian G w i j := by
  rw [effectiveLaplacian_def, Matrix.of_apply]

/-- Absorbing node-dependent diffusion coefficients into `effectiveLaplacian` reproduces the
inhomogeneous diffusive flux `D_i ∑_l ℒ_{il} u_l` (`MainDocument.tex:386–393`). -/
theorem effectiveLaplacian_mulVec_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → ℝ) (w : V → V → ℝ) (u : V → ℝ) (i : V) :
    (effectiveLaplacian G D w *ᵥ u) i = D i * (weightedLaplacian G w *ᵥ u) i := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **Asymmetry of effective Laplacians (`MainDocument.tex:394`)**: across any active edge
`G.Adj i j` with symmetric nonzero weight `w i j = w j i ≠ 0` and distinct node diffusions
`D i ≠ D j`, `effectiveLaplacian G D w` is not symmetric. -/
theorem effectiveLaplacian_not_symm_of_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → ℝ) (w : V → V → ℝ) {i j : V} (hadj : G.Adj i j)
    (hwsymm : w i j = w j i) (hwne : w i j ≠ 0) (hDne : D i ≠ D j) :
    ¬ (effectiveLaplacian G D w).IsSymm := by
  classical
  have hij : i ≠ j := G.ne_of_adj hadj
  intro hsymm
  have hentry : effectiveLaplacian G D w j i = effectiveLaplacian G D w i j := by
    simpa [Matrix.transpose_apply] using (congrFun (congrFun hsymm j) i).symm
  simp only [effectiveLaplacian_apply, weightedLaplacian_apply_of_ne G w hij.symm,
    weightedLaplacian_apply_of_ne G w hij, hadj.symm, hadj, ↓reduceIte, ← hwsymm] at hentry
  exact hDne (mul_right_cancel₀ hwne hentry.symm)

/-- **Multigraph structure of heterogeneous two-species diffusion (`MainDocument.tex:394`)**:
whenever `G.Adj i j` has nonzero weight `w i j ≠ 0` and species `u` and `v` have distinct
diffusivities `D_u i ≠ D_v i` at node `i`, their effective Laplacians `ℒ̂^{(u)}` and `ℒ̂^{(v)}`
are distinct matrices. -/
theorem effectiveLaplacian_ne_of_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D_u D_v : V → ℝ) (w : V → V → ℝ) {i j : V} (hadj : G.Adj i j)
    (hwne : w i j ≠ 0) (hDne : D_u i ≠ D_v i) :
    effectiveLaplacian G D_u w ≠ effectiveLaplacian G D_v w := by
  classical
  have hij : i ≠ j := G.ne_of_adj hadj
  intro heq
  have hentry : effectiveLaplacian G D_u w i j = effectiveLaplacian G D_v w i j :=
    congrFun (congrFun heq i) j
  simp only [effectiveLaplacian_apply, weightedLaplacian_apply_of_ne G w hij,
    hadj, ↓reduceIte] at hentry
  exact hDne (mul_right_cancel₀ hwne hentry)

end HeterogeneousDiffusion

end

end Papers.arxiv_2509_10124
