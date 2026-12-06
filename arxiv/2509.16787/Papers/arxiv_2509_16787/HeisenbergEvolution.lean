module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.Floquet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Heisenberg Evolution, Duhamel Identity, and Quantum Transport Exponents

Heisenberg evolution of the position operator, Duhamel's commutator formula, perturbation bounds,
discrete Schwartz moment bounds, and ballistic transport exponents for Rui Han and Moises Gomez
Solis, *On the Ballistic Transport for limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`).

## Main declarations

- `schrodingerPropagator_zero`, `schrodingerPropagator_add`, `schrodingerPropagator_neg_comp`,
  `comp_schrodingerPropagator_neg`, `adjoint_schrodingerPropagator`,
  `norm_schrodingerPropagator_apply`, `norm_schrodingerPropagator_le`,
  `hasDerivAt_schrodingerPropagator`, `hasDerivAt_schrodingerPropagator_apply`: unitary group and
  norm-derivative API for $e^{-itT}$.
- `heisenbergMomentumIntegral`, `inPositionDomain_schrodingerPropagator`, `heisenbergPosition`,
  `heisenbergPosition_eq_add_integral`: domain invariance $e^{-it\mathfrak{J}}(\mathfrak{D}(X))
  \subseteq \mathfrak{D}(X)$ and Duhamel's formula
  $X_{\mathfrak{J}}(t)\phi = X\phi + \int_0^t e^{is\mathfrak{J}} A e^{-is\mathfrak{J}}\phi\,ds$.
- `IsStrongBallistic`, `norm_schrodingerPropagator_sub_le`,
  `norm_heisenbergMomentumIntegral_sub_le`, `norm_heisenbergPosition_sub_le`: strong ballistic
  transport and `[Fil2017, Theorem A.1]` perturbation estimates.
- `inPositionDomain_of_inDiscreteSchwartz`, `summable_positionMoment_of_inDiscreteSchwartz`,
  `positionMoment_le_poly_of_inDiscreteSchwartz`,
  `upperTransportExp_eq_one_of_isStrongBallistic`,
  `lowerTransportExp_eq_one_of_isStrongBallistic`: polynomial upper bounds for discrete Schwartz
  states and $\beta_\phi^\pm(p) = 1$ under strong ballistic transport.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 1: unitary Schrödinger
  evolution, `IsStrongBallistic`, Schwartz moment bounds, and $\beta_\phi^\pm(p) = 1$ under
  standard Lean axioms.
- Section 4: `heisenbergMomentumIntegral`,
  `inPositionDomain_schrodingerPropagator`, `heisenbergPosition`,
  `heisenbergPosition_eq_add_integral` under standard Lean axioms.
- Section 5: `norm_heisenbergMomentumIntegral_sub_le` and
  `norm_heisenbergPosition_sub_le` under standard Lean axioms.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2509_16787

/-! ### Section 1: Unitary Schrödinger Propagator API -/

private lemma schrodingerPropagator_eq_exp_complex_smul (T : L2Z →L[ℂ] L2Z) (t : ℝ) :
    schrodingerPropagator T t = NormedSpace.exp ((t : ℂ) • -(Complex.I • T)) := by
  rw [schrodingerPropagator_def, smul_neg, smul_smul, ← neg_smul, mul_comm]

/-- At time $t = 0$, the Schrödinger propagator $e^{-i \cdot 0 \cdot T}$ is the identity. -/
@[simp]
theorem schrodingerPropagator_zero (T : L2Z →L[ℂ] L2Z) :
    schrodingerPropagator T 0 = ContinuousLinearMap.id ℂ L2Z := by
  rw [schrodingerPropagator_def]
  simp [ContinuousLinearMap.one_def]

/-- One-parameter group law $e^{-i(s+t)T} = e^{-isT} e^{-itT}$. -/
theorem schrodingerPropagator_add (T : L2Z →L[ℂ] L2Z) (s t : ℝ) :
    schrodingerPropagator T (s + t) =
      schrodingerPropagator T s ∘L schrodingerPropagator T t := by
  simp only [schrodingerPropagator_def]
  have hadd : -(Complex.I * ((s + t : ℝ) : ℂ)) =
      -(Complex.I * (s : ℂ)) + -(Complex.I * (t : ℂ)) := by push_cast; ring
  rw [hadd, ContinuousLinearMap.exp_add_smul]

/-- Left inverse identity $e^{itT} e^{-itT} = \mathrm{id}$. -/
@[simp]
theorem schrodingerPropagator_neg_comp (T : L2Z →L[ℂ] L2Z) (t : ℝ) :
    schrodingerPropagator T (-t) ∘L schrodingerPropagator T t =
      ContinuousLinearMap.id ℂ L2Z := by
  rw [← schrodingerPropagator_add, neg_add_cancel, schrodingerPropagator_zero]

/-- Right inverse identity $e^{-itT} e^{itT} = \mathrm{id}$. -/
@[simp]
theorem comp_schrodingerPropagator_neg (T : L2Z →L[ℂ] L2Z) (t : ℝ) :
    schrodingerPropagator T t ∘L schrodingerPropagator T (-t) =
      ContinuousLinearMap.id ℂ L2Z := by
  rw [← schrodingerPropagator_add, add_neg_cancel, schrodingerPropagator_zero]

/-- For a self-adjoint bounded operator $T$, the adjoint of $e^{-itT}$ is $e^{itT}$. -/
theorem adjoint_schrodingerPropagator {T : L2Z →L[ℂ] L2Z} (hT : IsSelfAdjoint T) (t : ℝ) :
    ContinuousLinearMap.adjoint (schrodingerPropagator T t) =
      schrodingerPropagator T (-t) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, schrodingerPropagator_def,
    schrodingerPropagator_def, NormedSpace.star_exp, star_smul, hT.star_eq]
  congr 2
  simp [RCLike.star_def]

/-- For self-adjoint $T$, the Schrödinger propagator $e^{-itT}$ preserves the $\ell^2$ norm. -/
theorem norm_schrodingerPropagator_apply {T : L2Z →L[ℂ] L2Z} (hT : IsSelfAdjoint T) (t : ℝ)
    (ψ : L2Z) :
    ‖schrodingerPropagator T t ψ‖ = ‖ψ‖ := by
  have hinner : ⟪schrodingerPropagator T t ψ, schrodingerPropagator T t ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_schrodingerPropagator hT t,
      ← ContinuousLinearMap.comp_apply, schrodingerPropagator_neg_comp,
      ContinuousLinearMap.id_apply]
  have hsq : ‖schrodingerPropagator T t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For self-adjoint $T$, the operator norm of $e^{-itT}$ is bounded by $1$. -/
theorem norm_schrodingerPropagator_le {T : L2Z →L[ℂ] L2Z} (hT : IsSelfAdjoint T) (t : ℝ) :
    ‖schrodingerPropagator T t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    rw [norm_schrodingerPropagator_apply hT t ψ, one_mul]

/-- Operator-norm derivative $\frac{d}{dt} e^{-itT} = -i T e^{-itT}$ in `L2Z →L[ℂ] L2Z`. -/
theorem hasDerivAt_schrodingerPropagator (T : L2Z →L[ℂ] L2Z) (t : ℝ) :
    HasDerivAt (schrodingerPropagator T)
      (-(Complex.I • (T ∘L schrodingerPropagator T t))) t := by
  have hd_c := hasDerivAt_exp_smul_const' (-(Complex.I • T)) (Complex.ofRealCLM t)
  have hd := HasDerivAt.scomp t hd_c (Complex.ofRealCLM.hasDerivAt (x := t))
  have hfun : ((fun z : ℂ ↦ NormedSpace.exp (z • -(Complex.I • T))) ∘ Complex.ofRealCLM) =
      schrodingerPropagator T :=
    funext fun u ↦ (schrodingerPropagator_eq_exp_complex_smul T u).symm
  rw [hfun, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hd
  refine hd.congr_deriv ?_
  rw [Complex.ofRealCLM_apply, ← schrodingerPropagator_eq_exp_complex_smul T t,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.smul_comp]

private lemma schrodingerPropagator_comm (T : L2Z →L[ℂ] L2Z) (t : ℝ) :
    T ∘L schrodingerPropagator T t = schrodingerPropagator T t ∘L T := by
  have heq := (hasDerivAt_exp_smul_const' (-(Complex.I • T)) (t : ℂ)).unique
    (hasDerivAt_exp_smul_const (-(Complex.I • T)) (t : ℂ))
  rw [← schrodingerPropagator_eq_exp_complex_smul T t, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, neg_inj] at heq
  exact (smul_right_inj Complex.I_ne_zero).mp heq

private lemma continuous_schrodingerPropagator (T : L2Z →L[ℂ] L2Z) :
    Continuous (schrodingerPropagator T) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_schrodingerPropagator T t).continuousAt

/-- Time-dependent Schrödinger equation $\frac{d}{dt}(e^{-itT}\psi) = -i T(e^{-itT}\psi)$. -/
theorem hasDerivAt_schrodingerPropagator_apply (T : L2Z →L[ℂ] L2Z) (t : ℝ) (ψ : L2Z) :
    HasDerivAt (fun s : ℝ ↦ schrodingerPropagator T s ψ)
      (-(Complex.I • T (schrodingerPropagator T t ψ))) t := by
  let ev : (L2Z →L[ℂ] L2Z) →L[ℝ] L2Z := (ContinuousLinearMap.apply ℂ L2Z ψ).restrictScalars ℝ
  exact HasFDerivAt.comp_hasDerivAt t ev.hasFDerivAt (hasDerivAt_schrodingerPropagator T t)

/-! ### Section 2: Domain Invariance, Heisenberg Position, and Duhamel Eq. (67) -/

private lemma l2_norm_sq_eq_tsum (ψ : L2Z) :
    Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) ∧ ‖ψ‖ ^ 2 = ∑' n : ℤ, ‖ψ n‖ ^ 2 := by
  have hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ψ.2.summable (by norm_num)
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  exact ⟨hsum, hnorm⟩

/-- Operator-valued Heisenberg momentum integral
$\int_0^t e^{is\mathfrak{J}_{a,b}} A_a e^{-is\mathfrak{J}_{a,b}}\,ds$. -/
@[nolint defsWithUnderscore]
def heisenbergMomentumIntegral (a b : LInftyReal) (t : ℝ) : L2Z →L[ℂ] L2Z :=
  ∫ s in (0 : ℝ)..t,
    schrodingerPropagator (JacobiOperator.jacobiOperator a b) (-s) ∘L
      (momentumOperator a ∘L schrodingerPropagator (JacobiOperator.jacobiOperator a b) s)

/-- Definitional formula for `heisenbergMomentumIntegral`. -/
lemma heisenbergMomentumIntegral_def (a b : LInftyReal) (t : ℝ) :
    heisenbergMomentumIntegral a b t =
      ∫ s in (0 : ℝ)..t,
        schrodingerPropagator (JacobiOperator.jacobiOperator a b) (-s) ∘L
          (momentumOperator a ∘L
            schrodingerPropagator (JacobiOperator.jacobiOperator a b) s) := by
  rfl

private lemma isBoundedBilinearMap_compL :
    IsBoundedBilinearMap ℝ
      (fun p : (L2Z →L[ℂ] L2Z) × (L2Z →L[ℂ] L2Z) ↦ p.1 ∘L p.2) where
  add_left _ _ _ := ContinuousLinearMap.add_comp _ _ _
  smul_left c f g := by ext ψ n; simp
  add_right _ _ _ := ContinuousLinearMap.comp_add _ _ _
  smul_right c f g := by ext ψ n; simp
  bound := ⟨1, zero_lt_one, fun f g ↦ by simpa using ContinuousLinearMap.opNorm_comp_le f g⟩

private lemma hasDerivAt_compL {f g : ℝ → L2Z →L[ℂ] L2Z} {f' g' : L2Z →L[ℂ] L2Z} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun u : ℝ ↦ f u ∘L g u) (f s ∘L g' + f' ∘L g s) s := by
  have hd := ((isBoundedBilinearMap_compL.hasFDerivAt (f s, g s)).comp s
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt
  simpa [Function.comp_def, IsBoundedBilinearMap.deriv] using hd

private lemma continuous_heisenbergIntegrand (J B : L2Z →L[ℂ] L2Z) :
    Continuous (fun s : ℝ ↦
      schrodingerPropagator J (-s) ∘L (B ∘L schrodingerPropagator J s)) :=
  isBoundedBilinearMap_compL.continuous.comp
    (((continuous_schrodingerPropagator J).comp continuous_neg).prodMk
      (isBoundedBilinearMap_compL.continuous.comp
        (continuous_const.prodMk (continuous_schrodingerPropagator J))))

/-- Evaluation of `heisenbergMomentumIntegral a b t` on a vector $\phi \in \ell^2(\mathbb{Z})$. -/
@[simp]
theorem heisenbergMomentumIntegral_apply (a b : LInftyReal) (t : ℝ) (ϕ : L2Z) :
    heisenbergMomentumIntegral a b t ϕ =
      ∫ s in (0 : ℝ)..t,
        schrodingerPropagator (JacobiOperator.jacobiOperator a b) (-s)
          (momentumOperator a
            (schrodingerPropagator (JacobiOperator.jacobiOperator a b) s ϕ)) := by
  rw [heisenbergMomentumIntegral_def, ContinuousLinearMap.intervalIntegral_apply
    ((continuous_heisenbergIntegrand _ _).intervalIntegrable 0 t)]
  rfl

private lemma conj_schrodingerPropagator_sub_eq_integral (J B : L2Z →L[ℂ] L2Z) (t : ℝ) :
    schrodingerPropagator J (-t) ∘L (B ∘L schrodingerPropagator J t) - B =
      ∫ s in (0 : ℝ)..t,
        schrodingerPropagator J (-s) ∘L
          ((Complex.I • (J ∘L B - B ∘L J)) ∘L schrodingerPropagator J s) := by
  let g : ℝ → L2Z →L[ℂ] L2Z := fun s ↦
    schrodingerPropagator J (-s) ∘L (B ∘L schrodingerPropagator J s)
  let g' : ℝ → L2Z →L[ℂ] L2Z := fun s ↦
    schrodingerPropagator J (-s) ∘L
      ((Complex.I • (J ∘L B - B ∘L J)) ∘L schrodingerPropagator J s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g (g' s) s := by
    intro s _
    have hd_neg : HasDerivAt (fun u : ℝ ↦ schrodingerPropagator J (-u))
        (Complex.I • (schrodingerPropagator J (-s) ∘L J)) s := by
      have h1 := HasDerivAt.scomp s (hasDerivAt_schrodingerPropagator J (-s)) (hasDerivAt_neg s)
      rw [schrodingerPropagator_comm J (-s)] at h1
      simpa [Function.comp_def] using h1
    have hd_right : HasDerivAt (fun u : ℝ ↦ B ∘L schrodingerPropagator J u)
        (B ∘L (-(Complex.I • (J ∘L schrodingerPropagator J s)))) s := by
      simpa using hasDerivAt_compL (hasDerivAt_const s B) (hasDerivAt_schrodingerPropagator J s)
    refine (hasDerivAt_compL hd_neg hd_right).congr_deriv ?_
    ext ψ n
    simp only [g', add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply, sub_apply,
      map_neg, map_smul, map_sub, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_heisenbergIntegrand J (Complex.I • (J ∘L B - B ∘L J))).intervalIntegrable 0 t)
  have hg_0 : g 0 = B := by simp [g]
  rw [hg_0] at hftc
  exact hftc.symm

private def clampedPosSeq (N : ℕ) : LInftyReal :=
  ⟨fun n : ℤ ↦ ((max (-(N : ℤ)) (min (N : ℤ) n) : ℤ) : ℝ), by
    refine memℓp_infty_iff.mpr ⟨(N : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    simp only [Real.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast (le_max_left (-(N : ℤ)) (min (N : ℤ) n)),
      by exact_mod_cast (max_le (by omega) (min_le_left (N : ℤ) n))⟩⟩

private lemma clampedPosSeq_apply (N : ℕ) (n : ℤ) :
    clampedPosSeq N n = ((max (-(N : ℤ)) (min (N : ℤ) n) : ℤ) : ℝ) := rfl

private lemma clampedPosSeq_eq_of_abs_le {N : ℕ} {n : ℤ} (h1 : -(N : ℤ) ≤ n) (h2 : n ≤ (N : ℤ)) :
    clampedPosSeq N n = (n : ℝ) := by
  rw [clampedPosSeq_apply, show max (-(N : ℤ)) (min (N : ℤ) n) = n by omega]

private lemma clampedPosSeq_succ_sub (N : ℕ) (n : ℤ) :
    clampedPosSeq N (n + 1) - clampedPosSeq N n =
      if -(N : ℤ) ≤ n ∧ n < (N : ℤ) then 1 else 0 := by
  rw [clampedPosSeq_apply, clampedPosSeq_apply]
  split_ifs with h
  · exact_mod_cast (show max (-(N : ℤ)) (min (N : ℤ) (n + 1)) -
      max (-(N : ℤ)) (min (N : ℤ) n) = 1 by omega)
  · exact_mod_cast (show max (-(N : ℤ)) (min (N : ℤ) (n + 1)) -
      max (-(N : ℤ)) (min (N : ℤ) n) = 0 by omega)

private lemma abs_clampedPosSeq_sub_le (N : ℕ) (n : ℤ) :
    |clampedPosSeq N n - (n : ℝ)| ≤ |(n : ℝ)| := by
  rw [clampedPosSeq_apply]
  rcases le_or_gt n (-(N : ℤ)) with hlo | hlo
  · rw [show max (-(N : ℤ)) (min (N : ℤ) n) = -(N : ℤ) by omega, Int.cast_neg, Int.cast_natCast]
    have hn_neg : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
    have hN_le : (n : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hlo
    rw [abs_of_nonpos hn_neg, abs_of_nonneg (by linarith)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  · rcases le_or_gt n (N : ℤ) with hhi | hhi
    · rw [show max (-(N : ℤ)) (min (N : ℤ) n) = n by omega, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [show max (-(N : ℤ)) (min (N : ℤ) n) = (N : ℤ) by omega, Int.cast_natCast]
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
      have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi.le
      rw [abs_of_nonneg hn_pos, abs_of_nonpos (by linarith)]
      linarith [Nat.cast_nonneg (α := ℝ) N]

private def clampedHopSeq (a : LInftyReal) (N : ℕ) : LInftyReal :=
  ⟨fun n : ℤ ↦ a n * (clampedPosSeq N (n + 1) - clampedPosSeq N n), by
    refine memℓp_infty_iff.mpr ⟨‖a‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    have ha : |a n| ≤ ‖a‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a n
    rw [Real.norm_eq_abs, abs_mul, clampedPosSeq_succ_sub]
    split_ifs <;> simp [ha]⟩

private lemma clampedHopSeq_apply (a : LInftyReal) (N : ℕ) (n : ℤ) :
    clampedHopSeq a N n = a n * (clampedPosSeq N (n + 1) - clampedPosSeq N n) := rfl

private lemma norm_clampedHopSeq_le (a : LInftyReal) (N : ℕ) :
    ‖clampedHopSeq a N‖ ≤ ‖a‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg a) fun n ↦ ?_
  rw [Real.norm_eq_abs, clampedHopSeq_apply, abs_mul, clampedPosSeq_succ_sub]
  have ha : |a n| ≤ ‖a‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a n
  split_ifs <;> simp [ha]

private lemma commutator_clampedPosSeq (a b : LInftyReal) (N : ℕ) :
    Complex.I • (JacobiOperator.jacobiOperator a b ∘L diagMulL2 (clampedPosSeq N) -
        diagMulL2 (clampedPosSeq N) ∘L JacobiOperator.jacobiOperator a b) =
      momentumOperator (clampedHopSeq a N) := by
  ext ψ n
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, lp.coeFn_smul, lp.coeFn_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, JacobiOperator.jacobiOperator_apply, diagMulL2_apply,
    momentumOperator_apply, clampedHopSeq_apply, Complex.ofReal_mul, Complex.ofReal_sub,
    sub_add_cancel]
  ring

private lemma tendsto_l2_of_eventually_eq_and_le {u : ℕ → L2Z} {v : L2Z} {g : ℤ → ℝ}
    (hg : Summable g)
    (hvanish : ∀ (N : ℕ) (n : ℤ),
      n ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) → u N n = v n)
    (hbound : ∀ (N : ℕ) (n : ℤ), ‖u N n - v n‖ ^ 2 ≤ g n) :
    Tendsto u atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun N : ℕ ↦ ∑' n : ℤ, ‖(u N - v) n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := fun N n ↦ ‖(u N - v) n‖ ^ 2) (g := fun _ ↦ (0 : ℝ)) hg
      (fun n ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop (n.natAbs + 1)] with N hN
        rw [lp.coeFn_sub, Pi.sub_apply, hvanish N n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          sub_self, norm_zero, sq, zero_mul])
      (Filter.Eventually.of_forall fun N n ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), lp.coeFn_sub, Pi.sub_apply]
        exact hbound N n)
  have hsq : Tendsto (fun N : ℕ ↦ ‖u N - v‖ ^ 2) atTop (𝓝 0) :=
    h0.congr fun N ↦ (l2_norm_sq_eq_tsum (u N - v)).2.symm
  have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hcomp
  exact hcomp.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_clampedPos_apply {ϕ : L2Z} (hϕ : inPositionDomain ϕ) :
    Tendsto (fun N : ℕ ↦ diagMulL2 (clampedPosSeq N) ϕ) atTop (𝓝 (positionOp ϕ hϕ)) := by
  refine tendsto_l2_of_eventually_eq_and_le (l2_norm_sq_eq_tsum (positionOp ϕ hϕ)).1 ?_ ?_
  · intro N n hn
    simp only [Finset.mem_Icc] at hn
    rw [diagMulL2_apply, positionOp_apply, clampedPosSeq_eq_of_abs_le hn.1 (by omega),
      Complex.ofReal_intCast]
  · intro N n
    rw [diagMulL2_apply, positionOp_apply, ← sub_mul, norm_mul, norm_mul]
    have hle : ‖(clampedPosSeq N n : ℂ) - (n : ℂ)‖ ≤ ‖(n : ℂ)‖ := by
      simpa [← Complex.ofReal_intCast, ← Complex.ofReal_sub] using abs_clampedPosSeq_sub_le N n
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) 2

private lemma tendsto_diagMulL2_clampedHopSeq (a : LInftyReal) (ψ : L2Z) :
    Tendsto (fun N : ℕ ↦ diagMulL2 (clampedHopSeq a N) ψ) atTop (𝓝 (diagMulL2 a ψ)) := by
  refine tendsto_l2_of_eventually_eq_and_le (l2_norm_sq_eq_tsum (diagMulL2 a ψ)).1 ?_ ?_
  · intro N n hn
    simp only [Finset.mem_Icc] at hn
    rw [diagMulL2_apply, diagMulL2_apply, clampedHopSeq_apply, clampedPosSeq_succ_sub,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn.1, by omega⟩ h, mul_one]
  · intro N n
    rw [diagMulL2_apply, diagMulL2_apply, ← sub_mul, norm_mul, norm_mul]
    have hle : ‖(clampedHopSeq a N n : ℂ) - (a n : ℂ)‖ ≤ ‖(a n : ℂ)‖ := by
      have hreal : |clampedHopSeq a N n - a n| ≤ |a n| := by
        rw [clampedHopSeq_apply, clampedPosSeq_succ_sub]
        split_ifs <;> simp
      simpa [← Complex.ofReal_sub] using hreal
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) 2

private lemma tendsto_momentumOperator_clampedHopSeq (a : LInftyReal) (ψ : L2Z) :
    Tendsto (fun N : ℕ ↦ momentumOperator (clampedHopSeq a N) ψ)
      atTop (𝓝 (momentumOperator a ψ)) := by
  let S := JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
  let Sinv := JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  have hrep : ∀ c : LInftyReal,
      momentumOperator c ψ = Complex.I • (diagMulL2 c (S ψ) - Sinv (diagMulL2 c ψ)) := by
    intro c
    ext n
    simp only [momentumOperator_apply, S, Sinv, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, diagMulL2_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, JacobiOperator.bilateralShift_apply,
      JacobiOperator.bilateralShift_symm_apply]
  simp_rw [hrep]
  exact ((tendsto_diagMulL2_clampedHopSeq a (S ψ)).sub
    (Sinv.continuous.tendsto _ |>.comp (tendsto_diagMulL2_clampedHopSeq a ψ))).const_smul Complex.I

private lemma schrodingerPropagator_position_core (a b : LInftyReal) (t : ℝ) {ϕ : L2Z}
    (hϕ : inPositionDomain ϕ) (n : ℤ) :
    (n : ℂ) * schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ n =
      schrodingerPropagator (JacobiOperator.jacobiOperator a b) t
        (positionOp ϕ hϕ + heisenbergMomentumIntegral a b t ϕ) n := by
  let J := JacobiOperator.jacobiOperator a b
  have hJ : IsSelfAdjoint J := JacobiOperator.isSelfAdjoint_jacobiOperator a b
  let F : ℕ → ℝ → L2Z := fun N s ↦
    schrodingerPropagator J (-s)
      (momentumOperator (clampedHopSeq a N) (schrodingerPropagator J s ϕ))
  have hF_cont : ∀ N : ℕ, Continuous (F N) := fun N ↦ by
    let ev : (L2Z →L[ℂ] L2Z) →L[ℝ] L2Z := (ContinuousLinearMap.apply ℂ L2Z ϕ).restrictScalars ℝ
    exact ev.continuous.comp
      (continuous_heisenbergIntegrand J (momentumOperator (clampedHopSeq a N)))
  have hint_conv : Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..t, F N s)
      atTop (𝓝 (heisenbergMomentumIntegral a b t ϕ)) := by
    rw [heisenbergMomentumIntegral_apply]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ 2 * ‖a‖ * ‖ϕ‖)
      (Filter.Eventually.of_forall fun N ↦ (hF_cont N).aestronglyMeasurable) ?_
      intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun s _ ↦ ?_
      dsimp only [F]
      rw [norm_schrodingerPropagator_apply hJ (-s)]
      calc ‖momentumOperator (clampedHopSeq a N) (schrodingerPropagator J s ϕ)‖
          ≤ ‖momentumOperator (clampedHopSeq a N)‖ * ‖schrodingerPropagator J s ϕ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖momentumOperator (clampedHopSeq a N)‖ * ‖ϕ‖ := by
            rw [norm_schrodingerPropagator_apply hJ s ϕ]
        _ ≤ (2 * ‖clampedHopSeq a N‖) * ‖ϕ‖ :=
            mul_le_mul_of_nonneg_right (norm_momentumOperator_le _) (norm_nonneg _)
        _ ≤ 2 * ‖a‖ * ‖ϕ‖ := by gcongr; exact norm_clampedHopSeq_le a N
    · exact Filter.Eventually.of_forall fun s _ ↦
        (schrodingerPropagator J (-s)).continuous.tendsto _ |>.comp
          (tendsto_momentumOperator_clampedHopSeq a (schrodingerPropagator J s ϕ))
  have hduhamel_N : ∀ N : ℕ,
      diagMulL2 (clampedPosSeq N) (schrodingerPropagator J t ϕ) =
        schrodingerPropagator J t
          (diagMulL2 (clampedPosSeq N) ϕ + ∫ s in (0 : ℝ)..t, F N s) := by
    intro N
    have h1 := congr_arg (fun L : L2Z →L[ℂ] L2Z ↦ L ϕ)
      (conj_schrodingerPropagator_sub_eq_integral
        (JacobiOperator.jacobiOperator a b) (diagMulL2 (clampedPosSeq N)) t)
    have hint_N : IntervalIntegrable _ volume 0 t :=
      (continuous_heisenbergIntegrand J
        (momentumOperator (clampedHopSeq a N))).intervalIntegrable 0 t
    rw [commutator_clampedPosSeq a b N, ContinuousLinearMap.intervalIntegral_apply hint_N] at h1
    simp only [sub_apply, ContinuousLinearMap.comp_apply] at h1
    have h3 := congr_arg (schrodingerPropagator J t) (sub_eq_iff_eq_add'.mp h1)
    rwa [← ContinuousLinearMap.comp_apply, comp_schrodingerPropagator_neg J t,
      ContinuousLinearMap.id_apply] at h3
  have hlhs_conv : Tendsto (fun N : ℕ ↦
      diagMulL2 (clampedPosSeq N) (schrodingerPropagator J t ϕ))
      atTop (𝓝 (schrodingerPropagator J t
        (positionOp ϕ hϕ + heisenbergMomentumIntegral a b t ϕ))) :=
    (((schrodingerPropagator J t).continuous.tendsto _).comp
      ((tendsto_clampedPos_apply hϕ).add hint_conv)).congr fun N ↦ (hduhamel_N N).symm
  have hcoord_cont : Continuous (fun w : L2Z ↦ w n) :=
    continuous_iff_continuousAt.mpr fun w ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun w' hw' ↦ by
        calc dist (w' n) (w n) = ‖(w' - w) n‖ := by rw [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply]
          _ ≤ ‖w' - w‖ := lp.norm_apply_le_norm (by norm_num) (w' - w) n
          _ < ε := by rwa [← dist_eq_norm]⟩
  have hpt_const : Tendsto (fun N : ℕ ↦
      diagMulL2 (clampedPosSeq N) (schrodingerPropagator J t ϕ) n)
      atTop (𝓝 ((n : ℂ) * schrodingerPropagator J t ϕ n)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN
    rw [diagMulL2_apply, clampedPosSeq_eq_of_abs_le (by omega) (by omega), Complex.ofReal_intCast]
  exact tendsto_nhds_unique hpt_const ((hcoord_cont.tendsto _).comp hlhs_conv)

/-- Unitary Schrödinger time evolution generated by a bounded Jacobi operator preserves the
position domain $\mathfrak{D}(X)$. -/
theorem inPositionDomain_schrodingerPropagator (a b : LInftyReal) (t : ℝ) {ϕ : L2Z}
    (hϕ : inPositionDomain ϕ) :
    inPositionDomain (schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ) := by
  rw [inPositionDomain_iff]
  have heq : (fun n : ℤ ↦
      (n : ℂ) * schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ n) =
      (schrodingerPropagator (JacobiOperator.jacobiOperator a b) t
        (positionOp ϕ hϕ + heisenbergMomentumIntegral a b t ϕ) : ℤ → ℂ) :=
    funext (schrodingerPropagator_position_core a b t hϕ)
  rw [heq]
  exact (schrodingerPropagator (JacobiOperator.jacobiOperator a b) t
    (positionOp ϕ hϕ + heisenbergMomentumIntegral a b t ϕ)).2

/-- Heisenberg-evolved position operator $X_{\mathfrak{J}_{a,b}}(t)\phi =
e^{it\mathfrak{J}_{a,b}} X e^{-it\mathfrak{J}_{a,b}} \phi$ on $\mathfrak{D}(X)$. -/
@[nolint defsWithUnderscore]
def heisenbergPosition (a b : LInftyReal) (t : ℝ) (ϕ : L2Z) (hϕ : inPositionDomain ϕ) : L2Z :=
  schrodingerPropagator (JacobiOperator.jacobiOperator a b) (-t)
    (positionOp (schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ)
      (inPositionDomain_schrodingerPropagator a b t hϕ))

/-- Definitional formula for `heisenbergPosition`. -/
lemma heisenbergPosition_def (a b : LInftyReal) (t : ℝ) (ϕ : L2Z) (hϕ : inPositionDomain ϕ) :
    heisenbergPosition a b t ϕ hϕ =
      schrodingerPropagator (JacobiOperator.jacobiOperator a b) (-t)
        (positionOp (schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ)
          (inPositionDomain_schrodingerPropagator a b t hϕ)) := by
  rfl

/-- Unitarity of $e^{it\mathfrak{J}_{a,b}}$ gives $\|X_{\mathfrak{J}}(t)\phi\| =
\|X e^{-it\mathfrak{J}}\phi\|$. -/
@[simp]
theorem norm_heisenbergPosition_eq (a b : LInftyReal) (t : ℝ) (ϕ : L2Z)
    (hϕ : inPositionDomain ϕ) :
    ‖heisenbergPosition a b t ϕ hϕ‖ =
      ‖positionOp (schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ)
        (inPositionDomain_schrodingerPropagator a b t hϕ)‖ :=
  norm_schrodingerPropagator_apply (JacobiOperator.isSelfAdjoint_jacobiOperator a b) (-t) _

/-- Duhamel commutator identity $X_{\mathfrak{J}}(t)\phi = X\phi +
\int_0^t e^{is\mathfrak{J}} A_a e^{-is\mathfrak{J}}\phi\,ds$. -/
theorem heisenbergPosition_eq_add_integral (a b : LInftyReal) (t : ℝ) {ϕ : L2Z}
    (hϕ : inPositionDomain ϕ) :
    heisenbergPosition a b t ϕ hϕ = positionOp ϕ hϕ + heisenbergMomentumIntegral a b t ϕ := by
  let J := JacobiOperator.jacobiOperator a b
  have hpos_eq : positionOp (schrodingerPropagator J t ϕ)
      (inPositionDomain_schrodingerPropagator a b t hϕ) =
      schrodingerPropagator J t (positionOp ϕ hϕ + heisenbergMomentumIntegral a b t ϕ) := by
    ext n
    rw [positionOp_apply]
    exact schrodingerPropagator_position_core a b t hϕ n
  rw [heisenbergPosition_def, hpos_eq, ← ContinuousLinearMap.comp_apply,
    schrodingerPropagator_neg_comp J t, ContinuousLinearMap.id_apply]

/-! ### Section 3: Strong Ballistic Transport & Perturbation Bounds -/

/-- Strong ballistic transport for a Jacobi coefficient pair `(a, b)`: there exists a bounded
self-adjoint operator $Q$ with $\ker(Q) \cap \ell^1(\mathbb{Z}) = \{0\}$ such that
$\lim_{t \to \infty} t^{-1} X_{\mathfrak{J}_{a,b}}(t)\phi = Q\phi$ in $\ell^2(\mathbb{Z})$ for
every $\phi \in \mathfrak{D}(X)$. -/
@[nolint defsWithUnderscore]
def IsStrongBallistic (a b : LInftyReal) : Prop :=
  ∃ Q : L2Z →L[ℂ] L2Z, IsSelfAdjoint Q ∧
    (∀ ϕ : L2Z, Memℓp (ϕ : ℤ → ℂ) 1 → Q ϕ = 0 → ϕ = 0) ∧
    ∀ (ϕ : L2Z) (hϕ : inPositionDomain ϕ),
      Tendsto (fun t : ℝ ↦ (t⁻¹ : ℝ) • heisenbergPosition a b t ϕ hϕ) atTop (𝓝 (Q ϕ))

@[simp]
lemma isStrongBallistic_iff (a b : LInftyReal) :
    IsStrongBallistic a b ↔
      ∃ Q : L2Z →L[ℂ] L2Z, IsSelfAdjoint Q ∧
        (∀ ϕ : L2Z, Memℓp (ϕ : ℤ → ℂ) 1 → Q ϕ = 0 → ϕ = 0) ∧
        ∀ (ϕ : L2Z) (hϕ : inPositionDomain ϕ),
          Tendsto (fun t : ℝ ↦ (t⁻¹ : ℝ) • heisenbergPosition a b t ϕ hϕ) atTop (𝓝 (Q ϕ)) := by
  rfl

/-- Duhamel perturbation bound $\|e^{-isT_1} - e^{-isT_2}\| \le |s| \|T_1 - T_2\|$ for bounded
self-adjoint operators $T_1, T_2$ on $\ell^2(\mathbb{Z})$. -/
theorem norm_schrodingerPropagator_sub_le {T₁ T₂ : L2Z →L[ℂ] L2Z}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) (s : ℝ) :
    ‖schrodingerPropagator T₁ s - schrodingerPropagator T₂ s‖ ≤ |s| * ‖T₁ - T₂‖ := by
  let F : ℝ → L2Z →L[ℂ] L2Z := fun u ↦
    schrodingerPropagator T₁ u ∘L schrodingerPropagator T₂ (s - u)
  let F' : ℝ → L2Z →L[ℂ] L2Z := fun u ↦
    -(Complex.I • (schrodingerPropagator T₁ u ∘L
      ((T₁ - T₂) ∘L schrodingerPropagator T₂ (s - u))))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt F (F' u) u := by
    intro u _
    have hd₁ : HasDerivAt (schrodingerPropagator T₁)
        (-(Complex.I • (schrodingerPropagator T₁ u ∘L T₁))) u := by
      have h := hasDerivAt_schrodingerPropagator T₁ u
      rwa [schrodingerPropagator_comm T₁ u] at h
    have hd₂ : HasDerivAt (fun v : ℝ ↦ schrodingerPropagator T₂ (s - v))
        (Complex.I • (T₂ ∘L schrodingerPropagator T₂ (s - u))) u := by
      have hsub := ((hasDerivAt_const u s).sub (hasDerivAt_id u)).congr_deriv
        (by ring : (0 : ℝ) - 1 = -1)
      simpa [Function.comp_def] using
        HasDerivAt.scomp u (hasDerivAt_schrodingerPropagator T₂ (s - u)) hsub
    refine (hasDerivAt_compL hd₁ hd₂).congr_deriv ?_
    ext ψ n
    simp only [F', add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply, sub_apply,
      map_smul, map_sub, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcont : Continuous F' := by
    have hc₂ : Continuous (fun u : ℝ ↦ (T₁ - T₂) ∘L schrodingerPropagator T₂ (s - u)) :=
      isBoundedBilinearMap_compL.continuous.comp
        (continuous_const.prodMk
          ((continuous_schrodingerPropagator T₂).comp (continuous_const.sub continuous_id)))
    exact (isBoundedBilinearMap_compL.continuous.comp
      ((continuous_schrodingerPropagator T₁).prodMk hc₂)).const_smul Complex.I |>.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 s)
  have hFs : F s = schrodingerPropagator T₁ s := by simp [F]
  have hF0 : F 0 = schrodingerPropagator T₂ s := by simp [F]
  rw [hFs, hF0] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) s, ‖F' u‖ ≤ ‖T₁ - T₂‖ := by
    intro u _
    dsimp only [F']
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    calc ‖schrodingerPropagator T₁ u ∘L ((T₁ - T₂) ∘L schrodingerPropagator T₂ (s - u))‖
        ≤ ‖schrodingerPropagator T₁ u‖ *
            (‖T₁ - T₂‖ * ‖schrodingerPropagator T₂ (s - u)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖T₁ - T₂‖ * 1) :=
          mul_le_mul (norm_schrodingerPropagator_le hT₁ u)
            (mul_le_mul_of_nonneg_left (norm_schrodingerPropagator_le hT₂ (s - u)) (norm_nonneg _))
            (by positivity) zero_le_one
      _ = ‖T₁ - T₂‖ := by ring
  calc ‖∫ u in (0 : ℝ)..s, F' u‖
      ≤ ‖T₁ - T₂‖ * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = |s| * ‖T₁ - T₂‖ := by rw [sub_zero, mul_comm]

private lemma norm_hopping_le_of_isRBounded {R : ℝ} {a b : LInftyReal}
    (hR : isRBounded R a b) : ‖a‖ ≤ R := by
  obtain ⟨hR_pos, hR_bd⟩ := (isRBounded_iff R a b).mp hR
  refine lp.norm_le_of_forall_le hR_pos.le fun n ↦ ?_
  obtain ⟨ha_lo, ha_hi, _⟩ := hR_bd n
  rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (div_pos zero_lt_one hR_pos) ha_lo)]
  exact ha_hi

private lemma norm_momentumOperator_sub_le_jacobi (a₁ b₁ a₂ b₂ : LInftyReal) :
    ‖momentumOperator a₁ - momentumOperator a₂‖ ≤
      2 * ‖JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂‖ := by
  rw [momentumOperator_sub]
  refine (norm_momentumOperator_le (a₁ - a₂)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ ?_
  simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
    (le_max_left _ _).trans (norm_sub_coeff_le_norm_jacobiOperator_sub a₁ b₁ a₂ b₂ n)

/-- Perturbation estimate for the time-averaged Heisenberg momentum integral
(`[Fil2017, Theorem A.1]`). -/
theorem norm_heisenbergMomentumIntegral_sub_le {R : ℝ} {a₁ b₁ a₂ b₂ : LInftyReal}
    (hR₁ : isRBounded R a₁ b₁) (hR₂ : isRBounded R a₂ b₂) {t : ℝ} (ht : 1 ≤ t) :
    ‖(t⁻¹ : ℝ) • (heisenbergMomentumIntegral a₁ b₁ t - heisenbergMomentumIntegral a₂ b₂ t)‖ ≤
      2 * (R + 1) * t *
        ‖JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂‖ := by
  let J₁ := JacobiOperator.jacobiOperator a₁ b₁
  let J₂ := JacobiOperator.jacobiOperator a₂ b₂
  have hJ₁ : IsSelfAdjoint J₁ := JacobiOperator.isSelfAdjoint_jacobiOperator a₁ b₁
  have hJ₂ : IsSelfAdjoint J₂ := JacobiOperator.isSelfAdjoint_jacobiOperator a₂ b₂
  let A₁ := momentumOperator a₁
  let A₂ := momentumOperator a₂
  have hA₁_le : ‖A₁‖ ≤ 2 * R :=
    (norm_momentumOperator_le a₁).trans (by linarith [norm_hopping_le_of_isRBounded hR₁])
  have hA₂_le : ‖A₂‖ ≤ 2 * R :=
    (norm_momentumOperator_le a₂).trans (by linarith [norm_hopping_le_of_isRBounded hR₂])
  have hR_pos : 0 < R := ((isRBounded_iff R a₁ b₁).mp hR₁).1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let I₁ : ℝ → L2Z →L[ℂ] L2Z := fun s ↦
    schrodingerPropagator J₁ (-s) ∘L (A₁ ∘L schrodingerPropagator J₁ s)
  let I₂ : ℝ → L2Z →L[ℂ] L2Z := fun s ↦
    schrodingerPropagator J₂ (-s) ∘L (A₂ ∘L schrodingerPropagator J₂ s)
  have hdiff_int : heisenbergMomentumIntegral a₁ b₁ t - heisenbergMomentumIntegral a₂ b₂ t =
      ∫ s in (0 : ℝ)..t, (I₁ s - I₂ s) :=
    (intervalIntegral.integral_sub
      ((continuous_heisenbergIntegrand J₁ A₁).intervalIntegrable 0 t)
      ((continuous_heisenbergIntegrand J₂ A₂).intervalIntegrable 0 t)).symm
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖I₁ s - I₂ s‖ ≤ (4 * R * s + 2) * ‖J₁ - J₂‖ := by
    intro s hs
    have hs_nonneg : 0 ≤ s := hs.1.le
    let T₁_s := (schrodingerPropagator J₁ (-s) - schrodingerPropagator J₂ (-s)) ∘L
      (A₁ ∘L schrodingerPropagator J₁ s)
    let T₂_s := schrodingerPropagator J₂ (-s) ∘L ((A₁ - A₂) ∘L schrodingerPropagator J₁ s)
    let T₃_s := schrodingerPropagator J₂ (-s) ∘L
      (A₂ ∘L (schrodingerPropagator J₁ s - schrodingerPropagator J₂ s))
    have hdecomp : I₁ s - I₂ s = T₁_s + T₂_s + T₃_s := by
      ext ψ n
      simp only [I₁, I₂, T₁_s, T₂_s, T₃_s, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        map_sub, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
      ring
    have hop3 : ∀ A B C : L2Z →L[ℂ] L2Z, ‖A ∘L (B ∘L C)‖ ≤ ‖A‖ * (‖B‖ * ‖C‖) := fun A B C ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    have hb₁ : ‖T₁_s‖ ≤ 2 * R * s * ‖J₁ - J₂‖ :=
      (hop3 _ _ _).trans <| (mul_le_mul (norm_schrodingerPropagator_sub_le hJ₁ hJ₂ (-s))
        (mul_le_mul hA₁_le (norm_schrodingerPropagator_le hJ₁ s) (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans_eq (by rw [abs_neg, abs_of_nonneg hs_nonneg]; ring)
    have hb₂ : ‖T₂_s‖ ≤ 2 * ‖J₁ - J₂‖ :=
      (hop3 _ _ _).trans <| (mul_le_mul (norm_schrodingerPropagator_le hJ₂ (-s))
        (mul_le_mul (norm_momentumOperator_sub_le_jacobi a₁ b₁ a₂ b₂)
          (norm_schrodingerPropagator_le hJ₁ s) (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one).trans_eq (by ring)
    have hb₃ : ‖T₃_s‖ ≤ 2 * R * s * ‖J₁ - J₂‖ :=
      (hop3 _ _ _).trans <| (mul_le_mul (norm_schrodingerPropagator_le hJ₂ (-s))
        (mul_le_mul hA₂_le (norm_schrodingerPropagator_sub_le hJ₁ hJ₂ s)
          (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one).trans_eq (by rw [abs_of_nonneg hs_nonneg]; ring)
    rw [hdecomp]
    linarith [norm_add_le (T₁_s + T₂_s) T₃_s, norm_add_le T₁_s T₂_s, hb₁, hb₂, hb₃]
  have hint_maj : IntervalIntegrable (fun s : ℝ ↦ (4 * R * s + 2) * ‖J₁ - J₂‖) volume 0 t :=
    (((continuous_const.mul continuous_id).add continuous_const).mul
      continuous_const).intervalIntegrable 0 t
  have hint_val : (∫ s in (0 : ℝ)..t, (4 * R * s + 2) * ‖J₁ - J₂‖) =
      (2 * R * t ^ 2 + 2 * t) * ‖J₁ - J₂‖ := by
    let P : ℝ → ℝ := fun s ↦ (2 * R * s ^ 2 + 2 * s) * ‖J₁ - J₂‖
    have hdP : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt P ((4 * R * s + 2) * ‖J₁ - J₂‖) s := fun s _ ↦
      ((((hasDerivAt_pow 2 s).congr_deriv (by ring : ((2 : ℕ) : ℝ) * s ^ (2 - 1) = 2 * s)).const_mul
        (2 * R)).add ((hasDerivAt_id s).const_mul 2)).congr_deriv
        (by ring : 2 * R * (2 * s) + 2 * 1 = 4 * R * s + 2) |>.mul_const ‖J₁ - J₂‖
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdP hint_maj
    simp only [P] at hftc
    linarith [hftc]
  have hnorm_int : ‖heisenbergMomentumIntegral a₁ b₁ t - heisenbergMomentumIntegral a₂ b₂ t‖ ≤
      (2 * R * t ^ 2 + 2 * t) * ‖J₁ - J₂‖ := by
    rw [hdiff_int, ← hint_val]
    exact intervalIntegral.norm_integral_le_of_norm_le ht_pos.le
      (Filter.Eventually.of_forall hpt) hint_maj
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
  calc t⁻¹ * ‖heisenbergMomentumIntegral a₁ b₁ t - heisenbergMomentumIntegral a₂ b₂ t‖
      ≤ t⁻¹ * ((2 * R * t ^ 2 + 2 * t) * ‖J₁ - J₂‖) :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr ht_pos.le)
    _ = (2 * R * t + 2) * ‖J₁ - J₂‖ := by field_simp [ht_pos.ne']
    _ ≤ 2 * (R + 1) * t * ‖J₁ - J₂‖ := by nlinarith [norm_nonneg (J₁ - J₂)]

private lemma norm_l2_le_norm_toL1 {ϕ : L2Z} (hϕ : inPositionDomain ϕ) :
    ‖ϕ‖ ≤ ‖toL1OfPositionDomain ϕ hϕ‖ := by
  let ϕ₁ := toL1OfPositionDomain ϕ hϕ
  obtain ⟨hsum_ϕ, h2⟩ := l2_norm_sq_eq_tsum ϕ
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) ϕ₁
  simp only [ENNReal.toReal_one, Real.rpow_one] at h1
  have hsum_ϕ₁ : Summable (fun n : ℤ ↦ ‖ϕ₁ n‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using ϕ₁.2.summable (by norm_num)
  have hsq : ‖ϕ‖ ^ 2 ≤ ‖ϕ₁‖ ^ 2 := by
    calc ‖ϕ‖ ^ 2 = ∑' n : ℤ, ‖ϕ n‖ ^ 2 := h2
      _ ≤ ∑' n : ℤ, ‖ϕ₁‖ * ‖ϕ₁ n‖ := by
          refine hsum_ϕ.tsum_le_tsum (fun n ↦ ?_) (hsum_ϕ₁.mul_left ‖ϕ₁‖)
          have hpt : ‖ϕ n‖ ≤ ‖ϕ₁‖ := by
            simpa only [ϕ₁, toL1OfPositionDomain_apply] using
              lp.norm_apply_le_norm one_ne_zero ϕ₁ n
          have heq : ‖ϕ₁ n‖ = ‖ϕ n‖ := by simp [ϕ₁]
          rw [sq, heq]
          exact mul_le_mul_of_nonneg_right hpt (norm_nonneg _)
      _ = ‖ϕ₁‖ * ∑' n : ℤ, ‖ϕ₁ n‖ := tsum_mul_left
      _ = ‖ϕ₁‖ ^ 2 := by rw [← h1, sq]
  nlinarith [norm_nonneg ϕ, norm_nonneg ϕ₁]

/-- Perturbation estimate for the Heisenberg-evolved position operator on $\mathfrak{D}(X)$
(Eq. (86), line 774; `[Fil2017, Theorem A.1]`). -/
theorem norm_heisenbergPosition_sub_le {R : ℝ} {a₁ b₁ a₂ b₂ : LInftyReal}
    (hR₁ : isRBounded R a₁ b₁) (hR₂ : isRBounded R a₂ b₂) {t : ℝ} (ht : 1 ≤ t) {ϕ : L2Z}
    (hϕ : inPositionDomain ϕ) :
    ‖(t⁻¹ : ℝ) • (heisenbergPosition a₁ b₁ t ϕ hϕ - heisenbergPosition a₂ b₂ t ϕ hϕ)‖ ≤
      2 * (R + 1) * t *
        ‖JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂‖ *
        ‖toL1OfPositionDomain ϕ hϕ‖ := by
  have hsmul : (t⁻¹ : ℝ) • (heisenbergPosition a₁ b₁ t ϕ hϕ - heisenbergPosition a₂ b₂ t ϕ hϕ) =
      ((t⁻¹ : ℝ) • (heisenbergMomentumIntegral a₁ b₁ t - heisenbergMomentumIntegral a₂ b₂ t)) ϕ :=
    by rw [heisenbergPosition_eq_add_integral, heisenbergPosition_eq_add_integral,
      add_sub_add_left_eq_sub, ← sub_apply, smul_apply]
  rw [hsmul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine mul_le_mul (norm_heisenbergMomentumIntegral_sub_le hR₁ hR₂ ht)
    (norm_l2_le_norm_toL1 hϕ) (norm_nonneg _) ?_
  have hpos : 0 < R := ((isRBounded_iff R a₁ b₁).mp hR₁).1
  positivity

/-! ### Section 4: Schwartz Moment Bounds & Quantum Transport Exponents -/

/-- Every discrete Schwartz state belongs to the position domain $\mathfrak{D}(X)$. -/
theorem inPositionDomain_of_inDiscreteSchwartz {ϕ : L2Z} (hϕ : inDiscreteSchwartz ϕ) :
    inPositionDomain ϕ := by
  rw [inPositionDomain_iff]
  have h1 : Memℓp (fun n : ℤ ↦ (n : ℂ) * ϕ n) 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    refine ((inDiscreteSchwartz_iff ϕ).mp hϕ 1 zero_lt_one).congr fun n ↦ ?_
    simp [ENNReal.toReal_one]
  exact h1.of_exponent_ge (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private lemma norm_diagMulL2_le' (c : LInftyReal) : ‖diagMulL2 c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun ψ ↦ ?_
  obtain ⟨hsum_c, h1⟩ := l2_norm_sq_eq_tsum (diagMulL2 c ψ)
  obtain ⟨hsum_ψ, h2⟩ := l2_norm_sq_eq_tsum ψ
  have hsq : ‖diagMulL2 c ψ‖ ^ 2 ≤ (‖c‖ * ‖ψ‖) ^ 2 := by
    calc ‖diagMulL2 c ψ‖ ^ 2 = ∑' n : ℤ, ‖diagMulL2 c ψ n‖ ^ 2 := h1
      _ ≤ ∑' n : ℤ, ‖c‖ ^ 2 * ‖ψ n‖ ^ 2 := by
          refine hsum_c.tsum_le_tsum (fun n ↦ ?_) (hsum_ψ.mul_left (‖c‖ ^ 2))
          rw [diagMulL2_apply, norm_mul, mul_pow]
          have hc : ‖(c n : ℂ)‖ ≤ ‖c‖ := by
            simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero c n
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)
      _ = ‖c‖ ^ 2 * ∑' n : ℤ, ‖ψ n‖ ^ 2 := tsum_mul_left
      _ = (‖c‖ * ‖ψ‖) ^ 2 := by rw [← h2, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg c) (norm_nonneg ψ))).mp hsq

private lemma summable_init_even_moment {ϕ : L2Z} (hϕ : inDiscreteSchwartz ϕ) (k : ℕ) :
    Summable (fun n : ℤ ↦ (|(n : ℝ)| + 1) ^ (2 * k) * ‖ϕ n‖ ^ 2) := by
  obtain ⟨hsum_l2, _⟩ := l2_norm_sq_eq_tsum ϕ
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hsum_l2
  · have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    have hsch := ((inDiscreteSchwartz_iff ϕ).mp hϕ ((2 * k : ℕ) : ℝ) hk_pos).congr fun n ↦ by
      rw [Real.rpow_natCast]
    have hdom : Summable (fun n : ℤ ↦
        (2 : ℝ) ^ (2 * k) * (‖ϕ‖ * (|(n : ℝ)| ^ (2 * k) * ‖ϕ n‖) + ‖ϕ n‖ ^ 2)) :=
      ((hsch.mul_left ‖ϕ‖).add hsum_l2).mul_left ((2 : ℝ) ^ (2 * k))
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
    have hpow : (|(n : ℝ)| + 1) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) * (|(n : ℝ)| ^ (2 * k) + 1) := by
      rcases le_total |(n : ℝ)| 1 with hle | hge
      · calc (|(n : ℝ)| + 1) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ (2 : ℝ) ^ (2 * k) * (|(n : ℝ)| ^ (2 * k) + 1) := by
              nlinarith [pow_nonneg (abs_nonneg (n : ℝ)) (2 * k)]
      · calc (|(n : ℝ)| + 1) ^ (2 * k) ≤ (2 * |(n : ℝ)|) ^ (2 * k) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = (2 : ℝ) ^ (2 * k) * |(n : ℝ)| ^ (2 * k) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ (2 * k) * (|(n : ℝ)| ^ (2 * k) + 1) := by nlinarith
    have hpt : ‖ϕ n‖ ≤ ‖ϕ‖ := lp.norm_apply_le_norm (by norm_num) ϕ n
    have hterm : (|(n : ℝ)| ^ (2 * k) * ‖ϕ n‖) * ‖ϕ n‖ ≤
        ‖ϕ‖ * (|(n : ℝ)| ^ (2 * k) * ‖ϕ n‖) := by
      rw [mul_comm ‖ϕ‖]
      exact mul_le_mul_of_nonneg_left hpt (by positivity)
    calc (|(n : ℝ)| + 1) ^ (2 * k) * ‖ϕ n‖ ^ 2
        ≤ ((2 : ℝ) ^ (2 * k) * (|(n : ℝ)| ^ (2 * k) + 1)) * ‖ϕ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (2 : ℝ) ^ (2 * k) * ((|(n : ℝ)| ^ (2 * k) * ‖ϕ n‖) * ‖ϕ n‖ + ‖ϕ n‖ ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (2 * k) * (‖ϕ‖ * (|(n : ℝ)| ^ (2 * k) * ‖ϕ n‖) + ‖ϕ n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm le_rfl) h2pos.le

private def truncBase (N : ℕ) (n : ℤ) : ℝ := min (N : ℝ) |(n : ℝ)| + 1

private lemma one_le_truncBase (N : ℕ) (n : ℤ) : 1 ≤ truncBase N n := by
  simp only [truncBase]; linarith [le_min (Nat.cast_nonneg N) (abs_nonneg (n : ℝ))]

private lemma truncBase_le_nat (N : ℕ) (n : ℤ) : truncBase N n ≤ (N : ℝ) + 1 := by
  simp only [truncBase]; linarith [min_le_left (N : ℝ) |(n : ℝ)|]

private lemma truncBase_le_abs (N : ℕ) (n : ℤ) : truncBase N n ≤ |(n : ℝ)| + 1 := by
  simp only [truncBase]; linarith [min_le_right (N : ℝ) |(n : ℝ)|]

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · rw [min_eq_right hx, min_eq_right hy]

private lemma abs_truncBase_sub_le (N : ℕ) (m n : ℤ) :
    |truncBase N m - truncBase N n| ≤ |(m : ℝ) - (n : ℝ)| := by
  simp only [truncBase, add_sub_add_right_eq_sub]
  exact (abs_min_sub_min_le (N : ℝ) |(m : ℝ)| |(n : ℝ)|).trans
    (abs_abs_sub_abs_le_abs_sub (m : ℝ) (n : ℝ))

private lemma abs_pow_sub_pow_le {u v : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v) (hdiff : |u - v| ≤ 1)
    (k : ℕ) :
    |u ^ (k + 1) - v ^ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * u ^ k := by
  induction k with
  | zero => simpa using hdiff
  | succ k ih =>
    have hv_le : v ≤ 2 * u := by linarith [(abs_le.mp hdiff).1]
    have hv_pow : v ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * u ^ (k + 1) :=
      (pow_le_pow_left₀ hv hv_le _).trans_eq (mul_pow 2 u (k + 1))
    have hid : u ^ (k + 2) - v ^ (k + 2) =
        u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1) := by ring
    rw [hid]
    calc |u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1)|
        ≤ |u * (u ^ (k + 1) - v ^ (k + 1))| + |(u - v) * v ^ (k + 1)| := abs_add_le _ _
      _ = u * |u ^ (k + 1) - v ^ (k + 1)| + |u - v| * v ^ (k + 1) := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_nonneg (pow_nonneg hv _)]
      _ ≤ u * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * u ^ k) +
            1 * ((2 : ℝ) ^ (k + 1) * u ^ (k + 1)) := by gcongr
      _ = (((k + 1 : ℕ) : ℝ) + 2) * ((2 : ℝ) ^ k * u ^ (k + 1)) := by ring
      _ ≤ (2 * ((k + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ k * u ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      _ = ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * u ^ (k + 1) := by ring

private def truncWeightSeq (N k : ℕ) : LInftyReal :=
  ⟨fun n : ℤ ↦ truncBase N n ^ k, by
    refine memℓp_infty_iff.mpr ⟨((N : ℝ) + 1) ^ k, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    have h0 : 0 ≤ truncBase N n := by linarith [one_le_truncBase N n]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
    exact pow_le_pow_left₀ h0 (truncBase_le_nat N n) k⟩

private lemma truncWeightSeq_apply (N k : ℕ) (n : ℤ) :
    truncWeightSeq N k n = truncBase N n ^ k := rfl

private lemma truncDiffRatio_le (a : LInftyReal) (N k : ℕ) {m n i : ℤ}
    (hmn : |(m : ℝ) - (n : ℝ)| ≤ 1) :
    |a i * ((truncBase N m ^ (k + 1) - truncBase N n ^ (k + 1)) / truncBase N m ^ k)| ≤
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * ‖a‖ := by
  have hu := one_le_truncBase N m
  have hv : 0 ≤ truncBase N n := by linarith [one_le_truncBase N n]
  have hpos : 0 < truncBase N m ^ k := pow_pos (lt_of_lt_of_le zero_lt_one hu) k
  have hpow := abs_pow_sub_pow_le hu hv ((abs_truncBase_sub_le N m n).trans hmn) k
  have hdiv : |(truncBase N m ^ (k + 1) - truncBase N n ^ (k + 1)) / truncBase N m ^ k| ≤
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr hpow
  have ha : |a i| ≤ ‖a‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a i
  rw [abs_mul]
  calc |a i| * |(truncBase N m ^ (k + 1) - truncBase N n ^ (k + 1)) / truncBase N m ^ k|
      ≤ ‖a‖ * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) :=
        mul_le_mul ha hdiv (abs_nonneg _) (norm_nonneg a)
    _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * ‖a‖ := by ring

private lemma commutator_truncWeight_norm_le (a b : LInftyReal) (N k : ℕ) (ψ : L2Z) :
    ‖(JacobiOperator.jacobiOperator a b ∘L diagMulL2 (truncWeightSeq N (k + 1)) -
        diagMulL2 (truncWeightSeq N (k + 1)) ∘L JacobiOperator.jacobiOperator a b) ψ‖ ≤
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * ‖a‖ * ‖diagMulL2 (truncWeightSeq N k) ψ‖ := by
  let M : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * ‖a‖
  have hstep_plus : ∀ n : ℤ,
      |a n * ((truncBase N (n + 1) ^ (k + 1) - truncBase N n ^ (k + 1)) /
        truncBase N (n + 1) ^ k)| ≤ M := fun n ↦
    truncDiffRatio_le a N k (by rw [Int.cast_add, Int.cast_one, add_sub_cancel_left, abs_one])
  have hstep_minus : ∀ n : ℤ,
      |a (n - 1) * ((truncBase N (n - 1) ^ (k + 1) - truncBase N n ^ (k + 1)) /
        truncBase N (n - 1) ^ k)| ≤ M := fun n ↦
    truncDiffRatio_le a N k (by rw [Int.cast_sub, Int.cast_one, sub_sub_cancel_left, abs_neg,
      abs_one])
  let dPlus : LInftyReal :=
    ⟨fun n : ℤ ↦ a n * ((truncBase N (n + 1) ^ (k + 1) - truncBase N n ^ (k + 1)) /
        truncBase N (n + 1) ^ k), memℓp_infty_iff.mpr ⟨M, by
      rintro _ ⟨n, rfl⟩; simpa only [Real.norm_eq_abs] using hstep_plus n⟩⟩
  let dMinus : LInftyReal :=
    ⟨fun n : ℤ ↦ a (n - 1) * ((truncBase N (n - 1) ^ (k + 1) - truncBase N n ^ (k + 1)) /
        truncBase N (n - 1) ^ k), memℓp_infty_iff.mpr ⟨M, by
      rintro _ ⟨n, rfl⟩; simpa only [Real.norm_eq_abs] using hstep_minus n⟩⟩
  have hdPlus_le : ‖dPlus‖ ≤ M :=
    lp.norm_le_of_forall_le (by positivity) fun n ↦ by
      simpa only [Real.norm_eq_abs] using hstep_plus n
  have hdMinus_le : ‖dMinus‖ ≤ M :=
    lp.norm_le_of_forall_le (by positivity) fun n ↦ by
      simpa only [Real.norm_eq_abs] using hstep_minus n
  let S := JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
  let Sinv := JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  let w_k := diagMulL2 (truncWeightSeq N k) ψ
  have hrep : (JacobiOperator.jacobiOperator a b ∘L diagMulL2 (truncWeightSeq N (k + 1)) -
      diagMulL2 (truncWeightSeq N (k + 1)) ∘L JacobiOperator.jacobiOperator a b) ψ =
      diagMulL2 dPlus (S w_k) + diagMulL2 dMinus (Sinv w_k) := by
    ext n
    have hp_ne : (truncBase N (n + 1) : ℂ) ^ k ≠ 0 := by
      exact_mod_cast (pow_pos (lt_of_lt_of_le zero_lt_one (one_le_truncBase N (n + 1))) k).ne'
    have hm_ne : (truncBase N (n - 1) : ℂ) ^ k ≠ 0 := by
      exact_mod_cast (pow_pos (lt_of_lt_of_le zero_lt_one (one_le_truncBase N (n - 1))) k).ne'
    have hdP : (dPlus n : ℂ) = (a n : ℂ) *
        (((truncBase N (n + 1) : ℂ) ^ (k + 1) - (truncBase N n : ℂ) ^ (k + 1)) /
          (truncBase N (n + 1) : ℂ) ^ k) := by
      change ((a n * ((truncBase N (n + 1) ^ (k + 1) - truncBase N n ^ (k + 1)) /
        truncBase N (n + 1) ^ k) : ℝ) : ℂ) = _
      push_cast; rfl
    have hdM : (dMinus n : ℂ) = (a (n - 1) : ℂ) *
        (((truncBase N (n - 1) : ℂ) ^ (k + 1) - (truncBase N n : ℂ) ^ (k + 1)) /
          (truncBase N (n - 1) : ℂ) ^ k) := by
      change ((a (n - 1) * ((truncBase N (n - 1) ^ (k + 1) - truncBase N n ^ (k + 1)) /
        truncBase N (n - 1) ^ k) : ℝ) : ℂ) = _
      push_cast; rfl
    simp only [sub_apply, ContinuousLinearMap.comp_apply, lp.coeFn_add, lp.coeFn_sub,
      Pi.add_apply, Pi.sub_apply, JacobiOperator.jacobiOperator_apply, diagMulL2_apply, w_k, S,
      Sinv, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      JacobiOperator.bilateralShift_apply, JacobiOperator.bilateralShift_symm_apply,
      truncWeightSeq_apply, Complex.ofReal_pow, hdP, hdM]
    field_simp [hp_ne, hm_ne]
    ring
  rw [hrep]
  have h1 : ‖diagMulL2 dPlus (S w_k)‖ ≤ M * ‖w_k‖ := by
    calc ‖diagMulL2 dPlus (S w_k)‖ ≤ ‖diagMulL2 dPlus‖ * ‖S w_k‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖w_k‖ := by
          rw [show ‖S w_k‖ = ‖w_k‖ from JacobiOperator.bilateralShift.norm_map w_k]
          exact mul_le_mul_of_nonneg_right ((norm_diagMulL2_le' dPlus).trans hdPlus_le)
            (norm_nonneg _)
  have h2 : ‖diagMulL2 dMinus (Sinv w_k)‖ ≤ M * ‖w_k‖ := by
    calc ‖diagMulL2 dMinus (Sinv w_k)‖ ≤ ‖diagMulL2 dMinus‖ * ‖Sinv w_k‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖w_k‖ := by
          rw [show ‖Sinv w_k‖ = ‖w_k‖ from JacobiOperator.bilateralShift.symm.norm_map w_k]
          exact mul_le_mul_of_nonneg_right ((norm_diagMulL2_le' dMinus).trans hdMinus_le)
            (norm_nonneg _)
  calc ‖diagMulL2 dPlus (S w_k) + diagMulL2 dMinus (Sinv w_k)‖
      ≤ ‖diagMulL2 dPlus (S w_k)‖ + ‖diagMulL2 dMinus (Sinv w_k)‖ := norm_add_le _ _
    _ ≤ M * ‖w_k‖ + M * ‖w_k‖ := add_le_add h1 h2
    _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * ‖a‖ * ‖w_k‖ := by dsimp only [M]; ring

private lemma exists_truncWeight_poly_bound (a b : LInftyReal) {ϕ : L2Z}
    (hϕ : inDiscreteSchwartz ϕ) (k : ℕ) :
    ∃ C > 0, ∀ (N : ℕ) (t : ℝ),
      ‖diagMulL2 (truncWeightSeq N k)
        (schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ)‖ ≤
        C * (|t| + 1) ^ k := by
  let J := JacobiOperator.jacobiOperator a b
  have hJ : IsSelfAdjoint J := JacobiOperator.isSelfAdjoint_jacobiOperator a b
  induction k with
  | zero =>
    refine ⟨‖ϕ‖ + 1, by positivity, fun N t ↦ ?_⟩
    have hid : diagMulL2 (truncWeightSeq N 0)
        (schrodingerPropagator J t ϕ) = schrodingerPropagator J t ϕ := by
      ext n; simp [truncWeightSeq_apply]
    rw [hid, norm_schrodingerPropagator_apply hJ t ϕ, pow_zero, mul_one]
    linarith
  | succ k ih =>
    obtain ⟨C_k, hCk_pos, hCk⟩ := ih
    have hsum_init := summable_init_even_moment hϕ (k + 1)
    let B₀ : ℝ := Real.sqrt (∑' n : ℤ, (|(n : ℝ)| + 1) ^ (2 * (k + 1)) * ‖ϕ n‖ ^ 2) + 1
    have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
    let K_k : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * ‖a‖ * C_k
    have hKk_nonneg : 0 ≤ K_k := by positivity
    refine ⟨B₀ + K_k, by linarith, fun N t ↦ ?_⟩
    let W := diagMulL2 (truncWeightSeq N (k + 1))
    let D := J ∘L W - W ∘L J
    have hinit_le : ‖W ϕ‖ ≤ B₀ := by
      obtain ⟨hsum_W, hnorm⟩ := l2_norm_sq_eq_tsum (W ϕ)
      have hsq : ‖W ϕ‖ ^ 2 ≤ ∑' n : ℤ, (|(n : ℝ)| + 1) ^ (2 * (k + 1)) * ‖ϕ n‖ ^ 2 := by
        rw [hnorm]
        refine hsum_W.tsum_le_tsum (fun n ↦ ?_) hsum_init
        have htb0 : 0 ≤ truncBase N n := by linarith [one_le_truncBase N n]
        rw [diagMulL2_apply, norm_mul, mul_pow, truncWeightSeq_apply, Complex.ofReal_pow,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htb0,
          ← pow_mul, mul_comm (k + 1) 2]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ htb0 (truncBase_le_abs N n) _) (sq_nonneg _)
      dsimp only [B₀]
      linarith [Real.le_sqrt_of_sq_le hsq]
    have hftc := congr_arg (fun L : L2Z →L[ℂ] L2Z ↦ L ϕ)
      (conj_schrodingerPropagator_sub_eq_integral J W t)
    have hint_W : IntervalIntegrable _ volume 0 t :=
      (continuous_heisenbergIntegrand J (Complex.I • D)).intervalIntegrable 0 t
    rw [ContinuousLinearMap.intervalIntegral_apply hint_W] at hftc
    simp only [sub_apply, ContinuousLinearMap.comp_apply] at hftc
    have heq := sub_eq_iff_eq_add'.mp hftc
    have hint_bound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
        ‖schrodingerPropagator J (-s)
          ((Complex.I • D) (schrodingerPropagator J s ϕ))‖ ≤ K_k * (|t| + 1) ^ k := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rcases le_or_gt 0 t with ht | ht
        · rw [Set.uIoc_of_le ht] at hs
          rw [abs_of_nonneg hs.1.le, abs_of_nonneg ht]
          exact hs.2
        · rw [Set.uIoc_comm, Set.uIoc_of_le ht.le] at hs
          rw [abs_of_nonpos hs.2, abs_of_neg ht]
          linarith [hs.1]
      rw [norm_schrodingerPropagator_apply hJ (-s), smul_apply, norm_smul, Complex.norm_I, one_mul]
      calc ‖D (schrodingerPropagator J s ϕ)‖
          ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * ‖a‖ *
              ‖diagMulL2 (truncWeightSeq N k) (schrodingerPropagator J s ϕ)‖ :=
            commutator_truncWeight_norm_le a b N k _
        _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * ‖a‖ * (C_k * (|s| + 1) ^ k) :=
            mul_le_mul_of_nonneg_left (hCk N s) (by positivity)
        _ = K_k * (|s| + 1) ^ k := by dsimp only [K_k]; ring
        _ ≤ K_k * (|t| + 1) ^ k :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) k) hKk_nonneg
    have hint_norm : ‖∫ s in (0 : ℝ)..t,
        schrodingerPropagator J (-s) ((Complex.I • D) (schrodingerPropagator J s ϕ))‖ ≤
        K_k * (|t| + 1) ^ (k + 1) := by
      calc _ ≤ (K_k * (|t| + 1) ^ k) * |t - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
        _ = K_k * (|t| + 1) ^ k * |t| := by rw [sub_zero]
        _ ≤ K_k * (|t| + 1) ^ k * (|t| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = K_k * (|t| + 1) ^ (k + 1) := by ring
    rw [← norm_schrodingerPropagator_apply hJ (-t) (W (schrodingerPropagator J t ϕ)), heq]
    calc ‖W ϕ + ∫ s in (0 : ℝ)..t,
            schrodingerPropagator J (-s) ((Complex.I • D) (schrodingerPropagator J s ϕ))‖
        ≤ ‖W ϕ‖ + ‖∫ s in (0 : ℝ)..t,
            schrodingerPropagator J (-s) ((Complex.I • D) (schrodingerPropagator J s ϕ))‖ :=
          norm_add_le _ _
      _ ≤ B₀ * (|t| + 1) ^ (k + 1) + K_k * (|t| + 1) ^ (k + 1) := by
          refine add_le_add ?_ hint_norm
          calc ‖W ϕ‖ ≤ B₀ * 1 := by linarith
            _ ≤ B₀ * (|t| + 1) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [abs_nonneg t])) hB₀_pos.le
      _ = (B₀ + K_k) * (|t| + 1) ^ (k + 1) := by ring

private lemma exists_even_moment_poly_bound (a b : LInftyReal) {ϕ : L2Z}
    (hϕ : inDiscreteSchwartz ϕ) (k : ℕ) :
    ∃ C > 0, ∀ t : ℝ,
      Summable (fun n : ℤ ↦
        (|(n : ℝ)| + 1) ^ (2 * k) *
          ‖schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ n‖ ^ 2) ∧
      (∑' n : ℤ,
        (|(n : ℝ)| + 1) ^ (2 * k) *
          ‖schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ n‖ ^ 2) ≤
        C * (|t| + 1) ^ (2 * k) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_truncWeight_poly_bound a b hϕ k
  let J := JacobiOperator.jacobiOperator a b
  refine ⟨C₀ ^ 2, by positivity, fun t ↦ ?_⟩
  let f : ℤ → ℝ := fun n ↦ (|(n : ℝ)| + 1) ^ (2 * k) * ‖schrodingerPropagator J t ϕ n‖ ^ 2
  have hf_nonneg : 0 ≤ f := fun n ↦ by dsimp only [f]; positivity
  have hfin : ∀ u : Finset ℤ, ∑ n ∈ u, f n ≤ C₀ ^ 2 * (|t| + 1) ^ (2 * k) := by
    intro u
    let N : ℕ := u.sup Int.natAbs
    let Wψ := diagMulL2 (truncWeightSeq N k) (schrodingerPropagator J t ϕ)
    have hterm : ∀ n ∈ u, f n = ‖Wψ n‖ ^ 2 := by
      intro n hn
      have hle : |(n : ℝ)| ≤ (N : ℝ) := by
        have hnat : n.natAbs ≤ N := Finset.le_sup hn
        have hint : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := by omega
        exact abs_le.mpr ⟨by exact_mod_cast hint.1, by exact_mod_cast hint.2⟩
      have htb0 : 0 ≤ truncBase N n := by linarith [one_le_truncBase N n]
      have hbase : truncBase N n = |(n : ℝ)| + 1 := by simp only [truncBase, min_eq_right hle]
      dsimp only [f, Wψ]
      rw [diagMulL2_apply, norm_mul, mul_pow, truncWeightSeq_apply, Complex.ofReal_pow,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htb0, hbase,
        ← pow_mul, mul_comm k 2]
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨hsum_W, hnorm⟩ := l2_norm_sq_eq_tsum Wψ
    calc ∑ n ∈ u, ‖Wψ n‖ ^ 2
        ≤ ∑' n : ℤ, ‖Wψ n‖ ^ 2 := Summable.sum_le_tsum u (fun _ _ ↦ by positivity) hsum_W
      _ = ‖Wψ‖ ^ 2 := hnorm.symm
      _ ≤ (C₀ * (|t| + 1) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC₀ N t) 2
      _ = C₀ ^ 2 * (|t| + 1) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  exact ⟨summable_of_sum_le hf_nonneg hfin, Real.tsum_le_of_sum_le hf_nonneg hfin⟩

/-- For any discrete Schwartz initial state $\phi \in \mathcal{S}(\mathbb{Z})$ and $p > 0$, the
series defining the $p$-th position moment $|X|^p_\phi(t)$ is summable at every
$t \in \mathbb{R}$. -/
theorem summable_positionMoment_of_inDiscreteSchwartz (a b : LInftyReal) {ϕ : L2Z}
    (hϕ : inDiscreteSchwartz ϕ) {p : ℝ} (hp : 0 < p) (t : ℝ) :
    Summable (fun n : ℤ ↦
      (|(n : ℝ)| ^ p + 1) *
        ‖schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ n‖ ^ 2) := by
  let k : ℕ := Nat.floor p + 1
  have hp_le : p ≤ ((2 * k : ℕ) : ℝ) := by
    have hlt : p < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one p
    exact hlt.le.trans (by push_cast; linarith)
  obtain ⟨_, _, hmom⟩ := exists_even_moment_poly_bound a b hϕ k
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) ((hmom t).1.mul_left 2)
  have h1 : |(n : ℝ)| ^ p ≤ (|(n : ℝ)| + 1) ^ (2 * k) := by
    calc |(n : ℝ)| ^ p ≤ (|(n : ℝ)| + 1) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp.le
      _ ≤ (|(n : ℝ)| + 1) ^ ((2 * k : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (n : ℝ)]) hp_le
      _ = (|(n : ℝ)| + 1) ^ (2 * k) := Real.rpow_natCast _ _
  have h2 : (1 : ℝ) ≤ (|(n : ℝ)| + 1) ^ (2 * k) :=
    one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)])
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (by linarith : |(n : ℝ)| ^ p + 1 ≤ 2 * (|(n : ℝ)| + 1) ^ (2 * k))
      (sq_nonneg _)

/-- Polynomial upper bound $|X|^p_\phi(t) \le C (|t| + 1)^p$ for $\phi \in \mathcal{S}(\mathbb{Z})$
and $p > 0$. -/
theorem positionMoment_le_poly_of_inDiscreteSchwartz (a b : LInftyReal) {ϕ : L2Z}
    (hϕ : inDiscreteSchwartz ϕ) {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ t : ℝ,
      positionMoment (JacobiOperator.jacobiOperator a b) p ϕ t ≤ C * (|t| + 1) ^ p := by
  let J := JacobiOperator.jacobiOperator a b
  have hJ : IsSelfAdjoint J := JacobiOperator.isSelfAdjoint_jacobiOperator a b
  let k : ℕ := Nat.floor p + 1
  have hp_le : p ≤ ((2 * k : ℕ) : ℝ) := by
    have hlt : p < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one p
    exact hlt.le.trans (by push_cast; linarith)
  obtain ⟨C_k, hCk_pos, hmom⟩ := exists_even_moment_poly_bound a b hϕ k
  refine ⟨2 * ‖ϕ‖ ^ 2 + 2 * C_k + 1, by positivity, fun t ↦ ?_⟩
  let ψ := schrodingerPropagator J t ϕ
  obtain ⟨hsum_ψ, hnorm_ψ0⟩ := l2_norm_sq_eq_tsum ψ
  have hnorm_ψ : ∑' n : ℤ, ‖ψ n‖ ^ 2 = ‖ϕ‖ ^ 2 := by
    rw [← hnorm_ψ0, norm_schrodingerPropagator_apply hJ t ϕ]
  have ht_pos : 0 < |t| + 1 := by positivity
  let α : ℝ := 2 * (|t| + 1) ^ p
  let β : ℝ := 2 * (|t| + 1) ^ p / (|t| + 1) ^ (2 * k)
  have hpt : ∀ n : ℤ, (|(n : ℝ)| ^ p + 1) * ‖ψ n‖ ^ 2 ≤
      α * ‖ψ n‖ ^ 2 + β * ((|(n : ℝ)| + 1) ^ (2 * k) * ‖ψ n‖ ^ 2) := by
    intro n
    let r : ℝ := (|(n : ℝ)| + 1) / (|t| + 1)
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_pow : r ^ p ≤ 1 + r ^ (2 * k) := by
      rcases le_total r 1 with hle | hge
      · linarith [Real.rpow_le_one hr_nonneg hle hp.le, pow_nonneg hr_nonneg (2 * k)]
      · have h1 := Real.rpow_le_rpow_of_exponent_le hge hp_le
        rw [Real.rpow_natCast] at h1
        linarith
    have hnp : (|(n : ℝ)| + 1) ^ p ≤
        (|t| + 1) ^ p + (|t| + 1) ^ p / (|t| + 1) ^ (2 * k) * (|(n : ℝ)| + 1) ^ (2 * k) := by
      have heq : |(n : ℝ)| + 1 = (|t| + 1) * r := by dsimp only [r]; field_simp [ht_pos.ne']
      calc (|(n : ℝ)| + 1) ^ p = (|t| + 1) ^ p * r ^ p := by
            rw [heq, Real.mul_rpow ht_pos.le hr_nonneg]
        _ ≤ (|t| + 1) ^ p * (1 + r ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
        _ = (|t| + 1) ^ p + (|t| + 1) ^ p / (|t| + 1) ^ (2 * k) * (|(n : ℝ)| + 1) ^ (2 * k) := by
            dsimp only [r]; rw [div_pow]; ring
    have h2 : |(n : ℝ)| ^ p + 1 ≤ 2 * (|(n : ℝ)| + 1) ^ p := by
      have ha : |(n : ℝ)| ^ p ≤ (|(n : ℝ)| + 1) ^ p :=
        Real.rpow_le_rpow (abs_nonneg (n : ℝ)) (by linarith) hp.le
      have hb : (1 : ℝ) ≤ (|(n : ℝ)| + 1) ^ p :=
        Real.one_le_rpow (by linarith [abs_nonneg (n : ℝ)]) hp.le
      linarith
    calc (|(n : ℝ)| ^ p + 1) * ‖ψ n‖ ^ 2
        ≤ (2 * ((|t| + 1) ^ p +
            (|t| + 1) ^ p / (|t| + 1) ^ (2 * k) * (|(n : ℝ)| + 1) ^ (2 * k))) * ‖ψ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = α * ‖ψ n‖ ^ 2 + β * ((|(n : ℝ)| + 1) ^ (2 * k) * ‖ψ n‖ ^ 2) := by
          dsimp only [α, β]; ring
  rw [positionMoment_def]
  calc ∑' n : ℤ, (|(n : ℝ)| ^ p + 1) * ‖ψ n‖ ^ 2
      ≤ ∑' n : ℤ, (α * ‖ψ n‖ ^ 2 + β * ((|(n : ℝ)| + 1) ^ (2 * k) * ‖ψ n‖ ^ 2)) :=
        (summable_positionMoment_of_inDiscreteSchwartz a b hϕ hp t).tsum_le_tsum hpt
          ((hsum_ψ.mul_left α).add ((hmom t).1.mul_left β))
    _ = α * (∑' n : ℤ, ‖ψ n‖ ^ 2) +
          β * ∑' n : ℤ, (|(n : ℝ)| + 1) ^ (2 * k) * ‖ψ n‖ ^ 2 := by
        rw [(hsum_ψ.mul_left α).tsum_add ((hmom t).1.mul_left β), tsum_mul_left, tsum_mul_left]
    _ ≤ α * ‖ϕ‖ ^ 2 + β * (C_k * (|t| + 1) ^ (2 * k)) := by
        rw [hnorm_ψ]; gcongr; exact (hmom t).2
    _ = (2 * ‖ϕ‖ ^ 2 + 2 * C_k) * (|t| + 1) ^ p := by
        dsimp only [α, β]
        field_simp [pow_ne_zero (2 * k) ht_pos.ne']
    _ ≤ (2 * ‖ϕ‖ ^ 2 + 2 * C_k + 1) * (|t| + 1) ^ p := by
        have hp_nonneg : 0 ≤ (|t| + 1) ^ p := by positivity
        linarith

private lemma exists_positionMoment_lower_bound {a b : LInftyReal} (hbal : IsStrongBallistic a b)
    {ϕ : L2Z} (hϕ : inDiscreteSchwartz ϕ) (hϕ0 : ϕ ≠ 0) {p : ℝ} (hp : 0 < p) :
    ∃ c > 0, ∀ᶠ t : ℝ in atTop,
      c * t ^ p ≤ positionMoment (JacobiOperator.jacobiOperator a b) p ϕ t := by
  let J := JacobiOperator.jacobiOperator a b
  have hJ : IsSelfAdjoint J := JacobiOperator.isSelfAdjoint_jacobiOperator a b
  have hdom : inPositionDomain ϕ := inPositionDomain_of_inDiscreteSchwartz hϕ
  obtain ⟨Q, _, hQ_ker, hQ_lim⟩ := (isStrongBallistic_iff a b).mp hbal
  have hQ_pos : 0 < ‖Q ϕ‖ :=
    norm_pos_iff.mpr fun h0 ↦ hϕ0 (hQ_ker ϕ (memℓp_one_of_inPositionDomain hdom) h0)
  have hϕ_pos : 0 < ‖ϕ‖ := norm_pos_iff.mpr hϕ0
  let c₀ : ℝ := ‖Q ϕ‖ / 2
  have hc₀_pos : 0 < c₀ := half_pos hQ_pos
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖(t⁻¹ : ℝ) • heisenbergPosition a b t ϕ hdom‖)
      atTop (𝓝 ‖Q ϕ‖) :=
    (continuous_norm.tendsto (Q ϕ)).comp (hQ_lim ϕ hdom)
  have hev_m2 : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧
      Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖schrodingerPropagator J t ϕ n‖ ^ 2) ∧
      c₀ ^ 2 * t ^ 2 ≤
        ∑' n : ℤ, (n : ℝ) ^ 2 * ‖schrodingerPropagator J t ϕ n‖ ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      hnorm_lim.eventually (Metric.ball_mem_nhds ‖Q ϕ‖ hc₀_pos)] with t ht₁ ht_dist
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht₁
    rw [Real.dist_eq] at ht_dist
    have hlo : c₀ ≤ ‖(t⁻¹ : ℝ) • heisenbergPosition a b t ϕ hdom‖ := by
      have h := (abs_lt.mp ht_dist).1
      dsimp only [c₀] at h ⊢
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos),
      norm_heisenbergPosition_eq] at hlo
    have hmul : c₀ * t ≤ ‖positionOp (schrodingerPropagator J t ϕ)
        (inPositionDomain_schrodingerPropagator a b t hdom)‖ := by
      have h := mul_le_mul_of_nonneg_right hlo ht_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ ht_pos.ne', one_mul] at h
    obtain ⟨hsum_pos, hnorm⟩ := l2_norm_sq_eq_tsum
      (positionOp (schrodingerPropagator J t ϕ)
        (inPositionDomain_schrodingerPropagator a b t hdom))
    have hterm : ∀ n : ℤ,
        ‖positionOp (schrodingerPropagator J t ϕ)
          (inPositionDomain_schrodingerPropagator a b t hdom) n‖ ^ 2 =
          (n : ℝ) ^ 2 * ‖schrodingerPropagator J t ϕ n‖ ^ 2 := fun n ↦ by
      rw [positionOp_apply, norm_mul, mul_pow, Complex.norm_intCast, sq_abs]
    refine ⟨ht₁, hsum_pos.congr hterm, ?_⟩
    calc c₀ ^ 2 * t ^ 2 = (c₀ * t) ^ 2 := by ring
      _ ≤ ‖positionOp (schrodingerPropagator J t ϕ)
            (inPositionDomain_schrodingerPropagator a b t hdom)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmul 2
      _ = ∑' n : ℤ, (n : ℝ) ^ 2 * ‖schrodingerPropagator J t ϕ n‖ ^ 2 :=
          hnorm.trans (tsum_congr hterm)
  have hscale_finish : ∀ {γ t : ℝ}, 0 < γ → 0 < t →
      (1 / 2 : ℝ) * c₀ ^ 2 * t ^ 2 ≤ (γ * t) ^ (2 - p) * positionMoment J p ϕ t →
      (1 / 2 : ℝ) * c₀ ^ 2 * γ ^ (p - 2) * t ^ p ≤ positionMoment J p ϕ t := by
    intro γ t hγ ht hhalf
    calc (1 / 2 : ℝ) * c₀ ^ 2 * γ ^ (p - 2) * t ^ p
        = (1 / 2 : ℝ) * c₀ ^ 2 * γ ^ (p - 2) * (t ^ (p - 2) * t ^ 2) := by
            rw [← Real.rpow_two t, ← Real.rpow_add ht, (by ring : p - 2 + 2 = p)]
      _ = (γ * t) ^ (p - 2) * ((1 / 2 : ℝ) * c₀ ^ 2 * t ^ 2) := by
            rw [Real.mul_rpow hγ.le ht.le]; ring
      _ ≤ (γ * t) ^ (p - 2) * ((γ * t) ^ (2 - p) * positionMoment J p ϕ t) :=
            mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg (mul_pos hγ ht).le _)
      _ = positionMoment J p ϕ t := by
            rw [← mul_assoc, ← Real.rpow_add (mul_pos hγ ht),
              (by ring : p - 2 + (2 - p) = 0), Real.rpow_zero, one_mul]
  rcases le_or_gt 2 p with hp2 | hp2
  · let α : ℝ := c₀ / (Real.sqrt 2 * ‖ϕ‖)
    have hα_pos : 0 < α := by positivity
    refine ⟨(1 / 2 : ℝ) * c₀ ^ 2 * α ^ (p - 2), by positivity, ?_⟩
    filter_upwards [hev_m2] with t ⟨ht₁, hsum_x2, hm2⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht₁
    let L : ℝ := α * t
    have hL_pos : 0 < L := mul_pos hα_pos ht_pos
    let ψ := schrodingerPropagator J t ϕ
    obtain ⟨hsum_ψ, hnorm_ψ0⟩ := l2_norm_sq_eq_tsum ψ
    have hnorm_ψ : ∑' n : ℤ, ‖ψ n‖ ^ 2 = ‖ϕ‖ ^ 2 := by
      rw [← hnorm_ψ0, norm_schrodingerPropagator_apply hJ t ϕ]
    have hsum_mp := summable_positionMoment_of_inDiscreteSchwartz a b hϕ hp t
    have hpt : ∀ n : ℤ, (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2 ≤
        L ^ 2 * ‖ψ n‖ ^ 2 + L ^ (2 - p) * ((|(n : ℝ)| ^ p + 1) * ‖ψ n‖ ^ 2) := by
      intro n
      have hbase : (n : ℝ) ^ 2 ≤ L ^ 2 + L ^ (2 - p) * (|(n : ℝ)| ^ p + 1) := by
        rw [← sq_abs]
        rcases le_or_gt |(n : ℝ)| L with hle | hgt
        · linarith [pow_le_pow_left₀ (abs_nonneg (n : ℝ)) hle 2,
            show 0 ≤ L ^ (2 - p) * (|(n : ℝ)| ^ p + 1) by positivity]
        · have hn_pos : 0 < |(n : ℝ)| := lt_trans hL_pos hgt
          have hexp : L ^ (p - 2) ≤ |(n : ℝ)| ^ (p - 2) :=
            Real.rpow_le_rpow hL_pos.le hgt.le (by linarith)
          have hmul : L ^ (2 - p) * L ^ (p - 2) = 1 := by
            rw [← Real.rpow_add hL_pos, (by ring : 2 - p + (p - 2) = 0), Real.rpow_zero]
          have hprod : |(n : ℝ)| ^ (p - 2) * |(n : ℝ)| ^ 2 = |(n : ℝ)| ^ p := by
            rw [← Real.rpow_two, ← Real.rpow_add hn_pos, (by ring : p - 2 + 2 = p)]
          have h1 : |(n : ℝ)| ^ 2 ≤ L ^ (2 - p) * |(n : ℝ)| ^ p := by
            calc |(n : ℝ)| ^ 2 = L ^ (2 - p) * (L ^ (p - 2) * |(n : ℝ)| ^ 2) := by
                  rw [← mul_assoc, hmul, one_mul]
              _ ≤ L ^ (2 - p) * (|(n : ℝ)| ^ (p - 2) * |(n : ℝ)| ^ 2) := by gcongr
              _ = L ^ (2 - p) * |(n : ℝ)| ^ p := by rw [hprod]
          linarith [sq_nonneg L, show 0 ≤ L ^ (2 - p) by positivity]
      calc (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2
          ≤ (L ^ 2 + L ^ (2 - p) * (|(n : ℝ)| ^ p + 1)) * ‖ψ n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
        _ = L ^ 2 * ‖ψ n‖ ^ 2 + L ^ (2 - p) * ((|(n : ℝ)| ^ p + 1) * ‖ψ n‖ ^ 2) := by ring
    have htsum := hsum_x2.tsum_le_tsum hpt ((hsum_ψ.mul_left (L ^ 2)).add
      (hsum_mp.mul_left (L ^ (2 - p))))
    rw [(hsum_ψ.mul_left (L ^ 2)).tsum_add (hsum_mp.mul_left (L ^ (2 - p))), tsum_mul_left,
      tsum_mul_left, hnorm_ψ, ← positionMoment_def] at htsum
    have hL2 : L ^ 2 * ‖ϕ‖ ^ 2 = (1 / 2 : ℝ) * c₀ ^ 2 * t ^ 2 := by
      dsimp only [L, α]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (c₀ / (Real.sqrt 2 * ‖ϕ‖) * t) ^ 2 * ‖ϕ‖ ^ 2
          = c₀ ^ 2 * t ^ 2 * ‖ϕ‖ ^ 2 / (Real.sqrt 2 ^ 2 * ‖ϕ‖ ^ 2) := by ring
        _ = c₀ ^ 2 * t ^ 2 * ‖ϕ‖ ^ 2 / (2 * ‖ϕ‖ ^ 2) := by rw [hs2]
        _ = (1 / 2 : ℝ) * c₀ ^ 2 * t ^ 2 := by field_simp [hϕ_pos.ne']
    exact hscale_finish hα_pos ht_pos (by linarith [hm2, htsum, hL2])
  · obtain ⟨C₄, hC₄_pos, hC₄⟩ :=
      positionMoment_le_poly_of_inDiscreteSchwartz a b hϕ (by norm_num : (0 : ℝ) < 4)
    let β : ℝ := Real.sqrt (32 * C₄) / c₀
    have hβ_pos : 0 < β := by positivity
    refine ⟨(1 / 2 : ℝ) * c₀ ^ 2 * β ^ (p - 2), by positivity, ?_⟩
    filter_upwards [hev_m2] with t ⟨ht₁, hsum_x2, hm2⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht₁
    let K : ℝ := β * t
    have hK_pos : 0 < K := mul_pos hβ_pos ht_pos
    let ψ := schrodingerPropagator J t ϕ
    have hsum_mp := summable_positionMoment_of_inDiscreteSchwartz a b hϕ hp t
    have hsum_m4 := summable_positionMoment_of_inDiscreteSchwartz a b hϕ
      (by norm_num : (0 : ℝ) < 4) t
    have hpt : ∀ n : ℤ, (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2 ≤
        K ^ (2 - p) * ((|(n : ℝ)| ^ p + 1) * ‖ψ n‖ ^ 2) +
          (K ^ 2)⁻¹ * ((|(n : ℝ)| ^ (4 : ℝ) + 1) * ‖ψ n‖ ^ 2) := by
      intro n
      have hbase : (n : ℝ) ^ 2 ≤
          K ^ (2 - p) * (|(n : ℝ)| ^ p + 1) + (K ^ 2)⁻¹ * (|(n : ℝ)| ^ (4 : ℝ) + 1) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp only [Int.cast_zero, sq, zero_mul]
          positivity
        · have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn0)
          rw [← sq_abs]
          rcases le_or_gt |(n : ℝ)| K with hle | hgt
          · have hexp : |(n : ℝ)| ^ (2 - p) ≤ K ^ (2 - p) :=
              Real.rpow_le_rpow hn_pos.le hle (by linarith)
            have hprod : |(n : ℝ)| ^ (2 - p) * |(n : ℝ)| ^ p = |(n : ℝ)| ^ 2 := by
              rw [← Real.rpow_add hn_pos, (by ring : 2 - p + p = 2), Real.rpow_two]
            have h1 : |(n : ℝ)| ^ 2 ≤ K ^ (2 - p) * |(n : ℝ)| ^ p := by
              rw [← hprod]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
            linarith [show 0 ≤ K ^ (2 - p) by positivity,
              show 0 ≤ (K ^ 2)⁻¹ * (|(n : ℝ)| ^ (4 : ℝ) + 1) by positivity]
          · have hsq_le : K ^ 2 ≤ |(n : ℝ)| ^ 2 := pow_le_pow_left₀ hK_pos.le hgt.le 2
            have h1 : |(n : ℝ)| ^ 2 ≤ (K ^ 2)⁻¹ * |(n : ℝ)| ^ (4 : ℝ) := by
              have h4 : |(n : ℝ)| ^ (4 : ℝ) = |(n : ℝ)| ^ 2 * |(n : ℝ)| ^ 2 := by
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
              rw [h4, ← mul_assoc]
              calc |(n : ℝ)| ^ 2 = ((K ^ 2)⁻¹ * K ^ 2) * |(n : ℝ)| ^ 2 := by
                    rw [inv_mul_cancel₀ (pow_ne_zero 2 hK_pos.ne'), one_mul]
                _ ≤ ((K ^ 2)⁻¹ * |(n : ℝ)| ^ 2) * |(n : ℝ)| ^ 2 := by gcongr
            linarith [show 0 ≤ K ^ (2 - p) * (|(n : ℝ)| ^ p + 1) by positivity,
              show 0 ≤ (K ^ 2)⁻¹ by positivity]
      calc (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2
          ≤ (K ^ (2 - p) * (|(n : ℝ)| ^ p + 1) +
              (K ^ 2)⁻¹ * (|(n : ℝ)| ^ (4 : ℝ) + 1)) * ‖ψ n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
        _ = K ^ (2 - p) * ((|(n : ℝ)| ^ p + 1) * ‖ψ n‖ ^ 2) +
              (K ^ 2)⁻¹ * ((|(n : ℝ)| ^ (4 : ℝ) + 1) * ‖ψ n‖ ^ 2) := by ring
    have htsum := hsum_x2.tsum_le_tsum hpt
      ((hsum_mp.mul_left (K ^ (2 - p))).add (hsum_m4.mul_left (K ^ 2)⁻¹))
    rw [(hsum_mp.mul_left (K ^ (2 - p))).tsum_add (hsum_m4.mul_left (K ^ 2)⁻¹),
      tsum_mul_left, tsum_mul_left, ← positionMoment_def, ← positionMoment_def] at htsum
    have hm4_le : positionMoment J 4 ϕ t ≤ 16 * C₄ * t ^ 4 := by
      have h2 : (|t| + 1) ^ (4 : ℝ) ≤ 16 * t ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_of_pos ht_pos]
        exact (pow_le_pow_left₀ (by positivity) (by linarith : t + 1 ≤ 2 * t) 4).trans_eq (by ring)
      exact (hC₄ t).trans ((mul_le_mul_of_nonneg_left h2 hC₄_pos.le).trans_eq (by ring))
    have hK_term : (K ^ 2)⁻¹ * (16 * C₄ * t ^ 4) = (1 / 2 : ℝ) * c₀ ^ 2 * t ^ 2 := by
      dsimp only [K, β]
      have hs : Real.sqrt (32 * C₄) ^ 2 = 32 * C₄ := Real.sq_sqrt (by positivity)
      have hc0_ne : c₀ ≠ 0 := hc₀_pos.ne'
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hC4_ne : C₄ ≠ 0 := hC₄_pos.ne'
      calc ((Real.sqrt (32 * C₄) / c₀ * t) ^ 2)⁻¹ * (16 * C₄ * t ^ 4)
          = (c₀ ^ 2 / (Real.sqrt (32 * C₄) ^ 2 * t ^ 2)) * (16 * C₄ * t ^ 4) := by
              field_simp [hc0_ne, ht_ne]
        _ = (c₀ ^ 2 / (32 * C₄ * t ^ 2)) * (16 * C₄ * t ^ 4) := by rw [hs]
        _ = (1 / 2 : ℝ) * c₀ ^ 2 * t ^ 2 := by field_simp [hc0_ne, ht_ne, hC4_ne]; ring
    have hterm_le : (K ^ 2)⁻¹ * positionMoment J 4 ϕ t ≤ (1 / 2 : ℝ) * c₀ ^ 2 * t ^ 2 := by
      rw [← hK_term]
      exact mul_le_mul_of_nonneg_left hm4_le (by positivity)
    exact hscale_finish hβ_pos ht_pos (by linarith [hm2, htsum, hterm_le])

private lemma tendsto_transportRatio_one {a b : LInftyReal} (hbal : IsStrongBallistic a b)
    {ϕ : L2Z} (hϕ : inDiscreteSchwartz ϕ) (hϕ0 : ϕ ≠ 0) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦
      Real.log (positionMoment (JacobiOperator.jacobiOperator a b) p ϕ t) / (p * Real.log t))
      atTop (𝓝 1) := by
  let J := JacobiOperator.jacobiOperator a b
  obtain ⟨c, hc_pos, hlo⟩ := exists_positionMoment_lower_bound hbal hϕ hϕ0 hp
  obtain ⟨C, hC_pos, hhi⟩ := positionMoment_le_poly_of_inDiscreteSchwartz a b hϕ hp
  let C' : ℝ := C * (2 : ℝ) ^ p
  have hC'_pos : 0 < C' := by positivity
  have hplog_atTop : Tendsto (fun t : ℝ ↦ p * Real.log t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hp Real.tendsto_log_atTop
  have hlim_lo : Tendsto (fun t : ℝ ↦ Real.log c / (p * Real.log t) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop hplog_atTop).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim_hi : Tendsto (fun t : ℝ ↦ Real.log C' / (p * Real.log t) + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop hplog_atTop).add (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hlo] with t ht₂ hct
    have ht_pos : 0 < t := by linarith
    have hdenom_pos : 0 < p * Real.log t := mul_pos hp (Real.log_pos (by linarith))
    have hlog_le : Real.log c + p * Real.log t ≤ Real.log (positionMoment J p ϕ t) := by
      rw [← Real.log_rpow ht_pos p, ← Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos ht_pos p).ne']
      exact Real.log_le_log (mul_pos hc_pos (Real.rpow_pos_of_pos ht_pos p)) hct
    calc Real.log c / (p * Real.log t) + 1
        = (Real.log c + p * Real.log t) / (p * Real.log t) := by
          rw [add_div, div_self hdenom_pos.ne']
      _ ≤ Real.log (positionMoment J p ϕ t) / (p * Real.log t) :=
          div_le_div_of_nonneg_right hlog_le hdenom_pos.le
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hlo] with t ht₂ hct
    have ht_pos : 0 < t := by linarith
    have hdenom_pos : 0 < p * Real.log t := mul_pos hp (Real.log_pos (by linarith))
    have hmom_pos : 0 < positionMoment J p ϕ t :=
      lt_of_lt_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos ht_pos p)) hct
    have hmom_le : positionMoment J p ϕ t ≤ C' * t ^ p := by
      calc positionMoment J p ϕ t ≤ C * (|t| + 1) ^ p := hhi t
        _ ≤ C * (2 * t) ^ p := by
            rw [abs_of_pos ht_pos]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) hp.le) hC_pos.le
        _ = C' * t ^ p := by dsimp only [C']; rw [Real.mul_rpow zero_le_two ht_pos.le, mul_assoc]
    have hlog_le : Real.log (positionMoment J p ϕ t) ≤ Real.log C' + p * Real.log t := by
      rw [← Real.log_rpow ht_pos p,
        ← Real.log_mul hC'_pos.ne' (Real.rpow_pos_of_pos ht_pos p).ne']
      exact Real.log_le_log hmom_pos hmom_le
    calc Real.log (positionMoment J p ϕ t) / (p * Real.log t)
        ≤ (Real.log C' + p * Real.log t) / (p * Real.log t) :=
          div_le_div_of_nonneg_right hlog_le hdenom_pos.le
      _ = Real.log C' / (p * Real.log t) + 1 := by rw [add_div, div_self hdenom_pos.ne']

/-- Under strong ballistic transport, every nonzero discrete Schwartz state has upper quantum
transport exponent $\beta_\phi^+(p) = 1$ for all $p > 0$. -/
theorem upperTransportExp_eq_one_of_isStrongBallistic {a b : LInftyReal}
    (hbal : IsStrongBallistic a b) {ϕ : L2Z} (hϕ : inDiscreteSchwartz ϕ) (hϕ0 : ϕ ≠ 0)
    {p : ℝ} (hp : 0 < p) :
    upperTransportExp (JacobiOperator.jacobiOperator a b) p ϕ = 1 := by
  rw [upperTransportExp_def]
  exact (tendsto_transportRatio_one hbal hϕ hϕ0 hp).limsup_eq

/-- Under strong ballistic transport, every nonzero discrete Schwartz state has lower quantum
transport exponent $\beta_\phi^-(p) = 1$ for all $p > 0$. -/
theorem lowerTransportExp_eq_one_of_isStrongBallistic {a b : LInftyReal}
    (hbal : IsStrongBallistic a b) {ϕ : L2Z} (hϕ : inDiscreteSchwartz ϕ) (hϕ0 : ϕ ≠ 0)
    {p : ℝ} (hp : 0 < p) :
    lowerTransportExp (JacobiOperator.jacobiOperator a b) p ϕ = 1 := by
  rw [lowerTransportExp_def]
  exact (tendsto_transportRatio_one hbal hϕ hϕ0 hp).liminf_eq

end Papers.arxiv_2509_16787
