module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.HessianPosDefBase

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Nondegenerate Critical Jacobians and Introductory One-Solution Theorem

Formalization of Theorem 4.5 (Eq. (4.1)) and Theorem C
from Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`,
`main.tex`), proved completely under standard Lean axioms:

- **Theorem 4.5**:
  `viroCritJacobianSignomial_block_eq`, `det_viroCritJacobianSignomial_neg`,
  `det_viroCritJacobianSignomial_ne_zero`, `det_viroCritJacobian_ne_zero`,
  `nonsingular_unique_critParam_signomial_of_isNonseparable`,
  `nonsingular_unique_critParam_of_isNonseparable`.
- **Theorem C**: `thm_alphabetic_1sol_relint`,
  `thm_alphabetic_1sol`.

## Source correspondence

Source: E. Feliu, J. Ferrer, M. L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Theorem C (`main.tex:286-291`).
- Theorem 4.5, Eq. (4.1) (`main.tex:2067-2091`).

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Theorem 4.5: Nondegeneracy of the Viro critical Jacobian (Eq. (4.1)) -/

section Theorem45

private lemma hasFDerivAt_monomialRpow {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    HasFDerivAt (Signomial.monomialRpow a)
      (∑ i : Fin n, (a i * (x i)⁻¹ * Signomial.monomialRpow a x) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  have h1 := hasFDerivAt_evalSignomial (Finsupp.single a 1) hx
  have heq : evalSignomial (Finsupp.single a (1 : ℝ)) = Signomial.monomialRpow a := by
    ext y; rw [evalSignomial_single, one_mul]
  rw [heq] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, toricGrad_single, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma fderiv_evalSignomial_single_eq {n : ℕ} (f : RealSignomial n) {y : Fin n → ℝ}
    (hy : y ∈ Signomial.posOrthant n) (j : Fin n) :
    fderiv ℝ (evalSignomial f) y (Pi.single j 1) =
      (y j)⁻¹ * ∑ a ∈ f.support, f a * a j * Signomial.monomialRpow a y := by
  have hyj : y j ≠ 0 := (Signomial.mem_posOrthant_iff.mp hy j).ne'
  have h := congrArg ((y j)⁻¹ * ·) (fderiv_evalSignomial_single_mul f hy j)
  rw [inv_mul_cancel_left₀ hyj, toricGrad_eq_sum_support] at h
  exact h

private lemma hasFDerivAt_viroCritMapSignomial_zero {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ)
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ viroCritMapSignomial Apos Aneg c h y 0)
      (∑ a : ↑(Apos ∪ Aneg), (signVec Apos Aneg a * c a) •
        (((Signomial.monomialRpow a.1 x * h a * t ^ (h a - 1)) •
            (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) +
          ((t ^ (h a)) • ∑ j : Fin n, (a.1 j * (x j)⁻¹ * Signomial.monomialRpow a.1 x) •
            ((ContinuousLinearMap.proj j.succ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)))))
      (Fin.cons t x) := by
  have heq : (fun y : Fin (n + 1) → ℝ ↦ viroCritMapSignomial Apos Aneg c h y 0) =
      fun y : Fin (n + 1) → ℝ ↦ ∑ a : ↑(Apos ∪ Aneg),
        (signVec Apos Aneg a * c a) *
          ((y 0) ^ (h a) * Signomial.monomialRpow a.1 (Fin.tail y)) := by
    ext y
    simp only [viroCritMapSignomial_def, critSystem_zero, signomialOfNonsigned_def,
      evalSignomial_finset_sum, evalSignomial_single, viroCoeff_apply]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [heq]
  let tx : Fin (n + 1) → ℝ := Fin.cons t x
  change HasFDerivAt _ _ tx
  have hp0 : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ y 0)
      (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) tx :=
    (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt
  let tailL : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := Fin.tail
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have htail_eq : Fin.tail tx = x := by simp [tx]
  refine HasFDerivAt.fun_sum fun a _ ↦ ?_
  have hrpow : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ (y 0) ^ (h a))
      ((h a * t ^ (h a - 1)) •
        (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) tx := by
    have htx0 : tx 0 = t := by simp [tx]
    have hz : HasDerivAt (fun u : ℝ ↦ u ^ (h a)) (h a * t ^ (h a - 1)) (tx 0) := by
      rw [htx0]; exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    exact hz.comp_hasFDerivAt tx hp0
  have hmon : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ Signomial.monomialRpow a.1 (Fin.tail y))
      ((∑ j : Fin n, (a.1 j * (x j)⁻¹ * Signomial.monomialRpow a.1 x) •
          (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)).comp tailL) tx := by
    have h1 := hasFDerivAt_monomialRpow a.1 hx
    rw [← htail_eq] at h1
    exact h1.comp tx tailL.hasFDerivAt
  have hmon' : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ Signomial.monomialRpow a.1 (Fin.tail y))
      (∑ j : Fin n, (a.1 j * (x j)⁻¹ * Signomial.monomialRpow a.1 x) •
        (ContinuousLinearMap.proj j.succ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) tx := by
    refine hmon.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change a.1 j * (x j)⁻¹ * Signomial.monomialRpow a.1 x * Fin.tail v j = _
    rfl
  have hmul := (hrpow.mul hmon').const_mul (signVec Apos Aneg a * c a)
  refine hmul.congr_fderiv ?_
  ext v
  simp only [tx, Fin.cons_zero, htail_eq, FunLike.coe_smul,
    add_apply, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply]
  ring

private lemma differentiableAt_viroCritMapSignomial_succ {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ)
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) (i : Fin n) :
    DifferentiableAt ℝ (fun y : Fin (n + 1) → ℝ ↦ viroCritMapSignomial Apos Aneg c h y i.succ)
      (Fin.cons t x) := by
  have heq : (fun y : Fin (n + 1) → ℝ ↦ viroCritMapSignomial Apos Aneg c h y i.succ) =
      fun y : Fin (n + 1) → ℝ ↦ ∑ a : ↑(Apos ∪ Aneg),
        (signVec Apos Aneg a * c a * a.1 i) *
          ((y 0) ^ (h a) * Signomial.monomialRpow a.1 (Fin.tail y)) := by
    ext y
    simp only [viroCritMapSignomial_def, critSystem_succ, signomialOfNonsigned_def,
      toricGrad_finset_sum, toricGrad_single, viroCoeff_apply]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [heq]
  have hp0 : DifferentiableAt ℝ (fun y : Fin (n + 1) → ℝ ↦ y 0) (Fin.cons t x) :=
    (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).differentiableAt
  let tailL : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := Fin.tail
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  refine DifferentiableAt.fun_sum fun a _ ↦ ?_
  refine (DifferentiableAt.mul (hp0.rpow_const (Or.inl (by simp [ht.ne']))) ?_).const_mul _
  exact (hasFDerivAt_monomialRpow a.1 hx).differentiableAt.comp (Fin.cons t x)
    tailL.differentiableAt

/-- **Theorem 4.5 (Block-triangular Jacobian identity, Eq. (4.1))**
(`main.tex:2079-2091`): at any $(t, x) \in \mathbb{R}_{>0} \times
\mathbb{R}^n_{>0}$ solving `critSystem Apos Aneg (viroCoeff c h t) x = 0`, the Jacobian matrix
$J_F(t, x)$ has top row $(\partial_t f_t(x), 0, \dots, 0)$ with $\partial_t f_t(x) < 0$ and
lower-right $n \times n$ block $\mathrm{diag}(x)\,\mathrm{Hess}(f_t)(x)$, hence
$\det(J_F(t, x)) = \partial_t f_t(x) \cdot (\prod_i x_i) \cdot \det(\mathrm{Hess}(f_t)(x))$,
proved under standard Lean axioms. -/
theorem viroCritJacobianSignomial_block_eq {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n)
    (hcrit : critSystem Apos Aneg (viroCoeff c h t) x = 0) :
    let M := viroCritJacobianSignomial Apos Aneg c h t x
    let ft := viroSignomial Apos Aneg c h t
    M 0 0 = -∑ b : ↥Aneg,
        c ⟨b.1, Finset.mem_union_right _ b.2⟩ * h ⟨b.1, Finset.mem_union_right _ b.2⟩ *
          t ^ (h ⟨b.1, Finset.mem_union_right _ b.2⟩ - 1) * Signomial.monomialRpow b.1 x ∧
      M 0 0 < 0 ∧
      (∀ j : Fin n, M 0 j.succ = 0) ∧
      (∀ i j : Fin n, M i.succ j.succ = x i * hessianMatrix (evalSignomial ft) x i j) ∧
      M.det = M 0 0 * (∏ i : Fin n, x i) * (hessianMatrix (evalSignomial ft) x).det := by
  intro M ft
  rw [isLiftingHeight_iff] at hh
  have hsing : x ∈ posSingSet ft := by
    dsimp [ft]; rw [viroSignomial_def]; exact (critSystem_eq_zero_iff hx).mp hcrit
  have hfd0 := hasFDerivAt_viroCritMapSignomial_zero Apos Aneg c h ht hx
  have hM00 : M 0 0 = -∑ b : ↥Aneg,
      c ⟨b.1, Finset.mem_union_right _ b.2⟩ * h ⟨b.1, Finset.mem_union_right _ b.2⟩ *
        t ^ (h ⟨b.1, Finset.mem_union_right _ b.2⟩ - 1) * Signomial.monomialRpow b.1 x := by
    dsimp [M]; rw [viroCritJacobianSignomial_def, jacobianMatrix_apply, hfd0.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one,
      Fin.succ_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    rw [split_union_sum hdisj]
    have hpos0 : ∑ a : ↥Apos, signVec Apos Aneg ⟨a.1, Finset.mem_union_left _ a.2⟩ *
        c ⟨a.1, Finset.mem_union_left _ a.2⟩ *
        (Signomial.monomialRpow a.1 x * h ⟨a.1, Finset.mem_union_left _ a.2⟩ *
          t ^ (h ⟨a.1, Finset.mem_union_left _ a.2⟩ - 1)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have hha : h ⟨a.1, Finset.mem_union_left _ a.2⟩ = 0 :=
          hh.2 _ (Finset.disjoint_left.mp hdisj a.2)
        simp [hha]
    rw [hpos0, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [signVec_of_mem_right hdisj b.2]; ring
  have hM00_neg : M 0 0 < 0 := by
    rw [hM00, neg_lt_zero]
    have : Nonempty ↥Aneg := hneg.to_subtype
    refine Finset.sum_pos (fun b _ ↦ ?_) Finset.univ_nonempty
    have hcb : 0 < c ⟨b.1, Finset.mem_union_right _ b.2⟩ := mem_posCoeffOrthant_iff.mp hc _
    have hhb : 0 < h ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
      hh.1 ⟨b.1, Finset.mem_union_right _ b.2⟩ b.2
    have htp : 0 < t ^ (h ⟨b.1, Finset.mem_union_right _ b.2⟩ - 1) :=
      Real.rpow_pos_of_pos ht _
    have hmon : 0 < Signomial.monomialRpow b.1 x := Signomial.monomialRpow_pos b.1 hx
    positivity
  have hM0j : ∀ j : Fin n, M 0 j.succ = 0 := fun j ↦ by
    dsimp [M]; rw [viroCritJacobianSignomial_def, jacobianMatrix_apply, hfd0.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply]
    have hzero_term (a : ↑(Apos ∪ Aneg)) :
        signVec Apos Aneg a * c a * (Signomial.monomialRpow a.1 x * h a * t ^ (h a - 1) *
          (if (0 : Fin (n + 1)) = j.succ then (1 : ℝ) else 0) +
          t ^ h a * ∑ k : Fin n, a.1 k * (x k)⁻¹ * Signomial.monomialRpow a.1 x *
            (if k.succ = j.succ then (1 : ℝ) else 0)) =
        (x j)⁻¹ * (signVec Apos Aneg a * (c a * t ^ h a) * a.1 j *
          Signomial.monomialRpow a.1 x) := by
      have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Fin.succ_inj.ne.mpr hk])
        (fun hj' ↦ absurd (Finset.mem_univ j) hj')]
      simp [hne]
      ring
    simp_rw [hzero_term, ← Finset.mul_sum]
    have hgrad_sum : ∑ a : ↑(Apos ∪ Aneg),
        signVec Apos Aneg a * (c a * t ^ h a) * a.1 j * Signomial.monomialRpow a.1 x =
        toricGrad ft x j := by
      simp only [ft, viroSignomial_def, signomialOfNonsigned_def, toricGrad_finset_sum,
        toricGrad_single, viroCoeff_apply]
    rw [hgrad_sum, (mem_posSingSet_iff.mp hsing).2.2 j, mul_zero]
  have hMij : ∀ i j : Fin n, M i.succ j.succ = x i * hessianMatrix (evalSignomial ft) x i j := by
    intro i j
    dsimp [M]; rw [viroCritJacobianSignomial_def, jacobianMatrix_apply]
    let tx : Fin (n + 1) → ℝ := Fin.cons t x
    let ej : Fin n → ℝ := Pi.single j 1
    let γ : ℝ → Fin (n + 1) → ℝ := fun u ↦ Fin.cons t (x + u • ej)
    have hγ0 : γ 0 = tx := by simp [γ, tx]
    have hγ_eq : γ = fun u ↦ tx + u • Pi.single j.succ (1 : ℝ) := by
      ext u k
      refine Fin.cases ?_ (fun m ↦ ?_) k
      · simp [γ, tx, Fin.succ_ne_zero]
      · simp [γ, tx, ej, Pi.single_apply, Fin.succ_inj]
    have hγ_deriv : HasDerivAt γ (Pi.single j.succ 1) 0 := by
      rw [hγ_eq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j.succ (1 : ℝ))).const_add tx
    have hdiff :
        DifferentiableAt ℝ (fun y ↦ viroCritMapSignomial Apos Aneg c h y i.succ) (γ 0) := by
      rw [hγ0]; exact differentiableAt_viroCritMapSignomial_succ Apos Aneg c h ht hx i
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_deriv
    have hcomp_deriv : fderiv ℝ (fun y ↦ viroCritMapSignomial Apos Aneg c h y i.succ)
        tx (Pi.single j.succ 1) =
        deriv (fun u ↦ viroCritMapSignomial Apos Aneg c h (γ u) i.succ) 0 := by
      rw [← hγ0, ← hcomp.deriv]; rfl
    have hopen := (Signomial.isOpen_posOrthant n).mem_nhds hx
    have htend_x : Tendsto (fun u : ℝ ↦ x + u • ej) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have hc : ContinuousAt (fun u : ℝ ↦ x + u • ej) (0 : ℝ) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      rwa [ContinuousAt, zero_smul, add_zero] at hc
    have hev_u : (fun u : ℝ ↦ viroCritMapSignomial Apos Aneg c h (γ u) i.succ) =ᶠ[𝓝 0]
        fun u : ℝ ↦ (x + u • ej) i *
          fderiv ℝ (evalSignomial ft) (x + u • ej) (Pi.single i 1) := by
      filter_upwards [htend_x.eventually hopen] with u hu
      dsimp [γ]
      rw [viroCritMapSignomial_def, critSystem_succ, Fin.cons_zero, Fin.tail_cons,
        ← viroSignomial_def, ← fderiv_evalSignomial_single_mul ft hu i]
      rfl
    have hev_x : (fun z : Fin n → ℝ ↦ fderiv ℝ (evalSignomial ft) z (Pi.single i 1)) =ᶠ[𝓝 x]
        fun z : Fin n → ℝ ↦ (z i)⁻¹ * ∑ a ∈ ft.support, ft a * a i * Signomial.monomialRpow a z :=
      Filter.eventually_of_mem hopen fun z hz ↦ fderiv_evalSignomial_single_eq ft hz i
    have hdiff_fd : DifferentiableAt ℝ
        (fun z : Fin n → ℝ ↦ fderiv ℝ (evalSignomial ft) z (Pi.single i 1)) x := by
      have hproj_i : HasFDerivAt (fun z : Fin n → ℝ ↦ z i)
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) x :=
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
      have hinv := (hasDerivAt_inv (Signomial.mem_posOrthant_iff.mp hx i).ne').comp_hasFDerivAt
        x hproj_i
      have hsum : HasFDerivAt
          (fun z : Fin n → ℝ ↦ ∑ a ∈ ft.support, ft a * a i * Signomial.monomialRpow a z)
          (∑ a ∈ ft.support, (ft a * a i) • ∑ k : Fin n,
            (a k * (x k)⁻¹ * Signomial.monomialRpow a x) •
              (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
        HasFDerivAt.fun_sum fun a _ ↦ (hasFDerivAt_monomialRpow a hx).const_mul (ft a * a i)
      exact ((hinv.mul hsum).congr_of_eventuallyEq hev_x).differentiableAt
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • ej) ej 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add x
      simpa using this
    have hfd_at0 :
        HasFDerivAt (fun z : Fin n → ℝ ↦ fderiv ℝ (evalSignomial ft) z (Pi.single i 1))
          (fderiv ℝ (fun z : Fin n → ℝ ↦ fderiv ℝ (evalSignomial ft) z (Pi.single i 1)) x)
          (x + (0 : ℝ) • ej) := by
      simpa using hdiff_fd.hasFDerivAt
    have hfd_deriv : HasDerivAt
        (fun u : ℝ ↦ fderiv ℝ (evalSignomial ft) (x + u • ej) (Pi.single i 1))
        (hessianMatrix (evalSignomial ft) x j i) 0 := by
      rw [hessianMatrix_apply]
      exact hfd_at0.comp_hasDerivAt (0 : ℝ) hline
    have hxi_deriv : HasDerivAt (fun u : ℝ ↦ (x + u • ej) i) (ej i) 0 :=
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
    have hprod_deriv := (hxi_deriv.mul hfd_deriv).congr_of_eventuallyEq hev_u
    have hfd_at_x : fderiv ℝ (evalSignomial ft) x (Pi.single i 1) = 0 := by
      rw [(mem_posSingSet_iff_fderiv_eq_zero.mp hsing).2.2]; simp
    rw [hcomp_deriv, hprod_deriv.deriv]
    simp only [zero_smul, add_zero, hfd_at_x, mul_zero, zero_add]
    have hsym :
        hessianMatrix (evalSignomial ft) x j i = hessianMatrix (evalSignomial ft) x i j := by
      have hh := isHermitian_hessianMatrix_evalSignomial ft hx
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
      simpa [Matrix.transpose_apply] using (congrFun (congrFun hh j) i).symm
    rw [hsym]
  have hdet : M.det = M 0 0 * (∏ i : Fin n, x i) * (hessianMatrix (evalSignomial ft) x).det := by
    have hblock := Matrix.twoBlockTriangular_det' M (fun k : Fin (n + 1) ↦ k = 0)
      fun i hi j hj ↦ by
        subst hi
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        exact hM0j j'
    have h0_eq : (M.toSquareBlockProp (fun k : Fin (n + 1) ↦ k = 0)).det = M 0 0 := by
      let e0 : Unique {k : Fin (n + 1) // k = 0} :=
        ⟨⟨⟨0, rfl⟩⟩, fun k ↦ Subtype.ext k.2⟩
      rw [Matrix.det_unique]
      change M ↑(default : {k : Fin (n + 1) // k = 0})
        ↑(default : {k : Fin (n + 1) // k = 0}) = M 0 0
      rw [(default : {k : Fin (n + 1) // k = 0}).2]
    have h0_eq' :
        @Matrix.det _ _ (Subtype.fintype fun k : Fin (n + 1) ↦ k = 0) _ _
          (M.toSquareBlockProp (fun k : Fin (n + 1) ↦ k = 0)) = M 0 0 := by
      have hf : (Subtype.fintype fun k : Fin (n + 1) ↦ k = 0) = Fintype.subtypeEq 0 :=
        Subsingleton.elim _ _
      exact (congrArg (fun inst ↦ @Matrix.det _ _ inst _ _
        (M.toSquareBlockProp (fun k : Fin (n + 1) ↦ k = 0))) hf).trans h0_eq
    let eSucc : Fin n ≃ {k : Fin (n + 1) // ¬k = 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun k ↦ k.1.pred k.2
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun k ↦ Subtype.ext (Fin.succ_pred k.1 k.2) }
    have h1_eq : (M.toSquareBlockProp (fun k : Fin (n + 1) ↦ ¬k = 0)).det =
        (∏ i : Fin n, x i) * (hessianMatrix (evalSignomial ft) x).det := by
      rw [← Matrix.det_reindex_self eSucc.symm]
      have hre : Matrix.reindex eSucc.symm eSucc.symm
          (M.toSquareBlockProp (fun k : Fin (n + 1) ↦ ¬k = 0)) =
          Matrix.diagonal x * hessianMatrix (evalSignomial ft) x := by
        ext i j
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.toSquareBlockProp_def, Matrix.of_apply, eSucc, Matrix.diagonal_mul]
        exact hMij i j
      rw [hre, Matrix.det_mul, Matrix.det_diagonal]
    exact hblock.trans ((congrArg₂ (· * ·) h0_eq' h1_eq).trans (mul_assoc _ _ _).symm)
  exact ⟨hM00, hM00_neg, hM0j, hMij, hdet⟩

/-- **Theorem 4.5 (signomial form)** (`main.tex:2067-2091`): for full-dimensional nonseparable
$(\mathcal{A}_+, \mathcal{A}_-)$ with
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, $c \in
\mathbb{R}^{\mathcal{A}}_{>0}$, and real lifting height $h \colon \mathcal{A} \to \mathbb{R}$
lifting $\mathcal{A}_-$, every positive solution $(t, x) \in \mathbb{R}_{>0} \times
\mathbb{R}^n_{>0}$ of $F(c \star t^h, x) = 0$ satisfies $\det(J_F(t, x)) < 0$, proved under
standard Lean axioms. -/
theorem det_viroCritJacobianSignomial_neg {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg)) (hneg : Aneg.Nonempty)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n)
    (hcrit : critSystem Apos Aneg (viroCoeff c h t) x = 0) :
    (viroCritJacobianSignomial Apos Aneg c h t x).det < 0 := by
  have hdisj := (isNonseparable_iff.mp hns).1
  obtain ⟨_, h00_neg, _, _, hdet⟩ := viroCritJacobianSignomial_block_eq hdisj hneg hc hh ht hx hcrit
  have hsing : x ∈ posSingSet (viroSignomial Apos Aneg c h t) := by
    rw [viroSignomial_def]
    exact (critSystem_eq_zero_iff hx).mp hcrit
  have hft_supp : viroSignomial Apos Aneg c h t ∈ signomialSet Apos Aneg :=
    mem_signomialSet_iff.mpr (hasSignedSupport_viroSignomial hdisj hc h ht)
  have hhess_pos : 0 < (hessianMatrix (evalSignomial (viroSignomial Apos Aneg c h t)) x).det :=
    det_hessianMatrix_pos_of_isNonseparable_mem_posSingSet hfull hns hrelint hft_supp hsing
  have hprod_pos : 0 < ∏ i : Fin n, x i :=
    Finset.prod_pos fun i _ ↦ Signomial.mem_posOrthant_iff.mp hx i
  rw [hdet]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h00_neg hprod_pos) hhess_pos

/-- **Theorem 4.5 (nonvanishing Jacobian determinant, signomial form)**
(`main.tex:2067-2091`), proved under standard Lean axioms.
-/
theorem det_viroCritJacobianSignomial_ne_zero {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg)) (hneg : Aneg.Nonempty)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n)
    (hcrit : critSystem Apos Aneg (viroCoeff c h t) x = 0) :
    (viroCritJacobianSignomial Apos Aneg c h t x).det ≠ 0 :=
  (det_viroCritJacobianSignomial_neg hns hfull hneg hrelint hc hh ht hx hcrit).ne

/-- **Theorem 4.5 (integer exponents)** (`main.tex:2067-2091`): if
$(\mathcal{A}_+, \mathcal{A}_-) \subseteq \mathbb{Z}^n \times
\mathbb{Z}^n$ is disjoint, full dimensional, nonseparable with
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, and
$\mathcal{A}_- \neq \varnothing$, then every positive solution $(t, x) \in \mathbb{R}_{>0} \times
\mathbb{R}^n_{>0}$ of $F(c \star t^h, x) = 0$ is nonsingular ($\det(J_F(t, x)) \ne 0$), proved
under standard Lean axioms. -/
theorem det_viroCritJacobian_ne_zero {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)}
    (hfull : IsFullDim (castSupport (Apos ∪ Aneg))) (hneg : Aneg.Nonempty)
    (hns : IsNonseparable (castSupport Apos) (castSupport Aneg))
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n)
    (hcrit : critSystem (castSupport Apos) (castSupport Aneg)
      (viroCoeff (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) t) x = 0) :
    (viroCritJacobian Apos Aneg c h t x).det ≠ 0 := by
  have hunion : castSupport Apos ∪ castSupport Aneg = castSupport (Apos ∪ Aneg) := by
    convert (castSupport_union Apos Aneg).symm
  have hneg' : (castSupport Aneg).Nonempty := by
    obtain ⟨b, hb⟩ := hneg; exact ⟨castExp b, mem_castSupport_castExp_iff.mpr hb⟩
  have hc' : castSignedFun Apos Aneg c ∈ posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg) :=
    mem_posCoeffOrthant_iff.mpr fun a ↦ by
      have ha2 : a.1 ∈ castSupport (Apos ∪ Aneg) := hunion ▸ a.2
      obtain ⟨u, hu, heq⟩ := mem_castSupport_iff.mp ha2
      have ha_eq : a = ⟨castExp u, by rw [heq]; exact a.2⟩ := Subtype.ext heq.symm
      rw [ha_eq, castSignedFun_castExp Apos Aneg c u hu]
      exact mem_posCoeffOrthant_iff.mp hc _
  have hh' := isLiftingHeight_castSignedFun hh
  rw [viroCritJacobian_def]
  exact det_viroCritJacobianSignomial_ne_zero hns (by rwa [hunion]) hneg' hrelint hc' hh' ht hx
    hcrit

/-- **Theorem 4.5 (unique critical solution is nonsingular, signomial form)**
(`main.tex:2067-2073`): for a full-dimensional
nonseparable signed support $(\mathcal{A}_+, \mathcal{A}_-) \subseteq \mathbb{R}^n \times
\mathbb{R}^n$ with $\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$,
$\mathcal{A}_- \neq \varnothing$, and any real lifting height $h \colon \mathcal{A} \to
\mathbb{R}$, the unique critical parameter $t_*$ extends to a unique positive solution $(t_*, x_*)$
with $\det(J_F(t_*, x_*)) \ne 0$, proved under standard Lean axioms. -/
theorem nonsingular_unique_critParam_signomial_of_isNonseparable {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg)) (hneg : Aneg.Nonempty)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    ∃! tx : ℝ × (Fin n → ℝ), 0 < tx.1 ∧ tx.2 ∈ Signomial.posOrthant n ∧
      critSystem Apos Aneg (viroCoeff c h tx.1) tx.2 = 0 ∧
      tx.1 ∈ interiorCritParamSet Apos Aneg c h ∧
      (∀ t', t' ∈ interiorCritParamSet Apos Aneg c h → t' = tx.1) ∧
      (viroCritJacobianSignomial Apos Aneg c h tx.1 tx.2).det ≠ 0 := by
  obtain ⟨⟨t_star, x_star⟩, ⟨ht_pos, hx_orth, hcrit⟩, huniq⟩ :=
    existsUnique_viroCritSol_of_isNonseparable_signomial hns hfull hneg hrelint hc hh
  have hsing_t : x_star ∈ posSingSet (viroSignomial Apos Aneg c h t_star) := by
    rw [viroSignomial_def]
    exact (critSystem_eq_zero_iff hx_orth).mp hcrit
  have ht_mem : t_star ∈ interiorCritParamSet Apos Aneg c h :=
    mem_interiorCritParamSet_iff_posSingSet.mpr ⟨ht_pos, x_star, hsing_t⟩
  have ht_uniq : ∀ t', t' ∈ interiorCritParamSet Apos Aneg c h → t' = t_star := by
    intro t' ht'
    obtain ⟨ht'_pos, x', hx'_sing⟩ := mem_interiorCritParamSet_iff_posSingSet.mp ht'
    rw [viroSignomial_def] at hx'_sing
    have hx'_orth := (mem_posSingSet_iff.mp hx'_sing).1
    have hcrit' := (critSystem_eq_zero_iff hx'_orth).mpr hx'_sing
    exact congrArg Prod.fst (huniq (t', x') ⟨ht'_pos, hx'_orth, hcrit'⟩)
  have hjac := det_viroCritJacobianSignomial_ne_zero hns hfull hneg hrelint hc hh ht_pos hx_orth
    hcrit
  refine ⟨(t_star, x_star), ⟨ht_pos, hx_orth, hcrit, ht_mem, ht_uniq, hjac⟩, ?_⟩
  rintro ⟨t', x'⟩ ⟨ht'_pos, hx'_orth, hcrit', _, _, _⟩
  exact huniq (t', x') ⟨ht'_pos, hx'_orth, hcrit'⟩

/-- **Theorem 4.5 (unique critical solution is nonsingular, integer exponents)**
(`main.tex:2067-2073`): for a full-dimensional
nonseparable signed support $(\mathcal{A}_+, \mathcal{A}_-) \subseteq \mathbb{Z}^n \times
\mathbb{Z}^n$ with $\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, the
unique critical parameter $t_* \in S$ extends to a unique positive solution $(t_*, x_*) \in
\mathbb{R}_{>0} \times \mathbb{R}^n_{>0}$ with $\det(J_F(t_*, x_*)) \ne 0$, proved under standard
Lean axioms. -/
theorem nonsingular_unique_critParam_of_isNonseparable {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)}
    (hfull : IsFullDim (castSupport (Apos ∪ Aneg))) (hneg : Aneg.Nonempty)
    (hns : IsNonseparable (castSupport Apos) (castSupport Aneg))
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    ∃! tx : ℝ × (Fin n → ℝ), 0 < tx.1 ∧ tx.2 ∈ Signomial.posOrthant n ∧
      critSystem (castSupport Apos) (castSupport Aneg)
        (viroCoeff (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) tx.1) tx.2 = 0 ∧
      tx.1 ∈ laurentInteriorCritParamSet Apos Aneg c h ∧
      (∀ t', t' ∈ laurentInteriorCritParamSet Apos Aneg c h → t' = tx.1) ∧
      (viroCritJacobian Apos Aneg c h tx.1 tx.2).det ≠ 0 := by
  obtain ⟨⟨t_star, x_star⟩, ⟨ht_pos, hx_orth, hcrit⟩, huniq⟩ :=
    existsUnique_viroCritSol_of_isNonseparable hfull hneg hns hrelint hc hh
  have hsing_t : x_star ∈ posSingSet (laurentToSignomial (viroLaurent Apos Aneg c h t_star)) := by
    rw [laurentToSignomial_viroLaurent, viroSignomial_def]
    exact (critSystem_eq_zero_iff hx_orth).mp hcrit
  have ht_mem : t_star ∈ laurentInteriorCritParamSet Apos Aneg c h :=
    mem_laurentInteriorCritParamSet_iff_posSingSet.mpr ⟨ht_pos, x_star, hsing_t⟩
  have ht_uniq : ∀ t', t' ∈ laurentInteriorCritParamSet Apos Aneg c h → t' = t_star := by
    intro t' ht'
    obtain ⟨ht'_pos, x', hx'_sing⟩ := mem_laurentInteriorCritParamSet_iff_posSingSet.mp ht'
    rw [laurentToSignomial_viroLaurent, viroSignomial_def] at hx'_sing
    have hx'_orth := (mem_posSingSet_iff.mp hx'_sing).1
    have hcrit' := (critSystem_eq_zero_iff hx'_orth).mpr hx'_sing
    exact congrArg Prod.fst (huniq (t', x') ⟨ht'_pos, hx'_orth, hcrit'⟩)
  have hjac :=
    det_viroCritJacobian_ne_zero hfull hneg hns hrelint hc hh ht_pos hx_orth hcrit
  refine ⟨(t_star, x_star), ⟨ht_pos, hx_orth, hcrit, ht_mem, ht_uniq, hjac⟩, ?_⟩
  rintro ⟨t', x'⟩ ⟨ht'_pos, hx'_orth, hcrit', _, _, _⟩
  exact huniq (t', x') ⟨ht'_pos, hx'_orth, hcrit'⟩

end Theorem45

/-! ### 2. Theorem C: Introductory one-solution theorem -/

section TheoremC

/-- **Theorem C (introductory 1-solution theorem, relative-interior form)**
(`main.tex:286-291`): for a real signomial $f$ with nonempty negative
support, full-dimensional $\mathrm{conv}(\mathcal{A}_+)$, nonseparable signed support
$(\mathcal{A}_+, \mathcal{A}_-)$, and
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, the critical parameter
set $T$ (`allFacesCritParamSet`) has exactly one element $t_*$, the signomial
$f_{c(t_*)}$ has a unique positive singular zero $x_*$, and $(t_*, x_*)$ is a nondegenerate zero of
the critical system, proved under standard Lean axioms. -/
theorem thm_alphabetic_1sol_relint {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n)
    (hneg : (negSupport f).Nonempty) (hfull : IsFullDim (posSupport f))
    (hns : IsNonseparable (posSupport f) (negSupport f))
    (hrelint : (negSupport f : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (posSupport f))) :
    let Apos := posSupport f
    let Aneg := negSupport f
    let c := nonsignedCoeff Apos Aneg f
    let h := unitNegHeight Apos Aneg
    ((allFacesCritParamSet Apos Aneg c h).Finite ∧
      (allFacesCritParamSet Apos Aneg c h).ncard = 1 ∧
      ∃! t_star : ℝ, t_star ∈ allFacesCritParamSet Apos Aneg c h) ∧
    ∃ t_star ∈ allFacesCritParamSet Apos Aneg c h, 0 < t_star ∧
      (posSingSet (viroSignomial Apos Aneg c h t_star)).Finite ∧
      (posSingSet (viroSignomial Apos Aneg c h t_star)).ncard = 1 ∧
      (∃! x_star : Fin n → ℝ, x_star ∈ posSingSet (viroSignomial Apos Aneg c h t_star)) ∧
      ∃ x_star ∈ posSingSet (viroSignomial Apos Aneg c h t_star),
        (viroCritJacobianSignomial Apos Aneg c h t_star x_star).det ≠ 0 := by
  intro Apos Aneg c h
  have hf_supp : HasSignedSupport f Apos Aneg := by rw [hasSignedSupport_def]; exact ⟨rfl, rfl⟩
  have hdisj : Disjoint Apos Aneg := disjoint_posSupport_negSupport f
  have hsub_pos : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos :=
    hrelint.trans intrinsicInterior_subset
  have hHull_eq : supportHull (Apos ∪ Aneg) = supportHull Apos :=
    supportHull_union_eq_left hsub_pos
  have hfull_union : IsFullDim (Apos ∪ Aneg) := by
    rw [isFullDim_iff, supportDim_union_eq_left hsub_pos]
    exact isFullDim_iff.mp hfull
  have hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)) := by
    rw [hHull_eq]; exact polytopeVertices_supportHull_subset Apos
  have hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) := mem_posCoeffOrthant_iff.mpr fun a ↦ by
    dsimp [c]; rw [nonsignedCoeff_apply, abs_pos]
    have ha_supp : a.1 ∈ f.support := by rw [hf_supp.support_eq]; exact a.2
    exact Finsupp.mem_support_iff.mp ha_supp
  have hh := isLiftingHeight_unitNegHeight Apos Aneg
  have htrunc_pos : truncSupport Apos (supportHull Apos) = Apos := by
    ext a; simp only [mem_truncSupport_iff, and_iff_left_iff_imp]
    exact fun ha ↦ subset_supportHull Apos ha
  have htrunc_neg : truncSupport Aneg (supportHull Apos) = Aneg := by
    ext b; simp only [mem_truncSupport_iff, and_iff_left_iff_imp]
    exact fun hb ↦ intrinsicInterior_subset (hrelint hb)
  have hnsΓ : IsNonseparable
      (truncSupport Apos (supportHull Apos)) (truncSupport Aneg (supportHull Apos)) := by
    simpa only [htrunc_pos, htrunc_neg] using hns
  obtain ⟨t_star, ht_mem, ht_uniq⟩ := existsUnique_mem_critParamSet_of_isNonseparable hdisj hneg
    (Convex.isFace_self _) hrelint hnsΓ hc hh
  have hcrit_eq_all : critParamSet Apos Aneg c h = allFacesCritParamSet Apos Aneg c h := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht_pos, Γ', hΓ', x, hx⟩ := mem_critParamSet_iff_posSingSet.mp ht
      rw [mem_negActiveFaces_iff] at hΓ'
      rw [mem_allFacesCritParamSet_iff]
      exact ⟨Γ', (isFace_negCarrierFace Apos Aneg).trans (isPolytope_supportHull (Apos ∪ Aneg))
        hΓ'.1, hΓ'.2.mono Set.inter_subset_left, ht_pos, x, hx⟩
    · intro ht
      rw [mem_allFacesCritParamSet_iff] at ht
      obtain ⟨F, hF_face, hF_ne, ht_pos, x, hx_sing⟩ := ht
      obtain ⟨hx_orth, hx_eval, _⟩ := mem_posSingSet_iff.mp hx_sing
      have hF_neg : (F ∩ (Aneg : Set (Fin n → ℝ))).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hP := isPolytope_supportHull (Apos ∪ Aneg)
        have hext := hF_face.eq_convexHull_extremePoints hP
        have hext_ne : ((supportHull (Apos ∪ Aneg)).extremePoints ℝ ∩ F).Nonempty := by
          by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0
          rw [h0, convexHull_empty] at hext; exact hF_ne.ne_empty hext
        obtain ⟨v, hv_ext, hv_F⟩ := hext_ne
        have hneg_emp : truncSupport Aneg F = ∅ := by
          ext b; simp only [mem_truncSupport_iff, Finset.notMem_empty, iff_false]
          exact fun ⟨hb_neg, hbF⟩ ↦ Set.ext_iff.mp hemp b |>.mp ⟨hbF, hb_neg⟩
        have hev_pos : 0 < evalSignomial (truncation (viroSignomial Apos Aneg c h t) F) x := by
          rw [viroSignomial_def, ← signomialOfNonsigned_restrictSignedCoeff,
            evalSignomial_signomialOfNonsigned (hneg_emp ▸ Finset.disjoint_empty_right _)]
          have hneg0 : ∑ b : ↑(truncSupport Aneg F),
              restrictSignedCoeff F (viroCoeff c h t) ⟨b.1, Finset.mem_union_right _ b.2⟩ *
                Signomial.monomialRpow b.1 x = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by
              have hb_emp : b.1 ∈ (∅ : Finset (Fin n → ℝ)) := hneg_emp ▸ b.2
              exact absurd hb_emp (Finset.notMem_empty _)
          rw [hneg0, sub_zero]
          have : Nonempty ↑(truncSupport Apos F) :=
            ⟨⟨v, mem_truncSupport_iff.mpr ⟨hvert (mem_polytopeVertices_iff.mpr hv_ext), hv_F⟩⟩⟩
          exact Finset.sum_pos (fun a _ ↦ by
            rw [restrictSignedCoeff_apply, viroCoeff_apply]
            exact mul_pos
              (mul_pos (mem_posCoeffOrthant_iff.mp hc _) (Real.rpow_pos_of_pos ht_pos _))
              (Signomial.monomialRpow_pos a.1 hx_orth)) Finset.univ_nonempty
        exact hev_pos.ne' hx_eval
      obtain ⟨b₀, hb₀F, hb₀_neg⟩ := hF_neg
      have hb₀_int : b₀ ∈ intrinsicInterior ℝ (supportHull (Apos ∪ Aneg)) :=
        hHull_eq ▸ hrelint hb₀_neg
      have hP := isPolytope_supportHull (Apos ∪ Aneg)
      have hF_full : F = supportHull (Apos ∪ Aneg) := by
        have h1 : supportHull (Apos ∪ Aneg) = Convex.minimalFace (supportHull (Apos ∪ Aneg)) b₀ :=
          (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP (Convex.isFace_self _)
            (intrinsicInterior_subset hb₀_int)).mpr hb₀_int
        exact Subset.antisymm hF_face.subset (h1 ▸ Convex.minimalFace_subset hF_face hb₀F)
      have hneg_face_full : negCarrierFace Apos Aneg = supportHull (Apos ∪ Aneg) := by
        have hface := isFace_negCarrierFace Apos Aneg
        have hb₀_nc := subset_negCarrierFace Apos Aneg hb₀_neg
        have h1 : supportHull (Apos ∪ Aneg) = Convex.minimalFace (supportHull (Apos ∪ Aneg)) b₀ :=
          (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP (Convex.isFace_self _)
            (intrinsicInterior_subset hb₀_int)).mpr hb₀_int
        exact Subset.antisymm hface.subset (h1 ▸ Convex.minimalFace_subset hface hb₀_nc)
      exact mem_critParamSet_iff_posSingSet.mpr ⟨ht_pos, F,
        mem_negActiveFaces_iff.mpr ⟨hneg_face_full ▸ hF_face, ⟨b₀, hb₀F, hb₀_neg⟩⟩, x, hx_sing⟩
  have hall_set : allFacesCritParamSet Apos Aneg c h = {t_star} := by
    rw [← hcrit_eq_all]
    ext t
    exact ⟨fun ht ↦ Set.mem_singleton_iff.mpr (ht_uniq t ht), fun ht ↦ by
      rwa [Set.mem_singleton_iff.mp ht]⟩
  have hpart1 : (allFacesCritParamSet Apos Aneg c h).Finite ∧
      (allFacesCritParamSet Apos Aneg c h).ncard = 1 ∧
      ∃! t_star : ℝ, t_star ∈ allFacesCritParamSet Apos Aneg c h :=
    ⟨by rw [hall_set]; exact Set.finite_singleton t_star,
      by rw [hall_set, Set.ncard_singleton],
      ⟨t_star, by rwa [← hcrit_eq_all], fun t ht ↦ ht_uniq t (hcrit_eq_all ▸ ht)⟩⟩
  have ht_int : t_star ∈ interiorCritParamSet Apos Aneg c h := by
    rwa [← critParamSet_eq_interiorCritParamSet_of_relint hneg hrelint c h]
  obtain ⟨ht_pos, x_star, hx_sing⟩ := mem_interiorCritParamSet_iff_posSingSet.mp ht_int
  have hft_supp : viroSignomial Apos Aneg c h t_star ∈ signomialSet Apos Aneg :=
    mem_signomialSet_iff.mpr (hasSignedSupport_viroSignomial hdisj hc h ht_pos)
  obtain ⟨hfin_x, hcard_x, huniq_x⟩ :=
    ncard_posSingSet_eq_one_of_isNonseparable hfull_union hns hrelint hft_supp ⟨x_star, hx_sing⟩
  have hx_orth : x_star ∈ Signomial.posOrthant n := (mem_posSingSet_iff.mp hx_sing).1
  have hcrit : critSystem Apos Aneg (viroCoeff c h t_star) x_star = 0 :=
    (critSystem_eq_zero_iff hx_orth).mpr (by rw [← viroSignomial_def]; exact hx_sing)
  have hjac : (viroCritJacobianSignomial Apos Aneg c h t_star x_star).det ≠ 0 :=
    det_viroCritJacobianSignomial_ne_zero hns hfull_union hneg hrelint hc hh ht_pos hx_orth hcrit
  exact ⟨hpart1, t_star, by rwa [← hcrit_eq_all], ht_pos, hfin_x, hcard_x, huniq_x,
    x_star, hx_sing, hjac⟩

/-- **Theorem C (introductory 1-solution theorem)** (`main.tex:286-291`): for a real signomial
$f$ with nonempty negative support, full-dimensional
$\mathrm{conv}(\mathcal{A}_+)$, nonseparable signed support $(\mathcal{A}_+, \mathcal{A}_-)$, and
$\mathcal{A}_- \subseteq \mathrm{int}(\mathrm{conv}(\mathcal{A}_+))$, the critical parameter set
$T$ (`allFacesCritParamSet`) has exactly one element $t_*$, the signomial $f_{c(t_*)}$ has a
unique positive singular zero $x_*$, and $(t_*, x_*)$ is a nondegenerate zero of the critical
system, proved under standard Lean axioms. -/
theorem thm_alphabetic_1sol {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n)
    (hneg : (negSupport f).Nonempty) (hfull : IsFullDim (posSupport f))
    (hns : IsNonseparable (posSupport f) (negSupport f))
    (hint : (negSupport f : Set (Fin n → ℝ)) ⊆ interior (supportHull (posSupport f))) :
    let Apos := posSupport f
    let Aneg := negSupport f
    let c := nonsignedCoeff Apos Aneg f
    let h := unitNegHeight Apos Aneg
    ((allFacesCritParamSet Apos Aneg c h).Finite ∧
      (allFacesCritParamSet Apos Aneg c h).ncard = 1 ∧
      ∃! t_star : ℝ, t_star ∈ allFacesCritParamSet Apos Aneg c h) ∧
    ∃ t_star ∈ allFacesCritParamSet Apos Aneg c h, 0 < t_star ∧
      (posSingSet (viroSignomial Apos Aneg c h t_star)).Finite ∧
      (posSingSet (viroSignomial Apos Aneg c h t_star)).ncard = 1 ∧
      (∃! x_star : Fin n → ℝ, x_star ∈ posSingSet (viroSignomial Apos Aneg c h t_star)) ∧
      ∃ x_star ∈ posSingSet (viroSignomial Apos Aneg c h t_star),
        (viroCritJacobianSignomial Apos Aneg c h t_star x_star).det ≠ 0 :=
  thm_alphabetic_1sol_relint f hneg hfull hns (hint.trans interior_subset_intrinsicInterior)

end TheoremC

end Papers.arxiv_2512_07373
