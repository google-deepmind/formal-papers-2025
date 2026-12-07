module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Position-Space Euclidean Spin Propagators

Formalizes Section 2 of `arXiv:2504.05850v2` (`gft2.tex`): the dimension parameter $\lambda$ with
$D = 2\lambda + 2$, numerator-form spin-$k$ propagators $Q_\nu^\alpha(x, y)$ (`\label{numform}`),
differential-form spin-$k$ propagators $Q_{\nu;\alpha}(x, y)$, endpoint swap antisymmetry,
double-edge product (`gft2.tex:347`), repeated-index contraction (`gft2.tex:352`), coordinate
partial differentiation (`\label{partialQ}`), low-spin numerator-to-differential transition
identities (`\label{ex1}`, `\label{ex2}`), and double-index Laplacian contraction (`\label{Qbb}`).

## Main declarations

* `lambdaDim`, `numPropagator`, `diffPropagator`.
* `numPropagator_swap`, `diffPropagator_swap`, `numPropagator_mul`, `sum_numPropagator_cons_cons`.
* `dropIndex`, `fderiv_numPropagator`, `partial_numPropagator`.
* `diffPropagator_zero`, `diffPropagator_one`, `diffPropagator_two`, `numPropagator_zero_unit`,
  `diffPropagator_one_zero_unit`, `diffPropagator_two_zero_unit`.
* `sum_diffPropagator_cons_cons`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 2
(`\label{Dl}`, `\label{numform}`, `\label{Qbb}`, `\label{partialQ}`, `\label{ex1}`,
`\label{ex2}`, lines 174--402).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Topology ENNReal
open Real Set

namespace Papers.arxiv_2504_05850

/-- Dimension parameter $\lambda = (D - 2) / 2$, so that $D = 2\lambda + 2$. -/
def lambdaDim (D : ℕ) : ℝ := ((D : ℝ) - 2) / 2

theorem lambdaDim_def (D : ℕ) : lambdaDim D = ((D : ℝ) - 2) / 2 := (rfl)

theorem two_mul_lambdaDim_add_two (D : ℕ) : 2 * lambdaDim D + 2 = (D : ℝ) := by
  rw [lambdaDim_def]
  ring

theorem lambdaDim_pos {D : ℕ} (hD : 2 < D) : 0 < lambdaDim D := by
  rw [lambdaDim_def]
  have hD' : (2 : ℝ) < D := by exact_mod_cast hD
  linarith

theorem lambdaDim_ne_zero {D : ℕ} (hD : D ≠ 2) : lambdaDim D ≠ 0 := by
  rw [lambdaDim_def]
  have hD' : (D : ℝ) ≠ 2 := by exact_mod_cast hD
  intro h
  apply hD'
  linarith

/-- Numerator-form spin-$k$ Euclidean propagator
$Q^\alpha_\nu(x, y) = \prod_{i=1}^k (y^{\alpha_i} - x^{\alpha_i}) / \|y - x\|^{2\lambda\nu + k}$
for $x \neq y$, guarded to `0` at $x = y$. -/
def numPropagator (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  if x = y then 0
  else (∏ i, (y (α i) - x (α i))) * ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ)))

theorem numPropagator_def (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    numPropagator D ν α x y =
      if x = y then 0
      else (∏ i, (y (α i) - x (α i))) * ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ))) :=
  (rfl)

@[simp]
theorem numPropagator_self (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    numPropagator D ν α x x = 0 := by
  simp [numPropagator]

theorem numPropagator_of_ne (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y) :
    numPropagator D ν α x y =
      (∏ i, (y (α i) - x (α i))) * ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ))) := by
  simp [numPropagator, hxy]

/-- Differential-form spin-$k$ Euclidean propagator
$Q_{\nu; \alpha}(x, y) = \partial_y^{\alpha_1} \cdots \partial_y^{\alpha_k}
\|y - x\|^{-(2\lambda\nu - k)}$ for $x \neq y$, guarded to `0` at $x = y$. -/
def diffPropagator (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  if x = y then 0
  else
    iteratedFDeriv ℝ k
      (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ))))
      y (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))

theorem diffPropagator_def (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    diffPropagator D ν α x y =
      if x = y then 0
      else
        iteratedFDeriv ℝ k
          (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ))))
          y (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)) :=
  (rfl)

@[simp]
theorem diffPropagator_self (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    diffPropagator D ν α x x = 0 := by
  simp [diffPropagator]

theorem diffPropagator_of_ne (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y) :
    diffPropagator D ν α x y =
      iteratedFDeriv ℝ k
        (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ))))
        y (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)) := by
  simp [diffPropagator, hxy]

/-! ### Antisymmetry, double-edge products, and repeated-index contractions -/

private lemma iteratedFDeriv_comp_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (f : E → F) (x : E) :
    iteratedFDeriv ℝ n (fun u ↦ f (-u)) x = (-1 : ℝ) ^ n • iteratedFDeriv ℝ n f (-x) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.neg ℝ
  have h0 : (fun u ↦ f (-u)) = f ∘ e := rfl
  have h1 := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (e x)) n
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, ← h0] at h1
  ext m
  rw [h1, ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
  have he : (fun i ↦ (e : E →L[ℝ] E) (m i)) = fun i ↦ (-1 : ℝ) • m i := by
    ext i
    simp [e]
  rw [he, ContinuousMultilinearMap.map_smul_univ]
  simp [e]

/-- Endpoint swap antisymmetry for numerator propagators:
$Q^\alpha_\nu(y, x) = (-1)^k Q^\alpha_\nu(x, y)$. -/
theorem numPropagator_swap (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    numPropagator D ν α y x = (-1 : ℝ) ^ k * numPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [numPropagator_of_ne D ν α hxy.symm, numPropagator_of_ne D ν α hxy, norm_sub_rev]
  have hprod : (∏ i : Fin k, (x (α i) - y (α i))) =
      (-1 : ℝ) ^ k * ∏ i : Fin k, (y (α i) - x (α i)) := by
    calc (∏ i : Fin k, (x (α i) - y (α i)))
        = ∏ i : Fin k, (-1 : ℝ) * (y (α i) - x (α i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          ring
      _ = (-1 : ℝ) ^ k * ∏ i : Fin k, (y (α i) - x (α i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hprod]
  ring

/-- Endpoint swap antisymmetry for differential propagators:
$Q_{\nu; \alpha}(y, x) = (-1)^k Q_{\nu; \alpha}(x, y)$. -/
theorem diffPropagator_swap (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    diffPropagator D ν α y x = (-1 : ℝ) ^ k * diffPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [diffPropagator_of_ne D ν α hxy.symm, diffPropagator_of_ne D ν α hxy]
  set p : ℝ := -(2 * lambdaDim D * ν - (k : ℝ))
  set f : EuclideanSpace ℝ (Fin D) → ℝ := fun u ↦ ‖u‖ ^ p
  set v : Fin k → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
  have heven : (fun u : EuclideanSpace ℝ (Fin D) ↦ f (-u)) = f := by
    ext u
    simp [f, norm_neg]
  change iteratedFDeriv ℝ k (fun u ↦ f (u - y)) x v =
    (-1 : ℝ) ^ k * iteratedFDeriv ℝ k (fun u ↦ f (u - x)) y v
  rw [iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
  have h1 := congrArg (fun φ : EuclideanSpace ℝ (Fin D) [×k]→L[ℝ] ℝ ↦ φ v)
    (iteratedFDeriv_comp_neg k f (x - y))
  rw [heven, neg_sub, smul_apply, smul_eq_mul] at h1
  exact h1

/-- Double-edge product identity for numerator propagators:
$Q^\alpha_\nu(x, y) Q^\beta_\mu(x, y) = Q^{\alpha \Vert \beta}_{\nu + \mu}(x, y)$. -/
theorem numPropagator_mul (D : ℕ) (ν μ : ℝ) {k l : ℕ} (α : Fin k → Fin D)
    (β : Fin l → Fin D) (x y : EuclideanSpace ℝ (Fin D)) :
    numPropagator D ν α x y * numPropagator D μ β x y =
      numPropagator D (ν + μ) (Fin.append α β) x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [numPropagator_of_ne D ν α hxy, numPropagator_of_ne D μ β hxy,
    numPropagator_of_ne D (ν + μ) (Fin.append α β) hxy]
  have hr : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
  have hprod : (∏ i : Fin (k + l), (y (Fin.append α β i) - x (Fin.append α β i))) =
      (∏ i : Fin k, (y (α i) - x (α i))) * (∏ j : Fin l, (y (β j) - x (β j))) := by
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hexp : ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ))) *
      ‖y - x‖ ^ (-(2 * lambdaDim D * μ + (l : ℝ))) =
      ‖y - x‖ ^ (-(2 * lambdaDim D * (ν + μ) + ((k + l : ℕ) : ℝ))) := by
    rw [← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  rw [hprod]
  linear_combination (∏ i : Fin k, (y (α i) - x (α i))) *
    (∏ j : Fin l, (y (β j) - x (β j))) * hexp

/-- Repeated-index contraction for numerator propagators:
$\sum_{a : \mathrm{Fin}\ D} Q^{a, a, \alpha_1, \dots, \alpha_k}_\nu(x, y) =
Q^\alpha_\nu(x, y)$. -/
theorem sum_numPropagator_cons_cons (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ∑ a : Fin D, numPropagator D ν (Fin.cons a (Fin.cons a α)) x y =
      numPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [numPropagator_of_ne D ν α hxy]
  have hr : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
  have hterm : ∀ a : Fin D,
      numPropagator D ν (Fin.cons a (Fin.cons a α)) x y =
        (y a - x a) ^ 2 * ((∏ i : Fin k, (y (α i) - x (α i))) *
          ‖y - x‖ ^ (-(2 * lambdaDim D * ν + ((k + 2 : ℕ) : ℝ)))) := fun a ↦ by
    rw [numPropagator_of_ne D ν (Fin.cons a (Fin.cons a α)) hxy, Fin.prod_univ_succ,
      Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hsq : ∑ a : Fin D, (y a - x a) ^ 2 = ‖y - x‖ ^ 2 := by
    have h := EuclideanSpace.real_norm_sq_eq (y - x)
    simpa [PiLp.sub_apply] using h.symm
  rw [hsq]
  calc ‖y - x‖ ^ 2 * ((∏ i : Fin k, (y (α i) - x (α i))) *
        ‖y - x‖ ^ (-(2 * lambdaDim D * ν + ((k + 2 : ℕ) : ℝ))))
      = (∏ i : Fin k, (y (α i) - x (α i))) *
          (‖y - x‖ ^ 2 * ‖y - x‖ ^ (-(2 * lambdaDim D * ν + ((k + 2 : ℕ) : ℝ)))) := by ring
    _ = (∏ i : Fin k, (y (α i) - x (α i))) *
          ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ))) := by
        congr 1
        rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_add hr]
        congr 1
        push_cast
        ring

/-! ### Coordinate derivatives and low-spin differential-to-numerator conversions -/

/-- Remove the `i`-th entry from a length-`k` multi-index `α : Fin k → Fin D`. -/
def dropIndex {D k : ℕ} : Fin k → (Fin k → Fin D) → (Fin (k - 1) → Fin D) :=
  match k with
  | 0 => fun i _ ↦ i.elim0
  | _ + 1 => fun i α ↦ Fin.removeNth i α

@[simp]
theorem dropIndex_succ {D k : ℕ} (i : Fin (k + 1)) (α : Fin (k + 1) → Fin D) :
    dropIndex i α = Fin.removeNth i α :=
  (rfl)

private lemma contDiffAt_norm_sub_rpow {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y)
    (p : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ p) y :=
  ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxy.symm)).rpow_const_of_ne
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))

private lemma hasFDerivAt_norm_sub_rpow {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y)
    (p : ℝ) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ p)
      ((p * ‖y - x‖ ^ (p - 2)) • innerSL ℝ (y - x)) y := by
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ u - x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) y :=
    (hasFDerivAt_id y).sub_const x
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ 2)
      (2 • innerSL ℝ (y - x)) y := by
    simpa using hsub.norm_sq
  have hrpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
  have hrpow := hsq.rpow_const (p := p / 2) (Or.inl (pow_ne_zero 2 hrpos.ne'))
  have hfun : (fun u : EuclideanSpace ℝ (Fin D) ↦ (‖u - x‖ ^ 2) ^ (p / 2)) =
      fun u ↦ ‖u - x‖ ^ p := by
    ext u
    rw [← Real.rpow_natCast ‖u - x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [hfun] at hrpow
  refine hrpow.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  have hp2 : (‖y - x‖ ^ 2) ^ (p / 2 - 1) = ‖y - x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_mul hrpos.le]
    congr 1
    ring
  rw [hp2]
  ring

private lemma fderiv_norm_sub_rpow {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y)
    (p : ℝ) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ p) y =
      (p * ‖y - x‖ ^ (p - 2)) • innerSL ℝ (y - x) :=
  (hasFDerivAt_norm_sub_rpow hxy p).fderiv

private lemma hasFDerivAt_snd_norm_sub_rpow {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)}
    (hxy : x ≠ y) (p : ℝ) :
    HasFDerivAt (fderiv ℝ fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ p)
      ((p * (p - 2) * ‖y - x‖ ^ (p - 4)) •
          ((innerSL ℝ (y - x)).smulRight (innerSL ℝ (y - x))) +
        (p * ‖y - x‖ ^ (p - 2)) •
          { toFun := fun w : EuclideanSpace ℝ (Fin D) ↦ innerSL ℝ w
            map_add' := fun u v ↦ map_add _ u v
            map_smul' := fun c u ↦ by
              ext v
              simp
            cont := (innerSL ℝ).continuous }) y := by
  have hnhds : ∀ᶠ u in 𝓝 y,
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z - x‖ ^ p) u =
        (p * ‖u - x‖ ^ (p - 2)) • innerSL ℝ (u - x) := by
    filter_upwards [isOpen_ne.mem_nhds hxy.symm] with u hu
    exact fderiv_norm_sub_rpow (Ne.symm hu) p
  have hc : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ p * ‖u - x‖ ^ (p - 2))
      (p • (((p - 2) * ‖y - x‖ ^ (p - 2 - 2)) • innerSL ℝ (y - x))) y :=
    (hasFDerivAt_norm_sub_rpow hxy (p - 2)).const_mul p
  let bilin : EuclideanSpace ℝ (Fin D) →L[ℝ]
      (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :=
    { toFun := fun w ↦ innerSL ℝ w
      map_add' := fun u v ↦ map_add _ u v
      map_smul' := fun c u ↦ by
        ext v
        simp
      cont := (innerSL ℝ).continuous }
  have hf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ innerSL ℝ (u - x)) bilin y := by
    have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ u - x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) y :=
      (hasFDerivAt_id y).sub_const x
    simpa [Function.comp_def, bilin] using bilin.hasFDerivAt.comp y hsub
  refine (hc.smul hf).congr_of_eventuallyEq hnhds |>.congr_fderiv ?_
  ext w v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply,
    smul_eq_mul, bilin]
  ring_nf

private lemma fderiv_snd_norm_sub_rpow_apply {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)}
    (hxy : x ≠ y) (p : ℝ) (w v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (fderiv ℝ fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ p) y w v =
      p * (p - 2) * ‖y - x‖ ^ (p - 4) * ⟪y - x, w⟫ * ⟪y - x, v⟫ +
        p * ‖y - x‖ ^ (p - 2) * ⟪w, v⟫ := by
  rw [(hasFDerivAt_snd_norm_sub_rpow hxy p).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply,
    smul_eq_mul]
  ring

private lemma hasFDerivAt_prod_coord_sub {D : ℕ} {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ ∏ i : Fin k, (u (α i) - x (α i)))
      (∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (y (α j) - x (α j))) •
        EuclideanSpace.proj (𝕜 := ℝ) (α i)) y := by
  refine HasFDerivAt.finsetProd fun i _ ↦ ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) (α i)).hasFDerivAt.sub_const (x (α i))

/-- Fréchet derivative of a numerator propagator at $y \neq x$. -/
theorem fderiv_numPropagator (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y) (v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (numPropagator D ν α x) y v =
      (∑ i : Fin k, v (α i) * (∏ j ∈ Finset.univ.erase i, (y (α j) - x (α j))) *
        ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ)))) -
      (2 * lambdaDim D * ν + (k : ℝ)) * ⟪y - x, v⟫ *
        (∏ i : Fin k, (y (α i) - x (α i))) *
        ‖y - x‖ ^ (-(2 * lambdaDim D * ν + (k : ℝ) + 2)) := by
  set p : ℝ := -(2 * lambdaDim D * ν + (k : ℝ))
  have hnhds : ∀ᶠ u in 𝓝 y,
      numPropagator D ν α x u =
        (∏ i : Fin k, (u (α i) - x (α i))) * ‖u - x‖ ^ p := by
    filter_upwards [isOpen_ne.mem_nhds hxy.symm] with u hu
    exact numPropagator_of_ne D ν α (Ne.symm hu)
  have hmul : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦
      (∏ i : Fin k, (u (α i) - x (α i))) * ‖u - x‖ ^ p) _ y :=
    (hasFDerivAt_prod_coord_sub α x y).mul (hasFDerivAt_norm_sub_rpow hxy p)
  rw [Filter.EventuallyEq.fderiv_eq hnhds, hmul.fderiv]
  simp only [add_apply, smul_apply, sum_apply, EuclideanSpace.coe_proj, innerSL_apply_apply,
    smul_eq_mul]
  rw [add_comm, Finset.mul_sum, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · have hp2 : p - 2 = -(2 * lambdaDim D * ν + (k : ℝ) + 2) := by
      simp only [p]
      ring
    rw [hp2]
    ring

private lemma prod_erase_eq_prod_dropIndex {D k : ℕ} (i : Fin (k + 1)) (α : Fin (k + 1) → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    (∏ j ∈ Finset.univ.erase i, (y (α j) - x (α j))) =
      ∏ j : Fin k, (y (dropIndex i α j) - x (dropIndex i α j)) := by
  have herase : Finset.univ.erase i = Finset.univ.map i.succAboveEmb := by
    rw [Fin.univ_succAbove k i, Finset.erase_cons]
  rw [herase, Finset.prod_map]
  rfl

/-- Coordinate partial derivative identity for numerator propagators (when $D \neq 2$):
$\partial_y^\beta Q^\alpha_\nu(x, y) = \sum_{i=1}^k \delta_{\beta, \alpha_i}
Q^{\alpha \setminus i}_{\nu + 1/(2\lambda)}(x, y) - (2\lambda\nu + k)
Q^{\beta, \alpha}_{\nu + 1/(2\lambda)}(x, y)$. -/
theorem partial_numPropagator {D : ℕ} (hD : D ≠ 2) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (β : Fin D) {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y) :
    fderiv ℝ (numPropagator D ν α x) y (EuclideanSpace.single β (1 : ℝ)) =
      (∑ i : Fin k, (if β = α i then (1 : ℝ) else 0) *
        numPropagator D (ν + 1 / (2 * lambdaDim D)) (dropIndex i α) x y) -
      (2 * lambdaDim D * ν + (k : ℝ)) *
        numPropagator D (ν + 1 / (2 * lambdaDim D)) (Fin.cons β α) x y := by
  have hlam : lambdaDim D ≠ 0 := lambdaDim_ne_zero hD
  have h2lam : 2 * lambdaDim D ≠ 0 := mul_ne_zero two_ne_zero hlam
  rw [fderiv_numPropagator D ν α hxy (EuclideanSpace.single β (1 : ℝ))]
  have hinner : ⟪y - x, EuclideanSpace.single β (1 : ℝ)⟫ = y β - x β := by
    rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      PiLp.sub_apply]
  have hsingle : ∀ i : Fin k,
      (EuclideanSpace.single β (1 : ℝ) : EuclideanSpace ℝ (Fin D)) (α i) =
        if β = α i then 1 else 0 := fun i ↦ by
    simp [PiLp.single_apply, eq_comm]
  rw [hinner]
  simp_rw [hsingle]
  congr 1
  · cases k with
    | zero => simp
    | succ m =>
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [numPropagator_of_ne D (ν + 1 / (2 * lambdaDim D)) (dropIndex i α) hxy,
        prod_erase_eq_prod_dropIndex i α x y]
      have hm : (m + 1 - 1 : ℕ) = m := Nat.add_sub_cancel m 1
      have hexp : -(2 * lambdaDim D * (ν + 1 / (2 * lambdaDim D)) + ((m + 1 - 1 : ℕ) : ℝ)) =
          -(2 * lambdaDim D * ν + ((m + 1 : ℕ) : ℝ)) := by
        rw [hm]
        push_cast
        field_simp
        ring
      rw [hexp]
      simp only [Nat.cast_add, Nat.cast_one]
      ac_rfl
  · rw [numPropagator_of_ne D (ν + 1 / (2 * lambdaDim D)) (Fin.cons β α) hxy,
      Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hexp : -(2 * lambdaDim D * (ν + 1 / (2 * lambdaDim D)) + ((k + 1 : ℕ) : ℝ)) =
        -(2 * lambdaDim D * ν + (k : ℝ) + 2) := by
      push_cast
      field_simp
      ring
    rw [hexp]
    ring

/-- Spin-0 differential propagator equals the spin-0 numerator propagator:
$Q_{\nu; \emptyset}(x, y) = Q^\emptyset_\nu(x, y)$. -/
theorem diffPropagator_zero (D : ℕ) (ν : ℝ) (α : Fin 0 → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    diffPropagator D ν α x y = numPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [diffPropagator_of_ne D ν α hxy, numPropagator_of_ne D ν α hxy,
    iteratedFDeriv_zero_apply, Fin.prod_univ_zero, one_mul]
  simp

/-- Spin-1 differential propagator in terms of the spin-1 numerator propagator:
$Q_{\nu; \alpha_1}(x, y) = (-2\lambda\nu + 1) Q^{\alpha_1}_\nu(x, y)$. -/
theorem diffPropagator_one (D : ℕ) (ν : ℝ) (α : Fin 1 → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    diffPropagator D ν α x y = (-2 * lambdaDim D * ν + 1) * numPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [diffPropagator_of_ne D ν α hxy, numPropagator_of_ne D ν α hxy,
    iteratedFDeriv_one_apply, fderiv_norm_sub_rpow hxy]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial, PiLp.sub_apply, Fin.prod_univ_one]
  have hexp : -(2 * lambdaDim D * ν - ((1 : ℕ) : ℝ)) - 2 =
      -(2 * lambdaDim D * ν + ((1 : ℕ) : ℝ)) := by
    norm_num
    ring
  rw [hexp]
  ring

/-- Spin-2 differential propagator in terms of numerator propagators:
$Q_{\nu; \alpha_1, \alpha_2}(x, y) = 4\lambda\nu(\lambda\nu - 1)
Q^{\alpha_1, \alpha_2}_\nu(x, y) - 2(\lambda\nu - 1)\delta_{\alpha_1, \alpha_2}
Q^\emptyset_\nu(x, y)$. -/
theorem diffPropagator_two (D : ℕ) (ν : ℝ) (α : Fin 2 → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    diffPropagator D ν α x y =
      4 * lambdaDim D * ν * (lambdaDim D * ν - 1) * numPropagator D ν α x y -
        2 * (lambdaDim D * ν - 1) * (if α 0 = α 1 then (1 : ℝ) else 0) *
          numPropagator D ν Fin.elim0 x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [diffPropagator_of_ne D ν α hxy, numPropagator_of_ne D ν α hxy,
    numPropagator_of_ne D ν Fin.elim0 hxy, iteratedFDeriv_two_apply,
    fderiv_snd_norm_sub_rpow_apply hxy]
  have h0 : ⟪y - x, EuclideanSpace.single (α 0) (1 : ℝ)⟫ = y (α 0) - x (α 0) := by
    rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      PiLp.sub_apply]
  have h1 : ⟪y - x, EuclideanSpace.single (α 1) (1 : ℝ)⟫ = y (α 1) - x (α 1) := by
    rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      PiLp.sub_apply]
  have h01 : ⟪(EuclideanSpace.single (α 0) (1 : ℝ) : EuclideanSpace ℝ (Fin D)),
      EuclideanSpace.single (α 1) (1 : ℝ)⟫ = if α 0 = α 1 then (1 : ℝ) else 0 := by
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  rw [h0, h1, h01, Fin.prod_univ_two, Fin.prod_univ_zero, one_mul]
  have hexp4 : -(2 * lambdaDim D * ν - ((2 : ℕ) : ℝ)) - 4 =
      -(2 * lambdaDim D * ν + ((2 : ℕ) : ℝ)) := by
    norm_num
    ring
  have hexp2 : -(2 * lambdaDim D * ν - ((2 : ℕ) : ℝ)) - 2 =
      -(2 * lambdaDim D * ν + ((0 : ℕ) : ℝ)) := by
    norm_num
  rw [hexp4, hexp2]
  simp only [Nat.cast_ofNat, Nat.cast_zero]
  ring

/-- Unit-vector specialization of the numerator propagator at $(0, u)$ with $\|u\| = 1$. -/
@[simp]
theorem numPropagator_zero_unit (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1) :
    numPropagator D ν α 0 u = ∏ i, u (α i) := by
  have hne : (0 : EuclideanSpace ℝ (Fin D)) ≠ u := by
    intro h
    rw [← h, norm_zero] at hu
    exact one_ne_zero hu.symm
  rw [numPropagator_of_ne D ν α hne]
  simp [hu]

/-- Unit-vector specialization of the spin-1 differential propagator at $(0, u)$
with $\|u\| = 1$. -/
theorem diffPropagator_one_zero_unit (D : ℕ) (ν : ℝ) (α : Fin 1 → Fin D)
    {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1) :
    diffPropagator D ν α 0 u = (-2 * lambdaDim D * ν + 1) * u (α 0) := by
  rw [diffPropagator_one, numPropagator_zero_unit D ν α hu, Fin.prod_univ_one]

/-- Unit-vector specialization of the spin-2 differential propagator at $(0, u)$
with $\|u\| = 1$. -/
theorem diffPropagator_two_zero_unit (D : ℕ) (ν : ℝ) (α : Fin 2 → Fin D)
    {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1) :
    diffPropagator D ν α 0 u =
      4 * lambdaDim D * ν * (lambdaDim D * ν - 1) * (u (α 0) * u (α 1)) -
        2 * (lambdaDim D * ν - 1) * (if α 0 = α 1 then (1 : ℝ) else 0) := by
  rw [diffPropagator_two, numPropagator_zero_unit D ν α hu,
    numPropagator_zero_unit D ν Fin.elim0 hu, Fin.prod_univ_two, Fin.prod_univ_zero, mul_one]

private lemma iteratedFDeriv_swap_first_two {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    {f : E → F} {y : E} (hf : ContDiffAt ℝ ⊤ f y) (w v : E) (m : Fin k → E) :
    iteratedFDeriv ℝ (k + 2) f y (Fin.cons w (Fin.cons v m)) =
      iteratedFDeriv ℝ (k + 2) f y (Fin.cons v (Fin.cons w m)) := by
  induction k generalizing F f y with
  | zero =>
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact ContDiffAt.isSymmSndFDerivAt hf (n := ⊤) (by simp) w v
  | succ k ih =>
    let u1 : Fin (k + 3) → E :=
      @Fin.cons (k + 2) (fun _ ↦ E) w (@Fin.cons (k + 1) (fun _ ↦ E) v m)
    let u2 : Fin (k + 3) → E :=
      @Fin.cons (k + 2) (fun _ ↦ E) v (@Fin.cons (k + 1) (fun _ ↦ E) w m)
    change iteratedFDeriv ℝ (k + 3) f y u1 = iteratedFDeriv ℝ (k + 3) f y u2
    conv_lhs => rw [iteratedFDeriv_succ_apply_right]
    conv_rhs => rw [iteratedFDeriv_succ_apply_right]
    have hf' : ContDiffAt ℝ ⊤ (fderiv ℝ f) y := hf.fderiv_right (m := ⊤) le_top
    let v1 : Fin (k + 2) → E :=
      @Fin.cons (k + 1) (fun _ ↦ E) w (@Fin.cons k (fun _ ↦ E) v (Fin.init m))
    let v2 : Fin (k + 2) → E :=
      @Fin.cons (k + 1) (fun _ ↦ E) v (@Fin.cons k (fun _ ↦ E) w (Fin.init m))
    have hinit1 : Fin.init u1 = v1 := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    have hinit2 : Fin.init u2 = v2 := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    rw [hinit1, hinit2, ih hf' (Fin.init m)]
    rfl

private lemma iteratedFDeriv_cons_eq_iteratedFDeriv_fderiv {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    {f : E → F} {y : E} (hf : ContDiffAt ℝ ⊤ f y) (w : E) (m : Fin k → E) :
    iteratedFDeriv ℝ (k + 1) f y (Fin.cons w m) =
      iteratedFDeriv ℝ k (fun u ↦ fderiv ℝ f u w) y m := by
  induction k generalizing F f y with
  | zero =>
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply]
    rfl
  | succ k ih =>
    have hm : m = Fin.cons (m 0) (Fin.tail m) := (Fin.cons_self_tail m).symm
    rw [hm, iteratedFDeriv_swap_first_two k hf w (m 0) (Fin.tail m)]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) y :=
      (hf.iteratedFDeriv_right (i := k + 1) (m := (1 : WithTop ℕ∞))
        (by simp)).differentiableAt one_ne_zero
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, Fin.tail_cons]
    have hnhds : ∀ᶠ u in 𝓝 y,
        iteratedFDeriv ℝ (k + 1) f u (Fin.cons w (Fin.tail m)) =
          iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ f z w) u (Fin.tail m) := by
      filter_upwards [hf.eventually (by decide)] with u hu
      exact ih hu (Fin.tail m)
    rw [Filter.EventuallyEq.fderiv_eq hnhds]
    have hf' : ContDiffAt ℝ ⊤ (fderiv ℝ f) y := hf.fderiv_right (m := ⊤) le_top
    have hfw : ContDiffAt ℝ ⊤ (fun z ↦ fderiv ℝ f z w) y := hf'.clm_apply contDiffAt_const
    have hdiff_kw : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ f z w)) y :=
      (hfw.iteratedFDeriv_right (i := k) (m := (1 : WithTop ℕ∞))
        (by simp)).differentiableAt one_ne_zero
    rw [← hdiff_kw.iteratedFDeriv_succ_apply_left', ← hm]

/-- Double-index Laplacian contraction for differential propagators:
$\sum_{a : \mathrm{Fin}\ D} Q_{\nu; a, a, \alpha_1, \dots, \alpha_k}(x, y) =
(k + 2 - 2\lambda\nu)(k + 2 - 2\lambda(\nu - 1)) Q_{\nu; \alpha_1, \dots, \alpha_k}(x, y)$. -/
theorem sum_diffPropagator_cons_cons (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ∑ a : Fin D, diffPropagator D ν (Fin.cons a (Fin.cons a α)) x y =
      ((k + 2 : ℝ) - 2 * lambdaDim D * ν) *
        ((k + 2 : ℝ) - 2 * lambdaDim D * (ν - 1)) *
        diffPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [diffPropagator_of_ne D ν α hxy]
  set p : ℝ := -(2 * lambdaDim D * ν - ((k + 2 : ℕ) : ℝ))
  set f : EuclideanSpace ℝ (Fin D) → ℝ := fun u ↦ ‖u - x‖ ^ p
  set v : Fin k → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
  have hf : ContDiffAt ℝ ⊤ f y := contDiffAt_norm_sub_rpow hxy p ⊤
  have hterm : ∀ a : Fin D,
      diffPropagator D ν (Fin.cons a (Fin.cons a α)) x y =
        iteratedFDeriv ℝ k
          (fun u ↦ fderiv ℝ (fderiv ℝ f) u
            (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ)))
          y v := fun a ↦ by
    let idx : Fin (k + 2) → Fin D := Fin.cons a (Fin.cons a α)
    rw [diffPropagator_of_ne D ν idx hxy]
    let ea : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single a (1 : ℝ)
    let m1 : Fin (k + 1) → EuclideanSpace ℝ (Fin D) :=
      @Fin.cons k (fun _ ↦ EuclideanSpace ℝ (Fin D)) ea v
    let m2 : Fin (k + 2) → EuclideanSpace ℝ (Fin D) :=
      @Fin.cons (k + 1) (fun _ ↦ EuclideanSpace ℝ (Fin D)) ea m1
    have h1 := iteratedFDeriv_cons_eq_iteratedFDeriv_fderiv (k + 1) hf ea m1
    have hf1 : ContDiffAt ℝ ⊤ (fun u ↦ fderiv ℝ f u ea) y :=
      (hf.fderiv_right (m := ⊤) le_top).clm_apply contDiffAt_const
    have h2 := iteratedFDeriv_cons_eq_iteratedFDeriv_fderiv k hf1 ea v
    have hinner_eq :
        (fun u' ↦ fderiv ℝ (fun u'' ↦ fderiv ℝ f u'' ea) u' ea) =ᶠ[𝓝 y]
        (fun u' ↦ fderiv ℝ (fderiv ℝ f) u' ea ea) := by
      filter_upwards [hf.eventually (by decide)] with u' hu'
      have hd1 : DifferentiableAt ℝ (fderiv ℝ f) u' :=
        (hu'.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      rw [fderiv_clm_apply hd1 (differentiableAt_const _)]
      simp
    have h3y : iteratedFDeriv ℝ k
        (fun u' ↦ fderiv ℝ (fun u'' ↦ fderiv ℝ f u'' ea) u' ea) y =
        iteratedFDeriv ℝ k (fun u' ↦ fderiv ℝ (fderiv ℝ f) u' ea ea) y :=
      (hinner_eq.iteratedFDeriv ℝ k).eq_of_nhds
    have hvec : (fun i : Fin (k + 2) ↦
          (EuclideanSpace.single (idx i) (1 : ℝ) : EuclideanSpace ℝ (Fin D))) = m2 := by
      ext i j
      cases i using Fin.cases with
      | zero => rfl
      | succ i' =>
        cases i' using Fin.cases <;> rfl
    change iteratedFDeriv ℝ (k + 2) f y
      (fun i : Fin (k + 2) ↦
        (EuclideanSpace.single (idx i) (1 : ℝ) : EuclideanSpace ℝ (Fin D))) = _
    rw [hvec, h1, h2, h3y]
  simp_rw [hterm]
  have hcomm_sum :
      (∑ a : Fin D, iteratedFDeriv ℝ k
        (fun u ↦ fderiv ℝ (fderiv ℝ f) u
          (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))) y v) =
      iteratedFDeriv ℝ k
        (fun u ↦ ∑ a : Fin D, fderiv ℝ (fderiv ℝ f) u
          (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))) y v := by
    have hsm : ∀ a ∈ (Finset.univ : Finset (Fin D)),
        ContDiffAt ℝ k (fun u ↦ fderiv ℝ (fderiv ℝ f) u
          (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))) y := fun a _ ↦
      (((hf.fderiv_right (m := ⊤) le_top).fderiv_right (m := ⊤) le_top).clm_apply
        contDiffAt_const |>.clm_apply contDiffAt_const).of_le le_top
    rw [← sum_apply, ← iteratedFDeriv_fun_sum_apply hsm]
  rw [hcomm_sum]
  set c : ℝ := ((k + 2 : ℝ) - 2 * lambdaDim D * ν) *
    ((k + 2 : ℝ) - 2 * lambdaDim D * (ν - 1))
  have hlap : (fun u : EuclideanSpace ℝ (Fin D) ↦ ∑ a : Fin D,
      fderiv ℝ (fderiv ℝ f) u
        (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))) =ᶠ[𝓝 y]
      (fun u ↦ c * ‖u - x‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ)))) := by
    filter_upwards [isOpen_ne.mem_nhds hxy.symm] with u hu
    have hxu : x ≠ u := Ne.symm hu
    dsimp only [f]
    simp_rw [fderiv_snd_norm_sub_rpow_apply hxu p]
    simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      PiLp.single_apply, ↓reduceIte, mul_one, PiLp.sub_apply]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsq : ∑ a : Fin D, p * (p - 2) * ‖u - x‖ ^ (p - 4) * (u a - x a) * (u a - x a) =
        p * (p - 2) * ‖u - x‖ ^ (p - 4) * ‖u - x‖ ^ 2 := by
      have h : ∑ a : Fin D, (u a - x a) ^ 2 = ‖u - x‖ ^ 2 := by
        have h' := EuclideanSpace.real_norm_sq_eq (u - x)
        simpa [PiLp.sub_apply] using h'.symm
      calc ∑ a : Fin D, p * (p - 2) * ‖u - x‖ ^ (p - 4) * (u a - x a) * (u a - x a)
          = ∑ a : Fin D, (p * (p - 2) * ‖u - x‖ ^ (p - 4)) * (u a - x a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
        _ = (p * (p - 2) * ‖u - x‖ ^ (p - 4)) * ∑ a : Fin D, (u a - x a) ^ 2 := by
            rw [← Finset.mul_sum]
        _ = p * (p - 2) * ‖u - x‖ ^ (p - 4) * ‖u - x‖ ^ 2 := by rw [h]
    rw [hsq]
    have hru : 0 < ‖u - x‖ := norm_sub_pos_iff.mpr hu
    have hpow4 : ‖u - x‖ ^ (p - 4) * ‖u - x‖ ^ 2 = ‖u - x‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖u - x‖ 2, ← Real.rpow_add hru]
      congr 1
      ring
    have hpow2 : ‖u - x‖ ^ (p - 2) = ‖u - x‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ))) := by
      congr 1
      simp only [p]
      push_cast
      ring
    calc p * (p - 2) * ‖u - x‖ ^ (p - 4) * ‖u - x‖ ^ 2 + (D : ℝ) * (p * ‖u - x‖ ^ (p - 2))
        = p * (p - 2) * (‖u - x‖ ^ (p - 4) * ‖u - x‖ ^ 2) +
            p * (D : ℝ) * ‖u - x‖ ^ (p - 2) := by ring
      _ = (p * (p + (D : ℝ) - 2)) * ‖u - x‖ ^ (p - 2) := by
            rw [hpow4]
            ring
      _ = c * ‖u - x‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ))) := by
            rw [hpow2]
            congr 1
            have hD : (D : ℝ) = 2 * lambdaDim D + 2 := (two_mul_lambdaDim_add_two D).symm
            simp only [p, c]
            rw [hD]
            push_cast
            ring
  have hsm0 : ContDiffAt ℝ k (fun u : EuclideanSpace ℝ (Fin D) ↦
      ‖u - x‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ)))) y :=
    contDiffAt_norm_sub_rpow hxy _ k
  change iteratedFDeriv ℝ k (fun u : EuclideanSpace ℝ (Fin D) ↦ ∑ a : Fin D,
    fderiv ℝ (fderiv ℝ f) u
      (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))) y v =
    c • (iteratedFDeriv ℝ k (fun u : EuclideanSpace ℝ (Fin D) ↦
      ‖u - x‖ ^ (-(2 * lambdaDim D * ν - (k : ℝ)))) y v)
  rw [(hlap.iteratedFDeriv ℝ k).eq_of_nhds, ← smul_apply,
    ← iteratedFDeriv_const_smul_apply hsm0]
  rfl


end Papers.arxiv_2504_05850

end
