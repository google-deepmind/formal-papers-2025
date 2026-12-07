module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Subalgebra
public import Papers.arxiv_2504_05850.Propagators
public import Papers.arxiv_2504_05850.TensorContractions
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Wirtinger Calculus, the $\delta$-Lie Algebra, and Invariant Chain Rule

Formalizes Section 8.1 (`gft2.tex:947--970`) of `arXiv:2504.05850v2`: the complex Wirtinger
derivatives $\partial_z, \partial_{\bar z}$, the differential operators $\delta_0, \delta_1,
\delta_2$ (`\label{delta2}`) and their three-dimensional solvable Lie algebra on smooth non-real
functions (`SmoothNonreal`, `deltaLieAlgebra`), and the invariant chain-rule identities
(`\label{diffz_zz}`, `\label{diff01}`) relating $\partial_z, \partial_{\bar z}, \delta_0,
\delta_1$ to partial derivatives with respect to $(z\bar z, (z-1)(\bar z-1))$.

## Main declarations

* `dz`, `dzBar`, `dz_dzBar_comm`, `dz_dzBar_eq_quarter_laplacian`.
* `deltaOp`, `deltaOp_two`, `deltaOp_zero_comm_one`, `deltaOp_zero_comm_two`,
  `deltaOp_one_comm_two`.
* `SmoothNonreal`, `deltaEnd`, `deltaLieAlgebra`, `linearIndependent_deltaEnd`,
  `finrank_deltaLieAlgebra`, `instIsSolvableDeltaLieAlgebra`.
* `invPair`, `partialInv0`, `partialInv1`, `dz_comp_invPair`, `dzBar_comp_invPair`,
  `partialInv0_eq_deltaOp`, `partialInv1_eq_deltaOp`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 8.1
(`\label{delta2}`, `\label{diffz_zz}`, `\label{diff01}`, lines 947--970).
-/

public section

noncomputable section

open scoped Topology ContDiff
open Set Complex

namespace Papers.arxiv_2504_05850

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Wirtinger derivatives and differential operators $\delta_0, \delta_1, \delta_2$ -/

/-- One-variable complex Wirtinger derivative $\partial_z f(z)$. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := TauCeti.wirtingerDeriv f z 1

theorem dz_def (f : ℂ → ℂ) (z : ℂ) : dz f z = TauCeti.wirtingerDeriv f z 1 := (rfl)

/-- One-variable conjugate Wirtinger derivative $\partial_{\bar z} f(z)$. -/
def dzBar (f : ℂ → ℂ) (z : ℂ) : ℂ := TauCeti.conjWirtingerDeriv f z 1

theorem dzBar_def (f : ℂ → ℂ) (z : ℂ) : dzBar f z = TauCeti.conjWirtingerDeriv f z 1 := (rfl)

theorem dz_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    dz f z = (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) := by
  simpa [dz_def] using TauCeti.wirtingerDeriv_apply (g := f) (x := z) (1 : ℂ)

theorem dzBar_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    dzBar f z = (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := by
  simpa [dzBar_def] using TauCeti.conjWirtingerDeriv_apply (g := f) (x := z) (1 : ℂ)

theorem dz_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  rw [dz_def, dz_def, h.wirtingerDeriv_eq]

theorem dzBar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dzBar f z = dzBar g z := by
  rw [dzBar_def, dzBar_def, h.conjWirtingerDeriv_eq]

@[simp] theorem dz_const (c z : ℂ) : dz (fun _ ↦ c) z = 0 := by simp [dz_eq_fderiv]
@[simp] theorem dzBar_const (c z : ℂ) : dzBar (fun _ ↦ c) z = 0 := by simp [dzBar_eq_fderiv]

@[simp] theorem dz_id (z : ℂ) : dz (fun w ↦ w) z = 1 := by
  change TauCeti.wirtingerDeriv (id : ℂ → ℂ) z 1 = 1
  rw [TauCeti.wirtingerDeriv_id]; rfl

@[simp] theorem dzBar_id (z : ℂ) : dzBar (fun w ↦ w) z = 0 := by
  change TauCeti.conjWirtingerDeriv (id : ℂ → ℂ) z 1 = 0
  rw [TauCeti.conjWirtingerDeriv_id]; rfl

@[simp] theorem dz_conj (z : ℂ) : dz (fun w ↦ starRingEnd ℂ w) z = 0 := by
  have hf : HasFDerivAt (fun w : ℂ ↦ starRingEnd ℂ w) (conjCLE : ℂ →L[ℝ] ℂ) z :=
    conjCLE.hasFDerivAt
  rw [dz_eq_fderiv, hf.fderiv]
  change (2 : ℂ)⁻¹ * (starRingEnd ℂ 1 - I * starRingEnd ℂ I) = 0
  simp [I_mul_I]

@[simp] theorem dzBar_conj (z : ℂ) : dzBar (fun w ↦ starRingEnd ℂ w) z = 1 := by
  have hf : HasFDerivAt (fun w : ℂ ↦ starRingEnd ℂ w) (conjCLE : ℂ →L[ℝ] ℂ) z :=
    conjCLE.hasFDerivAt
  rw [dzBar_eq_fderiv, hf.fderiv]
  change (2 : ℂ)⁻¹ * (starRingEnd ℂ 1 + I * starRingEnd ℂ I) = 1
  simp [I_mul_I]; norm_num

theorem dz_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    dz (fun w ↦ c * f w) z = c * dz f z := by
  rw [dz_eq_fderiv, dz_eq_fderiv, show (fun w ↦ c * f w) = c • f from rfl,
    fderiv_const_smul_field c]
  simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]; ring

theorem dzBar_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    dzBar (fun w ↦ c * f w) z = c * dzBar f z := by
  rw [dzBar_def, dzBar_def, show (fun w ↦ c * f w) = c • f from rfl,
    TauCeti.conjWirtingerDeriv_const_smul]; rfl

theorem dz_neg (f : ℂ → ℂ) (z : ℂ) : dz (fun w ↦ -f w) z = -dz f z := by
  simpa using dz_const_mul (-1) f z

theorem dzBar_neg (f : ℂ → ℂ) (z : ℂ) : dzBar (fun w ↦ -f w) z = -dzBar f z := by
  simpa using dzBar_const_mul (-1) f z

theorem dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dz (fun w ↦ f w + g w) z = dz f z + dz g z := by
  change TauCeti.wirtingerDeriv (f + g) z 1 = dz f z + dz g z
  rw [TauCeti.wirtingerDeriv_add hf hg]; rfl

theorem dzBar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dzBar (fun w ↦ f w + g w) z = dzBar f z + dzBar g z := by
  change TauCeti.conjWirtingerDeriv (f + g) z 1 = dzBar f z + dzBar g z
  rw [TauCeti.conjWirtingerDeriv_add hf hg]; rfl

theorem dz_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dz (fun w ↦ f w - g w) z = dz f z - dz g z := by
  change TauCeti.wirtingerDeriv (f - g) z 1 = dz f z - dz g z
  rw [TauCeti.wirtingerDeriv_sub hf hg]; rfl

theorem dzBar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dzBar (fun w ↦ f w - g w) z = dzBar f z - dzBar g z := by
  change TauCeti.conjWirtingerDeriv (f - g) z 1 = dzBar f z - dzBar g z
  rw [TauCeti.conjWirtingerDeriv_sub hf hg]; rfl

theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w * g w) z = f z * dz g z + dz f z * g z := by
  simpa [dz_def, smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply hf hg 1

theorem dzBar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dzBar (fun w ↦ f w * g w) z = f z * dzBar g z + dzBar f z * g z := by
  simpa [dzBar_def, smul_eq_mul] using TauCeti.conjWirtingerDeriv_smul_apply hf hg 1

theorem dz_pow {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (n : ℕ) :
    dz (fun w ↦ f w ^ n) z = (n : ℂ) * f z ^ (n - 1) * dz f z := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul := dz_mul (hf.pow k) hf
    change dz (fun w ↦ f w ^ k * f w) z = f z ^ k * dz f z + dz (fun w ↦ f w ^ k) z * f z at hmul
    have hpow : (fun w ↦ f w ^ (k + 1)) = fun w ↦ f w ^ k * f w := funext fun w ↦ pow_succ (f w) k
    rw [hpow, hmul, ih, Nat.add_sub_cancel]
    cases k <;> [simp; (push_cast; ring)]

theorem dzBar_pow {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (n : ℕ) :
    dzBar (fun w ↦ f w ^ n) z = (n : ℂ) * f z ^ (n - 1) * dzBar f z := by
  simpa [dzBar_def] using
    congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_fun_pow hf n)

private lemma inv_deriv_solve {d fz dzf : ℂ} (hz : fz ≠ 0) (hmul : fz * d + dzf * fz⁻¹ = 0) :
    d = -(fz ^ 2)⁻¹ * dzf := by
  have hsolve : fz * d = -dzf * fz⁻¹ := by linear_combination hmul
  calc d = fz⁻¹ * (fz * d) := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = -(fz ^ 2)⁻¹ * dzf := by rw [hsolve, sq, mul_inv]; ring

theorem dz_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    dz (fun w ↦ (f w)⁻¹) z = -(f z ^ 2)⁻¹ * dz f z := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hz).restrictScalars ℝ).comp z hf
  have hmul := dz_mul hf hinv
  have hone : (fun w ↦ f w * (f w)⁻¹) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hf.continuousAt.eventually_ne hz] with w hw using mul_inv_cancel₀ hw
  rw [dz_congr hone, dz_const] at hmul
  exact inv_deriv_solve hz hmul.symm

theorem dzBar_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    dzBar (fun w ↦ (f w)⁻¹) z = -(f z ^ 2)⁻¹ * dzBar f z := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hz).restrictScalars ℝ).comp z hf
  have hmul := dzBar_mul hf hinv
  have hone : (fun w ↦ f w * (f w)⁻¹) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hf.continuousAt.eventually_ne hz] with w hw using mul_inv_cancel₀ hw
  rw [dzBar_congr hone, dzBar_const] at hmul
  exact inv_deriv_solve hz hmul.symm

theorem contDiffAt_dz {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (dz f) z := by
  have h (w : ℂ) : ContDiffAt ℝ m (fun y ↦ fderiv ℝ f y w) z :=
    (hf.fderiv_right hmn).clm_apply contDiffAt_const
  rw [funext (dz_eq_fderiv f)]
  exact contDiffAt_const.mul ((h 1).sub (contDiffAt_const.mul (h I)))

theorem contDiffAt_dzBar {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (dzBar f) z := by
  have h (w : ℂ) : ContDiffAt ℝ m (fun y ↦ fderiv ℝ f y w) z :=
    (hf.fderiv_right hmn).clm_apply contDiffAt_const
  rw [funext (dzBar_eq_fderiv f)]
  exact contDiffAt_const.mul ((h 1).add (contDiffAt_const.mul (h I)))

theorem contDiffOn_dz_of_isOpen {f : ℂ → ℂ} {s : Set ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (dz f) s :=
  fun _ hz ↦ (contDiffAt_dz (hf.contDiffAt (hs.mem_nhds hz)) hmn).contDiffWithinAt

theorem contDiffOn_dzBar_of_isOpen {f : ℂ → ℂ} {s : Set ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (dzBar f) s :=
  fun _ hz ↦ (contDiffAt_dzBar (hf.contDiffAt (hs.mem_nhds hz)) hmn).contDiffWithinAt

private lemma hasFDerivAt_dz {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (dz f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
        I • (fderiv ℝ (fderiv ℝ f) z).flip I)) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).sub
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const I z)).const_smul I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq
        (.of_forall fun y ↦ dz_eq_fderiv f y) |>.congr_fderiv ?_
  ext a; simp

private lemma hasFDerivAt_dzBar {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (dzBar f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 +
        I • (fderiv ℝ (fderiv ℝ f) z).flip I)) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).add
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const I z)).const_smul I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq
        (.of_forall fun y ↦ dzBar_eq_fderiv f y) |>.congr_fderiv ?_
  ext a; simp

/-- Symmetry of mixed Wirtinger derivatives: $\partial_z \partial_{\bar z} f(z) =
\partial_{\bar z} \partial_z f(z)$ for any $C^2$ function $f : \mathbb{C} \to \mathbb{C}$. -/
theorem dz_dzBar_comm {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dzBar f) z = dzBar (dz f) z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [dz_eq_fderiv, dzBar_eq_fderiv, (hasFDerivAt_dzBar hf).fderiv, (hasFDerivAt_dz hf).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm I 1]
  ring

theorem dz_dzBar_eq_quarter_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dzBar f) z =
      (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I) := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [dz_eq_fderiv, (hasFDerivAt_dzBar hf).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm I 1]
  linear_combination (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z I I) * (-I_mul_I)

private lemma sub_conj_ne_zero_iff {z : ℂ} : z - starRingEnd ℂ z ≠ 0 ↔ z.im ≠ 0 := by
  rw [Complex.sub_conj]; simp [Complex.I_ne_zero]

/-- Differential operators $\delta_k = \frac{1}{z - \bar z}(z^k \partial_z - \bar z^k
\partial_{\bar z})$ from Section 8.1 (`gft2.tex:955`). -/
def deltaOp (k : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z - starRingEnd ℂ z)⁻¹ * (z ^ k * dz f z - (starRingEnd ℂ z) ^ k * dzBar f z)

theorem deltaOp_def (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    deltaOp k f z =
      (z - starRingEnd ℂ z)⁻¹ * (z ^ k * dz f z - (starRingEnd ℂ z) ^ k * dzBar f z) := (rfl)

/-- Explicit algebraic relation $\delta_2 = -z \bar z \delta_0 + (z + \bar z) \delta_1$
(`\label{delta2}`, `gft2.tex:959`). -/
theorem deltaOp_two (f : ℂ → ℂ) (z : ℂ) :
    deltaOp 2 f z = -(z * starRingEnd ℂ z) * deltaOp 0 f z +
      (z + starRingEnd ℂ z) * deltaOp 1 f z := by
  simp only [deltaOp_def, pow_zero, pow_one]; ring

@[simp] theorem deltaOp_const (k : ℕ) (c z : ℂ) : deltaOp k (fun _ ↦ c) z = 0 := by
  simp [deltaOp_def]

theorem deltaOp_of_im_eq_zero (k : ℕ) (f : ℂ → ℂ) {z : ℂ} (hz : z.im = 0) :
    deltaOp k f z = 0 := by
  have hsub : z - starRingEnd ℂ z = 0 := by rw [Complex.sub_conj, hz]; simp
  simp [deltaOp_def, hsub]

theorem deltaOp_congr {k : ℕ} {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    deltaOp k f z = deltaOp k g z := by
  rw [deltaOp_def, deltaOp_def, dz_congr h, dzBar_congr h]

theorem deltaOp_const_mul (k : ℕ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    deltaOp k (fun w ↦ c * f w) z = c * deltaOp k f z := by
  simp only [deltaOp_def, dz_const_mul, dzBar_const_mul]; ring

theorem deltaOp_neg (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    deltaOp k (fun w ↦ -f w) z = -deltaOp k f z := by
  simpa using deltaOp_const_mul k (-1) f z

theorem deltaOp_add {k : ℕ} {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    deltaOp k (fun w ↦ f w + g w) z = deltaOp k f z + deltaOp k g z := by
  simp only [deltaOp_def, dz_add hf hg, dzBar_add hf hg]; ring

theorem deltaOp_add_of_differentiableOn_nonreal (k : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℝ f {w : ℂ | w.im ≠ 0})
    (hg : DifferentiableOn ℝ g {w : ℂ | w.im ≠ 0}) (z : ℂ) :
    deltaOp k (fun w ↦ f w + g w) z = deltaOp k f z + deltaOp k g z := by
  by_cases hz : z.im = 0
  · simp [deltaOp_of_im_eq_zero _ _ hz]
  · have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    exact deltaOp_add (hf.differentiableAt (hopen.mem_nhds hz))
      (hg.differentiableAt (hopen.mem_nhds hz))

theorem deltaOp_sub {k : ℕ} {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    deltaOp k (fun w ↦ f w - g w) z = deltaOp k f z - deltaOp k g z := by
  simp only [deltaOp_def, dz_sub hf hg, dzBar_sub hf hg]; ring

theorem deltaOp_mul {k : ℕ} {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    deltaOp k (fun w ↦ f w * g w) z = f z * deltaOp k g z + deltaOp k f z * g z := by
  simp only [deltaOp_def, dz_mul hf hg, dzBar_mul hf hg]; ring

theorem contDiffAt_deltaOp {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (k : ℕ) (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) (hz : z.im ≠ 0) :
    ContDiffAt ℝ m (deltaOp k f) z := by
  have hd : ContDiffAt ℝ m (fun w ↦ (w - starRingEnd ℂ w)⁻¹) z :=
    (contDiffAt_id.sub conjCLE.contDiff.contDiffAt).inv (sub_conj_ne_zero_iff.mpr hz)
  exact hd.mul (((contDiffAt_id.pow k).mul (contDiffAt_dz hf hmn)).sub
    ((conjCLE.contDiff.contDiffAt.pow k).mul (contDiffAt_dzBar hf hmn)))

theorem contDiffOn_deltaOp_of_isOpen {f : ℂ → ℂ} {s : Set ℂ} {m n : WithTop ℕ∞}
    (k : ℕ) (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hmn : m + 1 ≤ n)
    (him : ∀ z ∈ s, z.im ≠ 0) : ContDiffOn ℝ m (deltaOp k f) s :=
  fun z hz ↦ (contDiffAt_deltaOp k (hf.contDiffAt (hs.mem_nhds hz)) hmn (him z hz)).contDiffWithinAt

private lemma diffAt_id_C (z : ℂ) : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
private lemma diffAt_conj_C (z : ℂ) : DifferentiableAt ℝ (fun w : ℂ ↦ starRingEnd ℂ w) z :=
  conjCLE.differentiableAt

private lemma deltaOp_zero_mul_conj {z : ℂ} (hz : z.im ≠ 0) :
    deltaOp 0 (fun w ↦ -(w * starRingEnd ℂ w)) z = 1 := by
  have hne : z - starRingEnd ℂ z ≠ 0 := sub_conj_ne_zero_iff.mpr hz
  rw [deltaOp_neg, deltaOp_def, dz_mul (diffAt_id_C z) (diffAt_conj_C z),
    dzBar_mul (diffAt_id_C z) (diffAt_conj_C z)]
  simp only [pow_zero, one_mul, dz_id, dz_conj, dzBar_id, dzBar_conj, mul_zero, mul_one,
    zero_add]
  calc -((z - starRingEnd ℂ z)⁻¹ * (starRingEnd ℂ z - (z + 0 * starRingEnd ℂ z)))
      = (z - starRingEnd ℂ z)⁻¹ * (z - starRingEnd ℂ z) := by ring
    _ = 1 := inv_mul_cancel₀ hne

private lemma deltaOp_zero_add_conj (z : ℂ) :
    deltaOp 0 (fun w ↦ w + starRingEnd ℂ w) z = 0 := by
  rw [deltaOp_def, dz_add (diffAt_id_C z) (diffAt_conj_C z),
    dzBar_add (diffAt_id_C z) (diffAt_conj_C z)]
  simp

private lemma deltaOp_one_mul_conj (z : ℂ) :
    deltaOp 1 (fun w ↦ -(w * starRingEnd ℂ w)) z = 0 := by
  rw [deltaOp_neg, deltaOp_def, dz_mul (diffAt_id_C z) (diffAt_conj_C z),
    dzBar_mul (diffAt_id_C z) (diffAt_conj_C z)]
  simp only [pow_one, dz_id, dz_conj, dzBar_id, dzBar_conj, mul_zero, mul_one, zero_add]
  ring

private lemma deltaOp_one_add_conj {z : ℂ} (hz : z.im ≠ 0) :
    deltaOp 1 (fun w ↦ w + starRingEnd ℂ w) z = 1 := by
  have hne : z - starRingEnd ℂ z ≠ 0 := sub_conj_ne_zero_iff.mpr hz
  rw [deltaOp_def, dz_add (diffAt_id_C z) (diffAt_conj_C z),
    dzBar_add (diffAt_id_C z) (diffAt_conj_C z)]
  simp only [pow_one, dz_id, dz_conj, dzBar_id, dzBar_conj, add_zero, zero_add, mul_one]
  exact inv_mul_cancel₀ hne

/-- Commutator relation $[\delta_0, \delta_1] f(z) = 0$ on the non-real locus (`gft2.tex:961`). -/
theorem deltaOp_zero_comm_one {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hz : z.im ≠ 0) :
    deltaOp 0 (deltaOp 1 f) z - deltaOp 1 (deltaOp 0 f) z = 0 := by
  have hne : z - starRingEnd ℂ z ≠ 0 := sub_conj_ne_zero_iff.mpr hz
  have hsub : DifferentiableAt ℝ (fun w ↦ w - starRingEnd ℂ w) z :=
    (diffAt_id_C z).sub (diffAt_conj_C z)
  have hd : DifferentiableAt ℝ (fun w ↦ (w - starRingEnd ℂ w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hne).restrictScalars ℝ).comp z hsub
  have hdz : DifferentiableAt ℝ (dz f) z :=
    (contDiffAt_dz hf (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdzb : DifferentiableAt ℝ (dzBar f) z :=
    (contDiffAt_dzBar hf (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg0 : DifferentiableAt ℝ (fun w ↦ dz f w - dzBar f w) z := hdz.sub hdzb
  have hg1 : DifferentiableAt ℝ (fun w ↦ w * dz f w - starRingEnd ℂ w * dzBar f w) z :=
    ((diffAt_id_C z).mul hdz).sub ((diffAt_conj_C z).mul hdzb)
  have hdz_sub : dz (fun w ↦ w - starRingEnd ℂ w) z = 1 := by
    rw [dz_sub (diffAt_id_C z) (diffAt_conj_C z), dz_id, dz_conj, sub_zero]
  have hdzb_sub : dzBar (fun w ↦ w - starRingEnd ℂ w) z = -1 := by
    rw [dzBar_sub (diffAt_id_C z) (diffAt_conj_C z), dzBar_id, dzBar_conj, zero_sub]
  have hdz_g1 : dz (fun w ↦ w * dz f w - starRingEnd ℂ w * dzBar f w) z =
      z * dz (dz f) z + dz f z - starRingEnd ℂ z * dzBar (dz f) z := by
    have h1 := dz_sub ((diffAt_id_C z).mul hdz) ((diffAt_conj_C z).mul hdzb)
    have h2 := dz_mul (diffAt_id_C z) hdz
    have h3 := dz_mul (diffAt_conj_C z) hdzb
    change dz (fun w ↦ w * dz f w - starRingEnd ℂ w * dzBar f w) z =
      dz (fun w ↦ w * dz f w) z - dz (fun w ↦ starRingEnd ℂ w * dzBar f w) z at h1
    rw [h1, h2, h3, dz_id, dz_conj, dz_dzBar_comm hf]
    ring
  have hdzb_g1 : dzBar (fun w ↦ w * dz f w - starRingEnd ℂ w * dzBar f w) z =
      z * dzBar (dz f) z - starRingEnd ℂ z * dzBar (dzBar f) z - dzBar f z := by
    have h1 := dzBar_sub ((diffAt_id_C z).mul hdz) ((diffAt_conj_C z).mul hdzb)
    have h2 := dzBar_mul (diffAt_id_C z) hdz
    have h3 := dzBar_mul (diffAt_conj_C z) hdzb
    change dzBar (fun w ↦ w * dz f w - starRingEnd ℂ w * dzBar f w) z =
      dzBar (fun w ↦ w * dz f w) z - dzBar (fun w ↦ starRingEnd ℂ w * dzBar f w) z at h1
    rw [h1, h2, h3, dzBar_id, dzBar_conj]
    ring
  have h0_eq : deltaOp 0 f = fun w ↦ (w - starRingEnd ℂ w)⁻¹ * (dz f w - dzBar f w) :=
    funext fun w ↦ by simp [deltaOp_def]
  have h1_eq : deltaOp 1 f =
      fun w ↦ (w - starRingEnd ℂ w)⁻¹ * (w * dz f w - starRingEnd ℂ w * dzBar f w) :=
    funext fun w ↦ by simp [deltaOp_def]
  rw [h1_eq, h0_eq, deltaOp_def, deltaOp_def]
  simp only [pow_zero, pow_one, one_mul, dz_mul hd hg1, dzBar_mul hd hg1, dz_mul hd hg0,
    dzBar_mul hd hg0, dz_inv hsub hne, dzBar_inv hsub hne, hdz_sub, hdzb_sub, hdz_g1, hdzb_g1,
    dz_sub hdz hdzb, dzBar_sub hdz hdzb, dz_dzBar_comm hf]
  field_simp [hne]; ring

private lemma deltaOp_comm_two_aux {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hz : z.im ≠ 0) (k : ℕ) (hk : k = 0 ∨ k = 1)
    (hc0 : deltaOp k (fun w ↦ -(w * starRingEnd ℂ w)) z = if k = 0 then 1 else 0)
    (hc1 : deltaOp k (fun w ↦ w + starRingEnd ℂ w) z = if k = 0 then 0 else 1) :
    deltaOp k (deltaOp 2 f) z - deltaOp 2 (deltaOp k f) z = deltaOp k f z := by
  have hd0 := (contDiffAt_deltaOp 0 hf (m := 1) (by norm_num) hz).differentiableAt (by norm_num)
  have hd1 := (contDiffAt_deltaOp 1 hf (m := 1) (by norm_num) hz).differentiableAt (by norm_num)
  have h_c0 : DifferentiableAt ℝ (fun w : ℂ ↦ -(w * starRingEnd ℂ w)) z :=
    ((diffAt_id_C z).mul (diffAt_conj_C z)).neg
  have h_c1 : DifferentiableAt ℝ (fun w : ℂ ↦ w + starRingEnd ℂ w) z :=
    (diffAt_id_C z).add (diffAt_conj_C z)
  have hadd := deltaOp_add (k := k) (f := fun w ↦ -(w * starRingEnd ℂ w) * deltaOp 0 f w)
    (g := fun w ↦ (w + starRingEnd ℂ w) * deltaOp 1 f w) (h_c0.mul hd0) (h_c1.mul hd1)
  rw [funext (deltaOp_two f), hadd, deltaOp_mul h_c0 hd0, deltaOp_mul h_c1 hd1, hc0, hc1,
    deltaOp_two (deltaOp k f) z]
  rcases hk with rfl | rfl
  · simp only [ite_true]; linear_combination (z + starRingEnd ℂ z) * deltaOp_zero_comm_one hf hz
  · simp only [Nat.one_ne_zero, ite_false]
    linear_combination (z * starRingEnd ℂ z) * deltaOp_zero_comm_one hf hz

/-- Commutator relation $[\delta_0, \delta_2] f(z) = \delta_0 f(z)$ on the non-real locus
(`gft2.tex:961`). -/
theorem deltaOp_zero_comm_two {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hz : z.im ≠ 0) :
    deltaOp 0 (deltaOp 2 f) z - deltaOp 2 (deltaOp 0 f) z = deltaOp 0 f z :=
  deltaOp_comm_two_aux hf hz 0 (Or.inl rfl) (by simp [deltaOp_zero_mul_conj hz])
    (by simp [deltaOp_zero_add_conj z])

/-- Commutator relation $[\delta_1, \delta_2] f(z) = \delta_1 f(z)$ on the non-real locus
(`gft2.tex:961`). -/
theorem deltaOp_one_comm_two {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hz : z.im ≠ 0) :
    deltaOp 1 (deltaOp 2 f) z - deltaOp 2 (deltaOp 1 f) z = deltaOp 1 f z :=
  deltaOp_comm_two_aux hf hz 1 (Or.inr rfl) (by simp [deltaOp_one_mul_conj z])
    (by simp [deltaOp_one_add_conj hz])

/-! ### Three-dimensional solvable Lie algebra spanned by $\{\delta_0, \delta_1, \delta_2\}$ -/

/-- Extension by zero from `{z : ℂ // z.im ≠ 0}` to `ℂ`. -/
def extendNonreal (f : {z : ℂ // z.im ≠ 0} → ℂ) (z : ℂ) : ℂ :=
  if hz : z.im ≠ 0 then f ⟨z, hz⟩ else 0

theorem extendNonreal_def (f : {z : ℂ // z.im ≠ 0} → ℂ) (z : ℂ) :
    extendNonreal f z = if hz : z.im ≠ 0 then f ⟨z, hz⟩ else 0 := (rfl)

theorem extendNonreal_of_ne (f : {z : ℂ // z.im ≠ 0} → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    extendNonreal f z = f ⟨z, hz⟩ :=
  dite_eq_left hz

/-- Space of $C^\infty$ complex-valued functions on `{z : ℂ | z.im ≠ 0}`. -/
def SmoothNonreal : Submodule ℂ ({z : ℂ // z.im ≠ 0} → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ (extendNonreal f) {z : ℂ | z.im ≠ 0}}
  zero_mem' := contDiffOn_const.congr fun z hz ↦ extendNonreal_of_ne 0 hz
  add_mem' {f g} hf hg := (hf.add hg).congr fun z hz ↦ by
    rw [extendNonreal_of_ne (f + g) hz, Pi.add_apply, extendNonreal_of_ne f hz,
      extendNonreal_of_ne g hz]
  smul_mem' c {f} hf := (contDiffOn_const.mul hf).congr fun z hz ↦ by
    rw [extendNonreal_of_ne (c • f) hz, Pi.smul_apply, smul_eq_mul, extendNonreal_of_ne f hz]

theorem mem_smoothNonreal_iff (f : {z : ℂ // z.im ≠ 0} → ℂ) :
    f ∈ SmoothNonreal ↔ ContDiffOn ℝ ∞ (extendNonreal f) {z : ℂ | z.im ≠ 0} := by
  rfl

/-- Linear operator $\delta_k$ acting on smooth functions on the non-real locus. -/
def deltaEnd (k : ℕ) : Module.End ℂ SmoothNonreal where
  toFun f := ⟨fun z ↦ deltaOp k (extendNonreal f.1) z.1, by
    rw [mem_smoothNonreal_iff]
    have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    have hf := (mem_smoothNonreal_iff f.1).mp f.2
    exact (contDiffOn_deltaOp_of_isOpen k hf hopen (by simp) fun _ hz ↦ hz).congr
      fun z hz ↦ extendNonreal_of_ne _ hz⟩
  map_add' f g := by
    ext z
    have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    have hf := (((mem_smoothNonreal_iff f.1).mp f.2).contDiffAt
      (hopen.mem_nhds z.2)).differentiableAt (by simp)
    have hg := (((mem_smoothNonreal_iff g.1).mp g.2).contDiffAt
      (hopen.mem_nhds z.2)).differentiableAt (by simp)
    have heq : extendNonreal (f.1 + g.1) =ᶠ[𝓝 z.1]
        fun w ↦ extendNonreal f.1 w + extendNonreal g.1 w := by
      filter_upwards [hopen.mem_nhds z.2] with w hw
      rw [extendNonreal_of_ne _ hw, Pi.add_apply, extendNonreal_of_ne _ hw,
        extendNonreal_of_ne _ hw]
    change deltaOp k (extendNonreal (f.1 + g.1)) z.1 =
      deltaOp k (extendNonreal f.1) z.1 + deltaOp k (extendNonreal g.1) z.1
    rw [deltaOp_congr heq, deltaOp_add hf hg]
  map_smul' c f := by
    ext z
    have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    have heq : extendNonreal (c • f.1) =ᶠ[𝓝 z.1] fun w ↦ c * extendNonreal f.1 w := by
      filter_upwards [hopen.mem_nhds z.2] with w hw
      rw [extendNonreal_of_ne _ hw, Pi.smul_apply, smul_eq_mul, extendNonreal_of_ne _ hw]
    change deltaOp k (extendNonreal (c • f.1)) z.1 = c * deltaOp k (extendNonreal f.1) z.1
    rw [deltaOp_congr heq, deltaOp_const_mul]

@[simp] theorem deltaEnd_apply (k : ℕ) (f : SmoothNonreal) (z : {z : ℂ // z.im ≠ 0}) :
    (deltaEnd k f).1 z = deltaOp k (extendNonreal f.1) z.1 := (rfl)

private lemma deltaEnd_comp_apply (j k : ℕ) (f : SmoothNonreal) (z : {z : ℂ // z.im ≠ 0}) :
    (deltaEnd j (deltaEnd k f)).1 z = deltaOp j (deltaOp k (extendNonreal f.1)) z.1 := by
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  refine deltaOp_congr ?_
  filter_upwards [hopen.mem_nhds z.2] with w hw
  rw [extendNonreal_of_ne _ hw, deltaEnd_apply]

private lemma deltaEnd_bracket_apply (j k : ℕ) (f : SmoothNonreal) (z : {z : ℂ // z.im ≠ 0})
    (hz2 : ContDiffAt ℝ 2 (extendNonreal f.1) z.1 →
      deltaOp j (deltaOp k (extendNonreal f.1)) z.1 -
        deltaOp k (deltaOp j (extendNonreal f.1)) z.1 = 0) :
    (⁅deltaEnd j, deltaEnd k⁆ f).1 z = 0 := by
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hf2 : ContDiffAt ℝ 2 (extendNonreal f.1) z.1 :=
    (((mem_smoothNonreal_iff f.1).mp f.2).contDiffAt (hopen.mem_nhds z.2)).of_le (by simp)
  change (deltaEnd j (deltaEnd k f)).1 z - (deltaEnd k (deltaEnd j f)).1 z = 0
  rw [deltaEnd_comp_apply, deltaEnd_comp_apply]
  exact hz2 hf2

private lemma deltaEnd_bracket_eq_self (j k : ℕ) (f : SmoothNonreal) (z : {z : ℂ // z.im ≠ 0})
    (hz2 : ContDiffAt ℝ 2 (extendNonreal f.1) z.1 →
      deltaOp j (deltaOp k (extendNonreal f.1)) z.1 -
        deltaOp k (deltaOp j (extendNonreal f.1)) z.1 =
        deltaOp j (extendNonreal f.1) z.1) :
    (⁅deltaEnd j, deltaEnd k⁆ f).1 z = (deltaEnd j f).1 z := by
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hf2 : ContDiffAt ℝ 2 (extendNonreal f.1) z.1 :=
    (((mem_smoothNonreal_iff f.1).mp f.2).contDiffAt (hopen.mem_nhds z.2)).of_le (by simp)
  change (deltaEnd j (deltaEnd k f)).1 z - (deltaEnd k (deltaEnd j f)).1 z = (deltaEnd j f).1 z
  rw [deltaEnd_comp_apply, deltaEnd_comp_apply, deltaEnd_apply]
  exact hz2 hf2

theorem deltaEnd_bracket_zero_one : ⁅deltaEnd 0, deltaEnd 1⁆ = 0 := by
  ext f z; exact deltaEnd_bracket_apply 0 1 f z (fun hf2 ↦ deltaOp_zero_comm_one hf2 z.2)

theorem deltaEnd_bracket_zero_two : ⁅deltaEnd 0, deltaEnd 2⁆ = deltaEnd 0 := by
  ext f z; exact deltaEnd_bracket_eq_self 0 2 f z (fun hf2 ↦ deltaOp_zero_comm_two hf2 z.2)

theorem deltaEnd_bracket_one_two : ⁅deltaEnd 1, deltaEnd 2⁆ = deltaEnd 1 := by
  ext f z; exact deltaEnd_bracket_eq_self 1 2 f z (fun hf2 ↦ deltaOp_one_comm_two hf2 z.2)

/-- The Lie subalgebra of `Module.End ℂ SmoothNonreal` generated by
`{deltaEnd 0, deltaEnd 1, deltaEnd 2}` (`gft2.tex:961`). -/
def deltaLieAlgebra : LieSubalgebra ℂ (Module.End ℂ SmoothNonreal) :=
  LieSubalgebra.lieSpan ℂ (Module.End ℂ SmoothNonreal) {deltaEnd 0, deltaEnd 1, deltaEnd 2}

theorem deltaLieAlgebra_def :
    deltaLieAlgebra =
      LieSubalgebra.lieSpan ℂ (Module.End ℂ SmoothNonreal)
        {deltaEnd 0, deltaEnd 1, deltaEnd 2} := (rfl)

private lemma bracket_gen_mem_span_zero_one {a b : Module.End ℂ SmoothNonreal}
    (ha : a ∈ ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _))
    (hb : b ∈ ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _)) :
    ⁅a, b⁆ ∈ Submodule.span ℂ ({deltaEnd 0, deltaEnd 1} : Set _) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · simp
  · rw [deltaEnd_bracket_zero_one]; exact zero_mem _
  · rw [deltaEnd_bracket_zero_two]; exact Submodule.subset_span (by simp)
  · rw [← lie_skew, deltaEnd_bracket_zero_one, neg_zero]; exact zero_mem _
  · simp
  · rw [deltaEnd_bracket_one_two]; exact Submodule.subset_span (by simp)
  · rw [← lie_skew, deltaEnd_bracket_zero_two]; exact neg_mem (Submodule.subset_span (by simp))
  · rw [← lie_skew, deltaEnd_bracket_one_two]; exact neg_mem (Submodule.subset_span (by simp))
  · simp

private lemma bracket_mem_span_zero_one {x y : Module.End ℂ SmoothNonreal}
    (hx : x ∈ Submodule.span ℂ ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _))
    (hy : y ∈ Submodule.span ℂ ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _)) :
    ⁅x, y⁆ ∈ Submodule.span ℂ ({deltaEnd 0, deltaEnd 1} : Set _) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact bracket_gen_mem_span_zero_one ha hb
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [lie_add]; exact add_mem h1 h2
    | smul c _ _ h1 => rw [lie_smul]; exact Submodule.smul_mem _ c h1
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_lie]; exact add_mem h1 h2
  | smul c _ _ h1 => rw [smul_lie]; exact Submodule.smul_mem _ c h1

private lemma deltaLieAlgebra_toSubmodule_eq_span :
    deltaLieAlgebra.toSubmodule =
      Submodule.span ℂ ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _) := by
  let S : LieSubalgebra ℂ (Module.End ℂ SmoothNonreal) :=
    { Submodule.span ℂ ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _) with
      lie_mem' := fun {x y} hx hy ↦ Submodule.span_mono (by intro z hz; simp at hz ⊢; tauto)
        (bracket_mem_span_zero_one hx hy) }
  exact le_antisymm (by change deltaLieAlgebra ≤ S; rw [deltaLieAlgebra_def,
    LieSubalgebra.lieSpan_le]; exact Submodule.subset_span)
    (Submodule.span_le.mpr LieSubalgebra.subset_lieSpan)

theorem linearIndependent_deltaEnd :
    LinearIndependent ℂ ![deltaEnd 0, deltaEnd 1, deltaEnd 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let idSmooth : SmoothNonreal := ⟨fun z ↦ z.1, by
    rw [mem_smoothNonreal_iff]
    exact contDiffOn_id.congr fun z hz ↦ extendNonreal_of_ne _ hz⟩
  have eval_at (z : ℂ) (hz : z.im ≠ 0) : c 0 + c 1 * z + c 2 * z ^ 2 = 0 := by
    have h0 := congrArg (fun L : Module.End ℂ SmoothNonreal ↦ (L idSmooth).1 ⟨z, hz⟩) hc
    rw [Fin.sum_univ_three] at h0
    change c 0 * deltaOp 0 (extendNonreal idSmooth.1) z +
      c 1 * deltaOp 1 (extendNonreal idSmooth.1) z +
      c 2 * deltaOp 2 (extendNonreal idSmooth.1) z = 0 at h0
    have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    have hid : extendNonreal idSmooth.1 =ᶠ[𝓝 z] fun w ↦ w := by
      filter_upwards [hopen.mem_nhds hz] with w hw using extendNonreal_of_ne _ hw
    rw [deltaOp_congr hid, deltaOp_congr hid, deltaOp_congr hid] at h0
    simp only [deltaOp_def, dz_id, dzBar_id, mul_one, mul_zero, sub_zero, pow_zero, pow_one] at h0
    have hne : (z - starRingEnd ℂ z)⁻¹ ≠ 0 := inv_ne_zero (sub_conj_ne_zero_iff.mpr hz)
    have hfactor : (z - starRingEnd ℂ z)⁻¹ * (c 0 + c 1 * z + c 2 * z ^ 2) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp hfactor).resolve_left hne
  have h1 := eval_at I (by simp)
  have h2 := eval_at (2 * I) (by simp)
  have h3 := eval_at (3 * I) (by simp)
  have hi2 : I ^ 2 = -1 := I_sq
  have h2sq : (2 * I) ^ 2 = -4 := by linear_combination 4 * hi2
  have h3sq : (3 * I) ^ 2 = -9 := by linear_combination 9 * hi2
  rw [hi2] at h1; rw [h2sq] at h2; rw [h3sq] at h3
  have hc2 : c 2 = 0 := by linear_combination -(1 / 2 : ℂ) * h1 + h2 - (1 / 2 : ℂ) * h3
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (show I * c 1 = 0 by
    linear_combination -h1 + h2 + 3 * hc2)).resolve_left Complex.I_ne_zero
  have hc0 : c 0 = 0 := by linear_combination h1 - I * hc1 + hc2
  intro i; fin_cases i <;> assumption

/-- The Lie algebra spanned by $\{\delta_0, \delta_1, \delta_2\}$ on the non-real locus is
three-dimensional (`gft2.tex:961`). -/
theorem finrank_deltaLieAlgebra : Module.finrank ℂ deltaLieAlgebra = 3 := by
  change Module.finrank ℂ deltaLieAlgebra.toSubmodule = 3
  rw [deltaLieAlgebra_toSubmodule_eq_span]
  have hrange : Set.range ![deltaEnd 0, deltaEnd 1, deltaEnd 2] =
      ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _) := by
    ext x; simp; tauto
  rw [← hrange, finrank_span_eq_card linearIndependent_deltaEnd, Fintype.card_fin]

/-- The three-dimensional Lie algebra spanned by $\{\delta_0, \delta_1, \delta_2\}$ is solvable
(`gft2.tex:961`). -/
instance instIsSolvableDeltaLieAlgebra : LieAlgebra.IsSolvable deltaLieAlgebra := by
  let A : Submodule ℂ deltaLieAlgebra := Submodule.span ℂ
    ({⟨deltaEnd 0, LieSubalgebra.subset_lieSpan (by simp)⟩,
      ⟨deltaEnd 1, LieSubalgebra.subset_lieSpan (by simp)⟩} : Set deltaLieAlgebra)
  have hcomm_ab : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ = (0 : deltaLieAlgebra) := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb =>
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · exact Subtype.ext deltaEnd_bracket_zero_one
        · exact Subtype.ext (by change ⁅deltaEnd 1, deltaEnd 0⁆ = 0; rw [← lie_skew,
            deltaEnd_bracket_zero_one, neg_zero])
        · simp
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
      | smul c _ _ h1 => rw [lie_smul, h1, smul_zero]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
    | smul c _ _ h1 => rw [smul_lie, h1, smul_zero]
  have h1 : ∀ x y : deltaLieAlgebra, ⁅x, y⁆ ∈ A := fun x y ↦ by
    have hx : x.1 ∈ Submodule.span ℂ ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _) :=
      deltaLieAlgebra_toSubmodule_eq_span ▸ x.2
    have hy : y.1 ∈ Submodule.span ℂ ({deltaEnd 0, deltaEnd 1, deltaEnd 2} : Set _) :=
      deltaLieAlgebra_toSubmodule_eq_span ▸ y.2
    obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp (bracket_mem_span_zero_one hx hy)
    have hxeq : ⁅x, y⁆ = c₀ • (⟨deltaEnd 0, LieSubalgebra.subset_lieSpan (by simp)⟩ :
        deltaLieAlgebra) + c₁ • ⟨deltaEnd 1, LieSubalgebra.subset_lieSpan (by simp)⟩ :=
      Subtype.ext hc.symm
    rw [hxeq]
    exact add_mem (Submodule.smul_mem A c₀ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem A c₁ (Submodule.subset_span (by simp)))
  have hd1_le : (LieAlgebra.derivedSeries ℂ deltaLieAlgebra 1 : Submodule ℂ deltaLieAlgebra) ≤
      A := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieIdeal.toLieSubalgebra_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact Submodule.span_le.mpr fun _ ⟨u, _, v, _, h⟩ ↦
      h ▸ by simpa [LieIdeal.coe_bracket_of_module] using h1 u v
  have hd2 : (LieAlgebra.derivedSeries ℂ deltaLieAlgebra 2 : Submodule ℂ deltaLieAlgebra) ≤ ⊥ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieIdeal.toLieSubalgebra_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact Submodule.span_le.mpr fun _ ⟨u, hu, v, hv, h⟩ ↦ by
      have hu' : u ∈ LieAlgebra.derivedSeries ℂ deltaLieAlgebra 1 :=
        (LieAlgebra.derivedSeries_def ℂ deltaLieAlgebra 1).symm ▸ hu
      have hv' : v ∈ LieAlgebra.derivedSeries ℂ deltaLieAlgebra 1 :=
        (LieAlgebra.derivedSeries_def ℂ deltaLieAlgebra 1).symm ▸ hv
      rw [← h]
      exact (Submodule.mem_bot ℂ).mpr (hcomm_ab u (hd1_le hu') v (hd1_le hv'))
  refine (LieAlgebra.isSolvable_iff ℂ deltaLieAlgebra).mpr ⟨2, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  exact (Submodule.mem_bot ℂ).mp (hd2 hx)

/-! ### Invariant chain rule (`\label{diffz_zz}`, `\label{diff01}`) -/

/-- Pair of Euclidean three-point invariants $((z \bar z)_{\mathrm{re}},
((z - 1)(\bar z - 1))_{\mathrm{re}})$ (`\label{eqinvs}`, `gft2.tex:706`). -/
def invPair (z : ℂ) : ℝ × ℝ :=
  ((z * starRingEnd ℂ z).re, ((z - 1) * (starRingEnd ℂ z - 1)).re)

theorem invPair_def (z : ℂ) :
    invPair z = ((z * starRingEnd ℂ z).re, ((z - 1) * (starRingEnd ℂ z - 1)).re) := (rfl)

theorem invPair_eq_sq (z : ℂ) :
    invPair z = (z.re ^ 2 + z.im ^ 2, (z.re - 1) ^ 2 + z.im ^ 2) := by
  rw [invPair_def]; ext <;> simp <;> ring

/-- Partial derivative $\partial_0 F$ with respect to the first invariant $z \bar z$
(`gft2.tex:951`). -/
def partialInv0 (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ F p (1, 0)

theorem partialInv0_def (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : partialInv0 F p = fderiv ℝ F p (1, 0) :=
  (rfl)

/-- Partial derivative $\partial_1 F$ with respect to $(z - 1)(\bar z - 1)$ (`gft2.tex:951`). -/
def partialInv1 (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ F p (0, 1)

theorem partialInv1_def (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : partialInv1 F p = fderiv ℝ F p (0, 1) :=
  (rfl)

private lemma hasFDerivAt_invPair (z : ℂ) :
    HasFDerivAt invPair
      ((2 * z.re) • (Complex.reCLM.smulRight ((1, 0) : ℝ × ℝ)) +
        (2 * (z.re - 1)) • (Complex.reCLM.smulRight ((0, 1) : ℝ × ℝ)) +
        (2 * z.im) • (Complex.imCLM.smulRight ((1, 1) : ℝ × ℝ))) z := by
  have hre := Complex.reCLM.hasFDerivAt (x := z)
  have him := Complex.imCLM.hasFDerivAt (x := z)
  have hre_sq : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa [pow_one] using hre.pow 2
  have him_sq : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
    simpa [pow_one] using him.pow 2
  have hre1_sq : HasFDerivAt (fun w : ℂ ↦ (w.re - 1) ^ 2)
      ((2 * (z.re - 1)) • Complex.reCLM) z := by
    simpa [pow_one] using (hre.sub_const 1).pow 2
  rw [funext invPair_eq_sq]
  refine ((hre_sq.add him_sq).prodMk (hre1_sq.add him_sq)).congr_fderiv ?_
  ext v <;> simp

private lemma fderiv_pair_decomp (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ F p (a, b) = (a : ℂ) * partialInv0 F p + (b : ℂ) * partialInv1 F p := by
  rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by ext <;> simp, map_add, map_smul,
    map_smul, Complex.real_smul, Complex.real_smul, partialInv0_def, partialInv1_def]

private lemma fderiv_comp_invPair_eval {F : ℝ × ℝ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (invPair z)) :
    (fderiv ℝ (F ∘ invPair) z 1 =
      (2 * z.re : ℂ) * partialInv0 F (invPair z) +
        (2 * (z.re - 1) : ℂ) * partialInv1 F (invPair z)) ∧
    (fderiv ℝ (F ∘ invPair) z I =
      (2 * z.im : ℂ) * (partialInv0 F (invPair z) + partialInv1 F (invPair z))) := by
  have hcomp := hF.hasFDerivAt.comp z (hasFDerivAt_invPair z)
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    one_re, one_im, I_re, I_im, zero_smul, one_smul, smul_zero, add_zero, zero_add]
  have h1 : (2 * z.re) • ((1, 0) : ℝ × ℝ) + (2 * (z.re - 1)) • (0, 1) =
      (2 * z.re, 2 * (z.re - 1)) := by ext <;> simp
  have h2 : (2 * z.im) • ((1, 1) : ℝ × ℝ) = (2 * z.im, 2 * z.im) := by ext <;> simp
  rw [h1, h2, fderiv_pair_decomp, fderiv_pair_decomp]
  constructor <;> [push_cast; (push_cast; ring)]
  rfl

/-- Wirtinger derivative $\partial_z$ in terms of invariant derivatives $\partial_0, \partial_1$
(`\label{diffz_zz}`, `gft2.tex:965`). -/
theorem dz_comp_invPair {F : ℝ × ℝ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (invPair z)) :
    dz (fun w ↦ F (invPair w)) z =
      starRingEnd ℂ z * partialInv0 F (invPair z) +
        (starRingEnd ℂ z - 1) * partialInv1 F (invPair z) := by
  obtain ⟨h1, hI⟩ := fderiv_comp_invPair_eval hF
  change dz (F ∘ invPair) z = _
  rw [dz_eq_fderiv, h1, hI]
  set p0 := partialInv0 F (invPair z)
  set p1 := partialInv1 F (invPair z)
  have hconj : starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * I := Complex.ext (by simp) (by simp)
  rw [hconj]; ring

/-- Conjugate Wirtinger derivative $\partial_{\bar z}$ in terms of invariant derivatives
$\partial_0, \partial_1$ (`\label{diffz_zz}`, `gft2.tex:965`). -/
theorem dzBar_comp_invPair {F : ℝ × ℝ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (invPair z)) :
    dzBar (fun w ↦ F (invPair w)) z =
      z * partialInv0 F (invPair z) + (z - 1) * partialInv1 F (invPair z) := by
  obtain ⟨h1, hI⟩ := fderiv_comp_invPair_eval hF
  change dzBar (F ∘ invPair) z = _
  rw [dzBar_eq_fderiv, h1, hI]
  set p0 := partialInv0 F (invPair z)
  set p1 := partialInv1 F (invPair z)
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  conv_rhs => rw [hz_eq]
  ring

/-- Expression $\partial_0 = \delta_1 - \delta_0$ on invariant functions (`\label{diff01}`,
`gft2.tex:969`). -/
theorem partialInv0_eq_deltaOp {F : ℝ × ℝ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (invPair z))
    (hz : z.im ≠ 0) :
    partialInv0 F (invPair z) =
      deltaOp 1 (fun w ↦ F (invPair w)) z - deltaOp 0 (fun w ↦ F (invPair w)) z := by
  have hne : z - starRingEnd ℂ z ≠ 0 := sub_conj_ne_zero_iff.mpr hz
  simp only [deltaOp_def, pow_zero, pow_one, one_mul, dz_comp_invPair hF, dzBar_comp_invPair hF]
  field_simp [hne]; ring

/-- Expression $\partial_1 = -\delta_1$ on invariant functions (`\label{diff01}`,
`gft2.tex:969`). -/
theorem partialInv1_eq_deltaOp {F : ℝ × ℝ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (invPair z))
    (hz : z.im ≠ 0) :
    partialInv1 F (invPair z) = -deltaOp 1 (fun w ↦ F (invPair w)) z := by
  have hne : z - starRingEnd ℂ z ≠ 0 := sub_conj_ne_zero_iff.mpr hz
  simp only [deltaOp_def, pow_one, dz_comp_invPair hF, dzBar_comp_invPair hF]
  field_simp [hne]; ring

end Papers.arxiv_2504_05850
