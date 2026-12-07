module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v2), https://arxiv.org/abs/2503.05871v2, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2503_05871.EnergySubspace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# $C^1([0, 1])$ Energy Inner Product Space up to $\mu^2 \le 11$ and $\mu = 2.9$ Benchmark

While the unshifted scalar energy $E_\psi$ requires $\mu^2 < 8$ for positive-definiteness on
unconstrained continuous triples $(\chi, \chi_z, \chi_t)$ in `EnergyModeSpace`, actual
$C^1([0, 1])$ mode profiles satisfying $\partial_z \chi = \chi_z$ on $(0, 1)$ enjoy
positive-definite unshifted scalar energy across the extended subextremal range $\mu^2 \le 11$
(`scalarEnergy_pos_of_hasDerivAt_ne_zero`). This covers the source paper's numerical benchmark
parameters $\mu = 2.9$ ($\mu^2 = 8.41$, Figures 3–9) and $\mu = 3.1$ ($\mu^2 = 9.61$, Figure 10).

## Main declarations

- `Papers.arxiv_2503_05871.SubextremalC1RNAdS4`: admissible RN-$\mathrm{AdS}_4$ parameters
  $(\mu, q, \vec{k}^2, z_c)$ with $\mu^2 \le 11$, $\vec{k}^2 \ge 0$, and `IsCauchyHorizonRoot μ zc`.
- `Papers.arxiv_2503_05871.EnergyC1ModeSpace`: $C^1([0, 1])$ scalar mode profiles
  $(\chi, \chi_z, \chi_t)$ with $\partial_z \chi = \chi_z$ on $(0, 1)$, equipped with a
  diamond-free `NormedAddCommGroup` and `InnerProductSpace ℂ` induced by `energyInner`.
- `Papers.arxiv_2503_05871.qnmC1Span`, `Papers.arxiv_2503_05871.mkQNMSubspaceC1`: QNM subspace
  bridge on `EnergyC1ModeSpace p`, together with `norm_truncatedPropagator_sq_eq_scalarEnergy_c1`,
  `evolvedSuperpositionC1_solves_hamiltonian`, and
  `energyGrowthCurve_eq_sSup_scalarEnergy_ratio_c1`.
- `Papers.arxiv_2503_05871.paperBenchmarkRNAdS4`, `Papers.arxiv_2503_05871.fig10RNAdS4`,
  `Papers.arxiv_2503_05871.paperBenchmarkSubspace`: concrete $M = 2$ non-orthogonal subspace
  witness at the paper's benchmark parameter $\mu = 2.9$ ($\mu^2 = 8.41$), $q = 1$, $\vec{k}^2 = 0$,
  $z_c = z_c(2.9)$, constructed from explicit $C^1([0, 1])$ test profiles `paperBenchmarkMode0` and
  `paperBenchmarkMode1` in `EnergyC1ModeSpace paperBenchmarkRNAdS4` (rather than closed-form QNM
  eigenfunctions of `\label{hamchi}`, which have no elementary closed forms; exact $C^2([0, 1])$
  QNM subspaces solving `\label{eq:Hamiltonian}` are bridged by
  `evolvedSuperpositionC1_solves_hamiltonian`), proving
  $0 < |\langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle| < 1$, $\mathcal{K}(\mathcal{H}_W) > 1$, and
  transient scalar energy growth.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v2`), Sections 3.3–3.5 and Figures 3–10:
  `\label{eq:innerprod}`, `\label{eq:Epsi}`, `\label{fig:array}`, `\label{fig:spec}`,
  `\label{sec:optimal}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open MeasureTheory intervalIntegral
open scoped InnerProductSpace ComplexOrder

/-! ### Admissible Parameters up to $\mu^2 \le 11$ and $C^1([0, 1])$ Mode Space -/

/-- Admissible RN-$\mathrm{AdS}_4$ parameter tuple $(\mu, q, \vec{k}^2, z_c)$ for $C^1([0, 1])$
mode profiles with $\mu^2 \le 11$, covering $\mu = 2.9$ ($\mu^2 = 8.41$) and $\mu = 3.1$
($\mu^2 = 9.61$). -/
@[ext]
structure SubextremalC1RNAdS4 where
  /-- Chemical potential $\mu$. -/
  μ : ℝ
  /-- Scalar $U(1)$ charge $q$. -/
  q : ℝ
  /-- Squared transverse momentum $\vec{k}^2$. -/
  kSq : ℝ
  /-- Cauchy horizon root $z_c$. -/
  zc : ℝ
  /-- $C^1([0, 1])$ energy-positivity bound $\mu^2 \le 11$. -/
  hμ11 : μ ^ 2 ≤ 11
  /-- Non-negativity of squared transverse momentum $\vec{k}^2 \ge 0$. -/
  hkSq : 0 ≤ kSq
  /-- Cauchy horizon cubic equation $\mu^2 z_c^3 - 4 z_c^2 - 4 z_c - 4 = 0$. -/
  hroot : IsCauchyHorizonRoot μ zc

namespace SubextremalC1RNAdS4

/-- Any parameter tuple satisfying $\mu^2 \le 11$ automatically satisfies $\mu^2 < 12$. -/
theorem hμ12 (p : SubextremalC1RNAdS4) : p.μ ^ 2 < 12 := by
  linarith [p.hμ11]

/-- Every Cauchy horizon root in `SubextremalC1RNAdS4` is strictly positive. -/
theorem hzc_pos (p : SubextremalC1RNAdS4) : 0 < p.zc :=
  pos_of_isCauchyHorizonRoot p.hroot

end SubextremalC1RNAdS4

/-- Canonical zero-extension of a function on $[0, 1]$ to $\mathbb{R}$. -/
def extendIcc (f : Set.Icc (0 : ℝ) 1 → ℂ) (z : ℝ) : ℂ :=
  if hz : z ∈ Set.Icc (0 : ℝ) 1 then f ⟨z, hz⟩ else 0

theorem extendIcc_def (f : Set.Icc (0 : ℝ) 1 → ℂ) (z : ℝ) :
    extendIcc f z = if hz : z ∈ Set.Icc (0 : ℝ) 1 then f ⟨z, hz⟩ else 0 := by
  rfl

@[simp]
theorem extendIcc_of_mem (f : Set.Icc (0 : ℝ) 1 → ℂ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc f z = f ⟨z, hz⟩ := by
  simp [extendIcc_def, hz]

private lemma extendIcc_of_notMem (f : Set.Icc (0 : ℝ) 1 → ℂ) {z : ℝ}
    (hz : z ∉ Set.Icc (0 : ℝ) 1) : extendIcc f z = 0 := by
  simp [extendIcc_def, hz]

private lemma extendIcc_zero : extendIcc (0 : Set.Icc (0 : ℝ) 1 → ℂ) = 0 := by
  ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;> simp [extendIcc_of_notMem, hz]

private lemma extendIcc_add (f g : Set.Icc (0 : ℝ) 1 → ℂ) :
    extendIcc (f + g) = extendIcc f + extendIcc g := by
  ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;> simp [extendIcc_of_notMem, hz]

private lemma extendIcc_neg (f : Set.Icc (0 : ℝ) 1 → ℂ) :
    extendIcc (-f) = -extendIcc f := by
  ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;> simp [extendIcc_of_notMem, hz]

private lemma extendIcc_sub (f g : Set.Icc (0 : ℝ) 1 → ℂ) :
    extendIcc (f - g) = extendIcc f - extendIcc g := by
  ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;> simp [extendIcc_of_notMem, hz]

private lemma extendIcc_smul (c : ℂ) (f : Set.Icc (0 : ℝ) 1 → ℂ) :
    extendIcc (c • f) = fun z ↦ c * extendIcc f z := by
  ext z; by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;> simp [extendIcc_of_notMem, hz]

/-- Space of $C^1([0, 1])$ scalar perturbation profiles $(\chi, \partial_z \chi,
\partial_\tau \chi)$ on $[0, 1]$ satisfying $\partial_z \chi = \chi_z$ on $(0, 1)$, indexed by
`p : SubextremalC1RNAdS4`. -/
@[ext]
structure EnergyC1ModeSpace (_p : SubextremalC1RNAdS4) where
  /-- Scalar radial profile $\chi$ restricted to $[0, 1]$. -/
  χ : Set.Icc (0 : ℝ) 1 → ℂ
  /-- Radial derivative profile $\partial_z \chi$ restricted to $[0, 1]$. -/
  χ_z : Set.Icc (0 : ℝ) 1 → ℂ
  /-- Time derivative profile $\partial_\tau \chi$ restricted to $[0, 1]$. -/
  χ_t : Set.Icc (0 : ℝ) 1 → ℂ
  /-- Continuity of $\chi$ on $[0, 1]$. -/
  continuous_χ : Continuous χ
  /-- Continuity of $\partial_z \chi$ on $[0, 1]$. -/
  continuous_χ_z : Continuous χ_z
  /-- Continuity of $\partial_\tau \chi$ on $[0, 1]$. -/
  continuous_χ_t : Continuous χ_t
  /-- Spatial differentiability compatibility $\partial_z \chi = \chi_z$ on $(0, 1)$. -/
  hasDeriv_χ : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (extendIcc χ) (extendIcc χ_z z) z

namespace EnergyC1ModeSpace

variable {p : SubextremalC1RNAdS4}

instance instZero : Zero (EnergyC1ModeSpace p) :=
  ⟨⟨0, 0, 0, continuous_const, continuous_const, continuous_const, fun z _ ↦ by
    rw [extendIcc_zero]
    simp only [Pi.zero_apply]
    exact hasDerivAt_const z (0 : ℂ)⟩⟩

instance instAdd : Add (EnergyC1ModeSpace p) :=
  ⟨fun ξ₁ ξ₂ ↦
    ⟨ξ₁.χ + ξ₂.χ, ξ₁.χ_z + ξ₂.χ_z, ξ₁.χ_t + ξ₂.χ_t,
      ξ₁.continuous_χ.add ξ₂.continuous_χ,
      ξ₁.continuous_χ_z.add ξ₂.continuous_χ_z,
      ξ₁.continuous_χ_t.add ξ₂.continuous_χ_t,
      fun z hz ↦ by
        rw [extendIcc_add, extendIcc_add]
        exact (ξ₁.hasDeriv_χ z hz).add (ξ₂.hasDeriv_χ z hz)⟩⟩

instance instNeg : Neg (EnergyC1ModeSpace p) :=
  ⟨fun ξ ↦
    ⟨-ξ.χ, -ξ.χ_z, -ξ.χ_t,
      ξ.continuous_χ.neg, ξ.continuous_χ_z.neg, ξ.continuous_χ_t.neg,
      fun z hz ↦ by
        rw [extendIcc_neg, extendIcc_neg]
        exact (ξ.hasDeriv_χ z hz).neg⟩⟩

instance instSub : Sub (EnergyC1ModeSpace p) :=
  ⟨fun ξ₁ ξ₂ ↦
    ⟨ξ₁.χ - ξ₂.χ, ξ₁.χ_z - ξ₂.χ_z, ξ₁.χ_t - ξ₂.χ_t,
      ξ₁.continuous_χ.sub ξ₂.continuous_χ,
      ξ₁.continuous_χ_z.sub ξ₂.continuous_χ_z,
      ξ₁.continuous_χ_t.sub ξ₂.continuous_χ_t,
      fun z hz ↦ by
        rw [extendIcc_sub, extendIcc_sub]
        exact (ξ₁.hasDeriv_χ z hz).sub (ξ₂.hasDeriv_χ z hz)⟩⟩

instance instSMulComplex : SMul ℂ (EnergyC1ModeSpace p) :=
  ⟨fun c ξ ↦
    ⟨c • ξ.χ, c • ξ.χ_z, c • ξ.χ_t,
      continuous_const.mul ξ.continuous_χ,
      continuous_const.mul ξ.continuous_χ_z,
      continuous_const.mul ξ.continuous_χ_t,
      fun z hz ↦ by
        rw [extendIcc_smul, extendIcc_smul]
        exact (ξ.hasDeriv_χ z hz).const_mul c⟩⟩

@[simp] theorem zero_χ (z : Set.Icc (0 : ℝ) 1) : (0 : EnergyC1ModeSpace p).χ z = 0 := by rfl
@[simp] theorem zero_χ_z (z : Set.Icc (0 : ℝ) 1) : (0 : EnergyC1ModeSpace p).χ_z z = 0 := by rfl
@[simp] theorem zero_χ_t (z : Set.Icc (0 : ℝ) 1) : (0 : EnergyC1ModeSpace p).χ_t z = 0 := by rfl

@[simp] theorem add_χ (ξ₁ ξ₂ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ + ξ₂).χ z = ξ₁.χ z + ξ₂.χ z := by rfl

@[simp] theorem add_χ_z (ξ₁ ξ₂ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ + ξ₂).χ_z z = ξ₁.χ_z z + ξ₂.χ_z z := by rfl

@[simp] theorem add_χ_t (ξ₁ ξ₂ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ + ξ₂).χ_t z = ξ₁.χ_t z + ξ₂.χ_t z := by rfl

@[simp] theorem neg_χ (ξ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (-ξ).χ z = -ξ.χ z := by rfl

@[simp] theorem neg_χ_z (ξ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (-ξ).χ_z z = -ξ.χ_z z := by rfl

@[simp] theorem neg_χ_t (ξ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (-ξ).χ_t z = -ξ.χ_t z := by rfl

@[simp] theorem sub_χ (ξ₁ ξ₂ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ - ξ₂).χ z = ξ₁.χ z - ξ₂.χ z := by rfl

@[simp] theorem sub_χ_z (ξ₁ ξ₂ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ - ξ₂).χ_z z = ξ₁.χ_z z - ξ₂.χ_z z := by rfl

@[simp] theorem sub_χ_t (ξ₁ ξ₂ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ - ξ₂).χ_t z = ξ₁.χ_t z - ξ₂.χ_t z := by rfl

@[simp] theorem smul_χ (c : ℂ) (ξ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (c • ξ).χ z = c * ξ.χ z := by rfl

@[simp] theorem smul_χ_z (c : ℂ) (ξ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (c • ξ).χ_z z = c * ξ.χ_z z := by rfl

@[simp] theorem smul_χ_t (c : ℂ) (ξ : EnergyC1ModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (c • ξ).χ_t z = c * ξ.χ_t z := by rfl

instance instAddCommGroup : AddCommGroup (EnergyC1ModeSpace p) where
  add_assoc a b c := by ext z <;> simp [add_assoc]
  zero_add a := by ext z <;> simp
  add_zero a := by ext z <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z <;> simp
  sub_eq_add_neg a b := by ext z <;> simp [sub_eq_add_neg]
  add_comm a b := by ext z <;> simp [add_comm]

instance instModuleComplex : Module ℂ (EnergyC1ModeSpace p) where
  one_smul a := by ext z <;> simp
  mul_smul c d a := by ext z <;> simp [mul_assoc]
  smul_zero c := by ext z <;> simp
  smul_add c a b := by ext z <;> simp [mul_add]
  add_smul c d a := by ext z <;> simp [add_mul]
  zero_smul a := by ext z <;> simp

/-- Canonical zero-extension of `ξ : EnergyC1ModeSpace p` to `HyperboloidalMode` on `ℝ`. -/
def toHyperboloidalMode (ξ : EnergyC1ModeSpace p) : HyperboloidalMode where
  χ := extendIcc ξ.χ
  χ_z := extendIcc ξ.χ_z
  χ_t := extendIcc ξ.χ_t

theorem toHyperboloidalMode_def (ξ : EnergyC1ModeSpace p) :
    ξ.toHyperboloidalMode =
      { χ := extendIcc ξ.χ
        χ_z := extendIcc ξ.χ_z
        χ_t := extendIcc ξ.χ_t } := by
  rfl

@[simp]
theorem toHyperboloidalMode_χ_of_mem (ξ : EnergyC1ModeSpace p) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ξ.toHyperboloidalMode.χ z = ξ.χ ⟨z, hz⟩ := by
  simp only [toHyperboloidalMode_def, extendIcc_of_mem _ hz]

@[simp]
theorem toHyperboloidalMode_χ_z_of_mem (ξ : EnergyC1ModeSpace p) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ξ.toHyperboloidalMode.χ_z z = ξ.χ_z ⟨z, hz⟩ := by
  simp only [toHyperboloidalMode_def, extendIcc_of_mem _ hz]

@[simp]
theorem toHyperboloidalMode_χ_t_of_mem (ξ : EnergyC1ModeSpace p) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ξ.toHyperboloidalMode.χ_t z = ξ.χ_t ⟨z, hz⟩ := by
  simp only [toHyperboloidalMode_def, extendIcc_of_mem _ hz]

/-- Continuity on $[0, 1]$ of all three components of `ξ.toHyperboloidalMode`. -/
theorem toHyperboloidalMode_continuousOn (ξ : EnergyC1ModeSpace p) :
    ContinuousOn ξ.toHyperboloidalMode.χ (Set.Icc 0 1) ∧
      ContinuousOn ξ.toHyperboloidalMode.χ_z (Set.Icc 0 1) ∧
      ContinuousOn ξ.toHyperboloidalMode.χ_t (Set.Icc 0 1) := by
  have h1 : (Set.Icc (0 : ℝ) 1).domRestrict ξ.toHyperboloidalMode.χ = ξ.χ :=
    funext fun z ↦ ξ.toHyperboloidalMode_χ_of_mem z.2
  have h2 : (Set.Icc (0 : ℝ) 1).domRestrict ξ.toHyperboloidalMode.χ_z = ξ.χ_z :=
    funext fun z ↦ ξ.toHyperboloidalMode_χ_z_of_mem z.2
  have h3 : (Set.Icc (0 : ℝ) 1).domRestrict ξ.toHyperboloidalMode.χ_t = ξ.χ_t :=
    funext fun z ↦ ξ.toHyperboloidalMode_χ_t_of_mem z.2
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_,
    continuousOn_iff_continuous_domRestrict.mpr ?_,
    continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  · rw [h1]; exact ξ.continuous_χ
  · rw [h2]; exact ξ.continuous_χ_z
  · rw [h3]; exact ξ.continuous_χ_t

/-- Spatial $C^1$ derivative compatibility of `ξ.toHyperboloidalMode` on $(0, 1)$. -/
theorem toHyperboloidalMode_hasDerivAt (ξ : EnergyC1ModeSpace p) :
    ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ξ.toHyperboloidalMode.χ (ξ.toHyperboloidalMode.χ_z z) z :=
  ξ.hasDeriv_χ

@[simp]
theorem toHyperboloidalMode_zero : (0 : EnergyC1ModeSpace p).toHyperboloidalMode = 0 := by
  refine HyperboloidalMode.ext ?_ ?_ ?_ <;> exact extendIcc_zero

@[simp]
theorem toHyperboloidalMode_add (ξ₁ ξ₂ : EnergyC1ModeSpace p) :
    (ξ₁ + ξ₂).toHyperboloidalMode = ξ₁.toHyperboloidalMode + ξ₂.toHyperboloidalMode := by
  refine HyperboloidalMode.ext ?_ ?_ ?_ <;> exact extendIcc_add _ _

@[simp]
theorem toHyperboloidalMode_smul (c : ℂ) (ξ : EnergyC1ModeSpace p) :
    (c • ξ).toHyperboloidalMode = c • ξ.toHyperboloidalMode := by
  refine HyperboloidalMode.ext ?_ ?_ ?_ <;> exact extendIcc_smul _ _

@[simp]
theorem toHyperboloidalMode_sum {ι : Type*} (s : Finset ι) (f : ι → EnergyC1ModeSpace p) :
    (∑ i ∈ s, f i).toHyperboloidalMode = ∑ i ∈ s, (f i).toHyperboloidalMode := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Restriction of a $C^1([0, 1])$ `HyperboloidalMode` to `EnergyC1ModeSpace p`. -/
def ofHyperboloidalMode (p : SubextremalC1RNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z) : EnergyC1ModeSpace p where
  χ z := ξ.χ z.1
  χ_z z := ξ.χ_z z.1
  χ_t z := ξ.χ_t z.1
  continuous_χ := continuousOn_iff_continuous_domRestrict.mp hχ
  continuous_χ_z := continuousOn_iff_continuous_domRestrict.mp hχz
  continuous_χ_t := continuousOn_iff_continuous_domRestrict.mp hχt
  hasDeriv_χ z hz := by
    have hev : extendIcc (fun w : Set.Icc (0 : ℝ) 1 ↦ ξ.χ w.1) =ᶠ[nhds z] ξ.χ := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
      exact extendIcc_of_mem _ ⟨hx.1.le, hx.2.le⟩
    rw [extendIcc_of_mem _ ⟨hz.1.le, hz.2.le⟩]
    exact (hderiv z hz).congr_of_eventuallyEq hev

theorem ofHyperboloidalMode_def (p : SubextremalC1RNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z) :
    (ofHyperboloidalMode p ξ hχ hχz hχt hderiv).χ = (fun z ↦ ξ.χ z.1) ∧
      (ofHyperboloidalMode p ξ hχ hχz hχt hderiv).χ_z = (fun z ↦ ξ.χ_z z.1) ∧
      (ofHyperboloidalMode p ξ hχ hχz hχt hderiv).χ_t = (fun z ↦ ξ.χ_t z.1) := by
  exact ⟨rfl, rfl, rfl⟩

@[simp]
theorem ofHyperboloidalMode_χ (p : SubextremalC1RNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z) (z : Set.Icc (0 : ℝ) 1) :
    (ofHyperboloidalMode p ξ hχ hχz hχt hderiv).χ z = ξ.χ z.1 := by
  rfl

@[simp]
theorem ofHyperboloidalMode_χ_z (p : SubextremalC1RNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z) (z : Set.Icc (0 : ℝ) 1) :
    (ofHyperboloidalMode p ξ hχ hχz hχt hderiv).χ_z z = ξ.χ_z z.1 := by
  rfl

@[simp]
theorem ofHyperboloidalMode_χ_t (p : SubextremalC1RNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z) (z : Set.Icc (0 : ℝ) 1) :
    (ofHyperboloidalMode p ξ hχ hχz hχt hderiv).χ_t z = ξ.χ_t z.1 := by
  rfl

end EnergyC1ModeSpace

/-! ### Genuine `InnerProductSpace ℂ` on `EnergyC1ModeSpace p` up to $\mu^2 \le 11$ -/

private lemma energyC1Inner_add_left_modes (p : SubextremalC1RNAdS4)
    (ξ₁ ξ₂ ξ₃ : EnergyC1ModeSpace p) :
    energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
        (ξ₁.toHyperboloidalMode + ξ₂.toHyperboloidalMode) ξ₃.toHyperboloidalMode =
      energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          ξ₁.toHyperboloidalMode ξ₃.toHyperboloidalMode +
        energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          ξ₂.toHyperboloidalMode ξ₃.toHyperboloidalMode := by
  have h1 := ξ₁.toHyperboloidalMode_continuousOn
  have h2 := ξ₂.toHyperboloidalMode_continuousOn
  have h3 := ξ₃.toHyperboloidalMode_continuousOn
  rw [← conj_energyInner, energyInner_eq_integral_regular p.hμ12 p.hroot]
  have hint31 : IntervalIntegrable
      (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
        ξ₃.toHyperboloidalMode ξ₁.toHyperboloidalMode) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      continuousOn_energyInnerRegularIntegrand p.q p.kSq p.hμ12 p.hzc_pos
        h3.1 h3.2.1 h3.2.2 h1.1 h1.2.1 h1.2.2).intervalIntegrable
  have hint32 : IntervalIntegrable
      (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
        ξ₃.toHyperboloidalMode ξ₂.toHyperboloidalMode) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      continuousOn_energyInnerRegularIntegrand p.q p.kSq p.hμ12 p.hzc_pos
        h3.1 h3.2.1 h3.2.2 h2.1 h2.2.1 h2.2.2).intervalIntegrable
  have hsplit : ∫ z in (0 : ℝ)..1,
      energyInnerRegularIntegrand p.μ p.q p.kSq p.zc ξ₃.toHyperboloidalMode
        (ξ₁.toHyperboloidalMode + ξ₂.toHyperboloidalMode) z =
      (∫ z in (0 : ℝ)..1,
        energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ₃.toHyperboloidalMode ξ₁.toHyperboloidalMode z) +
      (∫ z in (0 : ℝ)..1,
        energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ₃.toHyperboloidalMode ξ₂.toHyperboloidalMode z) := by
    rw [← intervalIntegral.integral_add hint31 hint32]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [energyInnerRegularIntegrand_def, energyInnerRegularIntegrand_def,
      energyInnerRegularIntegrand_def]
    simp only [HyperboloidalMode.add_χ, HyperboloidalMode.add_χ_z, HyperboloidalMode.add_χ_t]
    ring
  rw [hsplit, map_add,
    ← energyInner_eq_integral_regular p.hμ12 p.hroot ξ₃.toHyperboloidalMode ξ₁.toHyperboloidalMode,
    ← energyInner_eq_integral_regular p.hμ12 p.hroot ξ₃.toHyperboloidalMode ξ₂.toHyperboloidalMode,
    conj_energyInner, conj_energyInner]

/-- `InnerProductSpace.Core` on `EnergyC1ModeSpace p` induced by the Hermitian energy pairing
`energyInner` for all $\mu^2 \le 11$. -/
@[instance_reducible]
def energyC1InnerCore (p : SubextremalC1RNAdS4) :
    InnerProductSpace.Core ℂ (EnergyC1ModeSpace p) where
  inner ξ₁ ξ₂ :=
    energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
      ξ₁.toHyperboloidalMode ξ₂.toHyperboloidalMode
  conj_inner_symm ξ₁ ξ₂ :=
    conj_energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
      ξ₂.toHyperboloidalMode ξ₁.toHyperboloidalMode
  re_inner_nonneg ξ := by
    change 0 ≤ (energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
      ξ.toHyperboloidalMode ξ.toHyperboloidalMode).re
    rw [← scalarEnergy_def]
    have hc := ξ.toHyperboloidalMode_continuousOn
    exact scalarEnergy_nonneg_of_hasDerivAt p.hμ11 p.hkSq p.hroot hc.1 hc.2.1 hc.2.2
      ξ.toHyperboloidalMode_hasDerivAt
  add_left ξ₁ ξ₂ ξ₃ := by
    rw [EnergyC1ModeSpace.toHyperboloidalMode_add]
    exact energyC1Inner_add_left_modes p ξ₁ ξ₂ ξ₃
  smul_left ξ₁ ξ₂ r := by
    rw [EnergyC1ModeSpace.toHyperboloidalMode_smul]
    exact energyInner_smul_left p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc) r
      ξ₁.toHyperboloidalMode ξ₂.toHyperboloidalMode
  definite ξ hzero := by
    have hc := ξ.toHyperboloidalMode_continuousOn
    have hE0 :
        scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          ξ.toHyperboloidalMode = 0 := by
      rw [scalarEnergy_def, hzero, Complex.zero_re]
    have hvanish_Ioc : ∀ z ∈ Set.Ioc (0 : ℝ) 1,
        ξ.toHyperboloidalMode.χ z = 0 ∧ ξ.toHyperboloidalMode.χ_t z = 0 := by
      intro z hz
      constructor
      · by_contra hne
        have hpos := scalarEnergy_pos_of_hasDerivAt_ne_zero (q := p.q) p.hμ11 p.hkSq p.hroot
          hc.1 hc.2.1 hc.2.2 ξ.toHyperboloidalMode_hasDerivAt hz (Or.inl hne)
        linarith
      · by_contra hne
        have hpos := scalarEnergy_pos_of_hasDerivAt_ne_zero (q := p.q) p.hμ11 p.hkSq p.hroot
          hc.1 hc.2.1 hc.2.2 ξ.toHyperboloidalMode_hasDerivAt hz (Or.inr hne)
        linarith
    have hcont_c := continuousOn_energyInnerRegularIntegrand p.q p.kSq p.hμ12 p.hzc_pos
      hc.1 hc.2.1 hc.2.2 hc.1 hc.2.1 hc.2.2
    have hcont_re : ContinuousOn
        (fun z ↦ (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re) (Set.Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn hcont_c
    have hint : IntervalIntegrable
        (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ.toHyperboloidalMode ξ.toHyperboloidalMode)
        volume 0 1 :=
      (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont_c).intervalIntegrable
    have hint_zero :
        ∫ z in (0 : ℝ)..1,
          (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
            ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re = 0 := by
      have hre : (∫ z in (0 : ℝ)..1,
          energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
            ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re =
          ∫ z in (0 : ℝ)..1,
            (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
              ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re :=
        (Complex.reCLM.intervalIntegral_comp_comm hint).symm
      rw [← hre, ← energyInner_eq_integral_regular p.hμ12 p.hroot, hzero, Complex.zero_re]
    have hre_eq : ∀ z ∈ Set.Ioc (0 : ℝ) 1,
        (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
            ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re =
          pERegular p.μ z * Complex.normSq (ξ.toHyperboloidalMode.χ_z z) := by
      intro z hz
      obtain ⟨hχ, hχt⟩ := hvanish_Ioc z hz
      rw [energyInnerRegularIntegrand_def, hχ, hχt]
      simp [Complex.normSq_apply]; ring
    have hre_nonneg : ∀ z ∈ Set.Ioc (0 : ℝ) 1,
        0 ≤ (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re := by
      intro z hz
      rw [hre_eq z hz, pERegular_def]
      refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz.2))
        (blackeningCubicFactor_pos_of_lt p.hμ12 hz.1.le hz.2).le) (by norm_num))
        (Complex.normSq_nonneg _)
    have hvanish_z_Ioo : ∀ z ∈ Set.Ioo (0 : ℝ) 1, ξ.toHyperboloidalMode.χ_z z = 0 := by
      intro z hz
      have hp_pos : 0 < pERegular p.μ z := by
        rw [pERegular_def]
        exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hz.1) (sub_pos.mpr hz.2))
          (blackeningCubicFactor_pos_of_lt p.hμ12 hz.1.le hz.2.le)) (by norm_num)
      have hnonpos : (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hint_pos := intervalIntegral.integral_pos zero_lt_one hcont_re hre_nonneg
          ⟨z, ⟨hz.1.le, hz.2.le⟩, hpos⟩
        linarith
      have heq0 : pERegular p.μ z * Complex.normSq (ξ.toHyperboloidalMode.χ_z z) = 0 :=
        le_antisymm (hre_eq z ⟨hz.1, hz.2.le⟩ ▸ hnonpos)
          (mul_nonneg hp_pos.le (Complex.normSq_nonneg _))
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hp_pos.ne')
    have hclos : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    have hIoo1 : Set.EqOn ξ.toHyperboloidalMode.χ (0 : ℝ → ℂ) (Set.Ioo 0 1) :=
      fun z hz ↦ (hvanish_Ioc z ⟨hz.1, hz.2.le⟩).1
    have hIoo3 : Set.EqOn ξ.toHyperboloidalMode.χ_t (0 : ℝ → ℂ) (Set.Ioo 0 1) :=
      fun z hz ↦ (hvanish_Ioc z ⟨hz.1, hz.2.le⟩).2
    have hIcc1 : Set.EqOn ξ.toHyperboloidalMode.χ (0 : ℝ → ℂ) (Set.Icc 0 1) :=
      hIoo1.of_subset_closure hc.1 continuousOn_const Set.Ioo_subset_Icc_self hclos
    have hIcc2 : Set.EqOn ξ.toHyperboloidalMode.χ_z (0 : ℝ → ℂ) (Set.Icc 0 1) :=
      Set.EqOn.of_subset_closure hvanish_z_Ioo hc.2.1 continuousOn_const
        Set.Ioo_subset_Icc_self hclos
    have hIcc3 : Set.EqOn ξ.toHyperboloidalMode.χ_t (0 : ℝ → ℂ) (Set.Icc 0 1) :=
      hIoo3.of_subset_closure hc.2.2 continuousOn_const Set.Ioo_subset_Icc_self hclos
    ext z
    · simpa [EnergyC1ModeSpace.toHyperboloidalMode_χ_of_mem _ z.2] using hIcc1 z.2
    · simpa [EnergyC1ModeSpace.toHyperboloidalMode_χ_z_of_mem _ z.2] using hIcc2 z.2
    · simpa [EnergyC1ModeSpace.toHyperboloidalMode_χ_t_of_mem _ z.2] using hIcc3 z.2

theorem energyC1InnerCore_inner_apply (p : SubextremalC1RNAdS4)
    (ξ₁ ξ₂ : EnergyC1ModeSpace p) :
    (energyC1InnerCore p).inner ξ₁ ξ₂ =
      energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
        ξ₁.toHyperboloidalMode ξ₂.toHyperboloidalMode := by
  rfl

/-- Normed abelian group instance on `EnergyC1ModeSpace p` induced by `energyC1InnerCore p`. -/
instance instNormedAddCommGroupEnergyC1ModeSpace (p : SubextremalC1RNAdS4) :
    NormedAddCommGroup (EnergyC1ModeSpace p) :=
  (energyC1InnerCore p).toNormedAddCommGroup

/-- Diamond-free complex inner product space instance on `EnergyC1ModeSpace p` built directly
against `instNormedAddCommGroupEnergyC1ModeSpace`. -/
instance instInnerProductSpaceEnergyC1ModeSpace (p : SubextremalC1RNAdS4) :
    InnerProductSpace ℂ (EnergyC1ModeSpace p) where
  inner := (energyC1InnerCore p).inner
  norm_smul_le c ξ := by
    have hnorm : ∀ η : EnergyC1ModeSpace p,
        ‖η‖ = Real.sqrt (scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          η.toHyperboloidalMode) := fun η ↦ by
      change Real.sqrt (((energyC1InnerCore p).inner η η).re) = _
      rw [energyC1InnerCore_inner_apply, scalarEnergy_def]
    rw [hnorm, hnorm, EnergyC1ModeSpace.toHyperboloidalMode_smul, scalarEnergy_smul,
      Complex.normSq_eq_norm_sq, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]
  norm_sq_eq_re_inner ξ := by
    change (Real.sqrt (((energyC1InnerCore p).inner ξ ξ).re)) ^ 2 =
      ((energyC1InnerCore p).inner ξ ξ).re
    exact Real.sq_sqrt ((energyC1InnerCore p).re_inner_nonneg ξ)
  conj_inner_symm := (energyC1InnerCore p).conj_inner_symm
  add_left := (energyC1InnerCore p).add_left
  smul_left := (energyC1InnerCore p).smul_left

/-- Explicit energy integral formula for the inner product on `EnergyC1ModeSpace p`. -/
theorem inner_energyC1ModeSpace_eq (p : SubextremalC1RNAdS4) (ξ₁ ξ₂ : EnergyC1ModeSpace p) :
    ⟪ξ₁, ξ₂⟫_ℂ =
      energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
        ξ₁.toHyperboloidalMode ξ₂.toHyperboloidalMode := by
  rfl

/-- Identification of `‖ξ‖^2` on `EnergyC1ModeSpace p` with the unshifted scalar energy
$E_\psi[\xi]$. -/
theorem norm_sq_energyC1ModeSpace_eq_scalarEnergy (p : SubextremalC1RNAdS4)
    (ξ : EnergyC1ModeSpace p) :
    ‖ξ‖ ^ 2 =
      scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc) ξ.toHyperboloidalMode := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_energyC1ModeSpace_eq,
    scalarEnergy_def]

/-! ### Finite QNM Span Constructor and Physical Energy Bridge on `EnergyC1ModeSpace p` -/

/-- The finite-dimensional subspace `W ⊆ EnergyC1ModeSpace p` spanned by `M` $C^1([0, 1])$
profiles `ξ`. -/
def qnmC1Span {p : SubextremalC1RNAdS4} {M : ℕ} (ξ : Fin M → EnergyC1ModeSpace p) :
    Submodule ℂ (EnergyC1ModeSpace p) :=
  Submodule.span ℂ (Set.range ξ)

theorem qnmC1Span_def {p : SubextremalC1RNAdS4} {M : ℕ} (ξ : Fin M → EnergyC1ModeSpace p) :
    qnmC1Span ξ = Submodule.span ℂ (Set.range ξ) := by
  rfl

/-- Each spanning profile `ξ n` belongs to `qnmC1Span ξ`. -/
theorem mem_qnmC1Span {p : SubextremalC1RNAdS4} {M : ℕ} (ξ : Fin M → EnergyC1ModeSpace p)
    (n : Fin M) : ξ n ∈ qnmC1Span ξ := by
  rw [qnmC1Span_def]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- Constructor building a `QNMSubspace M (qnmC1Span ξ)` on `EnergyC1ModeSpace p` from any
`M` linearly independent $C^1([0, 1])$ profiles `ξ : Fin M → EnergyC1ModeSpace p` and
eigenfrequencies `ω`. -/
def mkQNMSubspaceC1 (p : SubextremalC1RNAdS4) {M : ℕ} (ξ : Fin M → EnergyC1ModeSpace p)
    (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ) : QNMSubspace M (qnmC1Span ξ) where
  tildeMode n := (‖ξ n‖⁻¹ : ℂ) • ⟨ξ n, mem_qnmC1Span ξ n⟩
  eigenfreq := ω
  norm_tildeMode n := by
    have hne : ξ n ≠ 0 := hli.ne_zero n
    have hnorm : ‖ξ n‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hv : ‖(⟨ξ n, mem_qnmC1Span ξ n⟩ : qnmC1Span ξ)‖ = ‖ξ n‖ := rfl
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), hv]
    exact inv_mul_cancel₀ hnorm
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n
    have hval : ∑ i : Fin M, (c i * (‖ξ i‖⁻¹ : ℂ)) • ξ i = 0 := by
      have hcval := congrArg Subtype.val hc
      simpa [mul_smul] using hcval
    have hcoef := Fintype.linearIndependent_iff.mp hli (fun i ↦ c i * (‖ξ i‖⁻¹ : ℂ)) hval n
    have hne : ((‖ξ n‖ : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hli.ne_zero n)))
    exact (mul_eq_zero.mp hcoef).resolve_right hne
  span_eq_top := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x.1 ∈ Submodule.span ℂ (Set.range ξ) := x.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨a, ha⟩ := hx
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun n ↦ a n * (‖ξ n‖ : ℂ), ?_⟩
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    rw [← ha]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hnorm : (‖ξ n‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hli.ne_zero n))
    rw [← mul_smul, mul_assoc, mul_inv_cancel₀ hnorm, mul_one]

@[simp]
theorem mkQNMSubspaceC1_tildeMode (p : SubextremalC1RNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyC1ModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ)
    (n : Fin M) :
    (mkQNMSubspaceC1 p ξ hli ω).tildeMode n =
      (‖ξ n‖⁻¹ : ℂ) • (⟨ξ n, mem_qnmC1Span ξ n⟩ : qnmC1Span ξ) := by
  rfl

@[simp]
theorem mkQNMSubspaceC1_eigenfreq (p : SubextremalC1RNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyC1ModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ)
    (n : Fin M) :
    (mkQNMSubspaceC1 p ξ hli ω).eigenfreq n = ω n := by
  rfl

private lemma mkQNMSubspaceC1_propagator_toHyperboloidalMode (p : SubextremalC1RNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyC1ModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ)
    (x₀ : qnmC1Span ξ) (c : Fin M → ℂ)
    (hc : ∑ n : Fin M, c n • (mkQNMSubspaceC1 p ξ hli ω).tildeMode n = x₀) (τ : ℝ) :
    ((mkQNMSubspaceC1 p ξ hli ω).truncatedPropagator τ x₀).1.toHyperboloidalMode =
      ∑ n : Fin M,
        c n • ((mkQNMSubspaceC1 p ξ hli ω).tildeMode n).1.toHyperboloidalMode.evolve (ω n) τ := by
  let S := mkQNMSubspaceC1 p ξ hli ω
  have hprop : S.truncatedPropagator τ x₀ =
      ∑ n : Fin M, (c n * Complex.exp (-Complex.I * ω n * (τ : ℂ))) • S.tildeMode n := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, S.truncatedPropagator_tildeMode, mkQNMSubspaceC1_eigenfreq, mul_smul]
  have hval : (S.truncatedPropagator τ x₀).1 =
      ∑ n : Fin M, (c n * Complex.exp (-Complex.I * ω n * (τ : ℂ))) • (S.tildeMode n).1 := by
    simpa [Submodule.coe_sum] using congrArg Subtype.val hprop
  rw [hval, EnergyC1ModeSpace.toHyperboloidalMode_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [EnergyC1ModeSpace.toHyperboloidalMode_smul, HyperboloidalMode.evolve_def, mul_smul]

/-- Physical energy identity along the truncated propagator in `qnmC1Span ξ`. -/
theorem norm_truncatedPropagator_sq_eq_scalarEnergy_c1 (p : SubextremalC1RNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyC1ModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ)
    (x₀ : qnmC1Span ξ) (c : Fin M → ℂ)
    (hc : ∑ n : Fin M, c n • (mkQNMSubspaceC1 p ξ hli ω).tildeMode n = x₀) (τ : ℝ) :
    ‖(mkQNMSubspaceC1 p ξ hli ω).truncatedPropagator τ x₀‖ ^ 2 =
      scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
        (∑ n : Fin M,
          c n • ((mkQNMSubspaceC1 p ξ hli ω).tildeMode n).1.toHyperboloidalMode.evolve
            (ω n) τ) := by
  rw [show ‖(mkQNMSubspaceC1 p ξ hli ω).truncatedPropagator τ x₀‖ =
      ‖((mkQNMSubspaceC1 p ξ hli ω).truncatedPropagator τ x₀).1‖ from rfl,
    norm_sq_energyC1ModeSpace_eq_scalarEnergy,
    mkQNMSubspaceC1_propagator_toHyperboloidalMode p ξ hli ω x₀ c hc τ]

private lemma hamiltonianAction_sum_c1 {ι : Type*} (μ q kSq z ft dft hp hpp : ℝ)
    (s : Finset ι) (χ χ_z χ_zz π π_z : ι → ℂ) :
    hamiltonianAction μ q kSq z ft dft hp hpp
        (∑ i ∈ s, χ i) (∑ i ∈ s, χ_z i) (∑ i ∈ s, χ_zz i) (∑ i ∈ s, π i) (∑ i ∈ s, π_z i) =
      ∑ i ∈ s, hamiltonianAction μ q kSq z ft dft hp hpp
        (χ i) (χ_z i) (χ_zz i) (π i) (π_z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := hamiltonianAction_smul μ q kSq z ft dft hp hpp 0 0 0 0 0 0
    simpa using h0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hamiltonianAction_add, ih]

private lemma modeState_sum_χ_c1 {ι : Type*} (s : Finset ι) (f : ι → HyperboloidalMode)
    (z : ℝ) : (∑ i ∈ s, f i).χ z = ∑ i ∈ s, (f i).χ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private lemma modeState_sum_χ_z_c1 {ι : Type*} (s : Finset ι) (f : ι → HyperboloidalMode)
    (z : ℝ) : (∑ i ∈ s, f i).χ_z z = ∑ i ∈ s, (f i).χ_z z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private lemma modeState_sum_χ_t_c1 {ι : Type*} (s : Finset ι) (f : ι → HyperboloidalMode)
    (z : ℝ) : (∑ i ∈ s, f i).χ_t z = ∑ i ∈ s, (f i).χ_t z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- When each basis profile `ξ n : EnergyC1ModeSpace p` lifts from a $C^2([0, 1])$ QNM eigenmode
solving `IsQNMEigenmode` with frequency `ω n`, every superposed trajectory solves
`\label{eq:Hamiltonian}` pointwise on $(0, 1)$ for every $\tau \in \mathbb{R}$. -/
theorem evolvedSuperpositionC1_solves_hamiltonian (p : SubextremalC1RNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyC1ModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ)
    (Z Z_z Z_zz : Fin M → ℝ → ℂ)
    (hZ : ∀ n, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Z n) (Z_z n z) z)
    (hZ_z : ∀ n, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Z_z n) (Z_zz n z) z)
    (hlift_χ : ∀ (n : Fin M) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1), (ξ n).χ ⟨z, hz⟩ = Z n z)
    (hlift_χ_z : ∀ (n : Fin M) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1),
      (ξ n).χ_z ⟨z, hz⟩ = Z_z n z)
    (hlift_χ_t : ∀ (n : Fin M) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1),
      (ξ n).χ_t ⟨z, hz⟩ = -Complex.I * ω n * Z n z)
    (hmode : ∀ n, IsQNMEigenmode p.μ p.q p.kSq (hyperboloidalBlackening p.μ)
      (hyperboloidalBlackeningDeriv p.μ) (hyperboloidalHeightDeriv p.μ p.zc)
      (hyperboloidalHeightSecondDeriv p.μ p.zc) (ω n) (Z n) (Z_z n) (Z_zz n))
    (c : Fin M → ℂ) (τ : ℝ) :
    let S := mkQNMSubspaceC1 p ξ hli ω
    let ψ : ℝ → HyperboloidalMode :=
      fun t ↦ ∑ n : Fin M, c n • (S.tildeMode n).1.toHyperboloidalMode.evolve (ω n) t
    let a : ℝ → Fin M → ℂ :=
      fun t n ↦ c n * (‖ξ n‖⁻¹ : ℂ) * Complex.exp (-Complex.I * ω n * (t : ℂ))
    ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (ψ t).χ z) ((ψ τ).χ_t z) τ ∧
      HasDerivAt (fun t ↦ (ψ t).χ_t z)
        (∑ n : Fin M, a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z))) τ ∧
      HasDerivAt (ψ τ).χ ((ψ τ).χ_z z) z ∧
      HasDerivAt (ψ τ).χ_z (∑ n : Fin M, a τ n * Z_zz n z) z ∧
      HasDerivAt (ψ τ).χ_t (∑ n : Fin M, a τ n * (-Complex.I * ω n * Z_z n z)) z ∧
      hamiltonianAction p.μ p.q p.kSq z (hyperboloidalBlackening p.μ z)
        (hyperboloidalBlackeningDeriv p.μ z) (hyperboloidalHeightDeriv p.μ p.zc z)
        (hyperboloidalHeightSecondDeriv p.μ p.zc z)
        ((ψ τ).χ z) ((ψ τ).χ_z z) (∑ n : Fin M, a τ n * Z_zz n z)
        ((ψ τ).χ_t z) (∑ n : Fin M, a τ n * (-Complex.I * ω n * Z_z n z)) =
        (Complex.I * (ψ τ).χ_t z,
          Complex.I * (∑ n : Fin M, a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z)))) := by
  intro S ψ a z hz
  have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have hχ_eq : ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (ψ t).χ x = ∑ n : Fin M, a t n * Z n x := fun t x hx ↦ by
    simp only [ψ, a, S, modeState_sum_χ_c1]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mkQNMSubspaceC1_tildeMode, EnergyC1ModeSpace.toHyperboloidalMode_smul,
      EnergyC1ModeSpace.toHyperboloidalMode_χ_of_mem _ hx, hlift_χ n x hx, mul_assoc,
      mul_left_comm]
  have hχz_eq : ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (ψ t).χ_z x = ∑ n : Fin M, a t n * Z_z n x := fun t x hx ↦ by
    simp only [ψ, a, S, modeState_sum_χ_z_c1]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mkQNMSubspaceC1_tildeMode, EnergyC1ModeSpace.toHyperboloidalMode_smul,
      EnergyC1ModeSpace.toHyperboloidalMode_χ_z_of_mem _ hx, hlift_χ_z n x hx, mul_assoc,
      mul_left_comm]
  have hχt_eq : ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (ψ t).χ_t x = ∑ n : Fin M, a t n * (-Complex.I * ω n * Z n x) := fun t x hx ↦ by
    simp only [ψ, a, S, modeState_sum_χ_t_c1]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mkQNMSubspaceC1_tildeMode, EnergyC1ModeSpace.toHyperboloidalMode_smul,
      EnergyC1ModeSpace.toHyperboloidalMode_χ_t_of_mem _ hx, hlift_χ_t n x hx, mul_assoc,
      mul_left_comm]
  have ha_dt : ∀ n : Fin M,
      HasDerivAt (fun t ↦ a t n) (a τ n * (-Complex.I * ω n)) τ := fun n ↦ by
    have hofR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) τ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id' τ)
    exact (((hofR.const_mul (-Complex.I * ω n)).cexp).const_mul
      (c n * (‖ξ n‖⁻¹ : ℂ))).congr_deriv (by dsimp only [a]; ring)
  have hdt1 : HasDerivAt (fun t ↦ (ψ t).χ z) ((ψ τ).χ_t z) τ := by
    rw [funext fun t ↦ hχ_eq t z hzIcc, hχt_eq τ z hzIcc]
    exact HasDerivAt.fun_sum fun n _ ↦ ((ha_dt n).mul_const (Z n z)).congr_deriv (by ring)
  have hdt2 : HasDerivAt (fun t ↦ (ψ t).χ_t z)
      (∑ n : Fin M, a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z))) τ := by
    rw [funext fun t ↦ hχt_eq t z hzIcc]
    exact HasDerivAt.fun_sum fun n _ ↦
      ((ha_dt n).mul_const (-Complex.I * ω n * Z n z)).congr_deriv (by ring)
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhds z := isOpen_Ioo.mem_nhds hz
  have hdz1 : HasDerivAt (ψ τ).χ ((ψ τ).χ_z z) z := by
    rw [hχz_eq τ z hzIcc]
    have hev : (ψ τ).χ =ᶠ[nhds z] fun x ↦ ∑ n : Fin M, a τ n * Z n x :=
      Filter.eventually_of_mem hIoo_mem fun x hx ↦ hχ_eq τ x ⟨hx.1.le, hx.2.le⟩
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact HasDerivAt.fun_sum fun n _ ↦ (hZ n z hzIcc).const_mul (a τ n)
  have hdz2 : HasDerivAt (ψ τ).χ_z (∑ n : Fin M, a τ n * Z_zz n z) z := by
    have hev : (ψ τ).χ_z =ᶠ[nhds z] fun x ↦ ∑ n : Fin M, a τ n * Z_z n x :=
      Filter.eventually_of_mem hIoo_mem fun x hx ↦ hχz_eq τ x ⟨hx.1.le, hx.2.le⟩
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact HasDerivAt.fun_sum fun n _ ↦ (hZ_z n z hzIcc).const_mul (a τ n)
  have hdz3 : HasDerivAt (ψ τ).χ_t (∑ n : Fin M, a τ n * (-Complex.I * ω n * Z_z n z)) z := by
    have hsum : HasDerivAt (fun x ↦ ∑ n : Fin M, a τ n * (-Complex.I * ω n) * Z n x)
        (∑ n : Fin M, a τ n * (-Complex.I * ω n) * Z_z n z) z :=
      HasDerivAt.fun_sum fun n _ ↦ (hZ n z hzIcc).const_mul (a τ n * (-Complex.I * ω n))
    refine (hsum.congr_deriv (by simp only [mul_assoc])).congr_of_eventuallyEq ?_
    filter_upwards [hIoo_mem] with x hx
    rw [hχt_eq τ x ⟨hx.1.le, hx.2.le⟩]
    simp only [mul_assoc]
  have hpde : hamiltonianAction p.μ p.q p.kSq z (hyperboloidalBlackening p.μ z)
        (hyperboloidalBlackeningDeriv p.μ z) (hyperboloidalHeightDeriv p.μ p.zc z)
        (hyperboloidalHeightSecondDeriv p.μ p.zc z)
        ((ψ τ).χ z) ((ψ τ).χ_z z) (∑ n : Fin M, a τ n * Z_zz n z)
        ((ψ τ).χ_t z) (∑ n : Fin M, a τ n * (-Complex.I * ω n * Z_z n z)) =
      (Complex.I * (ψ τ).χ_t z,
        Complex.I * (∑ n : Fin M, a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z)))) := by
    rw [hχ_eq τ z hzIcc, hχz_eq τ z hzIcc, hχt_eq τ z hzIcc, hamiltonianAction_sum_c1]
    have hterm : ∀ n : Fin M,
        hamiltonianAction p.μ p.q p.kSq z (hyperboloidalBlackening p.μ z)
          (hyperboloidalBlackeningDeriv p.μ z) (hyperboloidalHeightDeriv p.μ p.zc z)
          (hyperboloidalHeightSecondDeriv p.μ p.zc z)
          (a τ n * Z n z) (a τ n * Z_z n z) (a τ n * Z_zz n z)
          (a τ n * (-Complex.I * ω n * Z n z)) (a τ n * (-Complex.I * ω n * Z_z n z)) =
          (Complex.I * (a τ n * (-Complex.I * ω n * Z n z)),
            Complex.I * (a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z)))) := by
      intro n
      rw [hamiltonianAction_smul, (isQNMEigenmode_iff _ _ _ _ _ _ _ _ _ _ _).mp (hmode n) z hz]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · calc a τ n * (ω n * Z n z) = -(Complex.I * Complex.I) * (a τ n * (ω n * Z n z)) := by simp
          _ = Complex.I * (a τ n * (-Complex.I * ω n * Z n z)) := by ring
      · calc a τ n * (ω n * (-Complex.I * ω n * Z n z)) =
              -(Complex.I * Complex.I) * (a τ n * (ω n * (-Complex.I * ω n * Z n z))) := by simp
          _ = Complex.I * (a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z))) := by ring
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
    apply Prod.ext
    · rw [Prod.fst_sum]; dsimp only; rw [Finset.mul_sum]
    · rw [Prod.snd_sum]; dsimp only; rw [Finset.mul_sum]
  exact ⟨hdt1, hdt2, hdz1, hdz2, hdz3, hpde⟩

/-- Variational physical-energy ratio characterization of the growth curve on `qnmC1Span ξ`. -/
theorem energyGrowthCurve_eq_sSup_scalarEnergy_ratio_c1 (p : SubextremalC1RNAdS4) {M : ℕ}
    [NeZero M] (ξ : Fin M → EnergyC1ModeSpace p) (hli : LinearIndependent ℂ ξ)
    (ω : Fin M → ℂ) (τ : ℝ) :
    let S := mkQNMSubspaceC1 p ξ hli ω
    S.energyGrowthCurve τ =
      sSup ((fun x₀ : qnmC1Span ξ ↦
        scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          (S.truncatedPropagator τ x₀).1.toHyperboloidalMode /
        scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc) x₀.1.toHyperboloidalMode) ''
          {x₀ : qnmC1Span ξ | x₀ ≠ 0}) := by
  intro S
  rw [S.energyGrowthCurve_eq_sSup_ratio τ]
  congr 1
  refine Set.image_congr fun x₀ _ ↦ ?_
  rw [show ‖S.truncatedPropagator τ x₀‖ ^ 2 = ‖(S.truncatedPropagator τ x₀).1‖ ^ 2 from rfl,
    show ‖x₀‖ ^ 2 = ‖x₀.1‖ ^ 2 from rfl,
    norm_sq_energyC1ModeSpace_eq_scalarEnergy, norm_sq_energyC1ModeSpace_eq_scalarEnergy]

/-! ### Paper Benchmark RN-AdS$_4$ Witness at $\mu = 2.9$ ($\mu^2 = 8.41$) and $\mu = 3.1$ -/

/-- Source paper's primary RN-$\mathrm{AdS}_4$ black brane parameters (Figures 3–9):
$\mu = 2.9$ ($\mu^2 = 8.41 > 8$), $q = 1$, $\vec{k}^2 = 0$, $z_c = z_c(2.9)$. -/
def paperBenchmarkRNAdS4 : SubextremalC1RNAdS4 where
  μ := 29 / 10
  q := 1
  kSq := 0
  zc := cauchyHorizonZ (29 / 10)
  hμ11 := by norm_num
  hkSq := le_rfl
  hroot := isCauchyHorizonRoot_cauchyHorizonZ (by norm_num)

/-- Figure 10 superradiance-comparison parameter tuple at $\mu = 3.1$ ($\mu^2 = 9.61 \le 11$),
$q = 1$, $\vec{k}^2 = 0$, $z_c = z_c(3.1)$. -/
def fig10RNAdS4 : SubextremalC1RNAdS4 where
  μ := 31 / 10
  q := 1
  kSq := 0
  zc := cauchyHorizonZ (31 / 10)
  hμ11 := by norm_num
  hkSq := le_rfl
  hroot := isCauchyHorizonRoot_cauchyHorizonZ (by norm_num)

@[simp] theorem paperBenchmarkRNAdS4_μ : paperBenchmarkRNAdS4.μ = 29 / 10 := by rfl
@[simp] theorem paperBenchmarkRNAdS4_q : paperBenchmarkRNAdS4.q = 1 := by rfl
@[simp] theorem paperBenchmarkRNAdS4_kSq : paperBenchmarkRNAdS4.kSq = 0 := by rfl

private lemma quadProfile_hasDeriv (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (extendIcc (fun w : Set.Icc (0 : ℝ) 1 ↦ ((1 + w.1 ^ 2 : ℝ) : ℂ)))
      (extendIcc (fun w : Set.Icc (0 : ℝ) 1 ↦ ((2 * w.1 : ℝ) : ℂ)) z) z := by
  have hev : extendIcc (fun w : Set.Icc (0 : ℝ) 1 ↦ ((1 + w.1 ^ 2 : ℝ) : ℂ)) =ᶠ[nhds z]
      fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    exact extendIcc_of_mem _ ⟨hx.1.le, hx.2.le⟩
  rw [extendIcc_of_mem _ ⟨hz.1.le, hz.2.le⟩]
  exact (rnAdS4Modes_hasDerivAt z).congr_of_eventuallyEq hev

/-- Purely kinetic $C^1([0, 1])$ mode profile $(0, 0, 1)$ in
`EnergyC1ModeSpace paperBenchmarkRNAdS4`. -/
def paperBenchmarkKineticMode : EnergyC1ModeSpace paperBenchmarkRNAdS4 where
  χ _ := 0
  χ_z _ := 0
  χ_t _ := 1
  continuous_χ := continuous_const
  continuous_χ_z := continuous_const
  continuous_χ_t := continuous_const
  hasDeriv_χ z _ := by
    rw [show (fun _ : Set.Icc (0 : ℝ) 1 ↦ (0 : ℂ)) = 0 from rfl, extendIcc_zero]
    simp only [Pi.zero_apply]
    exact hasDerivAt_const z (0 : ℂ)

/-- Purely static $C^1([0, 1])$ mode profile $(1 + z^2, 2z, 0)$ in
`EnergyC1ModeSpace paperBenchmarkRNAdS4`. -/
def paperBenchmarkStaticMode : EnergyC1ModeSpace paperBenchmarkRNAdS4 where
  χ z := ((1 + z.1 ^ 2 : ℝ) : ℂ)
  χ_z z := ((2 * z.1 : ℝ) : ℂ)
  χ_t _ := 0
  continuous_χ := by fun_prop
  continuous_χ_z := by fun_prop
  continuous_χ_t := continuous_const
  hasDeriv_χ := quadProfile_hasDeriv

/-- First $C^1([0, 1])$ mode profile $(1 + z^2, 2z, 1)$ at $\mu = 2.9$. -/
def paperBenchmarkMode0 : EnergyC1ModeSpace paperBenchmarkRNAdS4 where
  χ z := ((1 + z.1 ^ 2 : ℝ) : ℂ)
  χ_z z := ((2 * z.1 : ℝ) : ℂ)
  χ_t _ := 1
  continuous_χ := by fun_prop
  continuous_χ_z := by fun_prop
  continuous_χ_t := continuous_const
  hasDeriv_χ := quadProfile_hasDeriv

/-- Second $C^1([0, 1])$ mode profile $(1 + z^2, 2z, 2)$ at $\mu = 2.9$. -/
def paperBenchmarkMode1 : EnergyC1ModeSpace paperBenchmarkRNAdS4 where
  χ z := ((1 + z.1 ^ 2 : ℝ) : ℂ)
  χ_z z := ((2 * z.1 : ℝ) : ℂ)
  χ_t _ := 2
  continuous_χ := by fun_prop
  continuous_χ_z := by fun_prop
  continuous_χ_t := continuous_const
  hasDeriv_χ := quadProfile_hasDeriv

@[simp] theorem paperBenchmarkKineticMode_χ (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkKineticMode.χ z = 0 := by rfl
@[simp] theorem paperBenchmarkKineticMode_χ_z (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkKineticMode.χ_z z = 0 := by rfl
@[simp] theorem paperBenchmarkKineticMode_χ_t (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkKineticMode.χ_t z = 1 := by rfl

@[simp] theorem paperBenchmarkStaticMode_χ (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkStaticMode.χ z = ((1 + z.1 ^ 2 : ℝ) : ℂ) := by rfl
@[simp] theorem paperBenchmarkStaticMode_χ_z (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkStaticMode.χ_z z = ((2 * z.1 : ℝ) : ℂ) := by rfl
@[simp] theorem paperBenchmarkStaticMode_χ_t (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkStaticMode.χ_t z = 0 := by rfl

@[simp] theorem paperBenchmarkMode0_χ (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkMode0.χ z = ((1 + z.1 ^ 2 : ℝ) : ℂ) := by rfl
@[simp] theorem paperBenchmarkMode0_χ_z (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkMode0.χ_z z = ((2 * z.1 : ℝ) : ℂ) := by rfl
@[simp] theorem paperBenchmarkMode0_χ_t (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkMode0.χ_t z = 1 := by rfl

@[simp] theorem paperBenchmarkMode1_χ (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkMode1.χ z = ((1 + z.1 ^ 2 : ℝ) : ℂ) := by rfl
@[simp] theorem paperBenchmarkMode1_χ_z (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkMode1.χ_z z = ((2 * z.1 : ℝ) : ℂ) := by rfl
@[simp] theorem paperBenchmarkMode1_χ_t (z : Set.Icc (0 : ℝ) 1) :
    paperBenchmarkMode1.χ_t z = 2 := by rfl

/-- Linear independence of `paperBenchmarkMode0` and `paperBenchmarkMode1` in
`EnergyC1ModeSpace paperBenchmarkRNAdS4`. -/
theorem linearIndependent_paperBenchmarkModes :
    LinearIndependent ℂ ![paperBenchmarkMode0, paperBenchmarkMode1] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc n
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hχ : c 0 + c 1 = 0 := by
    have h0 := congrArg (fun ξ : EnergyC1ModeSpace paperBenchmarkRNAdS4 ↦ ξ.χ z0) hc
    simpa [z0, Fin.sum_univ_two] using h0
  have hχt : c 0 + c 1 * 2 = 0 := by
    have ht := congrArg (fun ξ : EnergyC1ModeSpace paperBenchmarkRNAdS4 ↦ ξ.χ_t z0) hc
    simpa [z0, Fin.sum_univ_two] using ht
  have hc1 : c 1 = 0 := by linear_combination hχt - hχ
  have hc0 : c 0 = 0 := by linear_combination hχ - hc1
  fin_cases n
  · exact hc0
  · exact hc1

/-- Concrete two-mode `QNMSubspace 2` at the source paper's benchmark parameter $\mu = 2.9$
($\mu^2 = 8.41$), built from the explicit $C^1([0, 1])$ test profiles `paperBenchmarkMode0` and
`paperBenchmarkMode1` in `EnergyC1ModeSpace paperBenchmarkRNAdS4` with decaying frequencies
$\omega_0 = 5 - i$ and $\omega_1 = -5 - i$ (rather than closed-form QNM eigenfunctions of
`\label{hamchi}`, which have no elementary closed forms; exact $C^2([0, 1])$ QNM subspaces solving
`\label{eq:Hamiltonian}` are bridged by `evolvedSuperpositionC1_solves_hamiltonian`). -/
def paperBenchmarkSubspace :
    QNMSubspace 2 (qnmC1Span ![paperBenchmarkMode0, paperBenchmarkMode1]) :=
  mkQNMSubspaceC1 paperBenchmarkRNAdS4 ![paperBenchmarkMode0, paperBenchmarkMode1]
    linearIndependent_paperBenchmarkModes ![5 - Complex.I, -5 - Complex.I]

theorem paperBenchmarkSubspace_def :
    paperBenchmarkSubspace =
      mkQNMSubspaceC1 paperBenchmarkRNAdS4 ![paperBenchmarkMode0, paperBenchmarkMode1]
        linearIndependent_paperBenchmarkModes ![5 - Complex.I, -5 - Complex.I] := by
  rfl

private lemma paperBenchmarkMode0_eq :
    paperBenchmarkMode0 = paperBenchmarkStaticMode + paperBenchmarkKineticMode := by
  ext z <;> simp

private lemma paperBenchmarkMode1_eq :
    paperBenchmarkMode1 = paperBenchmarkStaticMode + (2 : ℂ) • paperBenchmarkKineticMode := by
  ext z <;> simp

private lemma inner_paperBenchmarkKinetic_static_re :
    (⟪paperBenchmarkKineticMode, paperBenchmarkStaticMode⟫_ℂ).re = 0 := by
  rw [inner_energyC1ModeSpace_eq,
    energyInner_eq_integral_regular paperBenchmarkRNAdS4.hμ12 paperBenchmarkRNAdS4.hroot]
  have hk := paperBenchmarkKineticMode.toHyperboloidalMode_continuousOn
  have hs := paperBenchmarkStaticMode.toHyperboloidalMode_continuousOn
  have hcont : ContinuousOn
      (energyInnerRegularIntegrand paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.q
        paperBenchmarkRNAdS4.kSq paperBenchmarkRNAdS4.zc
        paperBenchmarkKineticMode.toHyperboloidalMode
        paperBenchmarkStaticMode.toHyperboloidalMode)
      (Set.Icc 0 1) :=
    continuousOn_energyInnerRegularIntegrand paperBenchmarkRNAdS4.q paperBenchmarkRNAdS4.kSq
      paperBenchmarkRNAdS4.hμ12 paperBenchmarkRNAdS4.hzc_pos hk.1 hk.2.1 hk.2.2 hs.1 hs.2.1 hs.2.2
  have hint : IntervalIntegrable
      (energyInnerRegularIntegrand paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.q
        paperBenchmarkRNAdS4.kSq paperBenchmarkRNAdS4.zc
        paperBenchmarkKineticMode.toHyperboloidalMode
        paperBenchmarkStaticMode.toHyperboloidalMode) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont).intervalIntegrable
  have hre : (∫ z in (0 : ℝ)..1,
      energyInnerRegularIntegrand paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.q
        paperBenchmarkRNAdS4.kSq paperBenchmarkRNAdS4.zc
        paperBenchmarkKineticMode.toHyperboloidalMode
        paperBenchmarkStaticMode.toHyperboloidalMode z).re =
      ∫ z in (0 : ℝ)..1,
        (energyInnerRegularIntegrand paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.q
          paperBenchmarkRNAdS4.kSq paperBenchmarkRNAdS4.zc
          paperBenchmarkKineticMode.toHyperboloidalMode
          paperBenchmarkStaticMode.toHyperboloidalMode z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hre]
  have hzero : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      (energyInnerRegularIntegrand paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.q
        paperBenchmarkRNAdS4.kSq paperBenchmarkRNAdS4.zc
        paperBenchmarkKineticMode.toHyperboloidalMode
        paperBenchmarkStaticMode.toHyperboloidalMode z).re = 0 := by
    intro z hz
    rw [Set.uIcc_of_le zero_le_one] at hz
    rw [energyInnerRegularIntegrand_def]
    simp only [EnergyC1ModeSpace.toHyperboloidalMode_χ_of_mem _ hz,
      EnergyC1ModeSpace.toHyperboloidalMode_χ_z_of_mem _ hz,
      EnergyC1ModeSpace.toHyperboloidalMode_χ_t_of_mem _ hz,
      paperBenchmarkKineticMode_χ, paperBenchmarkKineticMode_χ_z, paperBenchmarkKineticMode_χ_t,
      paperBenchmarkStaticMode_χ, paperBenchmarkStaticMode_χ_z, paperBenchmarkStaticMode_χ_t,
      map_zero, map_one, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

private lemma paperBenchmarkKineticMode_norm_sq_pos : 0 < ‖paperBenchmarkKineticMode‖ ^ 2 := by
  rw [norm_sq_energyC1ModeSpace_eq_scalarEnergy]
  have hc := paperBenchmarkKineticMode.toHyperboloidalMode_continuousOn
  refine scalarEnergy_pos_of_hasDerivAt_ne_zero paperBenchmarkRNAdS4.hμ11
    paperBenchmarkRNAdS4.hkSq paperBenchmarkRNAdS4.hroot
    hc.1 hc.2.1 hc.2.2 paperBenchmarkKineticMode.toHyperboloidalMode_hasDerivAt
    (z₀ := 1) ⟨zero_lt_one, le_rfl⟩ (Or.inr ?_)
  simp

private lemma paperBenchmarkStaticMode_norm_sq_pos : 0 < ‖paperBenchmarkStaticMode‖ ^ 2 := by
  rw [norm_sq_energyC1ModeSpace_eq_scalarEnergy]
  have hc := paperBenchmarkStaticMode.toHyperboloidalMode_continuousOn
  refine scalarEnergy_pos_of_hasDerivAt_ne_zero paperBenchmarkRNAdS4.hμ11
    paperBenchmarkRNAdS4.hkSq paperBenchmarkRNAdS4.hroot
    hc.1 hc.2.1 hc.2.2 paperBenchmarkStaticMode.toHyperboloidalMode_hasDerivAt
    (z₀ := 1) ⟨zero_lt_one, le_rfl⟩ (Or.inl ?_)
  rw [EnergyC1ModeSpace.toHyperboloidalMode_χ_of_mem _ ⟨zero_le_one, le_rfl⟩,
    paperBenchmarkStaticMode_χ]
  norm_num

private lemma paperBenchmarkSubspace_eight_ninths_le_overlap_sq :
    (8 / 9 : ℝ) ≤
      ‖⟪paperBenchmarkSubspace.tildeMode 0, paperBenchmarkSubspace.tildeMode 1⟫_ℂ‖ ^ 2 := by
  let A : ℝ := ‖paperBenchmarkKineticMode‖ ^ 2
  let B : ℝ := ‖paperBenchmarkStaticMode‖ ^ 2
  have hA : 0 < A := paperBenchmarkKineticMode_norm_sq_pos
  have hB : 0 < B := paperBenchmarkStaticMode_norm_sq_pos
  have hA_re : (⟪paperBenchmarkKineticMode, paperBenchmarkKineticMode⟫_ℂ).re = A := by
    dsimp only [A]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  have hB_re : (⟪paperBenchmarkStaticMode, paperBenchmarkStaticMode⟫_ℂ).re = B := by
    dsimp only [B]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  have hKS : (⟪paperBenchmarkStaticMode, paperBenchmarkKineticMode⟫_ℂ).re = 0 := by
    rw [← inner_conj_symm paperBenchmarkStaticMode paperBenchmarkKineticMode, Complex.conj_re]
    exact inner_paperBenchmarkKinetic_static_re
  have h2_re : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z ↦ by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul]
  have hs2_re : ∀ z : ℂ, (starRingEnd ℂ (2 : ℂ) * z).re = 2 * z.re := fun z ↦ by
    rw [show starRingEnd ℂ (2 : ℂ) = ((2 : ℝ) : ℂ) by simp only [map_ofNat]; rfl,
      Complex.re_ofReal_mul]
  have hnorm0 : ‖paperBenchmarkMode0‖ ^ 2 = A + B := by
    rw [paperBenchmarkMode0_eq, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
      inner_add_left, inner_add_right, inner_add_right,
      Complex.add_re, Complex.add_re, Complex.add_re,
      hB_re, hKS, inner_paperBenchmarkKinetic_static_re, hA_re]
    ring
  have hnorm1 : ‖paperBenchmarkMode1‖ ^ 2 = 4 * A + B := by
    rw [paperBenchmarkMode1_eq, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
      Complex.add_re, Complex.add_re, Complex.add_re]
    simp only [h2_re, hs2_re, hA_re, hB_re, hKS, inner_paperBenchmarkKinetic_static_re]
    ring
  have hre_inner : (⟪paperBenchmarkMode0, paperBenchmarkMode1⟫_ℂ).re = 2 * A + B := by
    rw [paperBenchmarkMode0_eq, paperBenchmarkMode1_eq, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_right, inner_smul_right,
      Complex.add_re, Complex.add_re, Complex.add_re]
    simp only [h2_re, hA_re, hB_re, hKS, inner_paperBenchmarkKinetic_static_re]
    ring
  have hinner_sq_lb : (2 * A + B) ^ 2 ≤ ‖⟪paperBenchmarkMode0, paperBenchmarkMode1⟫_ℂ‖ ^ 2 := by
    rw [← hre_inner, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (⟪paperBenchmarkMode0, paperBenchmarkMode1⟫_ℂ).im]
  have hnorm_tilde_inner :
      ‖⟪paperBenchmarkSubspace.tildeMode 0, paperBenchmarkSubspace.tildeMode 1⟫_ℂ‖ ^ 2 =
        ‖⟪paperBenchmarkMode0, paperBenchmarkMode1⟫_ℂ‖ ^ 2 /
          (‖paperBenchmarkMode0‖ ^ 2 * ‖paperBenchmarkMode1‖ ^ 2) := by
    rw [paperBenchmarkSubspace_def, mkQNMSubspaceC1_tildeMode, mkQNMSubspaceC1_tildeMode,
      Submodule.coe_inner, SetLike.val_smul, SetLike.val_smul, inner_smul_left, inner_smul_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_inv₀, Complex.conj_ofReal]
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
    field_simp
  rw [hnorm_tilde_inner, hnorm0, hnorm1, le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  have hpoly : (8 / 9 : ℝ) * ((A + B) * (4 * A + B)) ≤ (2 * A + B) ^ 2 := by
    nlinarith [sq_nonneg (2 * A - B)]
  exact hpoly.trans hinner_sq_lb

/-- Figure 4 non-orthogonality witness in `EnergyC1ModeSpace paperBenchmarkRNAdS4` at $\mu = 2.9$:
$0 < |\langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle| < 1$. -/
theorem paperBenchmarkSubspace_overlap_bounds :
    0 < ‖⟪paperBenchmarkSubspace.tildeMode 0, paperBenchmarkSubspace.tildeMode 1⟫_ℂ‖ ∧
      ‖⟪paperBenchmarkSubspace.tildeMode 0, paperBenchmarkSubspace.tildeMode 1⟫_ℂ‖ < 1 := by
  have hsq : (0 : ℝ) <
      ‖⟪paperBenchmarkSubspace.tildeMode 0, paperBenchmarkSubspace.tildeMode 1⟫_ℂ‖ ^ 2 :=
    lt_of_lt_of_le (by norm_num) paperBenchmarkSubspace_eight_ninths_le_overlap_sq
  have hpos :
      0 < ‖⟪paperBenchmarkSubspace.tildeMode 0, paperBenchmarkSubspace.tildeMode 1⟫_ℂ‖ := by
    nlinarith
      [norm_nonneg ⟪paperBenchmarkSubspace.tildeMode 0, paperBenchmarkSubspace.tildeMode 1⟫_ℂ]
  exact ⟨hpos, norm_inner_tildeMode_lt_one paperBenchmarkSubspace⟩

/-- Positive semidefinite Gram matrix and lower-triangular Cholesky factorization for
`paperBenchmarkSubspace` at $\mu = 2.9$. -/
theorem paperBenchmarkSubspace_cholesky_gram (c₁ c₂ : Fin 2 → ℂ) :
    let F := paperBenchmarkSubspace.posSemidef_qnmGramMatrix.choleskyLower
    paperBenchmarkSubspace.qnmGramMatrix.PosSemidef ∧
      F.IsLowerTriangular ∧ (∀ i, 0 ≤ F i i) ∧
      energyInner paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.q paperBenchmarkRNAdS4.kSq
          (hyperboloidalHeightDeriv paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.zc)
          (∑ n : Fin 2, c₁ n • (paperBenchmarkSubspace.tildeMode n).1.toHyperboloidalMode)
          (∑ n : Fin 2, c₂ n • (paperBenchmarkSubspace.tildeMode n).1.toHyperboloidalMode) =
        ⟪F.toEuclideanLin (WithLp.toLp 2 c₁), F.toEuclideanLin (WithLp.toLp 2 c₂)⟫_ℂ := by
  obtain ⟨hlow, hdiag, hchol⟩ := inner_sum_tildeMode_eq_choleskyLower paperBenchmarkSubspace c₁ c₂
  refine ⟨paperBenchmarkSubspace.posSemidef_qnmGramMatrix, hlow, hdiag, ?_⟩
  rw [← hchol, Submodule.coe_inner, Submodule.coe_sum, Submodule.coe_sum]
  simp only [SetLike.val_smul]
  rw [inner_energyC1ModeSpace_eq, EnergyC1ModeSpace.toHyperboloidalMode_sum,
    EnergyC1ModeSpace.toHyperboloidalMode_sum]
  simp only [EnergyC1ModeSpace.toHyperboloidalMode_smul]

/-- Strictly super-unitary Kreiss constant $\mathcal{K}(\mathcal{H}_W) > 1$ at the source
paper's benchmark parameter $\mu = 2.9$ ($\mu^2 = 8.41$). -/
theorem paperBenchmarkSubspace_one_lt_kreissConst :
    1 < paperBenchmarkSubspace.truncatedKreissConst := by
  refine one_lt_kreissConst_of_twoMode_overlap paperBenchmarkSubspace ?_ ?_
  · ext n; rw [paperBenchmarkSubspace_def, mkQNMSubspaceC1_eigenfreq]
  · exact le_trans (by norm_num) paperBenchmarkSubspace_eight_ninths_le_overlap_sq

/-- **Transient Scalar Energy Growth at $\mu = 2.9$ ($\mu^2 = 8.41$)**:
although all eigenfrequencies in `paperBenchmarkSubspace` decay strictly ($\mathrm{Im}\,\omega_n
< 0$), there exist a finite time $\tau \ge 0$ and unit-energy initial data $x_0 \in W$ (in the
span of the explicit $C^1([0, 1])$ test profiles `paperBenchmarkMode0` and `paperBenchmarkMode1`)
whose evolved unshifted scalar energy $E_\psi[\mathcal{U}_W(\tau) x_0]$ strictly exceeds $1$. -/
theorem paperBenchmarkSubspace_transient_growth :
    (∀ n : Fin 2, (paperBenchmarkSubspace.eigenfreq n).im < 0) ∧
      ∃ (τ : ℝ) (x₀ : qnmC1Span ![paperBenchmarkMode0, paperBenchmarkMode1]),
        0 ≤ τ ∧
          scalarEnergy paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.q paperBenchmarkRNAdS4.kSq
            (hyperboloidalHeightDeriv paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.zc)
            x₀.1.toHyperboloidalMode = 1 ∧
          1 < scalarEnergy paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.q paperBenchmarkRNAdS4.kSq
            (hyperboloidalHeightDeriv paperBenchmarkRNAdS4.μ paperBenchmarkRNAdS4.zc)
            (paperBenchmarkSubspace.truncatedPropagator τ x₀).1.toHyperboloidalMode := by
  have hstable : ∀ n : Fin 2, (paperBenchmarkSubspace.eigenfreq n).im < 0 := by
    intro n; rw [paperBenchmarkSubspace_def, mkQNMSubspaceC1_eigenfreq]; fin_cases n <;> simp
  obtain ⟨τ, hτ, hG⟩ := paperBenchmarkSubspace.exists_transient_growth_of_one_lt_kreissConst
    hstable paperBenchmarkSubspace_one_lt_kreissConst
  obtain ⟨x₀, hx1, hxG⟩ := paperBenchmarkSubspace.exists_optimalPerturbation τ
  refine ⟨hstable, τ, x₀, hτ, ?_, ?_⟩
  · rw [← norm_sq_energyC1ModeSpace_eq_scalarEnergy, show ‖x₀.1‖ = ‖x₀‖ from rfl, hx1, one_pow]
  · rw [← norm_sq_energyC1ModeSpace_eq_scalarEnergy,
      show ‖(paperBenchmarkSubspace.truncatedPropagator τ x₀).1‖ =
        ‖paperBenchmarkSubspace.truncatedPropagator τ x₀‖ from rfl, hxG]
    exact hG

end Papers.arxiv_2503_05871
