module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Non-Deformation of Instantons under Analytic Stress-Tensor Deformations

Formalizes Section 4 (lines 1491–1860 of
`current_draft.tex`, `arXiv:2509.05081v1`):
first-order field-theory carriers `L(g, u, p)`, deformation densities `f(g, T)` with explicit
background metric dependence (capturing contractions such as $g^{\mu\rho} g^{\nu\sigma} T_{\mu\nu}
T_{\rho\sigma}$ in $\partial_g f$), first-order and all-orders Taylor/Picard preservation
(`lCoeff`, `lTrunc`, `allOrders_preservation`), and a 2D non-vacuity witness using the
metric-dependent $T\overline{T}$ operator.

## Formalization Notes

First-order field-theory Lagrangians $L(g, u, p)$ are closed under the Hilbert stress-tensor flow
$\partial_\gamma \mathcal{L} = f(g, T[\mathcal{L}])$, covering the sigma-model and gauge-theory
applications in Section 4.
-/

public section

open Filter Set
open scoped Matrix Matrix.Norms.Operator Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2509_05081

noncomputable section

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Jet (d : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Mat d × V × ((Fin d → ℝ) →L[ℝ] V)
private abbrev Lag (d : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Mat d → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ
private abbrev uncurryLag {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Lag d V) : Jet d V → ℝ := fun q ↦ L q.1 q.2.1 q.2.2
private lemma fderiv_const_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (g : E → ℝ) (y w : E) : fderiv ℝ (fun z ↦ c * g z) y w = c * fderiv ℝ g y w :=
  congrArg (· y w) (fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) c (f := g))

section FirstOrderTheory
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Hilbert stress-energy tensor $T_{\mu\nu}[L](g, u, p) = -2 \frac{\partial L}{\partial g^{\mu\nu}}
+ (g^{-1})_{\mu\nu} L(g, u, p)$ (Eq. (4.9) / line 1591). -/
def hilbertStressTensor (L : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ)
    (gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (g : Matrix (Fin d) (Fin d) ℝ)
    (u : V) (p : (Fin d → ℝ) →L[ℝ] V) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun μ ν ↦
  -2 * fderiv ℝ (fun M ↦ L M u p) g (Matrix.single μ ν 1) + gInv g μ ν * L g u p
/-- Unfolding lemma for `hilbertStressTensor`. -/
theorem hilbertStressTensor_def (L : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ)
    (gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (g : Matrix (Fin d) (Fin d) ℝ)
    (u : V) (p : (Fin d → ℝ) →L[ℝ] V) : hilbertStressTensor L gInv g u p = Matrix.of fun μ ν ↦
      -2 * fderiv ℝ (fun M ↦ L M u p) g (Matrix.single μ ν 1) + gInv g μ ν * L g u p := by rfl
/-- Entrywise evaluation of `hilbertStressTensor`. -/
@[simp, grind =] theorem hilbertStressTensor_apply (L : Matrix (Fin d) (Fin d) ℝ → V →
    ((Fin d → ℝ) →L[ℝ] V) → ℝ) (gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (g : Matrix (Fin d) (Fin d) ℝ) (u : V) (p : (Fin d → ℝ) →L[ℝ] V) (μ ν : Fin d) :
    hilbertStressTensor L gInv g u p μ ν =
      -2 * fderiv ℝ (fun M ↦ L M u p) g (Matrix.single μ ν 1) + gInv g μ ν * L g u p := by rfl
/-- Hilbert stress-energy tensor of the zero Lagrangian vanishes identically. -/
@[simp] theorem hilbertStressTensor_zero (gInv : Matrix (Fin d) (Fin d) ℝ →
    Matrix (Fin d) (Fin d) ℝ) (g : Matrix (Fin d) (Fin d) ℝ) (u : V)
    (p : (Fin d → ℝ) →L[ℝ] V) :
    hilbertStressTensor (fun _ _ _ ↦ (0 : ℝ)) gInv g u p = 0 := by ext μ ν; simp
/-- Additivity of `hilbertStressTensor` in the Lagrangian density. -/
theorem hilbertStressTensor_add {L₁ L₂ : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ}
    (gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) {g : Matrix (Fin d) (Fin d) ℝ}
    {u : V} {p : (Fin d → ℝ) →L[ℝ] V} (h₁ : DifferentiableAt ℝ (fun M ↦ L₁ M u p) g)
    (h₂ : DifferentiableAt ℝ (fun M ↦ L₂ M u p) g) :
    hilbertStressTensor (fun M u' p' ↦ L₁ M u' p' + L₂ M u' p') gInv g u p =
      hilbertStressTensor L₁ gInv g u p + hilbertStressTensor L₂ gInv g u p := by
  ext μ ν; simp only [hilbertStressTensor_apply, Matrix.add_apply]; rw [show fderiv ℝ (fun M ↦
    L₁ M u p + L₂ M u p) g = fderiv ℝ (fun M ↦ L₁ M u p) g + fderiv ℝ (fun M ↦ L₂ M u p) g from
    fderiv_add h₁ h₂, add_apply]; ring
/-- Homogeneous scaling of `hilbertStressTensor` in the Lagrangian density. -/
theorem hilbertStressTensor_smul (c : ℝ) (L : Matrix (Fin d) (Fin d) ℝ → V →
    ((Fin d → ℝ) →L[ℝ] V) → ℝ) (gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (g : Matrix (Fin d) (Fin d) ℝ) (u : V) (p : (Fin d → ℝ) →L[ℝ] V) : hilbertStressTensor
      (fun M u' p' ↦ c * L M u' p') gInv g u p = c • hilbertStressTensor L gInv g u p := by
  ext μ ν; simp only [hilbertStressTensor_apply, Matrix.smul_apply, smul_eq_mul]
  have h : fderiv ℝ (fun M ↦ c * L M u p) g (Matrix.single μ ν 1) = c * fderiv ℝ (fun M ↦
    L M u p) g (Matrix.single μ ν 1) := fderiv_const_mul_apply _ _ _ _; rw [h]; ring
/-- Linearity of `hilbertStressTensor` over finite sums of Lagrangians. -/
theorem hilbertStressTensor_sum {ι : Type*} (s : Finset ι) (L : ι → Matrix (Fin d) (Fin d) ℝ →
    V → ((Fin d → ℝ) →L[ℝ] V) → ℝ) (gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    {g : Matrix (Fin d) (Fin d) ℝ} {u : V} {p : (Fin d → ℝ) →L[ℝ] V}
    (hL : ∀ i ∈ s, DifferentiableAt ℝ (fun M ↦ L i M u p) g) : hilbertStressTensor
      (fun M u' p' ↦ ∑ i ∈ s, L i M u' p') gInv g u p =
      ∑ i ∈ s, hilbertStressTensor (L i) gInv g u p := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [hilbertStressTensor_add gInv (hL a (by simp))
      (.fun_sum fun i hi ↦ hL i (by simp [hi])), ih fun i hi ↦ hL i (by simp [hi])]
/-- Euler–Lagrange PDE pairing at `x` along test direction `v`. -/
def eulerLagrangeAt (L : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ)
    (η : Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → V) (x : Fin d → ℝ) (v : V) : ℝ :=
  fderiv ℝ (fun u ↦ L η u (fderiv ℝ φ x)) (φ x) v - ∑ μ : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ
    (fun p ↦ L η (φ y) p) (fderiv ℝ φ y) ((ContinuousLinearMap.proj μ).smulRight v))
    x (Pi.single μ 1)
/-- Unfolding lemma for `eulerLagrangeAt`. -/
theorem eulerLagrangeAt_def (L : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ)
    (η : Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → V) (x : Fin d → ℝ) (v : V) :
    eulerLagrangeAt L η φ x v = fderiv ℝ (fun u ↦ L η u (fderiv ℝ φ x)) (φ x) v - ∑ μ : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ L η (φ y) p) (fderiv ℝ φ y)
        ((ContinuousLinearMap.proj μ).smulRight v)) x (Pi.single μ 1) := by rfl
/-- Euler–Lagrange operator of the zero Lagrangian vanishes identically. -/
@[simp] theorem eulerLagrangeAt_zero (η : Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → V)
    (x : Fin d → ℝ) (v : V) : eulerLagrangeAt (fun _ _ _ ↦ (0 : ℝ)) η φ x v = 0 := by
  rw [eulerLagrangeAt_def]; simp
/-- Additivity of `eulerLagrangeAt` in the Lagrangian density. -/
theorem eulerLagrangeAt_add {L₁ L₂ : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ}
    {η : Matrix (Fin d) (Fin d) ℝ} {φ : (Fin d → ℝ) → V} {x : Fin d → ℝ} {v : V}
    (hu₁ : DifferentiableAt ℝ (fun u ↦ L₁ η u (fderiv ℝ φ x)) (φ x))
    (hu₂ : DifferentiableAt ℝ (fun u ↦ L₂ η u (fderiv ℝ φ x)) (φ x))
    (hp₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun p ↦ L₁ η (φ y) p) (fderiv ℝ φ y))
    (hp₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun p ↦ L₂ η (φ y) p) (fderiv ℝ φ y))
    (hm₁ : ∀ μ : Fin d, DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun p ↦ L₁ η (φ y) p)
      (fderiv ℝ φ y) ((ContinuousLinearMap.proj μ).smulRight v)) x)
    (hm₂ : ∀ μ : Fin d, DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun p ↦ L₂ η (φ y) p)
      (fderiv ℝ φ y) ((ContinuousLinearMap.proj μ).smulRight v)) x) :
    eulerLagrangeAt (fun g u p ↦ L₁ g u p + L₂ g u p) η φ x v =
      eulerLagrangeAt L₁ η φ x v + eulerLagrangeAt L₂ η φ x v := by
  let e (μ : Fin d) : (Fin d → ℝ) →L[ℝ] V := (ContinuousLinearMap.proj μ).smulRight v
  have hev (μ : Fin d) : (fun y ↦ fderiv ℝ (fun p ↦ L₁ η (φ y) p + L₂ η (φ y) p) (fderiv ℝ φ y)
      (e μ)) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (fun p ↦ L₁ η (φ y) p) (fderiv ℝ φ y) (e μ) +
      fderiv ℝ (fun p ↦ L₂ η (φ y) p) (fderiv ℝ φ y) (e μ) :=
    (hp₁.and hp₂).mono fun _ ⟨h1, h2⟩ ↦ congrArg (· (e μ)) (fderiv_add h1 h2)
  have hsum (μ : Fin d) := (congrArg (fun T : (Fin d → ℝ) →L[ℝ] ℝ ↦ T (Pi.single μ 1))
    ((hev μ).fderiv_eq.trans (fderiv_add (hm₁ μ) (hm₂ μ)))).trans (add_apply _ _ _)
  dsimp only [e] at hsum; simp only [eulerLagrangeAt_def, fderiv_fun_add hu₁ hu₂, add_apply]
  simp_rw [hsum, Finset.sum_add_distrib]; ring
/-- Homogeneous scaling of `eulerLagrangeAt` in the Lagrangian density. -/
theorem eulerLagrangeAt_smul (c : ℝ) (L : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ)
    (η : Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → V) (x : Fin d → ℝ) (v : V) :
    eulerLagrangeAt (fun g u p ↦ c * L g u p) η φ x v = c * eulerLagrangeAt L η φ x v := by
  simp only [eulerLagrangeAt_def]; simp_rw [fderiv_const_mul_apply, ← Finset.mul_sum]; ring
end FirstOrderTheory

section RegularityHelpers
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private def entryCLM (μ ν : Fin d) : Mat d →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun A ↦ A μ ν, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
  rw [one_mul, ← coe_nnNorm, ← coe_nnNorm, NNReal.coe_le_coe, Matrix.linfty_opNNNorm_def]
  exact (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ ν)).trans
    (Finset.le_sup (f := fun i ↦ ∑ j, ‖A i j‖₊) (Finset.mem_univ μ))
@[simp] private lemma entryCLM_apply (μ ν : Fin d) (A : Mat d) : entryCLM μ ν A = A μ ν := rfl
private lemma hilbertStressTensor_eq_sum (L : Lag d V) (gInv : Mat d → Mat d) (g : Mat d) (u : V)
    (p : (Fin d → ℝ) →L[ℝ] V) : hilbertStressTensor L gInv g u p = ∑ μ, ∑ ν, (-2 * fderiv ℝ
    (fun M ↦ L M u p) g (Matrix.single μ ν 1) + entryCLM μ ν (gInv g) * L g u p) •
    Matrix.single μ ν (1 : ℝ) := by
  classical
  ext i j; simp only [hilbertStressTensor_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    entryCLM_apply, Matrix.single_apply]; rw [Finset.sum_eq_single i (fun μ _ h ↦ by simp [h])
    (by simp), Finset.sum_eq_single j (fun ν _ h ↦ by simp [h]) (by simp)]; simp
private lemma diffAt_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {g : Mat d → E} {M : Mat d} (hn : 1 ≤ n) (hg : ContDiffAt ℝ n g M) : DifferentiableAt ℝ g M :=
  by convert hg.differentiableAt (by rintro rfl; simp at hn); rfl
private lemma diffAt_jet {L : Lag d V} {n : ℕ∞ω} {g : Mat d} {u : V} {p : (Fin d → ℝ) →L[ℝ] V}
    (hn : 1 ≤ n) (hL : ContDiffAt ℝ n (uncurryLag L) (g, u, p)) : DifferentiableAt ℝ
    (fun M ↦ L M u p) g ∧ DifferentiableAt ℝ (fun u' ↦ L g u' p) u ∧ DifferentiableAt ℝ
    (fun p' ↦ L g u p') p := have hD := hL.differentiableAt (by rintro rfl; simp at hn)
  ⟨diffAt_matrix hn (hL.comp g (contDiffAt_id.prodMk contDiffAt_const)),
    (hD.comp (f := fun u' ↦ (g, u', p)) u ((differentiableAt_const g).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const p)))),
    (hD.comp (f := fun p' ↦ (g, u, p')) p ((differentiableAt_const g).prodMk
      ((differentiableAt_const u).prodMk differentiableAt_id)))⟩
private lemma fderiv_comp_zero {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : E → F'} {f : F' → ℝ} {a : E} {b₀ : F'}
    (hg : DifferentiableAt ℝ g a) (hf : DifferentiableAt ℝ f (g a)) (hg0 : g a = b₀)
    (hdf0 : fderiv ℝ f b₀ = 0) : fderiv ℝ (fun y ↦ f (g y)) a = 0 := by
  ext w; exact (congrArg (· w) (hf.hasFDerivAt.comp a hg.hasFDerivAt).fderiv).trans
    (congrArg (· (fderiv ℝ g a w)) (hg0 ▸ hdf0))
private lemma fderiv_uncurry_eq_zero {f : Mat d → Mat d → ℝ} {η : Mat d}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (η, 0))
    (hf0 : ∀ᶠ g in 𝓝 η, f g 0 = 0) (hdf0 : fderiv ℝ (f η) 0 = 0) :
    fderiv ℝ (Function.uncurry f) (η, 0) = 0 := by
  refine ContinuousLinearMap.ext fun ⟨dg, dT⟩ ↦ ?_
  have h1 : fderiv ℝ (Function.uncurry f) (η, 0) (dg, 0) = 0 := by
    have hg0 : HasFDerivAt (fun g : Mat d ↦ (g, (0 : Mat d)))
        ((ContinuousLinearMap.id ℝ (Mat d)).prod 0) η :=
      (hasFDerivAt_id η).prodMk (hasFDerivAt_const (0 : Mat d) η)
    have hc := (hf.hasFDerivAt.comp η hg0).fderiv
    have heq : fderiv ℝ (fun g : Mat d ↦ f g 0) η = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hf0]; simp
    exact congrArg (· dg) (hc.symm.trans heq)
  have h2 : fderiv ℝ (Function.uncurry f) (η, 0) (0, dT) = 0 := by
    have hT0 : HasFDerivAt (fun T : Mat d ↦ (η, T))
        ((0 : Mat d →L[ℝ] Mat d).prod (ContinuousLinearMap.id ℝ (Mat d))) 0 :=
      (hasFDerivAt_const η (0 : Mat d)).prodMk (hasFDerivAt_id 0)
    have hc := (hf.hasFDerivAt.comp 0 hT0).fderiv
    exact congrArg (· dT) (hc.symm.trans hdf0)
  rw [show (dg, dT) = (dg, (0 : Mat d)) + ((0 : Mat d), dT) from by ext <;> simp,
    map_add, h1, h2, add_zero, zero_apply]
private lemma contDiffAt_hilbertStressTensor_param {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {L : P → Lag d V} {gInv : Mat d → Mat d} {m n : ℕ∞ω} {p₀ : P} {q₀ : Jet d V}
    (hmn : m + 1 ≤ n) (hL : ContDiffAt ℝ n (fun z : P × Jet d V ↦ L z.1 z.2.1 z.2.2.1 z.2.2.2)
      (p₀, q₀)) (hgInv : ContDiffAt ℝ m gInv q₀.1) : ContDiffAt ℝ m (fun z : P × Jet d V ↦
      hilbertStressTensor (L z.1) gInv z.2.1 z.2.2.1 z.2.2.2) (p₀, q₀) := by
  simp_rw [hilbertStressTensor_eq_sum]; refine .sum fun μ _ ↦ .sum fun ν _ ↦ ?_
  let mA : ContDiffAt ℝ m _ (p₀, q₀) := contDiffAt_fst.comp _ contDiffAt_snd
  have hcomp := hL.comp ((p₀, q₀), q₀.1) ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).contDiffAt
  exact ((contDiffAt_const.mul ((hcomp.fderiv mA hmn).clm_apply contDiffAt_const)).add
    (((entryCLM μ ν).contDiff.contDiffAt.comp (p₀, q₀) (hgInv.comp (p₀, q₀) mA)).mul
      (hL.of_le (le_trans le_self_add hmn)))).smul contDiffAt_const
private lemma diffAt_hilbertStressTensor_metric {L : Lag d V} {gInv : Mat d → Mat d} {η : Mat d}
    {u : V} {p : (Fin d → ℝ) →L[ℝ] V} (hL : ContDiffAt ℝ 2 (uncurryLag L) (η, u, p))
    (hgInv : DifferentiableAt ℝ gInv η) : DifferentiableAt ℝ (fun M ↦
    hilbertStressTensor L gInv M u p) η := by
  simp_rw [hilbertStressTensor_eq_sum]; have hfd := diffAt_matrix le_rfl ((hL.comp η
    (contDiffAt_id.prodMk contDiffAt_const)).fderiv_right (m := 1) le_rfl)
  exact .fun_sum fun i _ ↦ .fun_sum fun j _ ↦ (((differentiableAt_const _).mul (hfd.clm_apply
    (differentiableAt_const _))).add (((entryCLM i j).differentiableAt.comp η hgInv).mul
    (diffAt_jet one_le_two hL).1)).smul_const _
private lemma jet_continuousAt (η : Mat d) {φ : (Fin d → ℝ) → V} {x : Fin d → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) : ContinuousAt (fun y : Fin d → ℝ ↦ (η, φ y, fderiv ℝ φ y)) x :=
  continuousAt_const.prodMk (hφ.continuousAt.prodMk (hφ.fderiv_right (m := 1) le_rfl).continuousAt)
private lemma momentum_diffAt {L : Lag d V} {η : Mat d} {φ : (Fin d → ℝ) → V} {x : Fin d → ℝ}
    (v : V) (μ : Fin d) (hL : ContDiffAt ℝ 2 (uncurryLag L) (η, φ x, fderiv ℝ φ x)) (hφ :
    ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun p ↦ L η (φ y) p) (fderiv ℝ φ y)
    ((ContinuousLinearMap.proj μ).smulRight v)) x := (((hL.comp (x, fderiv ℝ φ x)
  (contDiffAt_const.prodMk ((hφ.comp _ contDiffAt_fst).prodMk contDiffAt_snd))).fderiv
  (hφ.fderiv_right (m := 1) le_rfl) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
end RegularityHelpers

section FirstOrderPreservation
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L₀ : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ}
  {gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {f : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
  {η : Matrix (Fin d) (Fin d) ℝ} {φ : (Fin d → ℝ) → V} {x : Fin d → ℝ}
/-- On-shell vanishing of the deformation density
$f(\eta, T_0(\eta, \varphi(x), D\varphi(x))) = 0$. -/
theorem compStress_eq_zero_at (hf0 : f η 0 = 0)
    (hT : hilbertStressTensor L₀ gInv η (φ x) (fderiv ℝ φ x) = 0) :
    f η (hilbertStressTensor L₀ gInv η (φ x) (fderiv ℝ φ x)) = 0 := by rw [hT, hf0]
private lemma compStress_euler_bundle (hf : ContDiffAt ℝ 2 (Function.uncurry f) (η, 0))
    (hdf0 : fderiv ℝ (f η) 0 = 0)
    (hL₀ : ContDiffAt ℝ 2 (uncurryLag L₀) (η, φ x, fderiv ℝ φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hT : ∀ᶠ y in 𝓝 x, hilbertStressTensor L₀ gInv η (φ y) (fderiv ℝ φ y) = 0) :
    DifferentiableAt ℝ (fun u ↦ f η (hilbertStressTensor L₀ gInv η u (fderiv ℝ φ x))) (φ x) ∧
      fderiv ℝ (fun u ↦ f η (hilbertStressTensor L₀ gInv η u (fderiv ℝ φ x))) (φ x) = 0 ∧
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun p ↦ f η (hilbertStressTensor L₀ gInv η (φ y) p))
        (fderiv ℝ φ y) ∧ fderiv ℝ (fun p ↦ f η (hilbertStressTensor L₀ gInv η (φ y) p))
        (fderiv ℝ φ y) = 0) := by
  have hT0 := hT.self_of_nhds
  have hfη : ContDiffAt ℝ 2 (f η) 0 := hf.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hfdiff := diffAt_matrix one_le_two hfη
  have hTc := (contDiffAt_hilbertStressTensor_param (L := fun (_ : ℝ) ↦ L₀) (gInv := fun _ ↦
    gInv η) (m := 1) (n := 2) (p₀ := (0 : ℝ)) (q₀ := (η, φ x, fderiv ℝ φ x)) le_rfl
    (hL₀.comp ((0 : ℝ), (η, φ x, fderiv ℝ φ x)) contDiffAt_snd) contDiffAt_const).comp
    (η, φ x, fderiv ℝ φ x) (contDiffAt_const.prodMk contDiffAt_id)
  have hTu := (hTc.comp (φ x) (contDiffAt_const.prodMk
    (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt one_ne_zero
  exact ⟨(hT0 ▸ hfdiff).comp (φ x) hTu, fderiv_comp_zero hTu (hT0 ▸ hfdiff) hT0 hdf0, (hT.and
    ((jet_continuousAt η hφ).eventually (hTc.eventually (by simp)))).mono fun y ⟨hyT, hyC⟩ ↦
      let hTp := (hyC.comp (fderiv ℝ φ y) (contDiffAt_const.prodMk (contDiffAt_const.prodMk
        contDiffAt_id))).differentiableAt one_ne_zero
      ⟨(hyT ▸ hfdiff).comp _ hTp, fderiv_comp_zero hTp (hyT ▸ hfdiff) hyT hdf0⟩⟩
/-- Vanishing of the Euler–Lagrange operator of $f(g, T_0)$ when $f(\eta, 0)=0$,
$\partial_T f(\eta, 0)=0$, and $T_0(\eta, \varphi(y), D\varphi(y)) = 0$ for `y` near `x`
(Eqs. (4.6)–(4.8) / lines 1539–1581). -/
theorem eulerLagrangeAt_compStress_eq_zero (hf : ContDiffAt ℝ 2 (Function.uncurry f) (η, 0))
    (hdf0 : fderiv ℝ (f η) 0 = 0)
    (hL₀ : ContDiffAt ℝ 2 (fun q : Matrix (Fin d) (Fin d) ℝ × V × ((Fin d → ℝ) →L[ℝ] V) ↦
      L₀ q.1 q.2.1 q.2.2) (η, φ x, fderiv ℝ φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hT : ∀ᶠ y in 𝓝 x, hilbertStressTensor L₀ gInv η (φ y) (fderiv ℝ φ y) = 0) (v : V) :
    eulerLagrangeAt (fun g u p ↦ f g (hilbertStressTensor L₀ gInv g u p)) η φ x v = 0 := by
  obtain ⟨_, hu0, hp⟩ := compStress_euler_bundle hf hdf0 hL₀ hφ hT
  rw [eulerLagrangeAt_def, hu0, zero_apply, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun μ _ ↦ by
    have hev : (fun y ↦ fderiv ℝ (fun p ↦ f η (hilbertStressTensor L₀ gInv η (φ y) p)) (fderiv ℝ φ
      y) ((ContinuousLinearMap.proj μ).smulRight v)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      hp.mono fun _ h ↦ by simp [h.2]
    rw [hev.fderiv_eq]; simp
/-- Vanishing of the Hilbert stress-energy tensor of $f(g, T_0)$ when $f(g, 0) = 0$ near $\eta$,
$\partial_T f(\eta, 0) = 0$, and $T_0(\eta, u, p) = 0$ (Eqs. (4.14)–(4.15) / lines 1615–1636),
accounting for both $\partial_g f$ metric contractions and $\partial_g T_0$. -/
theorem hilbertStressTensor_compStress_eq_zero
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (η, 0)) (hf0 : ∀ᶠ g in 𝓝 η, f g 0 = 0)
    (hdf0 : fderiv ℝ (f η) 0 = 0) {u : V} {p : (Fin d → ℝ) →L[ℝ] V}
    (hL₀ : ContDiffAt ℝ 2 (fun q : Matrix (Fin d) (Fin d) ℝ × V × ((Fin d → ℝ) →L[ℝ] V) ↦
      L₀ q.1 q.2.1 q.2.2) (η, u, p))
    (hgInv : DifferentiableAt ℝ gInv η) (hT : hilbertStressTensor L₀ gInv η u p = 0) :
    hilbertStressTensor (fun g u' p' ↦ f g (hilbertStressTensor L₀ gInv g u' p'))
      gInv η u p = 0 := by
  ext μ ν
  have hfdiff : DifferentiableAt ℝ (Function.uncurry f) (η, 0) := hf.differentiableAt (by norm_num)
  have hfd0 : fderiv ℝ (Function.uncurry f) (η, 0) = 0 := fderiv_uncurry_eq_zero hfdiff hf0 hdf0
  have hg_diff : DifferentiableAt ℝ (fun M ↦ (M, hilbertStressTensor L₀ gInv M u p)) η :=
    differentiableAt_id.prodMk (diffAt_hilbertStressTensor_metric hL₀ hgInv)
  have hfdM : fderiv ℝ (fun M ↦ f M (hilbertStressTensor L₀ gInv M u p)) η = 0 :=
    fderiv_comp_zero hg_diff (by rw [hT]; exact hfdiff) (by simp [hT]) hfd0
  rw [hilbertStressTensor_apply, hT, hf0.self_of_nhds, mul_zero, add_zero, hfdM]; simp
/-- First-order preservation under $\mathcal{L}^{(\gamma)} = \mathcal{L}_0 + \gamma f(g, T_0)$
(Section 4, lines 1531–1636). -/
theorem firstOrder_preservation (hf : ContDiffAt ℝ 2 (Function.uncurry f) (η, 0))
    (hf0 : ∀ᶠ g in 𝓝 η, f g 0 = 0) (hdf0 : fderiv ℝ (f η) 0 = 0) (hL₀ : ContDiffAt ℝ 2
      (fun q : Matrix (Fin d) (Fin d) ℝ × V × ((Fin d → ℝ) →L[ℝ] V) ↦ L₀ q.1 q.2.1 q.2.2)
      (η, φ x, fderiv ℝ φ x)) (hgInv : DifferentiableAt ℝ gInv η) (hφ : ContDiffAt ℝ 2 φ x)
    (hT : ∀ᶠ y in 𝓝 x, hilbertStressTensor L₀ gInv η (φ y) (fderiv ℝ φ y) = 0)
    (v : V) (hEOM : eulerLagrangeAt L₀ η φ x v = 0) (γ : ℝ) :
    let L₁ : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ :=
      fun g u p ↦ L₀ g u p + γ * f g (hilbertStressTensor L₀ gInv g u p)
    L₁ η (φ x) (fderiv ℝ φ x) = L₀ η (φ x) (fderiv ℝ φ x) ∧
      eulerLagrangeAt L₁ η φ x v = 0 ∧ hilbertStressTensor L₁ gInv η (φ x) (fderiv ℝ φ x) = 0 := by
  intro L₁; have hT0 := hT.self_of_nhds
  obtain ⟨hu_c, _, hp_c⟩ := compStress_euler_bundle hf hdf0 hL₀ hφ hT
  have hev (μ : Fin d) : (fun y ↦ fderiv ℝ (fun p ↦ γ * f η (hilbertStressTensor L₀ gInv η (φ y) p))
      (fderiv ℝ φ y) ((ContinuousLinearMap.proj μ).smulRight v)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    hp_c.mono fun _ hy ↦ by simp [fderiv_const_mul_apply, hy.2]
  have hadd := eulerLagrangeAt_add (L₂ := fun g u p ↦ γ * f g (hilbertStressTensor L₀ gInv g u p))
    (diffAt_jet one_le_two hL₀).2.1 ((differentiableAt_const _).mul hu_c) (((jet_continuousAt η
    hφ).eventually (hL₀.eventually (by norm_num))).mono fun _ h ↦ (diffAt_jet one_le_two h).2.2)
    (hp_c.mono fun _ hy ↦ (differentiableAt_const γ).mul hy.1) (fun μ ↦ momentum_diffAt v μ hL₀ hφ)
    fun μ ↦ (hev μ).differentiableAt_iff.mpr (differentiableAt_const 0)
  have hg_diff : DifferentiableAt ℝ (fun M ↦ (M, hilbertStressTensor L₀ gInv M (φ x)
      (fderiv ℝ φ x))) η := differentiableAt_id.prodMk (diffAt_hilbertStressTensor_metric hL₀ hgInv)
  have hfdiff : DifferentiableAt ℝ (Function.uncurry f) (η, 0) := hf.differentiableAt (by norm_num)
  have hfdiff' : DifferentiableAt ℝ (Function.uncurry f)
      (η, hilbertStressTensor L₀ gInv η (φ x) (fderiv ℝ φ x)) := by rw [hT0]; exact hfdiff
  have hM₁ := (differentiableAt_const γ).mul (hfdiff'.comp η hg_diff)
  dsimp only [L₁]; refine ⟨by simp [hT0, hf0.self_of_nhds], by rw [hadd, eulerLagrangeAt_smul,
    eulerLagrangeAt_compStress_eq_zero hf hdf0 hL₀ hφ hT v, hEOM, mul_zero, add_zero], by rw
    [hilbertStressTensor_add gInv (diffAt_jet one_le_two hL₀).1 hM₁, hilbertStressTensor_smul,
    hilbertStressTensor_compStress_eq_zero hf hf0 hdf0 hL₀ hgInv hT0, hT0, smul_zero, add_zero]⟩
end FirstOrderPreservation

section AllOrdersPreservation
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L₀ : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ} {η : Matrix (Fin d) (Fin d) ℝ}
  {gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {f : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
  {φ : (Fin d → ℝ) → V} {x : Fin d → ℝ}
private def taylorPair (L₀ : Lag d V) (f : Mat d → Mat d → ℝ) (gInv : Mat d → Mat d) :
    ℕ → Lag d V × (ℝ → Lag d V)
  | 0 => (L₀, fun _ ↦ L₀)
  | k + 1 => let prev := (taylorPair L₀ f gInv k).2
    let c g u p := ((k + 1 : ℝ)⁻¹ * (Nat.factorial k : ℝ)⁻¹) *
      iteratedDeriv k (fun s ↦ f g (hilbertStressTensor (prev s) gInv g u p)) 0
    (c, fun γ g u p ↦ prev γ g u p + γ ^ (k + 1) * c g u p)
/-- $k$-th Taylor coefficient $\mathcal{L}_k$ of the perturbative flow (lines 1659–1688). -/
def lCoeff (L₀ : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ :=
  (taylorPair L₀ f gInv k).1
/-- $k$-th truncated Lagrangian $\mathcal{L}^k(\gamma) = \sum_{i=0}^k \gamma^i \mathcal{L}_i$
(lines 1665–1674). -/
def lTrunc (L₀ : Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (gInv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (γ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ := (taylorPair L₀ f gInv k).2 γ
@[simp] theorem lCoeff_zero : lCoeff L₀ f gInv 0 = L₀ := by rfl
@[simp] theorem lTrunc_zero (γ : ℝ) : lTrunc L₀ f gInv 0 γ = L₀ := by rfl
theorem lCoeff_succ (k : ℕ) (g : Matrix (Fin d) (Fin d) ℝ) (u : V) (p : (Fin d → ℝ) →L[ℝ] V) :
    lCoeff L₀ f gInv (k + 1) g u p = ((k + 1 : ℝ)⁻¹ * (Nat.factorial k : ℝ)⁻¹) *
      iteratedDeriv k (fun s ↦ f g (hilbertStressTensor (lTrunc L₀ f gInv k s) gInv g u p)) 0 := by
  rfl
theorem lTrunc_succ (k : ℕ) (γ : ℝ) (g : Matrix (Fin d) (Fin d) ℝ) (u : V)
    (p : (Fin d → ℝ) →L[ℝ] V) : lTrunc L₀ f gInv (k + 1) γ g u p =
      lTrunc L₀ f gInv k γ g u p + γ ^ (k + 1) * lCoeff L₀ f gInv (k + 1) g u p := by rfl
theorem lTrunc_eq_sum (k : ℕ) (γ : ℝ) (g : Matrix (Fin d) (Fin d) ℝ) (u : V)
    (p : (Fin d → ℝ) →L[ℝ] V) : lTrunc L₀ f gInv k γ g u p =
      ∑ i ∈ Finset.range (k + 1), γ ^ i * lCoeff L₀ f gInv i g u p := by
  induction k with | zero => simp | succ k ih => rw [lTrunc_succ, ih, ← Finset.sum_range_succ]
private lemma lTrunc_at_zero (k : ℕ) : lTrunc L₀ f gInv k 0 = L₀ := by
  induction k with | zero => rfl | succ k ih => ext _ _ _; simp [lTrunc_succ, ih]
private lemma iteratedDeriv_contDiffAt_and_fderiv_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℝ × E → ℝ) (s₀ : ℝ) (q₀ : E) (hF : ContDiffAt ℝ ω F (s₀, q₀)) (k : ℕ) :
    ContDiffAt ℝ ω (fun p : ℝ × E ↦ iteratedDeriv k (fun t ↦ F (t, p.2)) p.1) (s₀, q₀) ∧ ∀ w : E,
    fderiv ℝ (fun q ↦ iteratedDeriv k (fun t ↦ F (t, q)) s₀) q₀ w =
    iteratedDeriv k (fun t ↦ fderiv ℝ (fun q ↦ F (t, q)) q₀ w) s₀ := by
  induction k generalizing F s₀ q₀ with | zero => exact ⟨hF, fun _ ↦ rfl⟩ | succ k ih =>
  let G : ℝ × E → ℝ := fun p ↦ _root_.deriv (fun t ↦ F (t, p.2)) p.1
  have hG_eq : G =ᶠ[𝓝 (s₀, q₀)] fun p ↦ fderiv ℝ F p (1, 0) := (hF.eventually (by simp)).mono
    fun _ hp ↦ by simpa [G, timeFDeriv_apply] using
      (hasDerivAt_parameterCurve (hp.differentiableAt (by simp))).deriv
  obtain ⟨hC, hD⟩ := ih G s₀ q₀ (((hF.fderiv_right (m := ω) (by simp)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hG_eq)
  refine ⟨by simpa [G, iteratedDeriv_succ'] using hC, fun w ↦ ?_⟩
  simp_rw [iteratedDeriv_succ']
  have hDw : (fderiv ℝ (fun q ↦ iteratedDeriv k (deriv fun t ↦ F (t, q)) s₀) q₀) w =
      iteratedDeriv k (fun t ↦ (fderiv ℝ (fun q ↦ G (t, q)) q₀) w) s₀ := hD w
  rw [hDw]
  let mkC : Continuous fun t : ℝ ↦ (t, q₀) := continuous_id.prodMk continuous_const
  refine Filter.EventuallyEq.iteratedDeriv_eq k ((mkC.continuousAt.eventually (hF.eventually
    (by simp))).mono fun t (ht : ContDiffAt ℝ ω F (t, q₀)) ↦ ?_); dsimp only
  rw [(ht.of_le (by simp)).deriv_parameterCurve_eventuallyEq_timeFDeriv.fderiv_eq,
    ← deriv_spatialFDeriv_apply (ht.of_le (by simp))]
  exact Filter.EventuallyEq.deriv_eq ((mkC.continuousAt.eventually (ht.eventually (by simp))).mono
    fun _ hr ↦ congrArg (· w) (fderiv_timeSlice (hr.differentiableAt (by simp))).symm)
private lemma zero_deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Lag d V}
    {q : Jet d V} {g : E → Jet d V} {a : E} (hC : ContDiffAt ℝ ω (uncurryLag L) q)
    (hfd : fderiv ℝ (uncurryLag L) q = 0) (hg : DifferentiableAt ℝ g a) (hgq : g a = q) :
    fderiv ℝ (fun z ↦ uncurryLag L (g z)) a = 0 := by
  have h0 := (hC.differentiableAt (by simp)).hasFDerivAt; erw [hfd] at h0
  ext w; exact congrArg (· w) ((hgq ▸ h0).comp a hg.hasFDerivAt).fderiv
private lemma zero_deriv_jet_props {L : Lag d V} (hC : ContDiffAt ℝ ω (uncurryLag L)
    (η, φ x, fderiv ℝ φ x)) (hφ : ContDiffAt ℝ 2 φ x) (hZ : ∀ᶠ y in 𝓝 x, L η (φ y)
    (fderiv ℝ φ y) = 0 ∧ fderiv ℝ (uncurryLag L) (η, φ y, fderiv ℝ φ y) = 0) (v : V) :
    fderiv ℝ (fun M ↦ L M (φ x) (fderiv ℝ φ x)) η = 0 ∧ fderiv ℝ (fun u ↦ L η u (fderiv ℝ φ x))
    (φ x) = 0 ∧ (∀ μ : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ L η (φ y) p) (fderiv ℝ φ y)
    ((ContinuousLinearMap.proj μ).smulRight v)) x = 0) ∧ eulerLagrangeAt L η φ x v = 0 ∧
    ∀ᶠ y in 𝓝 x, hilbertStressTensor L gInv η (φ y) (fderiv ℝ φ y) = 0 := by
  have hM {y} (hyC : ContDiffAt ℝ ω (uncurryLag L) (η, φ y, fderiv ℝ φ y)) (hyfd : fderiv ℝ
      (uncurryLag L) (η, φ y, fderiv ℝ φ y) = 0) : fderiv ℝ (fun M ↦ L M (φ y) (fderiv ℝ φ y))
      η = 0 := zero_deriv_comp hyC hyfd (diffAt_matrix le_rfl (contDiffAt_id.prodMk
    contDiffAt_const)) rfl
  have hu : fderiv ℝ (fun u ↦ L η u (fderiv ℝ φ x)) (φ x) = 0 := zero_deriv_comp hC
    hZ.self_of_nhds.2 ((differentiableAt_const η).prodMk (differentiableAt_id.prodMk
      (differentiableAt_const _))) rfl
  have hevC := (jet_continuousAt η hφ).eventually (hC.eventually (by simp))
  have hm (μ : Fin d) : fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ L η (φ y) p) (fderiv ℝ φ y)
      ((ContinuousLinearMap.proj μ).smulRight v)) x = 0 := by
    have hev : (fun y ↦ fderiv ℝ (fun p ↦ L η (φ y) p) (fderiv ℝ φ y) ((ContinuousLinearMap.proj
        μ).smulRight v)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := (hZ.and hevC).mono fun y ⟨⟨_, hyfd⟩, hyC⟩ ↦ by
      exact congrArg (· ((ContinuousLinearMap.proj μ).smulRight v))
        (zero_deriv_comp hyC hyfd ((differentiableAt_const η).prodMk
          ((differentiableAt_const (φ y)).prodMk differentiableAt_id)) rfl)
    rw [hev.fderiv_eq]; simp
  refine ⟨hM hC hZ.self_of_nhds.2, hu, hm, by simp [eulerLagrangeAt_def, hu, hm], (hZ.and
    hevC).mono fun y ⟨⟨hy0, hyfd⟩, hyC⟩ ↦ ?_⟩
  ext μ ν; rw [hilbertStressTensor_apply, hy0, mul_zero, add_zero, hM hyC hyfd]; simp
private lemma lCoeff_induction (hf : ContDiffAt ℝ ω (Function.uncurry f) (η, 0))
    (hf0 : ∀ᶠ g in 𝓝 η, f g 0 = 0) (hdf0 : fderiv ℝ (f η) 0 = 0)
    (hL₀ : ContDiffAt ℝ ω (uncurryLag L₀) (η, φ x, fderiv ℝ φ x)) (hgInv : ContDiffAt ℝ ω gInv η)
    (hφ : ContDiffAt ℝ 2 φ x) (hT : ∀ᶠ y in 𝓝 x, hilbertStressTensor L₀ gInv η (φ y)
    (fderiv ℝ φ y) = 0) (k : ℕ) : (∀ i ≤ k, ContDiffAt ℝ ω (uncurryLag (lCoeff L₀ f gInv i))
    (η, φ x, fderiv ℝ φ x)) ∧ (∀ i ≤ k, ∀ᶠ y in 𝓝 x, hilbertStressTensor (lCoeff L₀ f gInv i) gInv
    η (φ y) (fderiv ℝ φ y) = 0) ∧ ∀ i, 1 ≤ i → i ≤ k → ∀ᶠ y in 𝓝 x, lCoeff L₀ f gInv i η (φ y)
    (fderiv ℝ φ y) = 0 ∧ fderiv ℝ (uncurryLag (lCoeff L₀ f gInv i)) (η, φ y, fderiv ℝ φ y) = 0 := by
  induction k with | zero => refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun _ _ _ ↦ by omega⟩ <;>
    (obtain rfl : i = 0 := Nat.le_zero.mp hi; simpa using ‹_›) | succ k ih =>
  obtain ⟨hC, hTi, hZ⟩ := ih; let q₀ : Jet d V := (η, φ x, fderiv ℝ φ x)
  let T_k : ℝ × Jet d V → Mat d := fun z ↦
    hilbertStressTensor (lTrunc L₀ f gInv k z.1) gInv z.2.1 z.2.2.1 z.2.2.2
  let GT : ℝ × Jet d V → Mat d × Mat d := fun z ↦ (z.2.1, T_k z)
  let F : ℝ × Jet d V → ℝ := fun z ↦ Function.uncurry f (GT z)
  have hLtr : ContDiffAt ℝ ω (fun z : ℝ × Jet d V ↦ lTrunc L₀ f gInv k z.1 z.2.1 z.2.2.1
      z.2.2.2) (0, q₀) := by simp_rw [lTrunc_eq_sum]; exact .sum fun i hi ↦
    (contDiffAt_fst.pow i).mul ((hC i (Finset.mem_range_succ_iff.mp hi)).comp (0, q₀)
      contDiffAt_snd)
  have hTk := contDiffAt_hilbertStressTensor_param (by simp) hLtr hgInv
  have hGT : ContDiffAt ℝ ω GT (0, q₀) := (contDiffAt_fst.comp _ contDiffAt_snd).prodMk hTk
  have hF : ContDiffAt ℝ ω F (0, q₀) := (by simpa [GT, T_k, lTrunc_at_zero, hT.self_of_nhds, q₀]
    using hf : ContDiffAt ℝ ω (Function.uncurry f) _).comp (0, q₀) hGT
  have hC_succ : ContDiffAt ℝ ω (uncurryLag (lCoeff L₀ f gInv (k + 1))) q₀ := contDiffAt_const.mul
    ((iteratedDeriv_contDiffAt_and_fderiv_comm F 0 q₀ hF k).1.comp q₀ (contDiffAt_const.prodMk
      contDiffAt_id))
  have hprod := (hF.eventually (by simp)).and (hGT.eventually (by simp))
  rw [nhds_prod_eq] at hprod; obtain ⟨pS, hpS, pQ, hpQ, hSQ⟩ := Filter.eventually_prod_iff.mp hprod
  have hfdiff : DifferentiableAt ℝ (Function.uncurry f) (η, 0) := hf.differentiableAt (by simp)
  have hfd0 : fderiv ℝ (Function.uncurry f) (η, 0) = 0 := fderiv_uncurry_eq_zero hfdiff hf0 hdf0
  have hZ_succ : ∀ᶠ y in 𝓝 x, lCoeff L₀ f gInv (k + 1) η (φ y) (fderiv ℝ φ y) = 0 ∧
      fderiv ℝ (uncurryLag (lCoeff L₀ f gInv (k + 1))) (η, φ y, fderiv ℝ φ y) = 0 := by
    let jC {p : Jet d V → Prop} (h : ∀ᶠ q in 𝓝 q₀, p q) := (jet_continuousAt η hφ).eventually h
    filter_upwards [jC hpQ, (Filter.eventually_all_finset (Finset.range (k + 1))).mpr fun i hi ↦
      (hTi i (Finset.mem_range_succ_iff.mp hi)).and (jC ((hC i (Finset.mem_range_succ_iff.mp
        hi)).eventually (by simp)))] with y hyQ hyTC
    let qy : Jet d V := (η, φ y, fderiv ℝ φ y); have hyT_all (s : ℝ) : T_k (s, qy) = 0 := by
      dsimp only [T_k]; rw [show lTrunc L₀ f gInv k s = fun g u p ↦ ∑ i ∈ Finset.range (k + 1),
        s ^ i * lCoeff L₀ f gInv i g u p from by ext; apply lTrunc_eq_sum, hilbertStressTensor_sum
        _ _ gInv fun i hi ↦ (differentiableAt_const _).mul (diffAt_jet (by simp) (hyTC i hi).2).1]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hilbertStressTensor_smul, (hyTC i hi).1, smul_zero]
    have hGT_all (s : ℝ) : GT (s, qy) = (η, 0) := by simp [GT, qy, hyT_all s]
    have hfd_s (w : Jet d V) : (fun s ↦ fderiv ℝ (fun q : Jet d V ↦ F (s, q)) qy w) =ᶠ[𝓝 0]
        fun _ ↦ (0 : ℝ) := hpS.mono fun s hs ↦ congrArg (· w) (fderiv_comp_zero (g := fun q :
      Jet d V ↦ GT (s, q)) (((hSQ hs hyQ).2.comp qy (contDiffAt_const.prodMk
      contDiffAt_id)).differentiableAt (by simp))
      (hGT_all s ▸ hfdiff) (hGT_all s) hfd0)
    have h0s : (fun s ↦ f η (hilbertStressTensor (lTrunc L₀ f gInv k s) gInv η (φ y)
        (fderiv ℝ φ y))) = fun _ ↦ 0 :=
      funext fun s ↦ by simpa [T_k, qy, hyT_all s] using hf0.self_of_nhds
    refine ⟨by rw [lCoeff_succ, h0s]; simp, ContinuousLinearMap.ext fun w ↦ by
      change fderiv ℝ (fun z : Jet d V ↦ ((k + 1 : ℝ)⁻¹ * (Nat.factorial k : ℝ)⁻¹) *
        iteratedDeriv k (fun s ↦ F (s, z)) 0) qy w = (0 : Jet d V →L[ℝ] ℝ) w
      erw [fderiv_const_mul_apply, (iteratedDeriv_contDiffAt_and_fderiv_comm F 0 qy
        (hSQ hpS.self_of_nhds hyQ).1 k).2 w, (hfd_s w).iteratedDeriv_eq]; simp⟩
  have hT_succ := (zero_deriv_jet_props (gInv := gInv) hC_succ hφ hZ_succ 0).2.2.2.2
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi1 hi ↦ ?_⟩ <;> rcases Nat.le_succ_iff.mp hi with
    hik | rfl; exacts [hC i hik, hC_succ, hTi i hik, hT_succ, hZ i hi1 hik, hZ_succ]
/-- Every higher Taylor coefficient $\mathcal{L}_{k+1}$ ($k \ge 0$) vanishes on-shell near `x` and
has vanishing Euler–Lagrange operator and Hilbert stress tensor (lines 1714–1846). -/
theorem lCoeff_preservation (hf : ContDiffAt ℝ ω (Function.uncurry f) (η, 0))
    (hf0 : ∀ᶠ g in 𝓝 η, f g 0 = 0) (hdf0 : fderiv ℝ (f η) 0 = 0)
    (hL₀ : ContDiffAt ℝ ω (fun q : Matrix (Fin d) (Fin d) ℝ × V × ((Fin d → ℝ) →L[ℝ] V) ↦
      L₀ q.1 q.2.1 q.2.2) (η, φ x, fderiv ℝ φ x)) (hgInv : ContDiffAt ℝ ω gInv η)
    (hφ : ContDiffAt ℝ 2 φ x) (hT : ∀ᶠ y in 𝓝 x, hilbertStressTensor L₀ gInv η (φ y)
      (fderiv ℝ φ y) = 0) (v : V) (k : ℕ) :
    (∀ᶠ y in 𝓝 x, lCoeff L₀ f gInv (k + 1) η (φ y) (fderiv ℝ φ y) = 0) ∧
      eulerLagrangeAt (lCoeff L₀ f gInv (k + 1)) η φ x v = 0 ∧ (∀ᶠ y in 𝓝 x,
        hilbertStressTensor (lCoeff L₀ f gInv (k + 1)) gInv η (φ y) (fderiv ℝ φ y) = 0) := by
  obtain ⟨hC, _, hZ⟩ := lCoeff_induction hf hf0 hdf0 hL₀ hgInv hφ hT (k + 1)
  have hZk := hZ (k + 1) (Nat.succ_pos k) le_rfl; exact ⟨hZk.mono fun _ h ↦ h.1,
    (zero_deriv_jet_props (gInv := gInv) (hC (k + 1) le_rfl) hφ hZk v).2.2.2⟩
/-- All-orders truncated preservation: for every `k : ℕ` and `γ : ℝ`, $\mathcal{L}^k(\gamma)$
preserves the on-shell Lagrangian value, Euler–Lagrange equation, stress tensor, and first jet
derivatives (lines 1841–1847). -/
theorem lTrunc_preservation (hf : ContDiffAt ℝ ω (Function.uncurry f) (η, 0))
    (hf0 : ∀ᶠ g in 𝓝 η, f g 0 = 0) (hdf0 : fderiv ℝ (f η) 0 = 0)
    (hL₀ : ContDiffAt ℝ ω (fun q : Matrix (Fin d) (Fin d) ℝ × V × ((Fin d → ℝ) →L[ℝ] V) ↦
      L₀ q.1 q.2.1 q.2.2) (η, φ x, fderiv ℝ φ x)) (hgInv : ContDiffAt ℝ ω gInv η)
    (hφ : ContDiffAt ℝ 2 φ x) (hT : ∀ᶠ y in 𝓝 x, hilbertStressTensor L₀ gInv η (φ y)
      (fderiv ℝ φ y) = 0) (v : V) (hEOM : eulerLagrangeAt L₀ η φ x v = 0) (k : ℕ) (γ : ℝ) :
    lTrunc L₀ f gInv k γ η (φ x) (fderiv ℝ φ x) = L₀ η (φ x) (fderiv ℝ φ x) ∧
      eulerLagrangeAt (lTrunc L₀ f gInv k γ) η φ x v = 0 ∧
      hilbertStressTensor (lTrunc L₀ f gInv k γ) gInv η (φ x) (fderiv ℝ φ x) = 0 ∧
      fderiv ℝ (fun M ↦ lTrunc L₀ f gInv k γ M (φ x) (fderiv ℝ φ x)) η =
        fderiv ℝ (fun M ↦ L₀ M (φ x) (fderiv ℝ φ x)) η ∧
      fderiv ℝ (fun u ↦ lTrunc L₀ f gInv k γ η u (fderiv ℝ φ x)) (φ x) =
        fderiv ℝ (fun u ↦ L₀ η u (fderiv ℝ φ x)) (φ x) ∧
      (∀ μ : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ lTrunc L₀ f gInv k γ η (φ y) p)
        (fderiv ℝ φ y) ((ContinuousLinearMap.proj μ).smulRight v)) x =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ L₀ η (φ y) p) (fderiv ℝ φ y)
          ((ContinuousLinearMap.proj μ).smulRight v)) x) := by
  induction k with
  | zero => exact ⟨rfl, hEOM, hT.self_of_nhds, rfl, rfl, fun _ ↦ rfl⟩
  | succ k ih =>
  obtain ⟨hv, he, ht, hm, hu, hp⟩ := ih
  obtain ⟨hC, _, hZ⟩ := lCoeff_induction hf hf0 hdf0 hL₀ hgInv hφ hT (k + 1)
  let q₀ : Jet d V := (η, φ x, fderiv ℝ φ x); let P := lTrunc L₀ f gInv k γ
  have hPk : ContDiffAt ℝ ω (uncurryLag P) q₀ := by
    rw [show uncurryLag P = fun q ↦ ∑ i ∈ Finset.range (k + 1), γ ^ i * uncurryLag
      (lCoeff L₀ f gInv i) q from funext fun _ ↦ lTrunc_eq_sum _ _ _ _ _]
    exact .sum fun i hi ↦ contDiffAt_const.mul (hC i (Nat.le_succ_of_le
      (Finset.mem_range_succ_iff.mp hi)))
  let C : Lag d V := fun g u p ↦ γ ^ (k + 1) * lCoeff L₀ f gInv (k + 1) g u p
  have hCC : ContDiffAt ℝ ω (uncurryLag C) q₀ := contDiffAt_const.mul (hC (k + 1) le_rfl)
  have hCZ : ∀ᶠ y in 𝓝 x, C η (φ y) (fderiv ℝ φ y) = 0 ∧ fderiv ℝ (uncurryLag C) (η, φ y,
      fderiv ℝ φ y) = 0 := (hZ (k + 1) (Nat.succ_pos k) le_rfl).mono fun y ⟨h0, hfd⟩ ↦
    ⟨by simp [C, h0], ContinuousLinearMap.ext fun w ↦ by
      erw [fderiv_const_mul_apply, congrArg (· w) hfd]; simp⟩
  obtain ⟨hCM, hCu, hCm, hCEL, hCT⟩ := zero_deriv_jet_props (gInv := gInv) hCC hφ hCZ v
  let hpj {L : Lag d V} (h : ContDiffAt ℝ ω (uncurryLag L) q₀) := ((jet_continuousAt η
    hφ).eventually (h.eventually (by simp))).mono fun _ h' ↦ (diffAt_jet (by simp) h').2.2
  have hpP := hpj hPk; have hpC := hpj hCC; have dP := diffAt_jet (by simp) hPk
  have dC := diffAt_jet (by simp) hCC; have hmP μ := momentum_diffAt v μ (hPk.of_le (by simp)) hφ
  have hmC μ := momentum_diffAt v μ (hCC.of_le (by simp)) hφ
  rw [show lTrunc L₀ f gInv (k + 1) γ = fun g u p ↦ P g u p + C g u p from by
    ext; apply lTrunc_succ]
  have hfd : fderiv ℝ (fun M ↦ (fun g u p ↦ P g u p + C g u p) M (φ x) (fderiv ℝ φ x)) η =
      fderiv ℝ (fun M ↦ P M (φ x) (fderiv ℝ φ x)) η +
      fderiv ℝ (fun M ↦ C M (φ x) (fderiv ℝ φ x)) η := fderiv_add dP.1 dC.1
  refine ⟨by dsimp only; rw [hCZ.self_of_nhds.1, add_zero]; exact hv,
    by rw [eulerLagrangeAt_add dP.2.1 dC.2.1 hpP hpC hmP hmC, hCEL, add_zero, he],
    by rw [hilbertStressTensor_add gInv dP.1 dC.1, hCT.self_of_nhds, add_zero, ht],
    by rw [hfd, hCM, add_zero, hm], by rw [fderiv_fun_add dP.2.1 dC.2.1, hCu, add_zero, hu],
    fun μ ↦ ?_⟩
  let e : (Fin d → ℝ) →L[ℝ] V := (ContinuousLinearMap.proj μ).smulRight v
  have hev : (fun y ↦ fderiv ℝ (fun p ↦ P η (φ y) p + C η (φ y) p) (fderiv ℝ φ y) e) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun p ↦ P η (φ y) p) (fderiv ℝ φ y) e + fderiv ℝ (fun p ↦ C η (φ y) p)
      (fderiv ℝ φ y) e := (hpP.and hpC).mono fun _ ⟨h1, h2⟩ ↦ congrArg (· e) (fderiv_fun_add h1 h2)
  rw [hev.fderiv_eq, fderiv_fun_add (hmP μ) (hmC μ), hCm μ, add_zero, hp μ]
/-- Full non-deformation theorem along the convergent flow limit $\mathcal{L}^{(\gamma)} =
\lim_{k\to\infty} \mathcal{L}^k(\gamma)$ (Section 4, lines 1848–1856). -/
theorem allOrders_preservation (hf : ContDiffAt ℝ ω (Function.uncurry f) (η, 0))
    (hf0 : ∀ᶠ g in 𝓝 η, f g 0 = 0) (hdf0 : fderiv ℝ (f η) 0 = 0)
    (hL₀ : ContDiffAt ℝ ω (fun q : Matrix (Fin d) (Fin d) ℝ × V × ((Fin d → ℝ) →L[ℝ] V) ↦
      L₀ q.1 q.2.1 q.2.2) (η, φ x, fderiv ℝ φ x)) (hgInv : ContDiffAt ℝ ω gInv η)
    (hφ : ContDiffAt ℝ 2 φ x) (hT : ∀ᶠ y in 𝓝 x, hilbertStressTensor L₀ gInv η (φ y)
      (fderiv ℝ φ y) = 0) (v : V) (hEOM : eulerLagrangeAt L₀ η φ x v = 0)
    (LFlow : ℝ → Matrix (Fin d) (Fin d) ℝ → V → ((Fin d → ℝ) →L[ℝ] V) → ℝ) (γ : ℝ)
    (hConvL : Tendsto (fun k ↦ lTrunc L₀ f gInv k γ η (φ x) (fderiv ℝ φ x)) atTop
      (𝓝 (LFlow γ η (φ x) (fderiv ℝ φ x))))
    (hConvG : ∀ μ ν : Fin d, Tendsto (fun k ↦ fderiv ℝ (fun M ↦ lTrunc L₀ f gInv k γ M (φ x)
        (fderiv ℝ φ x)) η (Matrix.single μ ν 1))
      atTop (𝓝 (fderiv ℝ (fun M ↦ LFlow γ M (φ x) (fderiv ℝ φ x)) η (Matrix.single μ ν 1))))
    (hConvU : Tendsto (fun k ↦ fderiv ℝ (fun u ↦ lTrunc L₀ f gInv k γ η u (fderiv ℝ φ x)) (φ x) v)
      atTop (𝓝 (fderiv ℝ (fun u ↦ LFlow γ η u (fderiv ℝ φ x)) (φ x) v)))
    (hConvP : ∀ μ : Fin d, Tendsto (fun k ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ lTrunc L₀ f gInv
        k γ η (φ y) p) (fderiv ℝ φ y) ((ContinuousLinearMap.proj μ).smulRight v)) x (Pi.single μ 1))
      atTop (𝓝 (fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ LFlow γ η (φ y) p) (fderiv ℝ φ y)
        ((ContinuousLinearMap.proj μ).smulRight v)) x (Pi.single μ 1)))) :
    LFlow γ η (φ x) (fderiv ℝ φ x) = L₀ η (φ x) (fderiv ℝ φ x) ∧
      eulerLagrangeAt (LFlow γ) η φ x v = 0 ∧
      hilbertStressTensor (LFlow γ) gInv η (φ x) (fderiv ℝ φ x) = 0 := by
  have hpres := lTrunc_preservation hf hf0 hdf0 hL₀ hgInv hφ hT v hEOM
  have hts (a : ℕ → Fin d → ℝ) (b : Fin d → ℝ) (h : ∀ μ, Tendsto (a · μ) atTop (𝓝 (b μ)))
      (s : Finset (Fin d)) : Tendsto (fun k ↦ ∑ μ ∈ s, a k μ) atTop (𝓝 (∑ μ ∈ s, b μ)) :=
    Finset.induction_on s (by simp) fun i s hi ih ↦
      by simp_rw [Finset.sum_insert hi]; exact (h i).add ih
  refine ⟨tendsto_nhds_unique hConvL (tendsto_const_nhds.congr fun k ↦ (hpres k γ).1.symm),
    tendsto_nhds_unique (hConvU.sub (hts _ _ hConvP Finset.univ)) (tendsto_const_nhds.congr fun k ↦
      (hpres k γ).2.1.symm), ?_⟩
  ext μ ν; exact tendsto_nhds_unique (((tendsto_const_nhds (x := (-2 : ℝ))).mul (hConvG μ ν)).add
    ((tendsto_const_nhds (x := gInv η μ ν)).mul hConvL)) (tendsto_const_nhds.congr fun k ↦
      (congrArg (fun M : Mat d ↦ M μ ν) (hpres k γ).2.2.1).symm)
end AllOrdersPreservation

section NonVacuityWitness
private def toLpCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
@[simp] private lemma toLpCLM_apply (x : Fin 2 → ℝ) : toLpCLM x = WithLp.toLp 2 x := rfl
private lemma toLpCLM_inner (μ ν : Fin 2) : ⟪toLpCLM (Pi.single μ 1), toLpCLM (Pi.single ν 1)⟫ =
    if μ = ν then 1 else 0 := by fin_cases μ <;> fin_cases ν <;> simp [PiLp.inner_apply]
/-- Metric-dependent 2D $T\overline{T}$ deformation density
$f(g, T) = g^{\mu\rho} g^{\nu\sigma} T_{\mu\nu} T_{\rho\sigma} - (g^{\mu\nu} T_{\mu\nu})^2$
(Eqs. (4.4) and (4.12)–(4.13)). -/
def ttbarOp (g T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ ρ : Fin 2, ∑ σ : Fin 2,
    g μ ρ * g ν σ * T μ ν * T ρ σ - (∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * T μ ν) ^ 2
/-- Unfolding lemma for `ttbarOp`. -/
theorem ttbarOp_def (g T : Matrix (Fin 2) (Fin 2) ℝ) : ttbarOp g T =
    ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ ρ : Fin 2, ∑ σ : Fin 2,
      g μ ρ * g ν σ * T μ ν * T ρ σ - (∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * T μ ν) ^ 2 := by
  rfl
/-- Concrete 2D kinetic Lagrangian $L_0(g, u, p) = \frac{1}{2} \sum_{\mu,\nu} g_{\mu\nu}
\langle p_\mu, p_\nu \rangle$. -/
def kineticLagTwo (g : Matrix (Fin 2) (Fin 2) ℝ) (_ : EuclideanSpace ℝ (Fin 2))
    (p : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * ⟪p (Pi.single μ 1), p (Pi.single ν 1)⟫
/-- Unfolding lemma for `kineticLagTwo`. -/
theorem kineticLagTwo_def (g : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (p : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : kineticLagTwo g u p =
    (1 / 2 : ℝ) * ∑ μ : Fin 2, ∑ ν : Fin 2, g μ ν * ⟪p (Pi.single μ 1), p (Pi.single ν 1)⟫ := by
  rfl
/-- Non-constant conformal harmonic configuration $\varphi^*(x) = \mathrm{toLp}_2(x)$ in $d = 2$. -/
def conformalConfig (x : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
/-- Unfolding lemma for `conformalConfig`. -/
theorem conformalConfig_def (x : Fin 2 → ℝ) : conformalConfig x = WithLp.toLp 2 x := by rfl
/-- Concrete non-vacuity witness for `firstOrder_preservation`, `lTrunc_preservation`, and
`allOrders_preservation` on a non-constant 2D solution with $L_0(\varphi^*) = 1 \ne 0$ and
off-shell $\gamma$-nontriviality. -/
theorem nonVacuity_witness (x : Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) :
    let LFlow := fun γ' ↦ lTrunc kineticLagTwo ttbarOp Inv.inv 1 γ'
    fderiv ℝ conformalConfig x ≠ 0 ∧
      kineticLagTwo 1 (conformalConfig x) (fderiv ℝ conformalConfig x) = 1 ∧
      (γ ≠ 0 → LFlow γ 1 0 ((ContinuousLinearMap.proj (0 : Fin 2)).smulRight
        (WithLp.toLp 2 (Pi.single 0 1))) ≠ kineticLagTwo 1 0
        ((ContinuousLinearMap.proj (0 : Fin 2)).smulRight (WithLp.toLp 2 (Pi.single 0 1)))) ∧
      (LFlow γ 1 (conformalConfig x) (fderiv ℝ conformalConfig x) = 1 ∧
        eulerLagrangeAt (LFlow γ) 1 conformalConfig x v = 0 ∧
        hilbertStressTensor (LFlow γ) Inv.inv 1 (conformalConfig x)
          (fderiv ℝ conformalConfig x) = 0) := by
  intro LFlow; have hphi_fd : ∀ y, fderiv ℝ conformalConfig y = toLpCLM := fun _ ↦ toLpCLM.fderiv
  have hphi_ne : fderiv ℝ conformalConfig x ≠ 0 :=
    fun h ↦ by simpa [hphi_fd] using congrArg (fun T ↦ (T (Pi.single 0 1)).ofLp 0) h
  let e := entryCLM (d := 2)
  have hf0 : ∀ᶠ g in 𝓝 (1 : Mat 2), ttbarOp g 0 = 0 := Eventually.of_forall fun g ↦ by
    simp [ttbarOp]
  have htt_eq : Function.uncurry ttbarOp = fun q : Mat 2 × Mat 2 ↦
      ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ ρ : Fin 2, ∑ σ : Fin 2,
        ((e μ ρ q.1 * e ν σ q.1) * e μ ν q.2) * e ρ σ q.2 -
      (∑ μ : Fin 2, ∑ ν : Fin 2, e μ ν q.1 * e μ ν q.2) ^ 2 := rfl
  have hf_cd : ContDiffAt ℝ ω (Function.uncurry ttbarOp) (1, 0) := by
    rw [htt_eq]
    refine (ContDiff.sub (.sum fun μ _ ↦ .sum fun ν _ ↦ .sum fun ρ _ ↦ .sum fun σ _ ↦ ?_)
      ((ContDiff.sum fun μ _ ↦ ContDiff.sum fun ν _ ↦
        ((e μ ν).contDiff.comp contDiff_fst).mul ((e μ ν).contDiff.comp contDiff_snd)).pow
        2)).contDiffAt
    exact ((((e μ ρ).contDiff.comp contDiff_fst).mul ((e ν σ).contDiff.comp contDiff_fst)).mul
      ((e μ ν).contDiff.comp contDiff_snd)).mul ((e ρ σ).contDiff.comp contDiff_snd)
  have htt_one : ttbarOp 1 = fun T ↦
      e 0 1 T * e 0 1 T + e 1 0 T * e 1 0 T - 2 * (e 0 0 T * e 1 1 T) := by
    ext T; simp [e, ttbarOp, Fin.sum_univ_two]; ring
  have hdf0 : fderiv ℝ (ttbarOp 1) 0 = 0 := by
    rw [htt_one]
    exact (((((e 0 1).hasFDerivAt (x := 0)).mul ((e 0 1).hasFDerivAt (x := 0))).add
      (((e 1 0).hasFDerivAt (x := 0)).mul ((e 1 0).hasFDerivAt (x := 0)))).sub
      ((((e 0 0).hasFDerivAt (x := 0)).mul ((e 1 1).hasFDerivAt (x := 0))).const_mul
        2)).fderiv.trans (by
      simp only [map_zero]
      erw [zero_smul, zero_smul, zero_smul, zero_smul]; simp only [add_zero, smul_zero, sub_zero]
      rfl)
  have hL_cd : ContDiffAt ℝ ω (uncurryLag kineticLagTwo) (1, conformalConfig x,
      fderiv ℝ conformalConfig x) := (contDiff_const.mul (.sum fun μ _ ↦ .sum fun ν _ ↦
    ((e μ ν).contDiff.comp contDiff_fst).mul (contDiff_inner.comp (((contDiff_snd.comp
      contDiff_snd).clm_apply contDiff_const).prodMk ((contDiff_snd.comp contDiff_snd).clm_apply
      contDiff_const))))).contDiffAt
  have hgInv_cd : ContDiffAt ℝ ω (Inv.inv : Mat 2 → _) 1 := by
    rw [show (Inv.inv : Mat 2 → Mat 2) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
    exact contDiffAt_ringInverse (n := ω) ℝ (1 : (Mat 2)ˣ)
  have hL_fd (g u p) : fderiv ℝ (fun M ↦ kineticLagTwo M u p) g = ∑ μ : Fin 2, ∑ ν : Fin 2,
      ((1 / 2 : ℝ) * ⟪p (Pi.single μ 1), p (Pi.single ν 1)⟫) • e μ ν := by
    rw [show (fun M ↦ kineticLagTwo M u p) = ⇑(∑ μ : Fin 2, ∑ ν : Fin 2, ((1 / 2 : ℝ) *
      ⟪p (Pi.single μ 1), p (Pi.single ν 1)⟫) • e μ ν) from funext fun M ↦ by
      simp [kineticLagTwo, Fin.sum_univ_two, e]; ring]; exact ContinuousLinearMap.fderiv _
  have hT_all (y) : hilbertStressTensor kineticLagTwo Inv.inv 1 (conformalConfig y)
      (fderiv ℝ conformalConfig y) = 0 := by
    ext μ ν; rw [hilbertStressTensor_apply, hphi_fd, hL_fd, inv_one]; fin_cases μ <;> fin_cases ν
      <;> simp only [e, kineticLagTwo, Fin.sum_univ_two, toLpCLM_inner] <;> simp <;> norm_num
  have hEOM : eulerLagrangeAt kineticLagTwo 1 conformalConfig x v = 0 := by
    rw [eulerLagrangeAt_def]; simp_rw [hphi_fd]; dsimp only [kineticLagTwo]; simp
  have hL1_star : kineticLagTwo 1 (conformalConfig x) (fderiv ℝ conformalConfig x) = 1 := by
    rw [hphi_fd]; simp only [kineticLagTwo, Fin.sum_univ_two, toLpCLM_inner]; simp; norm_num
  let p₀ : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.proj (0 : Fin 2)).smulRight (WithLp.toLp 2 (Pi.single 0 1))
  have h_offshell : γ ≠ 0 → LFlow γ 1 0 p₀ ≠ kineticLagTwo 1 0 p₀ := fun hγ hEq ↦ by
    have hdiff := sub_eq_zero.mpr hEq; dsimp only [LFlow] at hdiff
    rw [lTrunc_succ, lTrunc_zero, lCoeff_succ, iteratedDeriv_zero, lTrunc_zero, pow_one,
      add_sub_cancel_left, htt_one] at hdiff
    simp only [e, entryCLM_apply, hilbertStressTensor_apply, hL_fd, inv_one] at hdiff
    simp [kineticLagTwo, p₀, Fin.sum_univ_two] at hdiff; norm_num at hdiff; exact hγ (by linarith)
  have hphi_cd : ContDiffAt ℝ 2 conformalConfig x :=
    (toLpCLM.contDiff (n := ω)).contDiffAt.of_le (by simp)
  have hpres (k : ℕ) := lTrunc_preservation hf_cd hf0 hdf0 hL_cd hgInv_cd hphi_cd
    (Eventually.of_forall hT_all) v hEOM k γ
  have hAll := allOrders_preservation hf_cd hf0 hdf0 hL_cd hgInv_cd hphi_cd
    (Eventually.of_forall hT_all) v hEOM LFlow γ
    (tendsto_const_nhds.congr fun k ↦ ((hpres k).1.trans (hpres 1).1.symm).symm)
    (fun μ ν ↦ tendsto_const_nhds.congr fun k ↦
      (congrArg (· (Matrix.single μ ν 1))
        ((hpres k).2.2.2.1.trans (hpres 1).2.2.2.1.symm)).symm)
    (tendsto_const_nhds.congr fun k ↦
      (congrArg (· v) ((hpres k).2.2.2.2.1.trans (hpres 1).2.2.2.2.1.symm)).symm)
    fun μ ↦ tendsto_const_nhds.congr fun k ↦
      (congrArg (· (Pi.single μ 1))
        (((hpres k).2.2.2.2.2 μ).trans ((hpres 1).2.2.2.2.2 μ).symm)).symm
  exact ⟨hphi_ne, hL1_star, h_offshell, hAll.1.trans hL1_star, hAll.2.1, hAll.2.2⟩
end NonVacuityWitness

end

end Papers.arxiv_2509_05081
