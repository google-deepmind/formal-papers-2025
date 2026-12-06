module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_04112.KawaharaDefs
public import Papers.arxiv_2508_04112.PeriodicSobolev
import Papers.arxiv_2508_04112.RelativeEnergy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relative Equilibrium Structure of the Generalized Kawahara Equation and Hyperbolization

Hamiltonian and Durán–Sanz-Serna relative equilibrium structure on `AddCircle L` for the
generalized Kawahara PDE (`arXiv:2508.04112v2`, Section 3.2.1 Eq. (3.50),
Section 3.3 Eq. (3.53)–Eq. (3.58), lines
1390–1543), documenting the two sign typos at line 1459 (`repairedBaselineHamiltonian`) and
lines 1517–1523 (`repairedHyperbolicSkewOp`).

## Source correspondence
* Section 3.2.1 and Section 3.3 (Eq. (3.50), Eq. (3.53),
  Eq. (3.58), lines 1390–1543 of `arXiv:2508.04112v2`).

## Formalization notes
1. Line 1459 displays `+\frac{1}{2} (\partial_x u)^2` in the baseline Hamiltonian `\mathcal{H}(u)`;
   `repairedBaselineHamiltonian` uses `-\frac{1}{2} (\partial_x u)^2` and
   `printedBaselineHamiltonian_sign_counterexample` exhibits `u(x) = \sin x` falsifying
   `scalarSkewOp (printedBaselineVarDeriv σ u) = genKawaharaRhs σ u`.
2. Lines 1517–1523 print `+\tau^{-1}\partial_x` in rows 4 and 5 of `\mathcal{J}`;
   `repairedHyperbolicSkewOp` uses `-\tau^{-1}\partial_x` in all four auxiliary rows and
   `printedHyperbolicSkewOp_sign_counterexample` shows sign reversal on rows 4–5 (`j = 3, 4`).
3. `IsSmoothHyperbolicKawaharaOn.hyperbolicKawaharaHamiltonian_eq_init` requires mean-zero
   initial auxiliary fields `q_1(0), ..., q_4(0)` so periodic primitives `periodicPrimitive`
   exist on `AddCircle L`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112
open Filter MeasureTheory Set
open scoped ContDiff Topology

private instance instFactTwoPiPos_relEq : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
theorem genKawaharaFlux_zero (σ : ℝ) : genKawaharaFlux σ 0 = 0 := by simp
/-- Scalar potential $F(u) = \sigma u^3 / 6 + u^4 / 12$ with derivative `genKawaharaFlux σ`. -/
def genKawaharaPotential (σ u : ℝ) : ℝ := σ * u ^ 3 / 6 + u ^ 4 / 12
theorem genKawaharaPotential_def (σ u : ℝ) :
    genKawaharaPotential σ u = σ * u ^ 3 / 6 + u ^ 4 / 12 := by rfl
@[simp] theorem genKawaharaPotential_zero (σ : ℝ) : genKawaharaPotential σ 0 = 0 := by
  simp [genKawaharaPotential]
/-- Smoothness of `genKawaharaPotential σ` on `ℝ`. -/
theorem contDiff_genKawaharaPotential (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (genKawaharaPotential σ) := by
  unfold genKawaharaPotential; fun_prop
/-- Pointwise derivative identity $F'(u) = f(u)$ for `genKawaharaPotential`. -/
theorem hasDerivAt_genKawaharaPotential (σ u : ℝ) :
    HasDerivAt (genKawaharaPotential σ) (genKawaharaFlux σ u) u := by
  rw [funext (genKawaharaPotential_def σ), genKawaharaFlux_apply]
  exact ((((hasDerivAt_pow 3 u).const_mul σ).div_const 6).add
    ((hasDerivAt_pow 4 u).div_const 12)).congr_deriv (by ring)
/-- Functional derivative identity `deriv (genKawaharaPotential σ) = genKawaharaFlux σ`. -/
@[simp] theorem deriv_genKawaharaPotential (σ : ℝ) :
    deriv (genKawaharaPotential σ) = genKawaharaFlux σ :=
  funext fun u ↦ (hasDerivAt_genKawaharaPotential σ u).deriv
/-- Pointwise derivative $f'(u) = \sigma u + u^2$ of `genKawaharaFlux σ`. -/
theorem hasDerivAt_genKawaharaFlux (σ u : ℝ) :
    HasDerivAt (genKawaharaFlux σ) (σ * u + u ^ 2) u := by
  rw [funext (genKawaharaFlux_apply σ)]
  exact ((((hasDerivAt_pow 2 u).const_mul σ).div_const 2).add
    ((hasDerivAt_pow 3 u).div_const 3)).congr_deriv (by ring)

private lemma fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (j : Fin 5) : P j := by
  match j with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
private lemma c1_sm {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ 1 f :=
  hf.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
private lemma hd_lin (a b t : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b t :=
  ((hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const b)).congr_deriv (by simp)
private lemma ext_cov {L : ℝ} {u v : AddCircle L → ℝ} (h : spaceCover u = spaceCover v) : u = v :=
  funext fun z ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; simpa [spaceCover_apply] using congrFun h x
private lemma cont_cov {L : ℝ} {v : AddCircle L → ℝ} (hv : Continuous (spaceCover v)) :
    Continuous v := (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples L))
  |>.isQuotientMap.continuous_iff.mpr (hv.congr fun _ ↦ by simp)
private lemma cov_d {L : ℝ} (v : AddCircle L → ℝ) :
    spaceCover (periodicSpaceDeriv v) = deriv (spaceCover v) :=
  funext fun x ↦ by rw [spaceCover_apply, periodicSpaceDeriv_coe]
private lemma sm_d {L : ℝ} {v : AddCircle L → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) (spaceCover v)) :
    ContDiff ℝ (⊤ : ℕ∞) (spaceCover (periodicSpaceDeriv v)) :=
  cov_d v ▸ (contDiff_infty_iff_deriv.mp hv).2
private lemma sm_id {L : ℝ} (k : ℕ) {v : AddCircle L → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) (spaceCover v)) :
    ContDiff ℝ (⊤ : ℕ∞) (spaceCover (periodicSpaceDeriv^[k] v)) := by
  induction k generalizing v with
  | zero => exact hv | succ k ih => exact Function.iterate_succ_apply _ k v ▸ ih (sm_d hv)
private lemma cov_id {L : ℝ} (k : ℕ) (v : AddCircle L → ℝ) :
    spaceCover (periodicSpaceDeriv^[k] v) = iteratedDeriv k (spaceCover v) := by
  induction k generalizing v with
  | zero => ext x; simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, cov_d, iteratedDeriv_succ']
private lemma d_add {L : ℝ} {u v : AddCircle L → ℝ} (hu : ContDiff ℝ 1 (spaceCover u))
    (hv : ContDiff ℝ 1 (spaceCover v)) :
    periodicSpaceDeriv (u + v) = periodicSpaceDeriv u + periodicSpaceDeriv v :=
  ext_cov <| funext fun x ↦ by
    simp only [cov_d, spaceCover_add, Pi.add_apply]
    exact deriv_add (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
private lemma d_sub {L : ℝ} {u v : AddCircle L → ℝ} (hu : ContDiff ℝ 1 (spaceCover u))
    (hv : ContDiff ℝ 1 (spaceCover v)) :
    periodicSpaceDeriv (u - v) = periodicSpaceDeriv u - periodicSpaceDeriv v :=
  ext_cov <| funext fun x ↦ by
    simp only [cov_d, spaceCover_sub, Pi.sub_apply]
    exact deriv_sub (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
private lemma d_neg {L : ℝ} (u : AddCircle L → ℝ) :
    periodicSpaceDeriv (-u) = -periodicSpaceDeriv u :=
  ext_cov <| funext fun x ↦ by simp only [cov_d, spaceCover_neg, Pi.neg_apply]; exact deriv.neg
private lemma d_smul {L : ℝ} (c : ℝ) (u : AddCircle L → ℝ) :
    periodicSpaceDeriv (c • u) = c • periodicSpaceDeriv u := ext_cov <| funext fun x ↦ by
  simp only [cov_d, spaceCover_smul, Pi.smul_apply, smul_eq_mul]; exact deriv_const_mul_field c
private lemma hd_id {L : ℝ} (k : ℕ) {v : AddCircle L → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) (spaceCover v)) (y : ℝ) :
    HasDerivAt (spaceCover (periodicSpaceDeriv^[k] v))
      ((periodicSpaceDeriv^[k + 1] v) (y : AddCircle L)) y := by
  rw [Function.iterate_succ_apply', periodicSpaceDeriv_coe]
  exact ((sm_id k hv).differentiable (by simp) y).hasDerivAt
private lemma id_lin {L : ℝ} (k : ℕ) (ε : ℝ) {u v : AddCircle L → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover u)) (hv : ContDiff ℝ (⊤ : ℕ∞) (spaceCover v)) :
    periodicSpaceDeriv^[k] (u + ε • v) =
      periodicSpaceDeriv^[k] u + ε • periodicSpaceDeriv^[k] v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, d_add (c1_sm hu) (spaceCover_smul ε v ▸ c1_sm (hv.const_smul ε)),
      d_smul, ih (sm_d hu) (sm_d hv)]
private lemma eq_of_hd0 {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Icc 0 T) : f t = f 0 := by
  rcases eq_or_lt_of_le hT with rfl | hTpos; · exact congrArg f (le_antisymm ht.2 ht.1)
  have heq : EqOn f (fun _ ↦ f (T / 2)) (Icc 0 T) :=
    Set.EqOn.of_subset_closure (fun s hs ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hd r hr).deriv) hs ⟨by linarith, by linarith⟩)
      hc continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hTpos.ne])
  exact (heq ht).trans (heq ⟨le_rfl, hT⟩).symm
private lemma sl_sm {L : ℝ} {w : ℝ → AddCircle L → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ w z.1 z.2)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (spaceCover (w t)) :=
  (show spaceCover (w t) = fun y : ℝ ↦ (fun z : ℝ × ℝ ↦ w z.1 z.2) (t, y) from
    funext fun _ ↦ by simp [spaceCover_apply]) ▸ hw.comp (contDiff_const.prodMk contDiff_id)
private lemma dt_sm {L : ℝ} {w : ℝ → AddCircle L → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ w z.1 z.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ periodicTimeDeriv w z.1 z.2) := by
  rw [show (fun z : ℝ × ℝ ↦ periodicTimeDeriv w z.1 z.2) =
      fun z : ℝ × ℝ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2) z (1, 0) from by
    ext ⟨t, y⟩; rw [periodicTimeDeriv_apply]; exact ((hw.differentiable (by simp) (t, y))
      |>.hasFDerivAt.comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).hasFDerivAt.prodMk
        (hasDerivAt_const t y).hasFDerivAt).hasDerivAt)).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hw.fderiv_right (by simp))
private lemma hd_tpt {L : ℝ} {w : ℝ → AddCircle L → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ w z.1 z.2)) (t : ℝ) (x : AddCircle L) :
    HasDerivAt (fun s ↦ w s x) (periodicTimeDeriv w t x) t := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ w s (y : AddCircle L)) :=
    hw.comp (contDiff_id.prodMk (contDiff_const (c := y)))
  simpa only [periodicTimeDeriv_apply] using (hc.differentiable (by simp) t).hasDerivAt
private lemma hd_int0 {a b : ℝ} (F F' : ℝ → ℝ → ℝ) (t₀ : ℝ) (hF : ∀ t, Continuous (F t))
    (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ t, ∀ x ∈ Set.uIoc a b, HasDerivAt (fun s ↦ F s x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in a..b, F t x) (∫ x in a..b, F' t₀ x) t₀ := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (t₀ - 1) (t₀ + 1)) (bound := fun _ ↦ M) (Ioo_mem_nhds (by linarith) (by linarith))
    (.of_forall fun t ↦ (hF t).aestronglyMeasurable) ((hF t₀).intervalIntegrable a b)
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun x hx t ht ↦ hM (t, x) ⟨Ioo_subset_Icc_self ht, Set.uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const (.of_forall fun x hx t _ ↦ hd t x hx)).2

section SpatialOps
variable {L : ℝ}

/-- Skew-symmetric scalar spatial operator $\mathcal{J} = -\partial_x$ on `AddCircle L`. -/
def scalarSkewOp (v : AddCircle L → ℝ) : AddCircle L → ℝ := -periodicSpaceDeriv v
theorem scalarSkewOp_def (v : AddCircle L → ℝ) : scalarSkewOp v = -periodicSpaceDeriv v := by rfl
@[simp] theorem scalarSkewOp_apply (v : AddCircle L → ℝ) (x : AddCircle L) :
    scalarSkewOp v x = -periodicSpaceDeriv v x := by rfl
/-- Spatial translation-generator identity $\mathcal{J}\delta\mathcal{I}(u) = -\partial_x u$. -/
theorem scalarSkewOp_baselineQuadInvariant_varDeriv (u : AddCircle L → ℝ) :
    scalarSkewOp u = -periodicSpaceDeriv u := by rfl
/-- Spatial evolution operator $-\partial_x f(u) - \partial_x^3 u + \partial_x^5 u$ of Kawahara. -/
def genKawaharaRhs (σ : ℝ) (u : AddCircle L → ℝ) : AddCircle L → ℝ :=
  -periodicSpaceDeriv (fun x ↦ genKawaharaFlux σ (u x)) -
    periodicSpaceDeriv^[3] u + periodicSpaceDeriv^[5] u
theorem genKawaharaRhs_def (σ : ℝ) (u : AddCircle L → ℝ) : genKawaharaRhs σ u =
    -periodicSpaceDeriv (fun x ↦ genKawaharaFlux σ (u x)) -
      periodicSpaceDeriv^[3] u + periodicSpaceDeriv^[5] u := by rfl
@[simp] theorem genKawaharaRhs_apply (σ : ℝ) (u : AddCircle L → ℝ) (x : AddCircle L) :
    genKawaharaRhs σ u x = -periodicSpaceDeriv (fun y ↦ genKawaharaFlux σ (u y)) x -
      (periodicSpaceDeriv^[3] u) x + (periodicSpaceDeriv^[5] u) x := by rfl
/-- Variational derivative $f(u) + \partial_x^2 u - \partial_x^4 u$ of repaired baseline $H$. -/
def repairedBaselineVarDeriv (σ : ℝ) (u : AddCircle L → ℝ) : AddCircle L → ℝ :=
  fun x ↦ genKawaharaFlux σ (u x) + (periodicSpaceDeriv^[2] u) x - (periodicSpaceDeriv^[4] u) x
theorem repairedBaselineVarDeriv_def (σ : ℝ) (u : AddCircle L → ℝ) : repairedBaselineVarDeriv σ u =
    fun x ↦ genKawaharaFlux σ (u x) + (periodicSpaceDeriv^[2] u) x - (periodicSpaceDeriv^[4] u) x :=
  by rfl
@[simp] theorem repairedBaselineVarDeriv_apply (σ : ℝ) (u : AddCircle L → ℝ) (x : AddCircle L) :
    repairedBaselineVarDeriv σ u x =
      genKawaharaFlux σ (u x) + (periodicSpaceDeriv^[2] u) x - (periodicSpaceDeriv^[4] u) x := by
  rfl
/-- Variational derivative $f(u) - \partial_x^2 u - \partial_x^4 u$ of printed baseline $H$. -/
def printedBaselineVarDeriv (σ : ℝ) (u : AddCircle L → ℝ) : AddCircle L → ℝ :=
  fun x ↦ genKawaharaFlux σ (u x) - (periodicSpaceDeriv^[2] u) x - (periodicSpaceDeriv^[4] u) x
theorem printedBaselineVarDeriv_def (σ : ℝ) (u : AddCircle L → ℝ) : printedBaselineVarDeriv σ u =
    fun x ↦ genKawaharaFlux σ (u x) - (periodicSpaceDeriv^[2] u) x - (periodicSpaceDeriv^[4] u) x :=
  by rfl
@[simp] theorem printedBaselineVarDeriv_apply (σ : ℝ) (u : AddCircle L → ℝ) (x : AddCircle L) :
    printedBaselineVarDeriv σ u x =
      genKawaharaFlux σ (u x) - (periodicSpaceDeriv^[2] u) x - (periodicSpaceDeriv^[4] u) x := by
  rfl
/-- `scalarSkewOp` applied to `repairedBaselineVarDeriv σ u` yields `genKawaharaRhs σ u`. -/
theorem scalarSkewOp_repairedBaselineVarDeriv (σ : ℝ) {u : AddCircle L → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover u)) :
    scalarSkewOp (repairedBaselineVarDeriv σ u) = genKawaharaRhs σ u := by
  have hf1 : ContDiff ℝ 1 (spaceCover (fun x ↦ genKawaharaFlux σ (u x))) :=
    (show spaceCover (fun x ↦ genKawaharaFlux σ (u x)) =
      fun y ↦ genKawaharaFlux σ (spaceCover u y) from funext fun _ ↦ by simp [spaceCover_apply]) ▸
      c1_sm ((contDiff_genKawaharaFlux σ).comp hu)
  rw [scalarSkewOp_def, show repairedBaselineVarDeriv σ u = ((fun x ↦ genKawaharaFlux σ (u x)) +
      periodicSpaceDeriv^[2] u) - periodicSpaceDeriv^[4] u from rfl,
    d_sub (spaceCover_add _ _ ▸ hf1.add (c1_sm (sm_id 2 hu))) (c1_sm (sm_id 4 hu)),
    d_add hf1 (c1_sm (sm_id 2 hu))]
  ext x; change -(periodicSpaceDeriv (fun x ↦ genKawaharaFlux σ (u x)) x +
    (periodicSpaceDeriv^[3] u) x - (periodicSpaceDeriv^[5] u) x) = genKawaharaRhs σ u x; simp; ring

/-- Variational derivative vector $\delta\mathcal{I}(q)$ of `hyperbolicKawaharaInvariant`. -/
def hyperbolicKawaharaInvariantVarDeriv (τ : ℝ) (q : Fin 5 → AddCircle L → ℝ) :
    Fin 5 → AddCircle L → ℝ := fun j x ↦ if j = 0 then q 0 x else τ * q j x
theorem hyperbolicKawaharaInvariantVarDeriv_def (τ : ℝ) (q : Fin 5 → AddCircle L → ℝ) :
    hyperbolicKawaharaInvariantVarDeriv τ q = fun j x ↦ if j = 0 then q 0 x else τ * q j x := by rfl
@[simp] theorem hyperbolicKawaharaInvariantVarDeriv_zero (τ : ℝ) (q : Fin 5 → AddCircle L → ℝ)
    (x : AddCircle L) : hyperbolicKawaharaInvariantVarDeriv τ q 0 x = q 0 x := by
  simp [hyperbolicKawaharaInvariantVarDeriv]
@[simp] theorem hyperbolicKawaharaInvariantVarDeriv_succ (τ : ℝ) (q : Fin 5 → AddCircle L → ℝ)
    (i : Fin 4) (x : AddCircle L) :
    hyperbolicKawaharaInvariantVarDeriv τ q i.succ x = τ * q i.succ x := by
  simp [hyperbolicKawaharaInvariantVarDeriv, Fin.succ_ne_zero]
/-- Printed diagonal operator $\mathrm{diag}(-\partial_x, -\tau^{-1}\partial_x,
-\tau^{-1}\partial_x, +\tau^{-1}\partial_x, +\tau^{-1}\partial_x)$ on `AddCircle L`. -/
def printedHyperbolicSkewOp (τ : ℝ) (v : Fin 5 → AddCircle L → ℝ) (j : Fin 5) : AddCircle L → ℝ :=
  if j = 0 then -periodicSpaceDeriv (v 0)
  else if j = 1 ∨ j = 2 then -(τ⁻¹ • periodicSpaceDeriv (v j))
  else τ⁻¹ • periodicSpaceDeriv (v j)
theorem printedHyperbolicSkewOp_def (τ : ℝ) (v : Fin 5 → AddCircle L → ℝ) :
    printedHyperbolicSkewOp τ v = fun j ↦ if j = 0 then -periodicSpaceDeriv (v 0) else
      if j = 1 ∨ j = 2 then -(τ⁻¹ • periodicSpaceDeriv (v j))
      else τ⁻¹ • periodicSpaceDeriv (v j) := by rfl
/-- Repaired skew-symmetric diagonal operator $\mathcal{J}$ on `AddCircle L`. -/
def repairedHyperbolicSkewOp (τ : ℝ) (v : Fin 5 → AddCircle L → ℝ) : Fin 5 → AddCircle L → ℝ :=
  fun j ↦ if j = 0 then -periodicSpaceDeriv (v 0) else -(τ⁻¹ • periodicSpaceDeriv (v j))
theorem repairedHyperbolicSkewOp_def (τ : ℝ) (v : Fin 5 → AddCircle L → ℝ) :
    repairedHyperbolicSkewOp τ v = fun j ↦
      if j = 0 then -periodicSpaceDeriv (v 0) else -(τ⁻¹ • periodicSpaceDeriv (v j)) := by rfl
@[simp] theorem repairedHyperbolicSkewOp_zero (τ : ℝ) (v : Fin 5 → AddCircle L → ℝ) :
    repairedHyperbolicSkewOp τ v 0 = -periodicSpaceDeriv (v 0) := by simp [repairedHyperbolicSkewOp]
@[simp] theorem repairedHyperbolicSkewOp_succ (τ : ℝ) (v : Fin 5 → AddCircle L → ℝ) (i : Fin 4) :
    repairedHyperbolicSkewOp τ v i.succ = -(τ⁻¹ • periodicSpaceDeriv (v i.succ)) := by
  simp [repairedHyperbolicSkewOp, Fin.succ_ne_zero]
/-- Five-component spatial evolution operator of the hyperbolic Kawahara system. -/
def hyperbolicKawaharaRhs (σ τ : ℝ) (q : Fin 5 → AddCircle L → ℝ) (j : Fin 5) : AddCircle L → ℝ :=
  match j with
  | 0 => -periodicSpaceDeriv (fun x ↦ genKawaharaFlux σ (q 0 x)) + periodicSpaceDeriv (q 4)
  | 1 => τ⁻¹ • (periodicSpaceDeriv (q 1) - periodicSpaceDeriv (q 3) + q 4)
  | 2 => τ⁻¹ • (periodicSpaceDeriv (q 2) - q 3) | 3 => τ⁻¹ • (-periodicSpaceDeriv (q 1) + q 2)
  | 4 => τ⁻¹ • (periodicSpaceDeriv (q 0) - q 1)
theorem hyperbolicKawaharaRhs_def (σ τ : ℝ) (q : Fin 5 → AddCircle L → ℝ) :
    hyperbolicKawaharaRhs σ τ q = fun j ↦ match j with
      | 0 => -periodicSpaceDeriv (fun x ↦ genKawaharaFlux σ (q 0 x)) + periodicSpaceDeriv (q 4)
      | 1 => τ⁻¹ • (periodicSpaceDeriv (q 1) - periodicSpaceDeriv (q 3) + q 4)
      | 2 => τ⁻¹ • (periodicSpaceDeriv (q 2) - q 3) | 3 => τ⁻¹ • (-periodicSpaceDeriv (q 1) + q 2)
      | 4 => τ⁻¹ • (periodicSpaceDeriv (q 0) - q 1) := by rfl
/-- Translation-generator identity $\mathcal{J}\delta\mathcal{I}(q)_j = -\partial_x q_j$. -/
theorem repairedHyperbolicSkewOp_invariantVarDeriv {τ : ℝ} (hτ : τ ≠ 0)
    (q : Fin 5 → AddCircle L → ℝ) (j : Fin 5) :
    repairedHyperbolicSkewOp τ (hyperbolicKawaharaInvariantVarDeriv τ q) j =
      -periodicSpaceDeriv (q j) := by
  by_cases hj : j = 0
  · subst hj; rw [repairedHyperbolicSkewOp_zero,
      show hyperbolicKawaharaInvariantVarDeriv τ q 0 = q 0 from funext fun _ ↦ by simp]
  · simp only [repairedHyperbolicSkewOp, hj, ↓reduceIte,
      show hyperbolicKawaharaInvariantVarDeriv τ q j = τ • q j from
        funext fun _ ↦ by simp [hyperbolicKawaharaInvariantVarDeriv, hj], d_smul]
    ext x; simp [← mul_assoc, inv_mul_cancel₀ hτ]

end SpatialOps

/-- Smooth $2\pi$-periodic counterexample $u(x) = \sin x$ for `printedBaselineVarDeriv`. -/
theorem printedBaselineHamiltonian_sign_counterexample (σ : ℝ) :
    let u : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift
    ContDiff ℝ (⊤ : ℕ∞) (spaceCover u) ∧
      scalarSkewOp (printedBaselineVarDeriv σ u) ≠ genKawaharaRhs σ u := by
  intro u; let x₀ : AddCircle (2 * Real.pi) := (0 : ℝ)
  have hcov : spaceCover u = Real.sin :=
    funext fun x ↦ by rw [spaceCover_apply]; exact Function.Periodic.lift_coe _ x
  refine ⟨hcov ▸ Real.contDiff_sin, fun heq ↦ ?_⟩; have hval := congrFun heq x₀
  have hd2 := fun x : ℝ ↦ show (periodicSpaceDeriv^[2] u) x = -Real.sin x by
    simpa [spaceCover_apply, hcov] using congrFun (cov_id 2 u) x
  have hd4 := fun x : ℝ ↦ show (periodicSpaceDeriv^[4] u) x = Real.sin x by
    simpa [spaceCover_apply, hcov, iteratedDeriv_succ] using congrFun (cov_id 4 u) x
  have hfc : spaceCover (fun y ↦ genKawaharaFlux σ (u y)) =
      fun x ↦ genKawaharaFlux σ (Real.sin x) := funext fun x ↦ by
    rw [spaceCover_apply]
    exact congrArg (genKawaharaFlux σ) (by simpa only [spaceCover_apply] using congrFun hcov x)
  have hpv : spaceCover (printedBaselineVarDeriv σ u) = fun x ↦ genKawaharaFlux σ (Real.sin x) :=
    funext fun x ↦ by
      rw [spaceCover_apply, printedBaselineVarDeriv_apply, hd2 x, hd4 x]
      have hx := congrFun hfc x; rw [spaceCover_apply] at hx; linarith
  have hdf0 : deriv (fun x ↦ genKawaharaFlux σ (Real.sin x)) 0 = 0 := by
    have hd := (hasDerivAt_genKawaharaFlux σ (Real.sin 0)).comp 0 (Real.hasDerivAt_sin 0)
    change deriv (genKawaharaFlux σ ∘ Real.sin) 0 = 0; rw [hd.deriv]; simp
  have hd30 : (periodicSpaceDeriv^[3] u) x₀ = -1 := by
    simpa [x₀, spaceCover_apply, hcov, iteratedDeriv_succ] using congrFun (cov_id 3 u) 0
  have hd50 : (periodicSpaceDeriv^[5] u) x₀ = 1 := by
    simpa [x₀, spaceCover_apply, hcov, iteratedDeriv_succ] using congrFun (cov_id 5 u) 0
  rw [scalarSkewOp_apply, periodicSpaceDeriv_coe, hpv, hdf0, neg_zero, genKawaharaRhs_apply,
    periodicSpaceDeriv_coe, hfc, hdf0, hd30, hd50] at hval; norm_num at hval

/-- Smooth periodic classical solution predicate on `[0, T]` for the hyperbolic Kawahara system. -/
def IsSmoothHyperbolicKawaharaOn (L T σ τ : ℝ) (q : Fin 5 → ℝ → AddCircle L → ℝ) : Prop :=
  (∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ q j z.1 z.2)) ∧ ∀ t ∈ Icc 0 T, ∀ x,
    periodicTimeDeriv (q 0) t x + periodicSpaceDeriv (fun y ↦ genKawaharaFlux σ (q 0 t y)) x -
      periodicSpaceDeriv (q 4 t) x = 0 ∧
    τ * periodicTimeDeriv (q 1) t x - periodicSpaceDeriv (q 1 t) x +
      periodicSpaceDeriv (q 3 t) x = q 4 t x ∧
    τ * periodicTimeDeriv (q 2) t x - periodicSpaceDeriv (q 2 t) x = -q 3 t x ∧
    τ * periodicTimeDeriv (q 3) t x + periodicSpaceDeriv (q 1 t) x = q 2 t x ∧
    τ * periodicTimeDeriv (q 4) t x - periodicSpaceDeriv (q 0 t) x = -q 1 t x
theorem isSmoothHyperbolicKawaharaOn_def (L T σ τ : ℝ) (q : Fin 5 → ℝ → AddCircle L → ℝ) :
    IsSmoothHyperbolicKawaharaOn L T σ τ q =
      ((∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ q j z.1 z.2)) ∧ ∀ t ∈ Icc 0 T, ∀ x,
        periodicTimeDeriv (q 0) t x + periodicSpaceDeriv (fun y ↦ genKawaharaFlux σ (q 0 t y)) x -
          periodicSpaceDeriv (q 4 t) x = 0 ∧
        τ * periodicTimeDeriv (q 1) t x - periodicSpaceDeriv (q 1 t) x +
          periodicSpaceDeriv (q 3 t) x = q 4 t x ∧
        τ * periodicTimeDeriv (q 2) t x - periodicSpaceDeriv (q 2 t) x = -q 3 t x ∧
        τ * periodicTimeDeriv (q 3) t x + periodicSpaceDeriv (q 1 t) x = q 2 t x ∧
        τ * periodicTimeDeriv (q 4) t x - periodicSpaceDeriv (q 0 t) x = -q 1 t x) := by rfl
@[simp] theorem isSmoothHyperbolicKawaharaOn_iff {L T σ τ : ℝ} {q : Fin 5 → ℝ → AddCircle L → ℝ} :
    IsSmoothHyperbolicKawaharaOn L T σ τ q ↔
      (∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ q j z.1 z.2)) ∧ ∀ t ∈ Icc 0 T, ∀ x,
        periodicTimeDeriv (q 0) t x + periodicSpaceDeriv (fun y ↦ genKawaharaFlux σ (q 0 t y)) x -
          periodicSpaceDeriv (q 4 t) x = 0 ∧
        τ * periodicTimeDeriv (q 1) t x - periodicSpaceDeriv (q 1 t) x +
          periodicSpaceDeriv (q 3 t) x = q 4 t x ∧
        τ * periodicTimeDeriv (q 2) t x - periodicSpaceDeriv (q 2 t) x = -q 3 t x ∧
        τ * periodicTimeDeriv (q 3) t x + periodicSpaceDeriv (q 1 t) x = q 2 t x ∧
        τ * periodicTimeDeriv (q 4) t x - periodicSpaceDeriv (q 0 t) x = -q 1 t x := by rfl
private lemma IsSmoothHyperbolicKawaharaOn.dt_eq_rhs {L T σ τ : ℝ}
    {q : Fin 5 → ℝ → AddCircle L → ℝ} (hq : IsSmoothHyperbolicKawaharaOn L T σ τ q)
    (hτ : τ ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin 5) (x : AddCircle L) :
    periodicTimeDeriv (q j) t x = hyperbolicKawaharaRhs σ τ (fun i ↦ q i t) j x := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := hq.2 t ht x
  have c : ∀ a b : ℝ, τ * a = b → a = τ⁻¹ * b := fun a b h ↦
    mul_left_cancel₀ hτ (by rw [← mul_assoc, mul_inv_cancel₀ hτ, one_mul]; exact h)
  revert j; refine fin5_cases ?_ ?_ ?_ ?_ ?_
  · change periodicTimeDeriv (q 0) t x = -periodicSpaceDeriv (fun y ↦ genKawaharaFlux σ (q 0 t y)) x
      + periodicSpaceDeriv (q 4 t) x; linarith
  · exact c _ (periodicSpaceDeriv (q 1 t) x - periodicSpaceDeriv (q 3 t) x + q 4 t x) (by linarith)
  · exact c _ (periodicSpaceDeriv (q 2 t) x - q 3 t x) (by linarith)
  · exact c _ (-periodicSpaceDeriv (q 1 t) x + q 2 t x) (by linarith)
  · exact c _ (periodicSpaceDeriv (q 0 t) x - q 1 t x) (by linarith)

section PeriodicIntegrals
variable {L : ℝ} [Fact (0 < L)]

private lemma int_c {v : AddCircle L → ℝ} (hv : Continuous v) : Integrable v volume :=
  hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma eq_int_c (f g : AddCircle L → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∫ x : AddCircle L, (f x - g x) = 0) : (∫ x : AddCircle L, f x) = ∫ x : AddCircle L, g x :=
  by linarith [MeasureTheory.integral_sub (int_c hf) (int_c hg)]
private lemma hd_int_ac (F F' : ℝ → AddCircle L → ℝ) (t₀ : ℝ) (hF : ∀ t, Continuous (F t))
    (hF' : Continuous (fun p : ℝ × AddCircle L ↦ F' p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun s ↦ F s x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L, F t x) (∫ x : AddCircle L, F' t₀ x) t₀ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle L)))
    |>.exists_bound_of_continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ univ) hF'.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t₀ - 1) (t₀ + 1))
    (bound := fun _ ↦ M) (Ioo_mem_nhds (by linarith) (by linarith))
    (.of_forall fun t ↦ (hF t).aestronglyMeasurable) (int_c (hF t₀))
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun x t ht ↦ hM (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩)
    (integrable_const M) (.of_forall fun x t _ ↦ hd t x)).2
private lemma hd_sp_int {w : ℝ → AddCircle L → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ w z.1 z.2)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x : AddCircle L, w t x)
      (∫ x : AddCircle L, periodicTimeDeriv w t₀ x) t₀ :=
  hd_int_ac w (periodicTimeDeriv w) t₀ (fun t ↦ cont_cov (sl_sm hw t).continuous)
    (((IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).isQuotientMap
      (continuous_id.prodMap (AddCircle.continuous_mk' L))
      (Function.Surjective.prodMap Function.surjective_id QuotientAddGroup.mk_surjective))
      |>.continuous_iff.mpr (dt_sm hw).continuous) (hd_tpt hw)

/-- Skew-symmetry of `scalarSkewOp` for the $L^2(\mathrm{AddCircle}\ L)$ pairing on $C^1$ fields. -/
theorem integral_mul_scalarSkewOp_eq_neg {w v : AddCircle L → ℝ}
    (hw : ContDiff ℝ 1 (spaceCover w)) (hv : ContDiff ℝ 1 (spaceCover v)) :
    (∫ x, w x * scalarSkewOp v x) = -∫ x, scalarSkewOp w x * v x := by
  simp only [scalarSkewOp_apply, mul_neg, neg_mul, integral_neg, neg_neg]
  linarith [integral_mul_periodicSpaceDeriv_eq_neg hw hv]
/-- Quadratic invariant $\mathcal{I}(u) = \int \frac{1}{2} u^2 \, \mathrm{d}x$ on `AddCircle L`. -/
def baselineQuadInvariant (u : AddCircle L → ℝ) : ℝ := ∫ x : AddCircle L, (1 / 2 : ℝ) * (u x) ^ 2
theorem baselineQuadInvariant_def (u : AddCircle L → ℝ) :
    baselineQuadInvariant u = ∫ x : AddCircle L, (1 / 2 : ℝ) * (u x) ^ 2 := by rfl
/-- Gateaux variational derivative of `baselineQuadInvariant` on smooth periodic fields. -/
theorem hasDerivAt_baselineQuadInvariant {u δu : AddCircle L → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover u)) (hδu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover δu)) :
    HasDerivAt (fun ε : ℝ ↦ baselineQuadInvariant (u + ε • δu))
      (∫ x : AddCircle L, u x * δu x) 0 := by
  have hcu := cont_cov hu.continuous; have hcδ := cont_cov hδu.continuous
  rw [show (fun ε : ℝ ↦ baselineQuadInvariant (u + ε • δu)) =
      fun ε : ℝ ↦ ∫ x, (1 / 2 : ℝ) * (u x + ε * δu x) ^ 2 from
    funext fun _ ↦ by rw [baselineQuadInvariant_def]; simp]
  simpa using hd_int_ac _ (fun ε x ↦ (u x + ε * δu x) * δu x) 0 (fun _ ↦ by fun_prop) (by fun_prop)
    fun ε x ↦ (((hd_lin (u x) (δu x) ε).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
/-- Baseline Hamiltonian functional with the printed $+$ sign on $\frac{1}{2}(\partial_x u)^2$. -/
def printedBaselineHamiltonian (σ : ℝ) (u : AddCircle L → ℝ) : ℝ :=
  ∫ x : AddCircle L, (genKawaharaPotential σ (u x) + (1 / 2 : ℝ) * (periodicSpaceDeriv u x) ^ 2 -
    (1 / 2 : ℝ) * (periodicSpaceDeriv (periodicSpaceDeriv u) x) ^ 2)
theorem printedBaselineHamiltonian_def (σ : ℝ) (u : AddCircle L → ℝ) :
    printedBaselineHamiltonian σ u = ∫ x : AddCircle L, (genKawaharaPotential σ (u x) +
      (1 / 2 : ℝ) * (periodicSpaceDeriv u x) ^ 2 -
      (1 / 2 : ℝ) * (periodicSpaceDeriv (periodicSpaceDeriv u) x) ^ 2) := by rfl
/-- Repaired baseline Hamiltonian functional on `AddCircle L`. -/
def repairedBaselineHamiltonian (σ : ℝ) (u : AddCircle L → ℝ) : ℝ :=
  ∫ x : AddCircle L, (genKawaharaPotential σ (u x) - (1 / 2 : ℝ) * (periodicSpaceDeriv u x) ^ 2 -
    (1 / 2 : ℝ) * (periodicSpaceDeriv (periodicSpaceDeriv u) x) ^ 2)
theorem repairedBaselineHamiltonian_def (σ : ℝ) (u : AddCircle L → ℝ) :
    repairedBaselineHamiltonian σ u = ∫ x : AddCircle L, (genKawaharaPotential σ (u x) -
      (1 / 2 : ℝ) * (periodicSpaceDeriv u x) ^ 2 -
      (1 / 2 : ℝ) * (periodicSpaceDeriv (periodicSpaceDeriv u) x) ^ 2) := by rfl

private lemma hd_signedBaseline (s σ : ℝ) {u δu : AddCircle L → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover u)) (hδu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover δu)) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x, (genKawaharaPotential σ ((u + ε • δu) x) +
        s * (1 / 2 : ℝ) * (periodicSpaceDeriv (u + ε • δu) x) ^ 2 -
        (1 / 2 : ℝ) * (periodicSpaceDeriv (periodicSpaceDeriv (u + ε • δu)) x) ^ 2))
      (∫ x, (genKawaharaFlux σ (u x) - s * (periodicSpaceDeriv^[2] u) x -
        (periodicSpaceDeriv^[4] u) x) * δu x) 0 := by
  have cu := cont_cov hu.continuous; have cδ := cont_cov hδu.continuous
  have cu1 := cont_cov (sm_d hu).continuous; have cδ1 := cont_cov (sm_d hδu).continuous
  have cu2 := cont_cov (sm_id 2 hu).continuous; have cδ2 := cont_cov (sm_id 2 hδu).continuous
  have cu4 := cont_cov (sm_id 4 hu).continuous
  have cf := (contDiff_genKawaharaFlux σ (n := (⊤ : ℕ∞))).continuous
  have cF := (contDiff_genKawaharaPotential σ).continuous
  rw [show (fun ε : ℝ ↦ ∫ x, (genKawaharaPotential σ ((u + ε • δu) x) +
        s * (1 / 2 : ℝ) * (periodicSpaceDeriv (u + ε • δu) x) ^ 2 -
        (1 / 2 : ℝ) * (periodicSpaceDeriv (periodicSpaceDeriv (u + ε • δu)) x) ^ 2)) =
      fun ε : ℝ ↦ ∫ x, (genKawaharaPotential σ (u x + ε * δu x) +
        s * (1 / 2 : ℝ) * (periodicSpaceDeriv u x + ε * periodicSpaceDeriv δu x) ^ 2 -
        (1 / 2 : ℝ) * ((periodicSpaceDeriv^[2] u) x + ε * (periodicSpaceDeriv^[2] δu) x) ^ 2) from
    funext fun ε ↦ integral_congr_ae (.of_forall fun x ↦ by
      have h1 := congrFun (id_lin 1 ε hu hδu) x; have h2 := congrFun (id_lin 2 ε hu hδu) x
      dsimp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      change genKawaharaPotential σ (u x + ε * δu x) + s * (1 / 2 : ℝ) * _ ^ 2 - (1 / 2) * _ ^ 2 = _
      rw [h1, h2]; rfl)]
  refine (hd_int_ac _ (fun ε x ↦ genKawaharaFlux σ (u x + ε * δu x) * δu x +
      s * (periodicSpaceDeriv u x + ε * periodicSpaceDeriv δu x) * periodicSpaceDeriv δu x -
      ((periodicSpaceDeriv^[2] u) x + ε * (periodicSpaceDeriv^[2] δu) x) *
        (periodicSpaceDeriv^[2] δu) x) 0 (fun _ ↦ by fun_prop) (by fun_prop) fun ε x ↦
      ((((hasDerivAt_genKawaharaPotential σ _).comp ε (hd_lin _ _ ε)).add
        (((hd_lin _ _ ε).pow 2).const_mul (s * (1 / 2 : ℝ)))).sub
        (((hd_lin _ _ ε).pow 2).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)).congr_deriv ?_
  simp only [zero_mul, add_zero]
  let W : AddCircle L → ℝ := fun x ↦ s * (periodicSpaceDeriv u x * δu x) -
    ((periodicSpaceDeriv^[2] u) x * periodicSpaceDeriv δu x - (periodicSpaceDeriv^[3] u) x * δu x)
  have hWc : spaceCover W = fun y ↦ s * (spaceCover (periodicSpaceDeriv u) y * spaceCover δu y) -
      (spaceCover (periodicSpaceDeriv^[2] u) y * spaceCover (periodicSpaceDeriv δu) y -
        spaceCover (periodicSpaceDeriv^[3] u) y * spaceCover δu y) := funext fun _ ↦ by simp [W]
  have hW : ContDiff ℝ 1 (spaceCover W) := hWc ▸ c1_sm ((((sm_d hu).mul hδu).const_smul s).sub
    (((sm_id 2 hu).mul (sm_d hδu)).sub ((sm_id 3 hu).mul hδu)))
  refine eq_int_c _ _ (by fun_prop) (by fun_prop)
    (integral_periodicSpaceDeriv_eq_zero hW ▸ integral_congr_ae (.of_forall fun x ↦ ?_))
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hdW : HasDerivAt (spaceCover W) (s * ((periodicSpaceDeriv^[2] u) y * δu y +
      periodicSpaceDeriv u y * periodicSpaceDeriv δu y) -
      (((periodicSpaceDeriv^[3] u) y * periodicSpaceDeriv δu y +
        (periodicSpaceDeriv^[2] u) y * (periodicSpaceDeriv^[2] δu) y) -
        ((periodicSpaceDeriv^[4] u) y * δu y +
          (periodicSpaceDeriv^[3] u) y * periodicSpaceDeriv δu y))) y := by
    rw [hWc]; exact ((((hd_id 1 hu y).mul (hd_id 0 hδu y)).const_mul s).sub
      (((hd_id 2 hu y).mul (hd_id 1 hδu y)).sub ((hd_id 3 hu y).mul (hd_id 0 hδu y)))).congr_deriv
      (by simp [spaceCover_apply])
  dsimp only; rw [periodicSpaceDeriv_coe W, hdW.deriv]; ring

/-- Directional Gateaux variational derivative of `repairedBaselineHamiltonian` on `AddCircle L`. -/
theorem hasDerivAt_repairedBaselineHamiltonian (σ : ℝ) {u δu : AddCircle L → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover u)) (hδu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover δu)) :
    HasDerivAt (fun ε : ℝ ↦ repairedBaselineHamiltonian σ (u + ε • δu))
      (∫ x : AddCircle L, (genKawaharaFlux σ (u x) + (periodicSpaceDeriv^[2] u) x -
        (periodicSpaceDeriv^[4] u) x) * δu x) 0 := by
  rw [show (fun ε : ℝ ↦ repairedBaselineHamiltonian σ (u + ε • δu)) = fun ε : ℝ ↦ ∫ x,
      (genKawaharaPotential σ ((u + ε • δu) x) + (-1 : ℝ) * (1 / 2 : ℝ) *
        (periodicSpaceDeriv (u + ε • δu) x) ^ 2 -
        (1 / 2 : ℝ) * (periodicSpaceDeriv (periodicSpaceDeriv (u + ε • δu)) x) ^ 2) from
    funext fun _ ↦ integral_congr_ae (.of_forall fun _ ↦ by ring)]
  simpa [sub_eq_add_neg, neg_mul] using hd_signedBaseline (-1) σ hu hδu
/-- Gateaux variational derivative of `printedBaselineHamiltonian`, showing $-\partial_x^2 u$. -/
theorem hasDerivAt_printedBaselineHamiltonian (σ : ℝ) {u δu : AddCircle L → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover u)) (hδu : ContDiff ℝ (⊤ : ℕ∞) (spaceCover δu)) :
    HasDerivAt (fun ε : ℝ ↦ printedBaselineHamiltonian σ (u + ε • δu))
      (∫ x : AddCircle L, (genKawaharaFlux σ (u x) - (periodicSpaceDeriv^[2] u) x -
        (periodicSpaceDeriv^[4] u) x) * δu x) 0 := by
  rw [show (fun ε : ℝ ↦ printedBaselineHamiltonian σ (u + ε • δu)) = fun ε : ℝ ↦ ∫ x,
      (genKawaharaPotential σ ((u + ε • δu) x) + (1 : ℝ) * (1 / 2 : ℝ) *
        (periodicSpaceDeriv (u + ε • δu) x) ^ 2 -
        (1 / 2 : ℝ) * (periodicSpaceDeriv (periodicSpaceDeriv (u + ε • δu)) x) ^ 2) from
    funext fun _ ↦ integral_congr_ae (.of_forall fun _ ↦ by ring)]
  simpa using hd_signedBaseline 1 σ hu hδu

private def rawPrim (v : AddCircle L → ℝ) : AddCircle L → ℝ :=
  AddCircle.liftIoc L 0 (fun y ↦ ∫ s in (0 : ℝ)..y, spaceCover v s)
/-- Canonical mean-zero periodic primitive operator $P(v)$ on `AddCircle L`. -/
def periodicPrimitive (v : AddCircle L → ℝ) : AddCircle L → ℝ :=
  fun x ↦ rawPrim v x - (1 / L) * ∫ z : AddCircle L, rawPrim v z
theorem periodicPrimitive_def (v : AddCircle L → ℝ) : periodicPrimitive v = fun x ↦
    AddCircle.liftIoc L 0 (fun y ↦ ∫ s in (0 : ℝ)..y, spaceCover v s) x - (1 / L) *
      ∫ z : AddCircle L, AddCircle.liftIoc L 0 (fun y ↦ ∫ s in (0 : ℝ)..y, spaceCover v s) z := by
  rfl
private lemma prim_eq_on_Ioc (v : AddCircle L → ℝ) {y : ℝ} (hy : y ∈ Set.uIoc 0 L) :
    periodicPrimitive v (y : AddCircle L) = (∫ s in (0 : ℝ)..y, spaceCover v s) -
      (1 / L) * ∫ z in (0 : ℝ)..L, ∫ s in (0 : ℝ)..z, spaceCover v s := by
  have hL : 0 < L := Fact.out; rw [Set.uIoc_of_le hL.le] at hy
  rw [periodicPrimitive, rawPrim, AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using hy),
    AddCircle.integral_liftIoc_eq_intervalIntegral L (t := 0)
      (f := fun z ↦ ∫ s in (0 : ℝ)..z, spaceCover v s), zero_add]
private lemma cov_rawPrim {v : AddCircle L → ℝ} (hv : Continuous (spaceCover v))
    (hm : ∫ x : AddCircle L, v x = 0) :
    spaceCover (rawPrim v) = fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, spaceCover v s := by
  have hper : Function.Periodic (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, spaceCover v s) L := fun y ↦ by
    change (∫ s in (0 : ℝ)..(y + L), spaceCover v s) = ∫ s in (0 : ℝ)..y, spaceCover v s
    rw [← intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable 0 y)
      (hv.intervalIntegrable y (y + L)), show (∫ s in y..(y + L), spaceCover v s) =
        ∫ x : AddCircle L, v x by
        simpa only [spaceCover_apply] using AddCircle.intervalIntegral_preimage L y v, hm, add_zero]
  ext x; rw [spaceCover_apply, rawPrim]; let y := AddCircle.equivIoc L 0 (x : AddCircle L)
  have hy : ((y : ℝ) : AddCircle L) = (x : AddCircle L) := AddCircle.coe_equivIoc
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hy
  rw [← hy, AddCircle.liftIoc_coe_apply y.2,
    show x = (y : ℝ) + k • L by have hk' : k • L = -(y : ℝ) + x := hk; linarith [hk']]
  simpa [zsmul_eq_mul] using (hper.int_mul k (y : ℝ)).symm
/-- Smoothness of `periodicPrimitive v` on `AddCircle L` for smooth mean-zero `v`. -/
theorem contDiff_spaceCover_periodicPrimitive {v : AddCircle L → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) (spaceCover v)) (hmean : ∫ x : AddCircle L, v x = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (spaceCover (periodicPrimitive v)) := by
  rw [show spaceCover (periodicPrimitive v) = fun y : ℝ ↦
      (∫ s in (0 : ℝ)..y, spaceCover v s) - (1 / L) * ∫ z : AddCircle L, rawPrim v z from
    funext fun y ↦ by rw [spaceCover_apply, periodicPrimitive, ← spaceCover_apply (rawPrim v),
      cov_rawPrim hv.continuous hmean]]
  have hF := fun y ↦ (hv.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
  exact (contDiff_infty_iff_deriv.mpr ⟨fun y ↦ (hF y).differentiableAt, by
    rw [show deriv (fun r ↦ ∫ s in (0 : ℝ)..r, spaceCover v s) = spaceCover v from
      funext fun y ↦ (hF y).deriv]; exact hv⟩).sub contDiff_const
/-- The canonical primitive `periodicPrimitive v` has zero spatial mean on `AddCircle L`. -/
theorem integral_periodicPrimitive_eq_zero {v : AddCircle L → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) (spaceCover v)) : ∫ x : AddCircle L, periodicPrimitive v x = 0 := by
  have hL : 0 < L := Fact.out; have hFc := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hv.continuous.intervalIntegrable a b) 0
  rw [← AddCircle.intervalIntegral_preimage L 0 (periodicPrimitive v), zero_add,
    intervalIntegral.integral_congr_ae (.of_forall fun _ hy ↦ prim_eq_on_Ioc v hy),
    intervalIntegral.integral_sub (hFc.intervalIntegrable 0 L) intervalIntegrable_const,
    intervalIntegral.integral_const]; simp [hL.ne']
/-- Fundamental theorem of calculus $\partial_x P(v) = v$ for smooth mean-zero fields. -/
theorem periodicSpaceDeriv_periodicPrimitive {v : AddCircle L → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) (spaceCover v)) (hmean : ∫ x : AddCircle L, v x = 0) :
    periodicSpaceDeriv (periodicPrimitive v) = v := ext_cov <| funext fun y ↦ by
  rw [cov_d, show spaceCover (periodicPrimitive v) = fun r : ℝ ↦
      (∫ s in (0 : ℝ)..r, spaceCover v s) - (1 / L) * ∫ z : AddCircle L, rawPrim v z from
    funext fun r ↦ by rw [spaceCover_apply, periodicPrimitive, ← spaceCover_apply (rawPrim v),
      cov_rawPrim hv.continuous hmean]]
  exact (((hv.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt).sub_const _).deriv
/-- Skew-adjointness of `periodicPrimitive` on smooth mean-zero periodic fields. -/
theorem integral_mul_periodicPrimitive_eq_neg {w v : AddCircle L → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) (spaceCover w)) (hv : ContDiff ℝ (⊤ : ℕ∞) (spaceCover v))
    (hmw : ∫ x : AddCircle L, w x = 0) (hmv : ∫ x : AddCircle L, v x = 0) :
    (∫ x : AddCircle L, w x * periodicPrimitive v x) =
      -∫ x : AddCircle L, periodicPrimitive w x * v x := by
  have hibp := integral_mul_periodicSpaceDeriv_eq_neg
    (c1_sm (contDiff_spaceCover_periodicPrimitive hw hmw))
    (c1_sm (contDiff_spaceCover_periodicPrimitive hv hmv))
  rw [periodicSpaceDeriv_periodicPrimitive hw hmw,
    periodicSpaceDeriv_periodicPrimitive hv hmv] at hibp; linarith

/-- Five-component Hamiltonian functional $\mathcal{H}(q)$ of the hyperbolic Kawahara system. -/
def hyperbolicKawaharaHamiltonian (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ) : ℝ :=
  ∫ x : AddCircle L,
    (genKawaharaPotential σ (q 0 x) - q 0 x * q 4 x - (q 1 x) ^ 2 / 2 + q 1 x * q 3 x -
      q 1 x * periodicPrimitive (q 4) x - (q 2 x) ^ 2 / 2 + q 2 x * periodicPrimitive (q 3) x)
theorem hyperbolicKawaharaHamiltonian_def (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ) :
    hyperbolicKawaharaHamiltonian σ q = ∫ x : AddCircle L,
      (genKawaharaPotential σ (q 0 x) - q 0 x * q 4 x - (q 1 x) ^ 2 / 2 + q 1 x * q 3 x -
        q 1 x * periodicPrimitive (q 4) x - (q 2 x) ^ 2 / 2 +
        q 2 x * periodicPrimitive (q 3) x) := by rfl
/-- Five-component variational derivative vector $\delta\mathcal{H}(q)$ of $\mathcal{H}(q)$. -/
def hyperbolicKawaharaVarDeriv (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ) (j : Fin 5) :
    AddCircle L → ℝ :=
  match j with
  | 0 => fun x ↦ genKawaharaFlux σ (q 0 x) - q 4 x
  | 1 => fun x ↦ -q 1 x + q 3 x - periodicPrimitive (q 4) x
  | 2 => fun x ↦ -q 2 x + periodicPrimitive (q 3) x
  | 3 => fun x ↦ q 1 x - periodicPrimitive (q 2) x
  | 4 => fun x ↦ -q 0 x + periodicPrimitive (q 1) x
theorem hyperbolicKawaharaVarDeriv_def (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ) :
    hyperbolicKawaharaVarDeriv σ q = fun j ↦ match j with
      | 0 => fun x ↦ genKawaharaFlux σ (q 0 x) - q 4 x
      | 1 => fun x ↦ -q 1 x + q 3 x - periodicPrimitive (q 4) x
      | 2 => fun x ↦ -q 2 x + periodicPrimitive (q 3) x
      | 3 => fun x ↦ q 1 x - periodicPrimitive (q 2) x
      | 4 => fun x ↦ -q 0 x + periodicPrimitive (q 1) x := by rfl
@[simp] theorem hyperbolicKawaharaVarDeriv_zero (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ)
    (x : AddCircle L) : hyperbolicKawaharaVarDeriv σ q 0 x = genKawaharaFlux σ (q 0 x) - q 4 x := by
  rfl
@[simp] theorem hyperbolicKawaharaVarDeriv_one (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ)
    (x : AddCircle L) :
    hyperbolicKawaharaVarDeriv σ q 1 x = -q 1 x + q 3 x - periodicPrimitive (q 4) x := by rfl
@[simp] theorem hyperbolicKawaharaVarDeriv_two (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ)
    (x : AddCircle L) :
    hyperbolicKawaharaVarDeriv σ q 2 x = -q 2 x + periodicPrimitive (q 3) x := by rfl
@[simp] theorem hyperbolicKawaharaVarDeriv_three (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ)
    (x : AddCircle L) :
    hyperbolicKawaharaVarDeriv σ q 3 x = q 1 x - periodicPrimitive (q 2) x := by rfl
@[simp] theorem hyperbolicKawaharaVarDeriv_four (σ : ℝ) (q : Fin 5 → AddCircle L → ℝ)
    (x : AddCircle L) :
    hyperbolicKawaharaVarDeriv σ q 4 x = -q 0 x + periodicPrimitive (q 1) x := by rfl

private lemma c1_varDeriv (σ : ℝ) {q : Fin 5 → AddCircle L → ℝ}
    (hq : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (spaceCover (q j)))
    (hmq : ∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, q j x = 0) :
    ∀ j : Fin 5, ContDiff ℝ 1 (spaceCover (hyperbolicKawaharaVarDeriv σ q j)) := by
  have hP1 := fun i hi ↦ c1_sm (contDiff_spaceCover_periodicPrimitive (hq i) (hmq i hi))
  have hq1 := fun i ↦ c1_sm (hq i); refine fin5_cases ?_ ?_ ?_ ?_ ?_
  · exact (show spaceCover (hyperbolicKawaharaVarDeriv σ q 0) = fun y ↦ genKawaharaFlux σ
      (spaceCover (q 0) y) - spaceCover (q 4) y from funext fun _ ↦ by simp [spaceCover_apply]) ▸
      (c1_sm ((contDiff_genKawaharaFlux σ).comp (hq 0))).sub (hq1 4)
  · exact (show spaceCover (hyperbolicKawaharaVarDeriv σ q 1) = fun y ↦ -spaceCover (q 1) y +
      spaceCover (q 3) y - spaceCover (periodicPrimitive (q 4)) y from funext fun _ ↦ by
      simp [spaceCover_apply]) ▸ ((hq1 1).neg.add (hq1 3)).sub (hP1 4 (by decide))
  · exact (show spaceCover (hyperbolicKawaharaVarDeriv σ q 2) = fun y ↦ -spaceCover (q 2) y +
      spaceCover (periodicPrimitive (q 3)) y from funext fun _ ↦ by simp [spaceCover_apply]) ▸
      (hq1 2).neg.add (hP1 3 (by decide))
  · exact (show spaceCover (hyperbolicKawaharaVarDeriv σ q 3) = fun y ↦ spaceCover (q 1) y -
      spaceCover (periodicPrimitive (q 2)) y from funext fun _ ↦ by simp [spaceCover_apply]) ▸
      (hq1 1).sub (hP1 2 (by decide))
  · exact (show spaceCover (hyperbolicKawaharaVarDeriv σ q 4) = fun y ↦ -spaceCover (q 0) y +
      spaceCover (periodicPrimitive (q 1)) y from funext fun _ ↦ by simp [spaceCover_apply]) ▸
      (hq1 0).neg.add (hP1 1 (by decide))
private lemma hd_int_pFn {v : ℝ → AddCircle L → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ v z.1 z.2)) :
    ∃ P : ℝ → ℝ → ℝ, Continuous (Function.uncurry P) ∧
      (∀ t, ∀ y ∈ Set.uIoc 0 L, P t y = periodicPrimitive (v t) (y : AddCircle L)) ∧
      (∀ t, ∀ y ∈ Set.uIoc 0 L, HasDerivAt (fun s ↦ P s y)
        (periodicPrimitive (periodicTimeDeriv v t) (y : AddCircle L)) t) := by
  let F (w : ℝ → AddCircle L → ℝ) (t y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, spaceCover (w t) s
  have cF : ∀ w : ℝ → AddCircle L → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ w z.1 z.2) →
      Continuous (Function.uncurry (F w)) := fun w hw ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z : ℝ × ℝ ↦ fun s ↦ spaceCover (w z.1) s)
      ((hw.comp (contDiff_fst.fst.prodMk contDiff_snd)).continuous.congr fun ⟨⟨_, _⟩, _⟩ ↦ by
        simp [spaceCover_apply]) continuous_snd
  have cFv := cF v hv; have cFvt := cF _ (dt_sm hv)
  let C : ℝ → ℝ := fun t ↦ (1 / L) * ∫ z in (0 : ℝ)..L, F v t z
  have cC : Continuous C := continuous_const.mul <|
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cFv 0 L
  have hdF : ∀ t y, HasDerivAt (fun s ↦ F v s y) (F (periodicTimeDeriv v) t y) t := fun t y ↦
    hd_int0 (fun s r ↦ spaceCover (v s) r) (fun s r ↦ spaceCover (periodicTimeDeriv v s) r) t
      (fun s ↦ (sl_sm hv s).continuous)
      ((dt_sm hv).continuous.congr fun ⟨_, _⟩ ↦ by rw [Function.uncurry, spaceCover_apply])
      fun s r _ ↦ by simpa only [spaceCover_apply] using hd_tpt hv s (r : AddCircle L)
  have hdC : ∀ t, HasDerivAt C ((1 / L) * ∫ z in (0 : ℝ)..L, F (periodicTimeDeriv v) t z) t :=
    fun t ↦ (hd_int0 (F v) (F (periodicTimeDeriv v)) t
      (fun s ↦ cFv.comp (continuous_const.prodMk continuous_id)) cFvt fun s z _ ↦ hdF s z)
      |>.const_mul (1 / L)
  exact ⟨fun t y ↦ F v t y - C t, cFv.sub (cC.comp continuous_fst),
    fun t y hy ↦ by rw [prim_eq_on_Ioc _ hy],
    fun t y hy ↦ ((hdF t y).sub (hdC t)).congr_deriv (prim_eq_on_Ioc _ hy).symm⟩
private lemma int_rawPrim_bound (z : AddCircle L → ℝ) (hz : Continuous (spaceCover z)) :
    Integrable (rawPrim z) volume ∧
      ∀ g : AddCircle L → ℝ, Continuous g →
        Integrable (fun x : AddCircle L ↦ g x * periodicPrimitive z x) volume := by
  have hL : 0 < L := Fact.out
  let F : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, spaceCover z s
  have hFc : Continuous F := intervalIntegral.continuous_primitive
    (fun a b ↦ hz.intervalIntegrable a b) 0
  have hmeas : Measurable (rawPrim z) :=
    (hFc.measurable.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIoc L 0).measurable
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hFc.continuousOn : ContinuousOn F (Icc 0 L))
  have hbd : ∀ x : AddCircle L, ‖rawPrim z x‖ ≤ M := fun x ↦ by
    let y := AddCircle.equivIoc L 0 x
    have hy : (y : ℝ) ∈ Icc 0 L := ⟨y.2.1.le, by linarith [y.2.2]⟩
    change ‖F y‖ ≤ M
    exact hM y hy
  have hi_raw : Integrable (rawPrim z) volume :=
    Integrable.of_bound hmeas.aestronglyMeasurable M (.of_forall hbd)
  refine ⟨hi_raw, fun g hg ↦ ?_⟩
  have hi_p : Integrable (periodicPrimitive z) volume := hi_raw.sub (integrable_const _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hi_p.bdd_mul hg.aestronglyMeasurable (.of_forall fun x ↦ hC x (mem_univ x))
private lemma hd_pair_prim {u v : ℝ → AddCircle L → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ v z.1 z.2)) :
    (∀ s, Integrable (fun x : AddCircle L ↦ u s x * periodicPrimitive (v s) x) volume) ∧
    ∀ s₀, HasDerivAt (fun s ↦ ∫ x : AddCircle L, u s x * periodicPrimitive (v s) x)
      ((∫ x, periodicTimeDeriv u s₀ x * periodicPrimitive (v s₀) x) +
        ∫ x, u s₀ x * periodicPrimitive (periodicTimeDeriv v s₀) x) s₀ := by
  obtain ⟨P, cP, hPe, hdP⟩ := hd_int_pFn hv; obtain ⟨Pt, cPt, hPte, -⟩ := hd_int_pFn (dt_sm hv)
  have cU : Continuous (fun z : ℝ × ℝ ↦ u z.1 z.2) := hu.continuous
  have cdU : Continuous (fun z : ℝ × ℝ ↦ periodicTimeDeriv u z.1 z.2) := (dt_sm hu).continuous
  have hInt : ∀ (w z : AddCircle L → ℝ) (Pr : ℝ → ℝ),
      (∀ y ∈ Set.uIoc 0 L, Pr y = periodicPrimitive z (y : AddCircle L)) →
      (∫ y in (0 : ℝ)..L, w (y : AddCircle L) * Pr y) =
        ∫ x : AddCircle L, w x * periodicPrimitive z x := fun w z Pr hPr ↦ by
    have hL : 0 < L := Fact.out
    have hcongr : (∫ y in (0 : ℝ)..L, w (y : AddCircle L) * Pr y) =
        ∫ y in (0 : ℝ)..L, w (y : AddCircle L) * periodicPrimitive z (y : AddCircle L) := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [hPr y (Set.uIoc_of_le hL.le ▸ hy)]
    rw [hcongr]
    simpa only [zero_add] using
      AddCircle.intervalIntegral_preimage L 0 (fun x ↦ w x * periodicPrimitive z x)
  refine ⟨fun s ↦ (int_rawPrim_bound (v s) (sl_sm hv s).continuous).2 (u s)
      (cont_cov (sl_sm hu s).continuous), fun s₀ ↦ ?_⟩
  rw [show (fun s ↦ ∫ x : AddCircle L, u s x * periodicPrimitive (v s) x) = fun s ↦
      ∫ y in (0 : ℝ)..L, u s (y : AddCircle L) * P s y from
    funext fun s ↦ (hInt (u s) (v s) (P s) (hPe s)).symm]
  refine (hd_int0 (fun s y ↦ u s (y : AddCircle L) * P s y)
    (fun s y ↦ periodicTimeDeriv u s (y : AddCircle L) * P s y + u s (y : AddCircle L) * Pt s y)
    s₀ (fun s ↦ (cU.mul cP).comp (continuous_const.prodMk continuous_id))
    ((cdU.mul cP).add (cU.mul cPt)) fun s y hy ↦
      ((hd_tpt hu s (y : AddCircle L)).mul (hdP s y hy)).congr_deriv
        (hPte s y hy ▸ rfl)).congr_deriv ?_
  have hL1 : IntervalIntegrable (fun y : ℝ ↦ periodicTimeDeriv u s₀ (y : AddCircle L) * P s₀ y)
      volume 0 L :=
    ((cdU.mul cP).comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ ↦ (s₀, y)))).intervalIntegrable
      0 L
  have hL2 : IntervalIntegrable (fun y : ℝ ↦ u s₀ (y : AddCircle L) * Pt s₀ y) volume 0 L :=
    ((cU.mul cPt).comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ ↦ (s₀, y)))).intervalIntegrable
      0 L
  rw [intervalIntegral.integral_add hL1 hL2, hInt _ _ _ (hPe s₀), hInt _ _ _ (hPte s₀)]
private lemma hd_ham_curve (σ : ℝ) {Q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hQ : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ Q j z.1 z.2)) :
    Continuous (fun s ↦ hyperbolicKawaharaHamiltonian σ (fun j ↦ Q j s)) ∧
    ∀ s₀ : ℝ, (∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, Q j s₀ x = 0) →
      (∫ x : AddCircle L, periodicTimeDeriv (Q 3) s₀ x = 0) →
      (∫ x : AddCircle L, periodicTimeDeriv (Q 4) s₀ x = 0) →
      HasDerivAt (fun s ↦ hyperbolicKawaharaHamiltonian σ (fun j ↦ Q j s))
        (∑ j : Fin 5, ∫ x : AddCircle L,
          hyperbolicKawaharaVarDeriv σ (fun j ↦ Q j s₀) j x * periodicTimeDeriv (Q j) s₀ x) s₀ := by
  let aFn : ℝ → AddCircle L → ℝ := fun s x ↦ genKawaharaPotential σ (Q 0 s x) -
    Q 0 s x * Q 4 s x - (Q 1 s x) ^ 2 / 2 + Q 1 s x * Q 3 s x - (Q 2 s x) ^ 2 / 2
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ aFn z.1 z.2) :=
    (((((contDiff_genKawaharaPotential σ).comp (hQ 0)).sub ((hQ 0).mul (hQ 4))).sub
      (((hQ 1).pow 2).div_const 2)).add ((hQ 1).mul (hQ 3))).sub (((hQ 2).pow 2).div_const 2)
  obtain ⟨i14, hd14⟩ := hd_pair_prim (hQ 1) (hQ 4); obtain ⟨i23, hd23⟩ := hd_pair_prim (hQ 2) (hQ 3)
  have hsp : (fun s ↦ hyperbolicKawaharaHamiltonian σ (fun j ↦ Q j s)) = fun s ↦
      (∫ x, aFn s x) - (∫ x, Q 1 s x * periodicPrimitive (Q 4 s) x) +
        (∫ x, Q 2 s x * periodicPrimitive (Q 3 s) x) := funext fun s ↦ by
    have iA := int_c (cont_cov (sl_sm hA s).continuous); rw [hyperbolicKawaharaHamiltonian_def]
    rw [integral_congr_ae (.of_forall fun _ ↦ show _ =
        (aFn s _ - Q 1 s _ * periodicPrimitive (Q 4 s) _) +
          Q 2 s _ * periodicPrimitive (Q 3 s) _ by dsimp [aFn]; ring)]
    have h1 := MeasureTheory.integral_sub iA (i14 s)
    have h2 := MeasureTheory.integral_add (iA.sub (i14 s)) (i23 s)
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2
    linarith [h1, h2]
  have hd_any := fun s₀ ↦ (((hd_sp_int hA s₀).sub (hd14 s₀)).add (hd23 s₀))
  refine ⟨hsp ▸ continuous_iff_continuousAt.mpr fun s ↦ (hd_any s).continuousAt,
    fun s₀ hmq hm3 hm4 ↦ ?_⟩
  rw [hsp]; refine (hd_any s₀).congr_deriv ?_
  have hqs := fun j ↦ sl_sm (hQ j) s₀; have hδs := fun j ↦ sl_sm (dt_sm (hQ j)) s₀
  have cδ := fun j ↦ cont_cov (hδs j).continuous
  have cPq := fun j hj ↦
    cont_cov (contDiff_spaceCover_periodicPrimitive (hqs j) (hmq j hj)).continuous
  rw [integral_mul_periodicPrimitive_eq_neg (hqs 1) (hδs 4) (hmq 1 (by decide)) hm4,
    integral_mul_periodicPrimitive_eq_neg (hqs 2) (hδs 3) (hmq 2 (by decide)) hm3]
  have i1 := int_c ((cδ 1).mul (cPq 4 (by decide)))
  have i2 := int_c ((cPq 1 (by decide)).mul (cδ 4))
  have i3 := int_c ((cδ 2).mul (cPq 3 (by decide)))
  have i4 := int_c ((cPq 2 (by decide)).mul (cδ 3))
  have ia := int_c (cont_cov (sl_sm (dt_sm hA) s₀).continuous)
  have hcomb : (∫ x, periodicTimeDeriv aFn s₀ x) - ((∫ x, periodicTimeDeriv (Q 1) s₀ x *
        periodicPrimitive (Q 4 s₀) x) + -∫ x, periodicPrimitive (Q 1 s₀) x *
        periodicTimeDeriv (Q 4) s₀ x) + ((∫ x, periodicTimeDeriv (Q 2) s₀ x *
        periodicPrimitive (Q 3 s₀) x) + -∫ x, periodicPrimitive (Q 2 s₀) x *
        periodicTimeDeriv (Q 3) s₀ x) = ∫ x, (periodicTimeDeriv aFn s₀ x -
        (periodicTimeDeriv (Q 1) s₀ x * periodicPrimitive (Q 4 s₀) x -
          periodicPrimitive (Q 1 s₀) x * periodicTimeDeriv (Q 4) s₀ x) +
        (periodicTimeDeriv (Q 2) s₀ x * periodicPrimitive (Q 3 s₀) x -
          periodicPrimitive (Q 2 s₀) x * periodicTimeDeriv (Q 3) s₀ x)) := by
    have h1 := MeasureTheory.integral_sub i1 i2
    have h2 := MeasureTheory.integral_sub i3 i4
    have h3 := MeasureTheory.integral_sub ia (i1.sub i2)
    have h4 := MeasureTheory.integral_add (ia.sub (i1.sub i2)) (i3.sub i4)
    simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 h4
    linarith [h1, h2, h3, h4]
  rw [hcomb, ← MeasureTheory.integral_finsetSum (f := fun j x ↦
      hyperbolicKawaharaVarDeriv σ (fun i ↦ Q i s₀) j x * periodicTimeDeriv (Q j) s₀ x) _
      (fun j _ ↦ int_c ((cont_cov (c1_varDeriv σ hqs hmq j).continuous).mul (cδ j)))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hqd := fun j ↦ hd_tpt (hQ j) s₀ (y : AddCircle L)
  have hap : periodicTimeDeriv aFn s₀ (y : AddCircle L) =
      genKawaharaFlux σ (Q 0 s₀ y) * periodicTimeDeriv (Q 0) s₀ y -
        (periodicTimeDeriv (Q 0) s₀ y * Q 4 s₀ y + Q 0 s₀ y * periodicTimeDeriv (Q 4) s₀ y) -
        2 * Q 1 s₀ y ^ (2 - 1) * periodicTimeDeriv (Q 1) s₀ y / 2 +
        (periodicTimeDeriv (Q 1) s₀ y * Q 3 s₀ y + Q 1 s₀ y * periodicTimeDeriv (Q 3) s₀ y) -
        2 * Q 2 s₀ y ^ (2 - 1) * periodicTimeDeriv (Q 2) s₀ y / 2 := by
    rw [periodicTimeDeriv_apply]
    exact (((((((hasDerivAt_genKawaharaPotential σ (Q 0 s₀ y)).comp s₀ (hqd 0)).sub
      ((hqd 0).mul (hqd 4))).sub (((hqd 1).pow 2).div_const 2)).add ((hqd 1).mul (hqd 3))).sub
      (((hqd 2).pow 2).div_const 2))).deriv
  dsimp only; rw [hap, Fin.sum_univ_five]
  simp only [hyperbolicKawaharaVarDeriv_zero, hyperbolicKawaharaVarDeriv_one,
    hyperbolicKawaharaVarDeriv_two, hyperbolicKawaharaVarDeriv_three,
    hyperbolicKawaharaVarDeriv_four]; ring

/-- Directional Gateaux variational derivative of `hyperbolicKawaharaHamiltonian` on smooth
periodic states with mean-zero $q_1, q_2, q_3, q_4$ and $\delta q_3, \delta q_4$. -/
theorem hasDerivAt_hyperbolicKawaharaHamiltonian (σ : ℝ) {q δq : Fin 5 → AddCircle L → ℝ}
    (hq : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (spaceCover (q j)))
    (hδq : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (spaceCover (δq j)))
    (hmq : ∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, q j x = 0)
    (hmδ3 : ∫ x : AddCircle L, δq 3 x = 0) (hmδ4 : ∫ x : AddCircle L, δq 4 x = 0) :
    HasDerivAt (fun ε : ℝ ↦ hyperbolicKawaharaHamiltonian σ (q + ε • δq))
      (∑ j : Fin 5, ∫ x : AddCircle L, hyperbolicKawaharaVarDeriv σ q j x * δq j x) 0 := by
  let Q : Fin 5 → ℝ → AddCircle L → ℝ := fun j ε x ↦ q j x + ε * δq j x
  have hQ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ Q j z.1 z.2) := fun j ↦
    (show (fun z : ℝ × ℝ ↦ Q j z.1 z.2) = fun z : ℝ × ℝ ↦ spaceCover (q j) z.2 +
      z.1 * spaceCover (δq j) z.2 from funext fun _ ↦ by simp [Q, spaceCover_apply]) ▸
      ((hq j).comp contDiff_snd).add (contDiff_fst.mul ((hδq j).comp contDiff_snd))
  have hdQ : ∀ j, periodicTimeDeriv (Q j) 0 = δq j := fun j ↦ ext_cov <| funext fun y ↦ by
    simpa only [spaceCover_apply, periodicTimeDeriv_apply] using (hd_lin (q j y) (δq j y) 0).deriv
  have h0 : (fun j ↦ Q j 0) = q := funext fun _ ↦ funext fun _ ↦ by simp [Q]
  have hm0 : ∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, Q j 0 x = 0 := fun j hj ↦ by
    simpa only [show Q j 0 = q j from congrFun h0 j] using hmq j hj
  rw [show (fun ε : ℝ ↦ hyperbolicKawaharaHamiltonian σ (q + ε • δq)) =
    fun ε : ℝ ↦ hyperbolicKawaharaHamiltonian σ (fun j ↦ Q j ε) from funext fun _ ↦ rfl]
  convert (hd_ham_curve σ hQ).2 0 hm0 (by rw [hdQ 3]; exact hmδ3) (by rw [hdQ 4]; exact hmδ4)
    using 2; rw [h0]; simp_rw [hdQ]

/-- Quadratic invariant $\mathcal{I}(q)$ of the hyperbolic generalized Kawahara relaxation. -/
def hyperbolicKawaharaInvariant (τ : ℝ) (q : Fin 5 → AddCircle L → ℝ) : ℝ :=
  ∫ x : AddCircle L, ((1 / 2 : ℝ) * (q 0 x) ^ 2 + (τ / 2) * ∑ i : Fin 4, (q i.succ x) ^ 2)
theorem hyperbolicKawaharaInvariant_def (τ : ℝ) (q : Fin 5 → AddCircle L → ℝ) :
    hyperbolicKawaharaInvariant τ q = ∫ x : AddCircle L,
      ((1 / 2 : ℝ) * (q 0 x) ^ 2 + (τ / 2) * ∑ i : Fin 4, (q i.succ x) ^ 2) := by rfl

private lemma hd_inv_curve (τ : ℝ) {Q : Fin 5 → ℝ → AddCircle L → ℝ}
    (hQ : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ Q j z.1 z.2)) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ hyperbolicKawaharaInvariant τ (fun j ↦ Q j s))
      (∑ j : Fin 5, ∫ x : AddCircle L,
        hyperbolicKawaharaInvariantVarDeriv τ (fun j ↦ Q j s₀) j x *
          periodicTimeDeriv (Q j) s₀ x) s₀ := by
  let dens : ℝ → AddCircle L → ℝ := fun s x ↦ (1 / 2 : ℝ) * (Q 0 s x) ^ 2 +
    (τ / 2) * ((Q 1 s x) ^ 2 + (Q 2 s x) ^ 2 + (Q 3 s x) ^ 2 + (Q 4 s x) ^ 2)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ dens z.1 z.2) :=
    (contDiff_const.mul ((hQ 0).pow 2)).add (contDiff_const.mul
      (((((hQ 1).pow 2).add ((hQ 2).pow 2)).add ((hQ 3).pow 2)).add ((hQ 4).pow 2)))
  rw [show (fun s ↦ hyperbolicKawaharaInvariant τ (fun j ↦ Q j s)) = fun s ↦ ∫ x, dens s x from
    funext fun _ ↦ integral_congr_ae (.of_forall fun _ ↦ by
      dsimp [dens]; rw [Fin.sum_univ_four]; simp only [Fin.succ_zero_eq_one]; rfl)]
  refine (hd_sp_int hsm s₀).congr_deriv ?_
  have cq := fun j ↦ cont_cov (sl_sm (hQ j) s₀).continuous
  have cd := fun j ↦ cont_cov (sl_sm (dt_sm (hQ j)) s₀).continuous
  rw [← MeasureTheory.integral_finsetSum (f := fun j x ↦
      hyperbolicKawaharaInvariantVarDeriv τ (fun i ↦ Q i s₀) j x * periodicTimeDeriv (Q j) s₀ x) _
    (fun j _ ↦ int_c <| by
      by_cases hj : j = 0
      · subst hj; simp only [hyperbolicKawaharaInvariantVarDeriv_zero]; exact (cq 0).mul (cd 0)
      · simp only [hyperbolicKawaharaInvariantVarDeriv, hj, ↓reduceIte]
        exact (continuous_const.mul (cq j)).mul (cd j))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hqd := fun j ↦ hd_tpt (hQ j) s₀ (y : AddCircle L)
  have hdd : HasDerivAt (fun s ↦ dens s (y : AddCircle L))
      (Q 0 s₀ y * periodicTimeDeriv (Q 0) s₀ y + τ * Q 1 s₀ y * periodicTimeDeriv (Q 1) s₀ y +
        τ * Q 2 s₀ y * periodicTimeDeriv (Q 2) s₀ y + τ * Q 3 s₀ y * periodicTimeDeriv (Q 3) s₀ y +
        τ * Q 4 s₀ y * periodicTimeDeriv (Q 4) s₀ y) s₀ :=
    ((((hqd 0).pow 2).const_mul (1 / 2 : ℝ)).add (((((((hqd 1).pow 2).add
      ((hqd 2).pow 2)).add ((hqd 3).pow 2)).add ((hqd 4).pow 2)).const_mul (τ / 2)))).congr_deriv
      (by ring)
  dsimp only; rw [periodicTimeDeriv_apply, hdd.deriv, Fin.sum_univ_five]
  simp [hyperbolicKawaharaInvariantVarDeriv]

/-- Directional Gateaux variational derivative of `hyperbolicKawaharaInvariant` on smooth states. -/
theorem hasDerivAt_hyperbolicKawaharaInvariant (τ : ℝ) {q δq : Fin 5 → AddCircle L → ℝ}
    (hq : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (spaceCover (q j)))
    (hδq : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (spaceCover (δq j))) :
    HasDerivAt (fun ε : ℝ ↦ hyperbolicKawaharaInvariant τ (q + ε • δq))
      (∑ j : Fin 5, ∫ x : AddCircle L,
        hyperbolicKawaharaInvariantVarDeriv τ q j x * δq j x) 0 := by
  let Q : Fin 5 → ℝ → AddCircle L → ℝ := fun j ε x ↦ q j x + ε * δq j x
  have hQ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ Q j z.1 z.2) := fun j ↦
    (show (fun z : ℝ × ℝ ↦ Q j z.1 z.2) = fun z : ℝ × ℝ ↦ spaceCover (q j) z.2 +
      z.1 * spaceCover (δq j) z.2 from funext fun _ ↦ by simp [Q, spaceCover_apply]) ▸
      ((hq j).comp contDiff_snd).add (contDiff_fst.mul ((hδq j).comp contDiff_snd))
  have hdQ : ∀ j, periodicTimeDeriv (Q j) 0 = δq j := fun j ↦ ext_cov <| funext fun y ↦ by
    simpa only [spaceCover_apply, periodicTimeDeriv_apply] using (hd_lin (q j y) (δq j y) 0).deriv
  have h0 : (fun j ↦ Q j 0) = q := funext fun _ ↦ funext fun _ ↦ by simp [Q]
  rw [show (fun ε : ℝ ↦ hyperbolicKawaharaInvariant τ (q + ε • δq)) =
    fun ε : ℝ ↦ hyperbolicKawaharaInvariant τ (fun j ↦ Q j ε) from funext fun _ ↦ rfl]
  convert hd_inv_curve τ hQ 0 using 2; rw [h0]; simp_rw [hdQ]

/-- Skew-symmetry of `repairedHyperbolicSkewOp τ` on `(AddCircle L → ℝ)^5`. -/
theorem sum_integral_mul_repairedHyperbolicSkewOp_eq_neg (τ : ℝ) {w v : Fin 5 → AddCircle L → ℝ}
    (hw : ∀ j : Fin 5, ContDiff ℝ 1 (spaceCover (w j)))
    (hv : ∀ j : Fin 5, ContDiff ℝ 1 (spaceCover (v j))) :
    (∑ j : Fin 5, ∫ x : AddCircle L, w j x * repairedHyperbolicSkewOp τ v j x) =
      -∑ j : Fin 5, ∫ x : AddCircle L, repairedHyperbolicSkewOp τ w j x * v j x := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = 0
  · subst hj
    simpa [repairedHyperbolicSkewOp_zero] using integral_mul_scalarSkewOp_eq_neg (hw 0) (hv 0)
  · simp only [repairedHyperbolicSkewOp, hj, ↓reduceIte, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (fun x ↦ w j x * -(τ⁻¹ * periodicSpaceDeriv (v j) x)) =
          fun x ↦ -τ⁻¹ * (w j x * periodicSpaceDeriv (v j) x) from funext fun _ ↦ by ring,
      show (fun x ↦ -(τ⁻¹ * periodicSpaceDeriv (w j) x) * v j x) =
          fun x ↦ -τ⁻¹ * (periodicSpaceDeriv (w j) x * v j x) from funext fun _ ↦ by ring,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_mul_periodicSpaceDeriv_eq_neg (hw j) (hv j)]; ring

/-- `repairedHyperbolicSkewOp τ` applied to `hyperbolicKawaharaVarDeriv σ q` reproduces
`hyperbolicKawaharaRhs σ τ q` on smooth periodic states with mean-zero $q_1, q_2, q_3, q_4$. -/
theorem repairedHyperbolicSkewOp_varDeriv_eq_rhs (σ τ : ℝ) {q : Fin 5 → AddCircle L → ℝ}
    (hq : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (spaceCover (q j)))
    (hmq : ∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, q j x = 0) :
    repairedHyperbolicSkewOp τ (hyperbolicKawaharaVarDeriv σ q) =
      hyperbolicKawaharaRhs σ τ q := by
  have hq1 := fun j ↦ c1_sm (hq j)
  have hnq1 : ∀ j, ContDiff ℝ 1 (spaceCover (-q j)) := fun j ↦ spaceCover_neg (q j) ▸ (hq1 j).neg
  have hP1 := fun j hj ↦ c1_sm (contDiff_spaceCover_periodicPrimitive (hq j) (hmq j hj))
  have hf0 : ContDiff ℝ 1 (spaceCover (fun x ↦ genKawaharaFlux σ (q 0 x))) :=
    (show spaceCover (fun x ↦ genKawaharaFlux σ (q 0 x)) = fun y ↦ genKawaharaFlux σ
      (spaceCover (q 0) y) from funext fun _ ↦ by simp [spaceCover_apply]) ▸
      c1_sm ((contDiff_genKawaharaFlux σ).comp (hq 0))
  ext j x; revert j; refine fin5_cases ?_ ?_ ?_ ?_ ?_
  · change -periodicSpaceDeriv ((fun y ↦ genKawaharaFlux σ (q 0 y)) - q 4) x = _
    rw [d_sub hf0 (hq1 4)]; simp [hyperbolicKawaharaRhs]; ring
  · change -(τ⁻¹ * periodicSpaceDeriv ((-q 1 + q 3) - periodicPrimitive (q 4)) x) = _
    rw [d_sub (spaceCover_add _ _ ▸ (hnq1 1).add (hq1 3)) (hP1 4 (by decide)), d_add (hnq1 1)
      (hq1 3), d_neg, periodicSpaceDeriv_periodicPrimitive (hq 4) (hmq 4 (by decide))]
    simp [hyperbolicKawaharaRhs]; ring
  · change -(τ⁻¹ * periodicSpaceDeriv (-q 2 + periodicPrimitive (q 3)) x) = _
    rw [d_add (hnq1 2) (hP1 3 (by decide)), d_neg,
      periodicSpaceDeriv_periodicPrimitive (hq 3) (hmq 3 (by decide))]
    simp [hyperbolicKawaharaRhs]; ring
  · change -(τ⁻¹ * periodicSpaceDeriv (q 1 - periodicPrimitive (q 2)) x) = _
    rw [d_sub (hq1 1) (hP1 2 (by decide)),
      periodicSpaceDeriv_periodicPrimitive (hq 2) (hmq 2 (by decide))]
    simp [hyperbolicKawaharaRhs]; ring
  · change -(τ⁻¹ * periodicSpaceDeriv (-q 0 + periodicPrimitive (q 1)) x) = _
    rw [d_add (hnq1 0) (hP1 1 (by decide)), d_neg,
      periodicSpaceDeriv_periodicPrimitive (hq 1) (hmq 1 (by decide))]
    simp [hyperbolicKawaharaRhs]; ring

/-- Auxiliary variables $q_1, q_2, q_3, q_4$ retain zero spatial mean across `[0, T]`. -/
theorem IsSmoothHyperbolicKawaharaOn.integral_aux_eq_zero {T σ τ : ℝ}
    {q : Fin 5 → ℝ → AddCircle L → ℝ} (hq : IsSmoothHyperbolicKawaharaOn L T σ τ q) (hτ : τ ≠ 0)
    (hT : 0 ≤ T) (hinit : ∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, q j 0 x = 0) :
    ∀ t ∈ Icc 0 T, ∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, q j t x = 0 := by
  let m : Fin 5 → ℝ → ℝ := fun j t ↦ ∫ x : AddCircle L, q j t x
  have hqt := fun j t ↦ c1_sm (sl_sm (hq.1 j) t)
  have cq := fun j t ↦ cont_cov (sl_sm (hq.1 j) t).continuous
  have cdt := fun j t ↦ cont_cov (sl_sm (dt_sm (hq.1 j)) t).continuous
  have hdt : ∀ t ∈ Icc 0 T, (∫ x, periodicTimeDeriv (q 1) t x) = τ⁻¹ * m 4 t ∧
      (∫ x, periodicTimeDeriv (q 2) t x) = -τ⁻¹ * m 3 t ∧
      (∫ x, periodicTimeDeriv (q 3) t x) = τ⁻¹ * m 2 t ∧
      (∫ x, periodicTimeDeriv (q 4) t x) = -τ⁻¹ * m 1 t := fun t ht ↦ by
    have eqc := fun j (c : ℝ) k (w : AddCircle L → ℝ) (hw : ContDiff ℝ 1 (spaceCover w))
        (h : ∀ x, periodicTimeDeriv (q j) t x - c * q k t x = periodicSpaceDeriv w x) ↦
      (eq_int_c (periodicTimeDeriv (q j) t) (fun x ↦ c * q k t x) (cdt j t)
        (continuous_const.mul (cq k t)) (funext h ▸ integral_periodicSpaceDeriv_eq_zero hw)).trans
        (MeasureTheory.integral_const_mul _ _)
    have cs := fun (c : ℝ) (w : AddCircle L → ℝ) (hw : ContDiff ℝ 1 (spaceCover w)) ↦
      (show spaceCover (c • w) = fun y ↦ c * spaceCover w y from
        funext fun _ ↦ by simp [spaceCover_apply]) ▸ hw.const_smul c
    refine ⟨eqc 1 τ⁻¹ 4 (τ⁻¹ • (q 1 t - q 3 t)) (cs τ⁻¹ _ (spaceCover_sub _ _ ▸
        (hqt 1 t).sub (hqt 3 t))) fun x ↦ ?_,
      eqc 2 (-τ⁻¹) 3 (τ⁻¹ • q 2 t) (cs τ⁻¹ _ (hqt 2 t)) fun x ↦ ?_,
      eqc 3 τ⁻¹ 2 ((-τ⁻¹) • q 1 t) (cs (-τ⁻¹) _ (hqt 1 t)) fun x ↦ ?_,
      eqc 4 (-τ⁻¹) 1 (τ⁻¹ • q 0 t) (cs τ⁻¹ _ (hqt 0 t)) fun x ↦ ?_⟩
    · rw [hq.dt_eq_rhs hτ ht 1 x, d_smul, Pi.smul_apply, d_sub (hqt 1 t) (hqt 3 t)]
      simp [hyperbolicKawaharaRhs]; ring
    · rw [hq.dt_eq_rhs hτ ht 2 x, d_smul]; simp [hyperbolicKawaharaRhs]; ring
    · rw [hq.dt_eq_rhs hτ ht 3 x, d_smul]; simp [hyperbolicKawaharaRhs]; ring
    · rw [hq.dt_eq_rhs hτ ht 4 x, d_smul]; simp [hyperbolicKawaharaRhs]; ring
  have pair0 : ∀ i k : Fin 5, (∀ s ∈ Icc 0 T, HasDerivAt (fun r ↦ (m i r) ^ 2 + (m k r) ^ 2) 0 s) →
      i ≠ 0 → k ≠ 0 → ∀ t ∈ Icc 0 T, (m i t) ^ 2 + (m k t) ^ 2 = 0 := fun i k hd hi hk t ht ↦ by
    simpa [m, hinit i hi, hinit k hk] using eq_of_hd0 hT
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hd s (Ioo_subset_Icc_self hs)) ht
  have z14 := pair0 1 4 (fun s hs ↦ by
    obtain ⟨e1, _, _, e4⟩ := hdt s hs
    exact (((hd_sp_int (hq.1 1) s).congr_deriv e1).pow 2 |>.add
      (((hd_sp_int (hq.1 4) s).congr_deriv e4).pow 2)).congr_deriv (by ring))
    (by decide) (by decide)
  have z23 := pair0 2 3 (fun s hs ↦ by
    obtain ⟨_, e2, e3, _⟩ := hdt s hs
    exact (((hd_sp_int (hq.1 2) s).congr_deriv e2).pow 2 |>.add
      (((hd_sp_int (hq.1 3) s).congr_deriv e3).pow 2)).congr_deriv (by ring))
    (by decide) (by decide)
  intro t ht; refine fin5_cases (fun hj ↦ absurd rfl hj) ?_ ?_ ?_ ?_
  · intro _; exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (m 1 t), sq_nonneg (m 4 t), z14 t ht])
  · intro _; exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (m 2 t), sq_nonneg (m 3 t), z23 t ht])
  · intro _; exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (m 2 t), sq_nonneg (m 3 t), z23 t ht])
  · intro _; exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (m 1 t), sq_nonneg (m 4 t), z14 t ht])

/-- Conservation of `hyperbolicKawaharaInvariant τ` on `[0, T]` along smooth periodic solutions. -/
theorem IsSmoothHyperbolicKawaharaOn.hyperbolicKawaharaInvariant_eq_init {T σ τ : ℝ}
    {q : Fin 5 → ℝ → AddCircle L → ℝ} (hq : IsSmoothHyperbolicKawaharaOn L T σ τ q) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, hyperbolicKawaharaInvariant τ (fun j ↦ q j t) =
      hyperbolicKawaharaInvariant τ (fun j ↦ q j 0) := by
  have hzd : ∀ t₀ ∈ Icc 0 T,
      HasDerivAt (fun s ↦ hyperbolicKawaharaInvariant τ (fun j ↦ q j s)) 0 t₀ := fun t₀ ht₀ ↦ by
    refine (hd_inv_curve τ hq.1 t₀).congr_deriv ?_
    have cq := fun j ↦ cont_cov (sl_sm (hq.1 j) t₀).continuous
    have cd := fun j ↦ cont_cov (sl_sm (dt_sm (hq.1 j)) t₀).continuous
    rw [← MeasureTheory.integral_finsetSum (f := fun j x ↦
        hyperbolicKawaharaInvariantVarDeriv τ (fun i ↦ q i t₀) j x * periodicTimeDeriv (q j) t₀ x) _
      (fun j _ ↦ int_c <| by
        by_cases hj : j = 0
        · subst hj; simp only [hyperbolicKawaharaInvariantVarDeriv_zero]; exact (cq 0).mul (cd 0)
        · simp only [hyperbolicKawaharaInvariantVarDeriv, hj, ↓reduceIte]
          exact (continuous_const.mul (cq j)).mul (cd j))]
    let G : AddCircle L → ℝ := fun x ↦
      -(q 0 t₀ x * genKawaharaFlux σ (q 0 t₀ x) - genKawaharaPotential σ (q 0 t₀ x)) +
        q 0 t₀ x * q 4 t₀ x + (1 / 2 : ℝ) * (q 1 t₀ x) ^ 2 + (1 / 2 : ℝ) * (q 2 t₀ x) ^ 2 -
        q 1 t₀ x * q 3 t₀ x
    have hqt₀ := fun j ↦ sl_sm (hq.1 j) t₀
    have hGc : spaceCover G = fun y : ℝ ↦ -(spaceCover (q 0 t₀) y * genKawaharaFlux σ
        (spaceCover (q 0 t₀) y) - genKawaharaPotential σ (spaceCover (q 0 t₀) y)) +
        spaceCover (q 0 t₀) y * spaceCover (q 4 t₀) y + (1 / 2 : ℝ) * (spaceCover (q 1 t₀) y) ^ 2 +
        (1 / 2 : ℝ) * (spaceCover (q 2 t₀) y) ^ 2 - spaceCover (q 1 t₀) y * spaceCover (q 3 t₀) y :=
      funext fun _ ↦ by simp [G]
    have hG1 : ContDiff ℝ 1 (spaceCover G) := by
      have hf := contDiff_genKawaharaFlux σ (n := (⊤ : ℕ∞))
      have hF := contDiff_genKawaharaPotential σ
      have c0 := hqt₀ 0; have c1 := hqt₀ 1; have c2 := hqt₀ 2; have c3 := hqt₀ 3; have c4 := hqt₀ 4
      rw [hGc]; exact c1_sm (by fun_prop)
    rw [show (fun x ↦ ∑ j : Fin 5, hyperbolicKawaharaInvariantVarDeriv τ (fun i ↦ q i t₀) j x *
          periodicTimeDeriv (q j) t₀ x) = periodicSpaceDeriv G from by
      ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hdq := fun j ↦ hd_id 0 (hqt₀ j) y
      have hdf := (hasDerivAt_genKawaharaFlux σ (q 0 t₀ y)).comp_of_eq y (hdq 0) (by simp)
      have hdF := (hasDerivAt_genKawaharaPotential σ (q 0 t₀ y)).comp_of_eq y (hdq 0) (by simp)
      have hdG : HasDerivAt (spaceCover G)
          (-(periodicSpaceDeriv (q 0 t₀) y * genKawaharaFlux σ (q 0 t₀ y) + q 0 t₀ y *
            ((σ * q 0 t₀ y + (q 0 t₀ y) ^ 2) * periodicSpaceDeriv (q 0 t₀) y) -
            genKawaharaFlux σ (q 0 t₀ y) * periodicSpaceDeriv (q 0 t₀) y) +
            (periodicSpaceDeriv (q 0 t₀) y * q 4 t₀ y + q 0 t₀ y * periodicSpaceDeriv (q 4 t₀) y) +
            (1 / 2 : ℝ) * (2 * q 1 t₀ y * periodicSpaceDeriv (q 1 t₀) y) +
            (1 / 2 : ℝ) * (2 * q 2 t₀ y * periodicSpaceDeriv (q 2 t₀) y) -
            (periodicSpaceDeriv (q 1 t₀) y * q 3 t₀ y + q 1 t₀ y * periodicSpaceDeriv (q 3 t₀) y))
          y := by
        rw [hGc]; exact (((((((hdq 0).mul hdf).sub hdF).neg.add ((hdq 0).mul (hdq 4))).add
          (((hdq 1).pow 2).const_mul (1 / 2 : ℝ))).add (((hdq 2).pow 2).const_mul (1 / 2 : ℝ))).sub
          ((hdq 1).mul (hdq 3))).congr_deriv (by simp [spaceCover_apply])
      rw [Fin.sum_univ_five, periodicSpaceDeriv_coe, hdG.deriv]
      simp only [hyperbolicKawaharaInvariantVarDeriv_zero, Fin.isValue]
      change q 0 t₀ y * periodicTimeDeriv (q 0) t₀ y + τ * q 1 t₀ y * periodicTimeDeriv (q 1) t₀ y +
        τ * q 2 t₀ y * periodicTimeDeriv (q 2) t₀ y + τ * q 3 t₀ y * periodicTimeDeriv (q 3) t₀ y +
        τ * q 4 t₀ y * periodicTimeDeriv (q 4) t₀ y = _
      obtain ⟨e0, e1, e2, e3, e4⟩ := hq.2 t₀ ht₀ y
      rw [show periodicSpaceDeriv (fun z ↦ genKawaharaFlux σ (q 0 t₀ z)) (y : AddCircle L) =
          (σ * q 0 t₀ y + (q 0 t₀ y) ^ 2) * periodicSpaceDeriv (q 0 t₀) y by
        rw [periodicSpaceDeriv_coe, show spaceCover (fun z ↦ genKawaharaFlux σ (q 0 t₀ z)) =
          genKawaharaFlux σ ∘ spaceCover (q 0 t₀) from funext fun _ ↦ by simp]
        exact hdf.deriv] at e0
      rw [show periodicTimeDeriv (q 0) t₀ y = -((σ * q 0 t₀ y + (q 0 t₀ y) ^ 2) *
            periodicSpaceDeriv (q 0 t₀) y) + periodicSpaceDeriv (q 4 t₀) y by linarith [e0],
        show τ * q 1 t₀ y * periodicTimeDeriv (q 1) t₀ y = q 1 t₀ y * (periodicSpaceDeriv (q 1 t₀) y
          - periodicSpaceDeriv (q 3 t₀) y + q 4 t₀ y) by linear_combination q 1 t₀ y * e1,
        show τ * q 2 t₀ y * periodicTimeDeriv (q 2) t₀ y = q 2 t₀ y * (periodicSpaceDeriv (q 2 t₀) y
          - q 3 t₀ y) by linear_combination q 2 t₀ y * e2,
        show τ * q 3 t₀ y * periodicTimeDeriv (q 3) t₀ y = q 3 t₀ y *
          (-periodicSpaceDeriv (q 1 t₀) y + q 2 t₀ y) by linear_combination q 3 t₀ y * e3,
        show τ * q 4 t₀ y * periodicTimeDeriv (q 4) t₀ y = q 4 t₀ y * (periodicSpaceDeriv (q 0 t₀) y
          - q 1 t₀ y) by linear_combination q 4 t₀ y * e4]; ring]
    exact integral_periodicSpaceDeriv_eq_zero hG1
  exact fun t ht ↦ eq_of_hd0 hT (fun s hs ↦ (hzd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hzd s (Ioo_subset_Icc_self hs)) ht

/-- Conservation of `hyperbolicKawaharaHamiltonian σ` on `[0, T]` along smooth periodic solutions
with $\tau \neq 0$ and mean-zero initial auxiliary fields $q_1(0), q_2(0), q_3(0), q_4(0)$. -/
theorem IsSmoothHyperbolicKawaharaOn.hyperbolicKawaharaHamiltonian_eq_init {T σ τ : ℝ}
    {q : Fin 5 → ℝ → AddCircle L → ℝ} (hq : IsSmoothHyperbolicKawaharaOn L T σ τ q) (hτ : τ ≠ 0)
    (hT : 0 ≤ T) (hinit : ∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, q j 0 x = 0) :
    ∀ t ∈ Icc 0 T, hyperbolicKawaharaHamiltonian σ (fun j ↦ q j t) =
      hyperbolicKawaharaHamiltonian σ (fun j ↦ q j 0) := by
  have hm := hq.integral_aux_eq_zero hτ hT hinit; obtain ⟨cH, hdH⟩ := hd_ham_curve σ hq.1
  refine fun t ht ↦ eq_of_hd0 hT cH.continuousOn (fun t₀ ht₀ ↦ ?_) ht
  have ht0 := Ioo_subset_Icc_self ht₀
  have hdm : ∀ j : Fin 5, j ≠ 0 → ∫ x : AddCircle L, periodicTimeDeriv (q j) t₀ x = 0 := fun j hj ↦
    ((hd_sp_int (hq.1 j) t₀).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds ht₀.1 ht₀.2) fun s hs ↦ (hm s (Ioo_subset_Icc_self hs) j hj).symm)).unique
      (hasDerivAt_const t₀ (0 : ℝ))
  refine (hdH t₀ (hm t₀ ht0) (hdm 3 (by decide)) (hdm 4 (by decide))).congr_deriv ?_
  have hqs := fun j ↦ sl_sm (hq.1 j) t₀
  have hdt_eq : (fun j ↦ periodicTimeDeriv (q j) t₀) =
      repairedHyperbolicSkewOp τ (hyperbolicKawaharaVarDeriv σ (fun j ↦ q j t₀)) := by
    rw [repairedHyperbolicSkewOp_varDeriv_eq_rhs σ τ hqs (hm t₀ ht0)]
    ext j x; exact hq.dt_eq_rhs hτ ht0 j x
  simp_rw [congrFun hdt_eq]; have hvc := c1_varDeriv σ hqs (hm t₀ ht0)
  have hss := sum_integral_mul_repairedHyperbolicSkewOp_eq_neg τ hvc hvc
  linarith [show (∑ j : Fin 5, ∫ x,
      repairedHyperbolicSkewOp τ (hyperbolicKawaharaVarDeriv σ (fun i ↦ q i t₀)) j x *
        hyperbolicKawaharaVarDeriv σ (fun i ↦ q i t₀) j x) = ∑ j : Fin 5, ∫ x,
      hyperbolicKawaharaVarDeriv σ (fun i ↦ q i t₀) j x *
        repairedHyperbolicSkewOp τ (hyperbolicKawaharaVarDeriv σ (fun i ↦ q i t₀)) j x from
    Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)]

end PeriodicIntegrals

/-- Smooth $2\pi$-periodic counterexample showing `printedHyperbolicSkewOp` reverses signs in
components $3$ and $4$. -/
theorem printedHyperbolicSkewOp_sign_counterexample (σ : ℝ) :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let s : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift
    let qI : Fin 5 → AddCircle (2 * Real.pi) → ℝ := ![0, 0, 0, s, s]
    let qH : Fin 5 → AddCircle (2 * Real.pi) → ℝ := fun _ ↦ s
    (∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (spaceCover (qI j))) ∧
    (∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (spaceCover (qH j)) ∧
      ∫ x : AddCircle (2 * Real.pi), qH j x = 0) ∧
    printedHyperbolicSkewOp 1 (hyperbolicKawaharaInvariantVarDeriv 1 qI) 3 ≠
      -periodicSpaceDeriv (qI 3) ∧
    printedHyperbolicSkewOp 1 (hyperbolicKawaharaVarDeriv σ qH) 3 ≠
      hyperbolicKawaharaRhs σ 1 qH 3 ∧
    printedHyperbolicSkewOp 1 (hyperbolicKawaharaVarDeriv σ qH) 4 ≠
      hyperbolicKawaharaRhs σ 1 qH 4 := by
  intro hF s qI qH; let x₀ : AddCircle (2 * Real.pi) := (0 : ℝ)
  have hcov : spaceCover s = Real.sin :=
    funext fun x ↦ by rw [spaceCover_apply]; exact Function.Periodic.lift_coe _ x
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (spaceCover s) := hcov ▸ Real.contDiff_sin
  have hmn : ∫ x : AddCircle (2 * Real.pi), s x = 0 := by
    rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 s, zero_add,
      show (fun x : ℝ ↦ s (x : AddCircle (2 * Real.pi))) = Real.sin from
        funext fun x ↦ by simpa only [spaceCover_apply] using congrFun hcov x, integral_sin]; simp
  have hd0 : periodicSpaceDeriv s x₀ = 1 := by
    rw [periodicSpaceDeriv_coe, hcov, Real.deriv_sin, Real.cos_zero]
  have hs0 : s x₀ = 0 := by simpa only [x₀, spaceCover_apply, Real.sin_zero] using congrFun hcov 0
  have hz : ContDiff ℝ (⊤ : ℕ∞) (spaceCover (0 : AddCircle (2 * Real.pi) → ℝ)) :=
    spaceCover_zero ▸ contDiff_const
  have hrep := repairedHyperbolicSkewOp_varDeriv_eq_rhs σ 1 (fun _ ↦ hsm) (fun _ _ ↦ hmn)
  refine ⟨fin5_cases hz hz hz hsm hsm, fun _ ↦ ⟨hsm, hmn⟩, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun h x₀; have hq3 : qI 3 = s := rfl
    change (1 : ℝ)⁻¹ * periodicSpaceDeriv (hyperbolicKawaharaInvariantVarDeriv 1 qI 3) x₀ =
      -periodicSpaceDeriv (qI 3) x₀ at hv
    rw [show hyperbolicKawaharaInvariantVarDeriv 1 qI 3 = s from
      funext fun _ ↦ by simp [hyperbolicKawaharaInvariantVarDeriv, hq3], hq3, hd0] at hv
    norm_num at hv
  · have h1 := congrFun h x₀; have h2 := congrFun (congrFun hrep 3) x₀
    have h3 : hyperbolicKawaharaRhs σ 1 qH 3 x₀ = -1 := by
      change (1 : ℝ)⁻¹ * (-periodicSpaceDeriv s x₀ + s x₀) = -1; rw [hd0, hs0]; norm_num
    have h4 : printedHyperbolicSkewOp 1 (hyperbolicKawaharaVarDeriv σ qH) 3 x₀ =
        -repairedHyperbolicSkewOp 1 (hyperbolicKawaharaVarDeriv σ qH) 3 x₀ := by
      simp [printedHyperbolicSkewOp, repairedHyperbolicSkewOp]
    linarith
  · have h1 := congrFun h x₀; have h2 := congrFun (congrFun hrep 4) x₀
    have h3 : hyperbolicKawaharaRhs σ 1 qH 4 x₀ = 1 := by
      change (1 : ℝ)⁻¹ * (periodicSpaceDeriv s x₀ - s x₀) = 1; rw [hd0, hs0]; norm_num
    have h4 : printedHyperbolicSkewOp 1 (hyperbolicKawaharaVarDeriv σ qH) 4 x₀ =
        -repairedHyperbolicSkewOp 1 (hyperbolicKawaharaVarDeriv σ qH) 4 x₀ := by
      simp [printedHyperbolicSkewOp, repairedHyperbolicSkewOp]
    linarith

end Papers.arxiv_2508_04112
end
