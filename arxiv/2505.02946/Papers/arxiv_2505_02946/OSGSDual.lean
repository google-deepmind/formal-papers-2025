module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheraz Ahmed Khan, Ramon Codina, Hauke
   Gravenkamp, "A variational multiscale approach to goal-oriented error estimation in finite
   element analysis of convection-diffusion-reaction equation problems", arXiv:2505.02946v1,
   https://arxiv.org/abs/2505.02946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02946.BrokenCDROperators

/-!
# Dual Convection-Diffusion-Reaction Problem and OSGS Stabilization

Formalization of Section 3 of Khan, Codina, and Gravenkamp (`arXiv:2505.02946`):

1. **Quantity of interest `Q` and strong dual CDR problem**: linear goal functional
   `Q(v) = \langle q, v \rangle = \int_\Omega q v d\mu`, additive decomposition over measurable
   element partitions, strong adjoint boundary value problem `\mathcal{L}^* z = q` in `\Omega`
   with `z = 0` on `\Gamma`, and pointwise dual residual `\mathcal{R}^* z = q - \mathcal{L}^* z`.
2. **Weak dual formulation, adjoint identity, and Lax–Milgram well-posedness**: dual bilinear
   form `B^*(z, v) = \int_\Omega (k \nabla z \cdot \nabla v - (a \cdot \nabla z) v + s z v) d\mu`,
   continuous bilinear operator `cdrDualFormL`, global adjoint identity `B^*(z, v) = B(v, z)` on
   `H^1_0(\Omega)` for divergence-free convection, unconditional coercivity and unique weak
   solvability, primal–dual reciprocity `Q(u) = L(z)`, strong-to-weak Green's identity, and
   conforming Galerkin dual approximations.
3. **Variational multiscale OSGS stabilization of the dual problem and broken-`C^2` operators**:
   one-sided element-wise Green's identities `B^*_K(z', v_h) = \langle z', \mathcal{L} v_h
   \rangle_K` (`main.tex`, line 373) and `B^*_K(z_h, v') = \langle \mathcal{L}^* z_h, v'
   \rangle_K` (`main.tex`, line 379), dual subgrid-scale approximation `z'_h|_K = \tau_K
   P^\perp(\mathcal{R}^* z_h)|_K`, abstract and broken-`C^2` stabilized dual forms
   `B^*_{\mathrm{stab}}`, `Q_{\mathrm{stab}}`, equivalence when `(L_h^*, L_h)` satisfy
   `IsElementwiseAdjointCDROp` and `IsElementwiseStrongCDROp`, strong-dual consistency, and
   stabilized dual Galerkin orthogonality.
4. **Implicit dual projection system and static condensation**: coupled two-field system for
   `(z_h, \xi_{h,\mathrm{d}}) \in V_h \times W_h` with `\xi_{h,\mathrm{d}} = P_h(q - \mathcal{L}^*
   z_h)` and Schur-complement static condensation
   `(K^* + P^*_\tau (M^*)^{-1} D^*) z_n = Q_\tau + P^*_\tau (M^*)^{-1} Q`.

## Main declarations

* `Papers.arxiv_2505_02946.cdrQoI`, `Papers.arxiv_2505_02946.cdrQoI_eq_setIntegral`,
  `Papers.arxiv_2505_02946.cdrQoI_eq_sum_elemInner`,
  `Papers.arxiv_2505_02946.IsStrongDualCDR`, `Papers.arxiv_2505_02946.cdrDualResidual`.
* `Papers.arxiv_2505_02946.cdrDualForm`, `Papers.arxiv_2505_02946.cdrDualFormL`,
  `Papers.arxiv_2505_02946.cdrDualForm_eq_cdrPrimalForm`,
  `Papers.arxiv_2505_02946.isCoercive_cdrDualFormL_of_poincare`,
  `Papers.arxiv_2505_02946.isCoercive_cdrDualFormL_of_subset_ball`,
  `Papers.arxiv_2505_02946.IsWeakDualCDR`, `Papers.arxiv_2505_02946.weakDualCDR`,
  `Papers.arxiv_2505_02946.existsUnique_isWeakDualCDR`,
  `Papers.arxiv_2505_02946.cdrQoI_eq_cdrForcing_of_isWeak`,
  `Papers.arxiv_2505_02946.cdrDualForm_eq_setIntegral_cdrAdjointOp`,
  `Papers.arxiv_2505_02946.isWeakDualCDR_of_isStrongDualCDR`,
  `Papers.arxiv_2505_02946.IsGalerkinDualCDR`, `Papers.arxiv_2505_02946.galerkinDualCDR`,
  `Papers.arxiv_2505_02946.existsUnique_isGalerkinDualCDR`,
  `Papers.arxiv_2505_02946.cdrDualForm_sub_galerkin_eq_zero`,
  `Papers.arxiv_2505_02946.cdrQoI_eq_cdrForcing_of_isGalerkin`.
* `Papers.arxiv_2505_02946.osgsDualBilinearForm`,
  `Papers.arxiv_2505_02946.osgsDualLinearForm`,
  `Papers.arxiv_2505_02946.IsOSGSDualSolution`,
  `Papers.arxiv_2505_02946.isOSGSDualSolution_iff_bilinear_eq_linear`,
  `Papers.arxiv_2505_02946.osgsDualBilinearForm_eq_linear_of_exact`,
  `Papers.arxiv_2505_02946.osgsDualBilinearForm_sub_eq_zero`,
  `Papers.arxiv_2505_02946.elemCDRDualForm`,
  `Papers.arxiv_2505_02946.elemCDRDualForm_eq_elemInner_cdrStrongOp`,
  `Papers.arxiv_2505_02946.elemCDRDualForm_eq_elemInner_cdrAdjointOp`,
  `Papers.arxiv_2505_02946.sum_elemCDRDualForm_eq_sum_elemInner_cdrStrongOp`,
  `Papers.arxiv_2505_02946.osgsBrokenDualLinearForm`,
  `Papers.arxiv_2505_02946.osgsBrokenDualBilinearForm`,
  `Papers.arxiv_2505_02946.IsBrokenOSGSDualSolution`,
  `Papers.arxiv_2505_02946.isOSGSDualSolution_iff_broken`.
* `Papers.arxiv_2505_02946.IsCoupledOSGSDualSystem`,
  `Papers.arxiv_2505_02946.isOSGSDualSolution_iff_coupled`,
  `Papers.arxiv_2505_02946.isCoupledOSGSDualMatrixSystem_iff_condensed`.

## Source correspondence

* `main.tex`:
  * Section 3.1 (Eqs. (23)–(24)): `cdrQoI`, `IsStrongDualCDR`, `cdrDualResidual`.
  * Section 3.2 (Eq. (26)): `cdrDualForm`, `cdrDualFormL`, `cdrDualForm_eq_cdrPrimalForm`,
    `IsWeakDualCDR`, `existsUnique_isWeakDualCDR`, `IsGalerkinDualCDR`,
    `existsUnique_isGalerkinDualCDR`.
  * Section 3.3 (Eqs. (27)–(32)): `elemCDRDualForm_eq_elemInner_cdrStrongOp`,
    `elemCDRDualForm_eq_elemInner_cdrAdjointOp`, `osgsDualBilinearForm`, `osgsDualLinearForm`,
    `IsOSGSDualSolution`, `osgsBrokenDualBilinearForm`, `osgsBrokenDualLinearForm`,
    `IsBrokenOSGSDualSolution`, `osgsDualBilinearForm_eq_linear_of_exact`,
    `osgsDualBilinearForm_sub_eq_zero`.
  * Section 3.4 (Eqs. (33)–(35)): `IsCoupledOSGSDualSystem`, `isOSGSDualSolution_iff_coupled`,
    `isCoupledOSGSDualMatrixSystem_iff_condensed`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace Laplacian MeasureTheory Matrix Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Matrix Topology

/-! ### 1. Quantity of Interest Functional and Strong Dual CDR Problem -/

section StrongDualAndQoI

variable {ι : Type*} [Fintype ι]

/-- Strong homogeneous Dirichlet boundary value problem for the adjoint CDR operator:
`\mathcal{L}^* z = q` in `\Omega` with `z = 0` on `\Gamma = \partial \Omega`. -/
@[nolint defsWithUnderscore] def IsStrongDualCDR (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (w_q w_z : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ContDiffOn ℝ 2 w_z Omega ∧
    ContinuousOn w_z (closure Omega) ∧
    (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), w_z x = 0) ∧
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), cdrAdjointOp k a s w_z x = w_q x

/-- Definitional unfolding of `IsStrongDualCDR`. -/
theorem isStrongDualCDR_def (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (w_q w_z : EuclideanSpace ℝ ι → ℝ) :
    IsStrongDualCDR Omega k a s w_q w_z ↔
      ContDiffOn ℝ 2 w_z Omega ∧
        ContinuousOn w_z (closure Omega) ∧
        (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), w_z x = 0) ∧
        ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), cdrAdjointOp k a s w_z x = w_q x := by
  rfl

/-- Equivalence between `IsStrongDualCDR` with velocity `a` and `IsStrongPrimalCDR` with
reversed velocity `-a`. -/
theorem isStrongDualCDR_iff_isStrongPrimalCDR_neg (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (w_q w_z : EuclideanSpace ℝ ι → ℝ) :
    IsStrongDualCDR Omega k a s w_q w_z ↔ IsStrongPrimalCDR Omega k (-a) s w_q w_z := by
  simp only [isStrongDualCDR_def, isStrongPrimalCDR_def, cdrAdjointOp_eq_cdrStrongOp_neg]

/-- Pointwise strong dual CDR residual `\mathcal{R}^* z = q - \mathcal{L}^* z`. -/
@[nolint defsWithUnderscore] def cdrDualResidual (q : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  q x - cdrAdjointOp k a s z x

/-- Definitional unfolding of `cdrDualResidual`. -/
theorem cdrDualResidual_def (q : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cdrDualResidual q k a s z x = q x - cdrAdjointOp k a s z x := by
  rfl

/-- Identification of the dual residual with the primal residual under reversed velocity `-a`. -/
@[simp, grind =]
theorem cdrDualResidual_eq_cdrResidual_neg (q : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cdrDualResidual q k a s z x = cdrResidual q k (-a) s z x := by
  rw [cdrDualResidual_def, cdrResidual_def, cdrAdjointOp_eq_cdrStrongOp_neg]

end StrongDualAndQoI

section QuantityOfInterest

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Linear quantity-of-interest functional
`Q(v) = \langle q, v \rangle = \int_\Omega q(x) v(x) d\mu(x)` on `H^1_0(\Omega)`. -/
@[nolint defsWithUnderscore]
def cdrQoI (q : Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
  cdrForcing q

/-- Definitional unfolding of `cdrQoI`. -/
theorem cdrQoI_def (q : Lp ℝ 2 (mu.restrict Omega)) :
    cdrQoI q = cdrForcing q := by
  rfl

/-- Set-integral representation `Q(v) = \int_\Omega q(x) v(x) d\mu(x)`. -/
theorem cdrQoI_eq_setIntegral (q : Lp ℝ 2 (mu.restrict Omega)) (v : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q v =
      ∫ x in Omega, q x * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu :=
  cdrForcing_eq_setIntegral q v

/-- Linearity of `cdrQoI` under subtraction: `Q(u) - Q(v) = Q(u - v)`. -/
theorem cdrQoI_sub (q : Lp ℝ 2 (mu.restrict Omega)) (u v : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q u - cdrQoI q v = cdrQoI q (u - v) :=
  (map_sub (cdrQoI q) u v).symm

/-- Element-wise sum decomposition of `Q(v)` over a measurable partition of `\Omega`. -/
theorem cdrQoI_eq_sum_elemInner {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (q : Lp ℝ 2 (mu.restrict Omega)) (v : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q v =
      ∑ K ∈ mesh, elemInner mu (cell K) q (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)) := by
  have hint : IntegrableOn (fun x ↦ q x * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x)
      Omega mu :=
    (L2.integrable_inner (𝕜 := ℝ) q (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [cdrQoI_eq_setIntegral, ← brokenInner_eq_setIntegral hpart hint, brokenInner_def]

end QuantityOfInterest

/-! ### 2. Weak Dual Formulation, Adjoint Identity, and Lax–Milgram Solvability -/

section WeakDualFormulation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

omit [DecidableEq ι] in
private lemma ha_neg_bound_of {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta : ℝ}
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖(-a) x‖ ≤ beta := fun x hx ↦ by
  rw [Pi.neg_apply, norm_neg]
  exact ha_bound x hx

/-- Weak dual CDR bilinear form
`B^*(z, v) = \int_\Omega (k \nabla z \cdot \nabla v - (a \cdot \nabla z) v + s z v) d\mu` on
`H^1_0(\Omega)`. -/
@[nolint defsWithUnderscore]
def cdrDualForm (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z v : TauCeti.W1p0 mu Omega 2) : ℝ :=
  cdrPrimalForm k (-a) s z v

/-- Definitional unfolding of `cdrDualForm`. -/
theorem cdrDualForm_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s z v = cdrPrimalForm k (-a) s z v := by
  rfl

/-- Explicit set-integral formula for `B^*(z, v)` on `H^1_0(\Omega)`. -/
theorem cdrDualForm_eq_setIntegral (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s z v = ∫ x in Omega,
      (k * ⟪TauCeti.W1p.gradient (z : TauCeti.W1p mu Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ -
        ⟪a x, TauCeti.W1p.gradient (z : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        s * TauCeti.W1p.value (z : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu := by
  rw [cdrDualForm_def, cdrPrimalForm_eq_setIntegral]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.neg_apply, inner_neg_left]
  ring

/-- Continuous bilinear form `cdrDualFormL : H^1_0(\Omega) →L[ℝ] StrongDual ℝ (H^1_0(\Omega))`
associated with `B^*`. -/
@[nolint defsWithUnderscore]
def cdrDualFormL (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
  cdrPrimalFormL k s ha_meas.neg (beta := beta) fun x hx ↦ by
    rw [Pi.neg_apply, norm_neg]
    exact ha_bound x hx

/-- Definitional unfolding of `cdrDualFormL`. -/
theorem cdrDualFormL_def (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    cdrDualFormL k s ha_meas ha_bound =
      cdrPrimalFormL k s ha_meas.neg (beta := beta) (fun x hx ↦ by
        rw [Pi.neg_apply, norm_neg]
        exact ha_bound x hx) := by
  rfl

/-- Evaluation identity for `cdrDualFormL`. -/
@[simp, grind =]
theorem cdrDualFormL_apply (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (z v : TauCeti.W1p0 mu Omega 2) :
    cdrDualFormL k s ha_meas ha_bound z v = cdrDualForm k a s z v := by
  rw [cdrDualFormL_def, cdrDualForm_def, cdrPrimalFormL_apply]

/-- **Global adjoint identity `B^*(z, v) = B(v, z)` on `H^1_0(\Omega)`**: when `a` is
essentially bounded and weakly divergence-free on `\Omega`, `cdrDualForm k a s z v =
cdrPrimalForm k a s v z` for all `z, v \in H^1_0(\Omega)`. -/
theorem cdrDualForm_eq_cdrPrimalForm (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (z v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s z v = cdrPrimalForm k a s v z :=
  cdrPrimalForm_neg_swap k s ha_meas ha_bound hdiv v z

/-- Diagonal energy identity for `cdrDualForm` with divergence-free convection:
`B^*(v, v) = k \|\nabla v\|_{L^2(\Omega)}^2 + s \|v\|_{L^2(\Omega)}^2`. -/
theorem cdrDualForm_self_eq_of_isWeakDivFreeOn (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s v v =
      k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 :=
  cdrPrimalForm_self_eq_of_isWeakDivFreeOn k s ha_meas.neg
    (ha_neg_bound_of ha_bound) hdiv.neg v

/-- **Unconditional coercivity of `cdrDualFormL` under Poincaré inequality**: for any `k > 0`,
`s \ge 0`, and bounded weakly divergence-free velocity `a`, `cdrDualFormL` is coercive on
`H^1_0(\Omega)` with constant `k / (P^2 + 1)`. -/
theorem isCoercive_cdrDualFormL_of_poincare {k s P : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    (hpoincare : ∀ v : TauCeti.W1p0 mu Omega 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ≤
        P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖) :
    IsCoercive (cdrDualFormL k s ha_meas ha_bound) := by
  rw [cdrDualFormL_def]
  exact isCoercive_cdrPrimalFormL_of_poincare hk hs ha_meas.neg
    (ha_neg_bound_of ha_bound) hdiv.neg hpoincare

/-- Coercivity of `cdrDualFormL` on any ball-contained Euclidean domain (with Lebesgue measure)
for any `k > 0`, `s \ge 0`, and bounded weakly divergence-free velocity `a`. -/
theorem isCoercive_cdrDualFormL_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R k s : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    (hk : 0 < k) (hs : 0 ≤ s)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (ha_meas : AEStronglyMeasurable a (volume.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn volume Omega a) :
    IsCoercive (cdrDualFormL (mu := volume) (Omega := Omega) k s ha_meas ha_bound) :=
  isCoercive_cdrDualFormL_of_poincare hk hs ha_meas ha_bound hdiv
    (fun v ↦ TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hOmega v.2)

/-- Weak dual CDR variational problem predicate on `V = H^1_0(\Omega)`: find `z \in V` such
that `B^*(z, v) = Q(v)` for all `v \in V`. -/
@[nolint defsWithUnderscore]
def IsWeakDualCDR (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z : TauCeti.W1p0 mu Omega 2) : Prop :=
  ∀ v : TauCeti.W1p0 mu Omega 2, cdrDualForm k a s z v = cdrQoI q v

/-- Definitional unfolding of `IsWeakDualCDR`. -/
theorem isWeakDualCDR_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z : TauCeti.W1p0 mu Omega 2) :
    IsWeakDualCDR k a s q z ↔
      ∀ v : TauCeti.W1p0 mu Omega 2, cdrDualForm k a s z v = cdrQoI q v := by
  rfl

private lemma isWeakDualCDR_iff_isWeakPrimalCDR_neg (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z : TauCeti.W1p0 mu Omega 2) :
    IsWeakDualCDR k a s q z ↔ IsWeakPrimalCDR k (-a) s q z := by
  simp only [isWeakDualCDR_def, isWeakPrimalCDR_def, cdrDualForm_def, cdrQoI_def]

/-- Weak dual CDR solution produced by Lax–Milgram from coercivity of `cdrDualFormL`. -/
@[nolint defsWithUnderscore]
def weakDualCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (q : Lp ℝ 2 (mu.restrict Omega)) : TauCeti.W1p0 mu Omega 2 :=
  hcoer.solutionOfFunctional (cdrQoI q)

/-- Existence and uniqueness of the weak dual CDR solution in `H^1_0(\Omega)` whenever
`cdrDualFormL` is coercive. -/
theorem existsUnique_isWeakDualCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (q : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! z : TauCeti.W1p0 mu Omega 2, IsWeakDualCDR k a s q z := by
  simpa only [IsWeakDualCDR, cdrDualFormL_apply] using
    hcoer.existsUnique_forall_eq (cdrQoI q)

/-- `weakDualCDR` satisfies `IsWeakDualCDR`. -/
theorem isWeakDualCDR_weakDualCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (q : Lp ℝ 2 (mu.restrict Omega)) :
    IsWeakDualCDR k a s q (weakDualCDR hcoer q) := by
  intro v
  rw [← cdrDualFormL_apply k s ha_meas ha_bound]
  exact hcoer.apply_solutionOfFunctional_eq (cdrQoI q) v

/-- **Continuous primal–dual reciprocity**: if `u` solves the weak primal problem `B(u, ·) = L`
and `z` solves the weak dual problem `B^*(z, ·) = Q` for bounded weakly divergence-free `a`,
then `Q(u) = L(z)`. -/
theorem cdrQoI_eq_cdrForcing_of_isWeak {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} {u z : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z) :
    cdrQoI q u = cdrForcing f z := by
  calc
    cdrQoI q u = cdrDualForm k a s z u := (hz u).symm
    _ = cdrPrimalForm k a s u z := cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z u
    _ = cdrForcing f z := (isWeakPrimalCDR_def k a s f u).mp hu z

/-- **Green's identity for the formal adjoint CDR operator**: if `z \in H^1_0(\Omega)` agrees a.e.
on `\Omega` with a `C^2(\Omega)` function `w_z` whose Laplacian lies in `L^2(\Omega)`, then for
every `v \in H^1_0(\Omega)`, `B^*(z, v) = \int_\Omega (\mathcal{L}^* w_z) v d\mu`. -/
theorem cdrDualForm_eq_setIntegral_cdrAdjointOp (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {z : TauCeti.W1p0 mu Omega 2} {w_z : EuclideanSpace ℝ ι → ℝ}
    (hw_z : ContDiffOn ℝ 2 w_z Omega)
    (hz : TauCeti.W1p.value (z : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict Omega] w_z)
    (hΔ : MemLp (Δ w_z) 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s z v =
      ∫ x in Omega, cdrAdjointOp k a s w_z x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
  rw [cdrDualForm_def, cdrPrimalForm_eq_setIntegral_cdrStrongOp k (-a) s hw_z hz hΔ
    ha_meas.neg (ha_neg_bound_of ha_bound) v]
  simp only [cdrAdjointOp_eq_cdrStrongOp_neg]

/-- Every classical/strong dual CDR solution on a bounded domain `Omega` (with
`\Delta w_z \in L^2(\Omega)`) is a weak dual CDR solution in `H^1_0(\Omega)`. -/
theorem isWeakDualCDR_of_isStrongDualCDR
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {q : Lp ℝ 2 (mu.restrict Omega)} {w_q w_z : EuclideanSpace ℝ ι → ℝ}
    (hw_q : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), w_q x = q x)
    (hstrong : IsStrongDualCDR Omega k a s w_q w_z)
    (hΔ : MemLp (Δ w_z) 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    ∃ z : TauCeti.W1p0 mu Omega 2,
      TauCeti.W1p.value (z : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict Omega] w_z ∧
        IsWeakDualCDR k a s q z := by
  have hprim := (isStrongDualCDR_iff_isStrongPrimalCDR_neg Omega k a s w_q w_z).mp hstrong
  obtain ⟨z, hz_ae, hz_weak⟩ := isWeakPrimalCDR_of_isStrongPrimalCDR hb k (-a) s
    hw_q hprim hΔ ha_meas.neg (ha_neg_bound_of ha_bound)
  exact ⟨z, hz_ae, (isWeakDualCDR_iff_isWeakPrimalCDR_neg k a s q z).mpr hz_weak⟩

/-- Conforming Galerkin finite element approximation predicate for the dual CDR problem on a
closed subspace `V_h \le H^1_0(\Omega)`: find `z_h \in V_h` such that
`B^*(z_h, v_h) = Q(v_h)` for all `v_h \in V_h`. -/
@[nolint defsWithUnderscore]
def IsGalerkinDualCDR (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z_h : TauCeti.W1p0 mu Omega 2) : Prop :=
  z_h ∈ V_h ∧ ∀ v_h ∈ V_h, cdrDualForm k a s z_h v_h = cdrQoI q v_h

/-- Definitional unfolding of `IsGalerkinDualCDR`. -/
theorem isGalerkinDualCDR_def (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z_h : TauCeti.W1p0 mu Omega 2) :
    IsGalerkinDualCDR V_h k a s q z_h ↔
      z_h ∈ V_h ∧ ∀ v_h ∈ V_h, cdrDualForm k a s z_h v_h = cdrQoI q v_h := by
  rfl

/-- Discrete Galerkin dual CDR solution on a complete subspace `V_h \le H^1_0(\Omega)`. -/
@[nolint defsWithUnderscore]
def galerkinDualCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (q : Lp ℝ 2 (mu.restrict Omega)) : TauCeti.W1p0 mu Omega 2 :=
  (hcoer.galerkinSolution V_h (cdrQoI q)).1

/-- Existence and uniqueness of the discrete Galerkin dual CDR solution in `V_h`. -/
theorem existsUnique_isGalerkinDualCDR {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (q : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! z_h : TauCeti.W1p0 mu Omega 2, IsGalerkinDualCDR V_h k a s q z_h := by
  simpa only [IsGalerkinDualCDR, cdrDualFormL_apply] using
    hcoer.existsUnique_mem_forall_eq V_h (cdrQoI q)

/-- `galerkinDualCDR` satisfies `IsGalerkinDualCDR`. -/
theorem isGalerkinDualCDR_galerkinDualCDR {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (q : Lp ℝ 2 (mu.restrict Omega)) :
    IsGalerkinDualCDR V_h k a s q (galerkinDualCDR hcoer V_h q) :=
  ⟨(hcoer.galerkinSolution V_h (cdrQoI q)).2, fun v_h hv_h ↦ by
    rw [← cdrDualFormL_apply k s ha_meas ha_bound]
    exact hcoer.apply_galerkinSolution_eq V_h (cdrQoI q) hv_h⟩

/-- **Dual Galerkin orthogonality**: `B^*(z - z_h, v_h) = 0` for all `v_h \in V_h`. -/
theorem cdrDualForm_sub_galerkin_eq_zero {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (q : Lp ℝ 2 (mu.restrict Omega)) {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    cdrDualForm k a s (weakDualCDR hcoer q - galerkinDualCDR hcoer V_h q) v_h = 0 := by
  rw [← cdrDualFormL_apply k s ha_meas ha_bound]
  exact hcoer.apply_solutionOfFunctional_sub_galerkinSolution_eq_zero V_h (cdrQoI q) hv_h

/-- **Discrete Galerkin primal–dual reciprocity**: if `u_h` solves the Galerkin primal problem and
`z_h` solves the Galerkin dual problem on the same subspace `V_h` for bounded weakly
divergence-free `a`, then `Q(u_h) = L(z_h)`. -/
theorem cdrQoI_eq_cdrForcing_of_isGalerkin
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} {u_h z_h : TauCeti.W1p0 mu Omega 2}
    (hu_h : IsGalerkinPrimalCDR V_h k a s f u_h)
    (hz_h : IsGalerkinDualCDR V_h k a s q z_h) :
    cdrQoI q u_h = cdrForcing f z_h := by
  have hu_h' := (isGalerkinPrimalCDR_def V_h k a s f u_h).mp hu_h
  calc
    cdrQoI q u_h = cdrDualForm k a s z_h u_h := (hz_h.2 u_h hu_h'.1).symm
    _ = cdrPrimalForm k a s u_h z_h :=
      cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z_h u_h
    _ = cdrForcing f z_h := hu_h'.2 z_h hz_h.1

end WeakDualFormulation

/-! ### 3. Variational Multiscale OSGS Formulation of the Dual Problem -/

section StabilizedDualOSGS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

omit [DecidableEq ι] in
/-- Stabilized dual OSGS linear functional
`Q_{\mathrm{stab}}(v_h) = Q(v_h) - \sum_K \langle \tau_K P^\perp q, \mathcal{L}_h v_h
\rangle_K`. -/
@[nolint defsWithUnderscore] def osgsDualLinearForm (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (v_h : TauCeti.W1p0 mu Omega 2) : ℝ :=
  cdrQoI q v_h - osgsStabPairing mu mesh cell τ W_h q (L_h v_h)

omit [DecidableEq ι] in
/-- Definitional unfolding of `osgsDualLinearForm`. -/
theorem osgsDualLinearForm_def (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualLinearForm q mesh cell τ W_h L_h v_h =
      cdrQoI q v_h - osgsStabPairing mu mesh cell τ W_h q (L_h v_h) := by
  rfl

omit [DecidableEq ι] in
private lemma osgsDualLinearForm_eq_primal (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualLinearForm q mesh cell τ W_h L_h v_h =
      osgsPrimalLinearForm q mesh cell τ W_h L_h v_h := by
  rw [osgsDualLinearForm_def, osgsPrimalLinearForm_def, cdrQoI_def]

/-- Stabilized dual OSGS bilinear form
`B^*_{\mathrm{stab}}(z_h, v_h) = B^*(z_h, v_h) - \sum_K \langle \tau_K P^\perp(\mathcal{L}_h^*
z_h), \mathcal{L}_h v_h \rangle_K`. -/
@[nolint defsWithUnderscore]
def osgsDualBilinearForm (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h v_h : TauCeti.W1p0 mu Omega 2) : ℝ :=
  cdrDualForm k a s z_h v_h -
    osgsStabPairing mu mesh cell τ W_h (L_h_star z_h) (L_h v_h)

/-- Definitional unfolding of `osgsDualBilinearForm`. -/
theorem osgsDualBilinearForm_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z_h v_h =
      cdrDualForm k a s z_h v_h -
        osgsStabPairing mu mesh cell τ W_h (L_h_star z_h) (L_h v_h) := by
  rfl

private lemma osgsDualBilinearForm_eq_primal (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z_h v_h =
      osgsPrimalBilinearForm k (-a) s mesh cell τ W_h L_h_star L_h z_h v_h := by
  rw [osgsDualBilinearForm_def, osgsPrimalBilinearForm_def, cdrDualForm_def]

/-- Residual-stabilized discrete OSGS dual solution predicate: find `z_h \in V_h` such that
`B^*(z_h, v_h) + \sum_K \langle \tau_K P^\perp(q - \mathcal{L}_h^* z_h), \mathcal{L}_h v_h
\rangle_K = Q(v_h)` for all `v_h \in V_h`. -/
@[nolint defsWithUnderscore] def IsOSGSDualSolution (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) : Prop :=
  z_h ∈ V_h ∧ ∀ v_h ∈ V_h,
    cdrDualForm k a s z_h v_h +
        osgsStabPairing mu mesh cell τ W_h (q - L_h_star z_h) (L_h v_h) =
      cdrQoI q v_h

/-- Definitional unfolding of `IsOSGSDualSolution`. -/
theorem isOSGSDualSolution_def (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h ↔
      z_h ∈ V_h ∧ ∀ v_h ∈ V_h,
        cdrDualForm k a s z_h v_h +
            osgsStabPairing mu mesh cell τ W_h (q - L_h_star z_h) (L_h v_h) =
          cdrQoI q v_h := by
  rfl

private lemma isOSGSDualSolution_iff_primal
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h ↔
      IsOSGSPrimalSolution V_h k (-a) s q mesh cell τ W_h L_h_star L_h z_h := by
  simp only [isOSGSDualSolution_def, isOSGSPrimalSolution_def, cdrDualForm_def, cdrQoI_def]

/-- **Equivalence of residual-stabilized and `B^*_{\mathrm{stab}} = Q_{\mathrm{stab}}` dual OSGS
forms**: for any measurable partition of `\Omega`, `z_h` solves `IsOSGSDualSolution` if and only if
`z_h \in V_h` and `B^*_{\mathrm{stab}}(z_h, v_h) = Q_{\mathrm{stab}}(v_h)` for all
`v_h \in V_h`. -/
theorem isOSGSDualSolution_iff_bilinear_eq_linear
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h ↔
      z_h ∈ V_h ∧ ∀ v_h ∈ V_h,
        osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z_h v_h =
          osgsDualLinearForm q mesh cell τ W_h L_h v_h := by
  simp_rw [isOSGSDualSolution_iff_primal, osgsDualBilinearForm_eq_primal,
    osgsDualLinearForm_eq_primal]
  exact isOSGSPrimalSolution_iff_bilinear_eq_linear V_h k (-a) s q hpart τ W_h L_h_star L_h z_h

/-- Left subtractivity of `osgsDualBilinearForm` on a measurable partition of `\Omega`. -/
theorem osgsDualBilinearForm_sub_left (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z₁ z₂ v : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h (z₁ - z₂) v =
      osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z₁ v -
        osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z₂ v := by
  simp_rw [osgsDualBilinearForm_eq_primal]
  exact osgsPrimalBilinearForm_sub_left k s ha_meas.neg
    (ha_neg_bound_of ha_bound) hpart τ W_h L_h_star L_h z₁ z₂ v

/-- **Consistency of the stabilized dual OSGS formulation**: if `z` solves the weak dual CDR
problem `B^*(z, v) = Q(v)` and satisfies the strong dual residual identity
`\mathcal{L}_h^* z = q` in `L^2(\Omega)`, then
`B^*_{\mathrm{stab}}(z, v) = Q_{\mathrm{stab}}(v)` for every `v \in H^1_0(\Omega)`. -/
theorem osgsDualBilinearForm_eq_linear_of_exact
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {z : TauCeti.W1p0 mu Omega 2} (hweak : IsWeakDualCDR k a s q z)
    (hstrong : L_h_star z = q) (v : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z v =
      osgsDualLinearForm q mesh cell τ W_h L_h v := by
  rw [osgsDualBilinearForm_eq_primal, osgsDualLinearForm_eq_primal]
  exact osgsPrimalBilinearForm_eq_linear_of_exact k (-a) s q mesh cell τ W_h
    L_h_star L_h ((isWeakDualCDR_iff_isWeakPrimalCDR_neg k a s q z).mp hweak) hstrong v

/-- **Stabilized dual Galerkin orthogonality**: when `z` is a consistent exact dual solution
(`B^*(z, ·) = Q` and `\mathcal{L}_h^* z = q`) and `z_h` solves the stabilized dual OSGS
formulation, `B^*_{\mathrm{stab}}(z - z_h, v_h) = 0` for all `v_h \in V_h`. -/
theorem osgsDualBilinearForm_sub_eq_zero
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {z z_h : TauCeti.W1p0 mu Omega 2} (hweak : IsWeakDualCDR k a s q z)
    (hstrong : L_h_star z = q)
    (hosgs : IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h)
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h (z - z_h) v_h = 0 := by
  rw [osgsDualBilinearForm_eq_primal]
  exact osgsPrimalBilinearForm_sub_eq_zero V_h k s ha_meas.neg
    (ha_neg_bound_of ha_bound) q hpart τ W_h L_h_star L_h
    ((isWeakDualCDR_iff_isWeakPrimalCDR_neg k a s q z).mp hweak) hstrong
    ((isOSGSDualSolution_iff_primal V_h k a s q mesh cell τ W_h L_h_star L_h z_h).mp hosgs)
    hv_h

end StabilizedDualOSGS

section ElementwiseDualGreensIdentity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Element-wise dual CDR bilinear form `B^*_K(z, v)` on `H^1(K)` (no boundary vanishing
assumed on `z` or `v`). -/
@[nolint defsWithUnderscore] def elemCDRDualForm (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z v : TauCeti.W1p mu K 2) : ℝ :=
  elemCDRForm K k (-a) s z v

/-- Definitional unfolding of `elemCDRDualForm`. -/
theorem elemCDRDualForm_def (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z v : TauCeti.W1p mu K 2) :
    elemCDRDualForm K k a s z v = elemCDRForm K k (-a) s z v := by
  rfl

/-- **One-sided element-wise dual Green's identity (`main.tex`, line 373, Eq. (29))**:
for a dual subgrid scale `z' \in H^1_0(K)` vanishing on `\partial K` and an arbitrary coarse
function `v_h \in H^1(K)` with `C^2(K)` representative `w_v` (`\Delta w_v \in L^2(K)`),
`B^*_K(z', v_h) = \langle z', \mathcal{L} w_v \rangle_K`. -/
theorem elemCDRDualForm_eq_elemInner_cdrStrongOp
    (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict K))
    {beta : ℝ} (ha_bound : ∀ x ∈ (K : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu K a)
    (z' : TauCeti.W1p0 mu K 2) {v_h : TauCeti.W1p mu K 2} {w_v : EuclideanSpace ℝ ι → ℝ}
    (hw_v : ContDiffOn ℝ 2 w_v K) (hv_h : TauCeti.W1p.value v_h =ᵐ[mu.restrict K] w_v)
    (hΔv : MemLp (Δ w_v) 2 (mu.restrict K)) :
    elemCDRDualForm K k a s (z' : TauCeti.W1p mu K 2) v_h =
      elemInner mu K (TauCeti.W1p.value (z' : TauCeti.W1p mu K 2)) (cdrStrongOp k a s w_v) := by
  rw [elemCDRDualForm_def, elemCDRForm_eq_elemInner_cdrAdjointOp K k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx)
    hdiv.neg z' hw_v hv_h hΔv,
    show cdrAdjointOp k (-a) s w_v = cdrStrongOp k a s w_v from
      funext fun x ↦ by rw [cdrAdjointOp_eq_cdrStrongOp_neg, neg_neg]]

/-- **One-sided element-wise dual Green's identity (`main.tex`, line 379)**: for a coarse dual
function `z_h \in H^1(K)` with `C^2(K)` representative `w_z` (`\Delta w_z \in L^2(K)`) and a
dual subgrid test function `v' \in H^1_0(K)` vanishing on `\partial K`,
`B^*_K(z_h, v') = \langle \mathcal{L}^* w_z, v' \rangle_K`. -/
theorem elemCDRDualForm_eq_elemInner_cdrAdjointOp
    (K : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict K))
    {beta : ℝ} (ha_bound : ∀ x ∈ (K : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {z_h : TauCeti.W1p mu K 2} {w_z : EuclideanSpace ℝ ι → ℝ}
    (hw_z : ContDiffOn ℝ 2 w_z K) (hz_h : TauCeti.W1p.value z_h =ᵐ[mu.restrict K] w_z)
    (hΔz : MemLp (Δ w_z) 2 (mu.restrict K)) (v' : TauCeti.W1p0 mu K 2) :
    elemCDRDualForm K k a s z_h (v' : TauCeti.W1p mu K 2) =
      elemInner mu K (cdrAdjointOp k a s w_z) (TauCeti.W1p.value (v' : TauCeti.W1p mu K 2)) := by
  rw [elemCDRDualForm_def, elemCDRForm_eq_elemInner_cdrStrongOp K k (-a) s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx)
    hw_z hz_h hΔz v',
    show cdrStrongOp k (-a) s w_z = cdrAdjointOp k a s w_z from
      funext fun x ↦ (cdrAdjointOp_eq_cdrStrongOp_neg k a s w_z x).symm]

/-- **Mesh-summed one-sided dual coarse-scale identity (`main.tex`, line 373)**: summing
element-wise `B^*_K(z'_K, v_{h,K})` over open mesh cells gives
`\sum_{K \in \mathrm{mesh}} \langle z'_K, \mathcal{L} w_{v,K} \rangle_K`. -/
theorem sum_elemCDRDualForm_eq_sum_elemInner_cdrStrongOp {ιK : Type*}
    (mesh : Finset ιK) (openCell : ιK → Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : ∀ K ∈ mesh, AEStronglyMeasurable a (mu.restrict (openCell K)))
    {beta : ℝ}
    (ha_bound : ∀ K ∈ mesh, ∀ x ∈ (openCell K : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : ∀ K ∈ mesh, IsWeakDivFreeOn mu (openCell K) a)
    (z' : ∀ K, TauCeti.W1p0 mu (openCell K) 2) (v_h : ∀ K, TauCeti.W1p mu (openCell K) 2)
    (w_v : ιK → EuclideanSpace ℝ ι → ℝ)
    (hw_v : ∀ K ∈ mesh, ContDiffOn ℝ 2 (w_v K) (openCell K))
    (hv_h : ∀ K ∈ mesh, TauCeti.W1p.value (v_h K) =ᵐ[mu.restrict (openCell K)] w_v K)
    (hΔv : ∀ K ∈ mesh, MemLp (Δ (w_v K)) 2 (mu.restrict (openCell K))) :
    (∑ K ∈ mesh, elemCDRDualForm (openCell K) k a s (z' K : TauCeti.W1p mu (openCell K) 2)
        (v_h K)) =
      ∑ K ∈ mesh, elemInner mu (openCell K)
        (TauCeti.W1p.value (z' K : TauCeti.W1p mu (openCell K) 2))
        (cdrStrongOp k a s (w_v K)) :=
  Finset.sum_congr rfl fun K hK ↦
    elemCDRDualForm_eq_elemInner_cdrStrongOp (openCell K) k s (ha_meas K hK) (ha_bound K hK)
      (hdiv K hK) (z' K) (hw_v K hK) (hv_h K hK) (hΔv K hK)

end ElementwiseDualGreensIdentity

section BrokenOSGSDual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Direct broken-`C^2` OSGS dual linear form
`Q_{\mathrm{stab}}(v_h) = Q(v_h) - \sum_K \langle \tau_K P^\perp q, \mathcal{L}_{\mathrm{br}}
v_h \rangle_K`. -/
@[nolint defsWithUnderscore] def osgsBrokenDualLinearForm {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (v_h : TauCeti.W1p0 mu Omega 2) (hv : IsBrokenC2On mu mesh openCell v_h) : ℝ :=
  cdrQoI q v_h -
    osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h q
      (brokenCdrStrongOp hpart k s ha_meas ha_bound v_h hv)

omit [DecidableEq ι] in
/-- Definitional unfolding of `osgsBrokenDualLinearForm`. -/
theorem osgsBrokenDualLinearForm_def {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (v_h : TauCeti.W1p0 mu Omega 2) (hv : IsBrokenC2On mu mesh openCell v_h) :
    osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q τ W_h v_h hv =
      cdrQoI q v_h -
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h q
          (brokenCdrStrongOp hpart k s ha_meas ha_bound v_h hv) := by rfl

omit [DecidableEq ι] in
private lemma osgsBrokenDualLinearForm_eq_primal {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (v_h : TauCeti.W1p0 mu Omega 2) (hv : IsBrokenC2On mu mesh openCell v_h) :
    osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q τ W_h v_h hv =
      osgsBrokenPrimalLinearForm hpart k s ha_meas.neg
        (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) q τ W_h v_h hv := by
  rw [osgsBrokenDualLinearForm_def, osgsBrokenPrimalLinearForm_def, cdrQoI_def,
    brokenCdrAdjointOp_neg]

/-- Direct broken-`C^2` OSGS dual bilinear form
`B^*_{\mathrm{stab}}(z_h, v_h) = B^*(z_h, v_h) - \sum_K \langle \tau_K
P^\perp(\mathcal{L}^*_{\mathrm{br}} z_h), \mathcal{L}_{\mathrm{br}} v_h \rangle_K`. -/
@[nolint defsWithUnderscore] def osgsBrokenDualBilinearForm {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z_h v_h : TauCeti.W1p0 mu Omega 2)
    (hz : IsBrokenC2On mu mesh openCell z_h) (hv : IsBrokenC2On mu mesh openCell v_h) : ℝ :=
  cdrDualForm k a s z_h v_h -
    osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
      (brokenCdrAdjointOp hpart k s ha_meas ha_bound z_h hz)
      (brokenCdrStrongOp hpart k s ha_meas ha_bound v_h hv)

/-- Definitional unfolding of `osgsBrokenDualBilinearForm`. -/
theorem osgsBrokenDualBilinearForm_def {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z_h v_h : TauCeti.W1p0 mu Omega 2)
    (hz : IsBrokenC2On mu mesh openCell z_h) (hv : IsBrokenC2On mu mesh openCell v_h) :
    osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound τ W_h z_h v_h hz hv =
      cdrDualForm k a s z_h v_h -
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
          (brokenCdrAdjointOp hpart k s ha_meas ha_bound z_h hz)
          (brokenCdrStrongOp hpart k s ha_meas ha_bound v_h hv) := by rfl

private lemma osgsBrokenDualBilinearForm_eq_primal {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z_h v_h : TauCeti.W1p0 mu Omega 2)
    (hz : IsBrokenC2On mu mesh openCell z_h) (hv : IsBrokenC2On mu mesh openCell v_h) :
    osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound τ W_h z_h v_h hz hv =
      osgsBrokenPrimalBilinearForm hpart k s ha_meas.neg
        (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx)
        τ W_h z_h v_h hz hv := by
  rw [osgsBrokenDualBilinearForm_def, osgsBrokenPrimalBilinearForm_def, cdrDualForm_def,
    brokenCdrAdjointOp_def, brokenCdrAdjointOp_neg]

/-- Direct broken-`C^2` OSGS dual solution predicate using the realized element-wise CDR
differential operators `\mathcal{L}^*_{\mathrm{br}}` and `\mathcal{L}_{\mathrm{br}}` (without
external operator parameters). -/
@[nolint defsWithUnderscore] def IsBrokenOSGSDualSolution {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z_h : TauCeti.W1p0 mu Omega 2) : Prop :=
  ∃ hz : z_h ∈ V_h, ∀ v_h : TauCeti.W1p0 mu Omega 2, ∀ hv : v_h ∈ V_h,
    cdrDualForm k a s z_h v_h +
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
          (q - brokenCdrAdjointOp hpart k s ha_meas ha_bound z_h (hVc2 hz))
          (brokenCdrStrongOp hpart k s ha_meas ha_bound v_h (hVc2 hv)) =
      cdrQoI q v_h

/-- Definitional unfolding of `IsBrokenOSGSDualSolution`. -/
theorem isBrokenOSGSDualSolution_def {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsBrokenOSGSDualSolution hpart V_h hVc2 k s ha_meas ha_bound q τ W_h z_h ↔
      ∃ hz : z_h ∈ V_h, ∀ v_h : TauCeti.W1p0 mu Omega 2, ∀ hv : v_h ∈ V_h,
        cdrDualForm k a s z_h v_h +
            osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
              (q - brokenCdrAdjointOp hpart k s ha_meas ha_bound z_h (hVc2 hz))
              (brokenCdrStrongOp hpart k s ha_meas ha_bound v_h (hVc2 hv)) =
          cdrQoI q v_h := by rfl

private lemma isBrokenOSGSDualSolution_iff_primal {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsBrokenOSGSDualSolution hpart V_h hVc2 k s ha_meas ha_bound q τ W_h z_h ↔
      IsBrokenOSGSPrimalSolution hpart V_h hVc2 k s ha_meas.neg
        (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) q τ W_h z_h := by
  refine exists_congr fun hz ↦ forall₂_congr fun v_h hv ↦ ?_
  have h1 : brokenCdrAdjointOp hpart k s ha_meas ha_bound z_h (hVc2 hz) =
      brokenCdrStrongOp hpart k s ha_meas.neg
        (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) z_h (hVc2 hz) :=
    rfl
  have h2 := (brokenCdrAdjointOp_neg hpart k s ha_meas ha_bound v_h (hVc2 hv)).symm
  rw [cdrDualForm_def, cdrQoI_def, h1, h2]

/-- Equivalence between `IsOSGSDualSolution` (with element-wise differential operators `L_h_star,
L_h`) and `IsBrokenOSGSDualSolution`. -/
theorem isOSGSDualSolution_iff_broken {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega)}
    (hLstar : IsElementwiseAdjointCDROp mu Omega mesh openCell k a s V_h L_h_star)
    (hL : IsElementwiseStrongCDROp mu Omega mesh openCell k a s V_h L_h)
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
        τ W_h L_h_star L_h z_h ↔
      IsBrokenOSGSDualSolution hpart V_h hVc2 k s ha_meas ha_bound q τ W_h z_h := by
  rw [isOSGSDualSolution_def]
  constructor
  · rintro ⟨hz, hvar⟩
    refine ⟨hz, fun v_h hv ↦ ?_⟩
    have heq1 := eq_brokenCdrAdjointOp_of_isElementwiseAdjointCDROp hpart k s ha_meas ha_bound
      hLstar hz (hVc2 hz)
    have heq2 := eq_brokenCdrStrongOp_of_isElementwiseStrongCDROp hpart k s ha_meas ha_bound
      hL hv (hVc2 hv)
    rw [← heq1, ← heq2]
    exact hvar v_h hv
  · rintro ⟨hz, hvar⟩
    refine ⟨hz, fun v_h hv ↦ ?_⟩
    have heq1 := eq_brokenCdrAdjointOp_of_isElementwiseAdjointCDROp hpart k s ha_meas ha_bound
      hLstar hz (hVc2 hz)
    have heq2 := eq_brokenCdrStrongOp_of_isElementwiseStrongCDROp hpart k s ha_meas ha_bound
      hL hv (hVc2 hv)
    rw [heq1, heq2]
    exact hvar v_h hv

/-- Equivalence of `IsBrokenOSGSDualSolution` and the bilinear equation
`B^*_{\mathrm{stab}}(z_h, v_h) = Q_{\mathrm{stab}}(v_h)`. -/
theorem isBrokenOSGSDualSolution_iff_bilinear_eq_linear {ιK : Type*}
    {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsBrokenOSGSDualSolution hpart V_h hVc2 k s ha_meas ha_bound q τ W_h z_h ↔
      ∃ hz : z_h ∈ V_h, ∀ v_h : TauCeti.W1p0 mu Omega 2, ∀ hv : v_h ∈ V_h,
        osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound τ W_h z_h v_h
            (hVc2 hz) (hVc2 hv) =
          osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q τ W_h v_h (hVc2 hv) := by
  rw [isBrokenOSGSDualSolution_iff_primal]
  refine (isBrokenOSGSPrimalSolution_iff_bilinear_eq_linear hpart V_h hVc2 k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) q τ W_h z_h).trans ?_
  refine exists_congr fun hz ↦ forall₂_congr fun v_h hv ↦ ?_
  have hb := osgsBrokenDualBilinearForm_eq_primal hpart k s ha_meas ha_bound τ W_h z_h v_h
    (hVc2 hz) (hVc2 hv)
  have hl := osgsBrokenDualLinearForm_eq_primal hpart k s ha_meas ha_bound q τ W_h v_h (hVc2 hv)
  rw [hb, hl]

/-- Left subtractivity of `osgsBrokenDualBilinearForm`. -/
theorem osgsBrokenDualBilinearForm_sub_left {ιK : Type*} {mesh : Finset ιK}
    {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z₁ z₂ v : TauCeti.W1p0 mu Omega 2)
    (hz₁ : IsBrokenC2On mu mesh openCell z₁) (hz₂ : IsBrokenC2On mu mesh openCell z₂)
    (hv : IsBrokenC2On mu mesh openCell v) :
    osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound τ W_h (z₁ - z₂) v
        (isBrokenC2On_sub hpart.subset_domain hz₁ hz₂) hv =
      osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound τ W_h z₁ v hz₁ hv -
        osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound τ W_h z₂ v hz₂ hv := by
  have h0 := osgsBrokenDualBilinearForm_eq_primal hpart k s ha_meas ha_bound τ W_h (z₁ - z₂) v
    (isBrokenC2On_sub hpart.subset_domain hz₁ hz₂) hv
  have h1 := osgsBrokenDualBilinearForm_eq_primal hpart k s ha_meas ha_bound τ W_h z₁ v hz₁ hv
  have h2 := osgsBrokenDualBilinearForm_eq_primal hpart k s ha_meas ha_bound τ W_h z₂ v hz₂ hv
  rw [h0, h1, h2]
  exact osgsBrokenPrimalBilinearForm_sub_left hpart k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) τ W_h z₁ z₂ v hz₁ hz₂ hv

/-- Consistency of `osgsBrokenDualBilinearForm`: if `z` solves the weak dual CDR problem and
satisfies `\mathcal{L}^*_{\mathrm{br}} z = q`, then `B^*_{\mathrm{stab}}(z, v) =
Q_{\mathrm{stab}}(v)` for every broken-`C^2` test function `v`. -/
theorem osgsBrokenDualBilinearForm_eq_linear_of_exact {ιK : Type*}
    {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {z : TauCeti.W1p0 mu Omega 2} (hz : IsBrokenC2On mu mesh openCell z)
    (hweak : IsWeakDualCDR k a s q z)
    (hstrong : brokenCdrAdjointOp hpart k s ha_meas ha_bound z hz = q)
    (v : TauCeti.W1p0 mu Omega 2) (hv : IsBrokenC2On mu mesh openCell v) :
    osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound τ W_h z v hz hv =
      osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q τ W_h v hv := by
  rw [osgsBrokenDualBilinearForm_eq_primal, osgsBrokenDualLinearForm_eq_primal]
  exact osgsBrokenPrimalBilinearForm_eq_linear_of_exact hpart k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) q τ W_h hz
    ((isWeakDualCDR_iff_isWeakPrimalCDR_neg k a s q z).mp hweak) hstrong v hv

/-- Stabilized dual Galerkin orthogonality for `osgsBrokenDualBilinearForm`. -/
theorem osgsBrokenDualBilinearForm_sub_eq_zero {ιK : Type*}
    {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {z : TauCeti.W1p0 mu Omega 2} (hz : IsBrokenC2On mu mesh openCell z)
    {z_h : TauCeti.W1p0 mu Omega 2} (hweak : IsWeakDualCDR k a s q z)
    (hstrong : brokenCdrAdjointOp hpart k s ha_meas ha_bound z hz = q)
    (hosgs : IsBrokenOSGSDualSolution hpart V_h hVc2 k s ha_meas ha_bound q τ W_h z_h)
    (hz_mem : z_h ∈ V_h)
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound τ W_h
        (z - z_h) v_h (isBrokenC2On_sub hpart.subset_domain hz (hVc2 hz_mem))
        (hVc2 hv_h) = 0 := by
  have h0 := osgsBrokenDualBilinearForm_eq_primal hpart k s ha_meas ha_bound τ W_h (z - z_h) v_h
    (isBrokenC2On_sub hpart.subset_domain hz (hVc2 hz_mem)) (hVc2 hv_h)
  rw [h0]
  exact osgsBrokenPrimalBilinearForm_sub_eq_zero hpart V_h hVc2 k s ha_meas.neg
    (fun x hx ↦ by rw [Pi.neg_apply, norm_neg]; exact ha_bound x hx) q τ W_h hz
    ((isWeakDualCDR_iff_isWeakPrimalCDR_neg k a s q z).mp hweak) hstrong
    ((isBrokenOSGSDualSolution_iff_primal hpart V_h hVc2 k s ha_meas ha_bound q τ W_h z_h).mp
      hosgs)
    hz_mem hv_h

end BrokenOSGSDual

/-! ### 4. Implicit Dual Projection System and Static Condensation -/

section ImplicitDualSystem

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Coupled two-field implicit OSGS dual system for
`(z_h, \xi_{h,\mathrm{d}}) \in V_h \times W_h`, where
`\xi_{h,\mathrm{d}} = P_h(q - \mathcal{L}_h^* z_h)` is the `L^2` projection of the dual
finite element residual onto `W_h`. -/
@[nolint defsWithUnderscore]
def IsCoupledOSGSDualSystem [DecidableEq ι] (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) (ξ_hd : Lp ℝ 2 (mu.restrict Omega)) : Prop :=
  z_h ∈ V_h ∧ ξ_hd ∈ W_h ∧
    (∀ v_h ∈ V_h,
      cdrDualForm k a s z_h v_h -
          (∑ K ∈ mesh, τ K * elemInner mu (cell K) (L_h_star z_h) (L_h v_h)) -
          (∑ K ∈ mesh, τ K * elemInner mu (cell K) ξ_hd (L_h v_h)) =
        cdrQoI q v_h - (∑ K ∈ mesh, τ K * elemInner mu (cell K) q (L_h v_h))) ∧
    (∀ ζ_h ∈ W_h,
      brokenInner mu mesh cell (L_h_star z_h) ζ_h + brokenInner mu mesh cell ξ_hd ζ_h =
        brokenInner mu mesh cell q ζ_h)

/-- Definitional unfolding of `IsCoupledOSGSDualSystem`. -/
theorem isCoupledOSGSDualSystem_def [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) (ξ_hd : Lp ℝ 2 (mu.restrict Omega)) :
    IsCoupledOSGSDualSystem V_h k a s q mesh cell τ W_h L_h_star L_h z_h ξ_hd ↔
      z_h ∈ V_h ∧ ξ_hd ∈ W_h ∧
        (∀ v_h ∈ V_h,
          cdrDualForm k a s z_h v_h -
              (∑ K ∈ mesh, τ K * elemInner mu (cell K) (L_h_star z_h) (L_h v_h)) -
              (∑ K ∈ mesh, τ K * elemInner mu (cell K) ξ_hd (L_h v_h)) =
            cdrQoI q v_h - (∑ K ∈ mesh, τ K * elemInner mu (cell K) q (L_h v_h))) ∧
        (∀ ζ_h ∈ W_h,
          brokenInner mu mesh cell (L_h_star z_h) ζ_h + brokenInner mu mesh cell ξ_hd ζ_h =
            brokenInner mu mesh cell q ζ_h) := by
  rfl

private lemma isCoupledOSGSDualSystem_iff_primal [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) (ξ_hd : Lp ℝ 2 (mu.restrict Omega)) :
    IsCoupledOSGSDualSystem V_h k a s q mesh cell τ W_h L_h_star L_h z_h ξ_hd ↔
      IsCoupledOSGSPrimalSystem V_h k (-a) s q mesh cell τ W_h L_h_star L_h z_h ξ_hd := by
  simp only [isCoupledOSGSDualSystem_def, isCoupledOSGSPrimalSystem_def, cdrDualForm_def,
    cdrQoI_def]

/-- **Equivalence of the single-field dual OSGS formulation and the coupled implicit dual
projection system**: `z_h` solves `IsOSGSDualSolution` if and only if there exists
`\xi_{h,\mathrm{d}} \in W_h` solving `IsCoupledOSGSDualSystem`. -/
theorem isOSGSDualSolution_iff_coupled [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h ↔
      ∃ ξ_hd : Lp ℝ 2 (mu.restrict Omega),
        IsCoupledOSGSDualSystem V_h k a s q mesh cell τ W_h L_h_star L_h z_h ξ_hd := by
  simp_rw [isOSGSDualSolution_iff_primal, isCoupledOSGSDualSystem_iff_primal]
  exact isOSGSPrimalSolution_iff_coupled V_h k (-a) s q hpart τ W_h L_h_star L_h z_h

omit [Fintype ι] [mu.IsAddHaarMeasure] in
/-- **Static condensation of the dual implicit projection degrees of freedom**: for the block
dual matrix system `[[K^*, -P^*_\tau], [D^*, M^*]] [z_n, \xi_{n,\mathrm{d}}]^T = [Q_\tau, Q]^T`
with invertible dual mass matrix `M^*`, eliminating `\xi_{n,\mathrm{d}}` yields the condensed
system `(K^* + P^*_\tau (M^*)^{-1} D^*) z_n = Q_\tau + P^*_\tau (M^*)^{-1} Q`. -/
theorem isCoupledOSGSDualMatrixSystem_iff_condensed {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {K_star : Matrix n n ℝ} {P_star_τ : Matrix n m ℝ}
    {D_star : Matrix m n ℝ} {M_star : Matrix m m ℝ} (hM : IsUnit M_star.det)
    (Q_τ z_n : n → ℝ) (Q_vec ξ_nd : m → ℝ) :
    IsCoupledOSGSMatrixSystem K_star P_star_τ D_star M_star Q_τ z_n Q_vec ξ_nd ↔
      (K_star + P_star_τ * M_star⁻¹ * D_star) *ᵥ z_n =
          Q_τ + (P_star_τ * M_star⁻¹) *ᵥ Q_vec ∧
        ξ_nd = M_star⁻¹ *ᵥ (Q_vec - D_star *ᵥ z_n) :=
  isCoupledOSGSMatrixSystem_iff_condensed hM Q_τ z_n Q_vec ξ_nd

omit [Fintype ι] [mu.IsAddHaarMeasure] in
/-- Adjoint block-matrix correspondence between the statically condensed primal matrix
`K + P_\tau M^{-1} D` and dual matrix `K^* + P^*_\tau (M^*)^{-1} D^*` when `K^* = K^T`,
`P^*_\tau = -D^T`, `D^* = -P_\tau^T`, and `(M^*)^T = M`. -/
theorem dualCondensedMatrix_eq_transpose {n m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix n n ℝ) (P_τ : Matrix n m ℝ) (D : Matrix m n ℝ) (M : Matrix m m ℝ) :
    Kᵀ + (-Dᵀ) * (Mᵀ)⁻¹ * (-P_τᵀ) = (K + P_τ * M⁻¹ * D)ᵀ := by
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [Matrix.mul_assoc]

end ImplicitDualSystem

end Papers.arxiv_2505_02946

end
