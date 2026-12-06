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

public import Papers.arxiv_2505_02946.OSGSDual

/-!
# VMS Goal-Oriented A Posteriori Error Estimation (`\eta_1`, `\eta_2`, Equivalence, and Norms)

Formalization of Section 4 of Khan, Codina, and Gravenkamp (`arXiv:2505.02946`):

1. **Explicit VMS goal-oriented error estimator `\eta_1` (Section 4.1)**: exact primal VMS error
   decomposition `u = u_h + u'_h + e'_p`, linearity identity `Q(u) - Q(u_h) = Q(u'_h) + Q(e'_p)`,
   local indicator `\eta_1^K = \langle q, \tau_K P^\perp(\mathcal{R} u_h) \rangle_K`, global
   estimator `\eta_1 = \sum_K \eta_1^K`, and uniform-`\tau` projection identity
   `\eta_1 = \tau_0 \langle P^\perp q, P^\perp(\mathcal{R} u_h) \rangle_\Omega`.
2. **Implicit duality-based goal-oriented error estimator `\eta_2` (Section 4.2)**: exact
   continuous and Galerkin duality error representations `Q(u) - Q(u_h) = B^*(z, u - u_h) =
   B(u - u_h, z) = B(u - u_h, z - z_h)`, exact OSGS residual-adjoint representation
   `Q(u) - Q(u_h) = \langle z - z_h, \mathcal{R} u_h \rangle_\Omega + \sum_K \langle \tau_K
   P^\perp(\mathcal{R} u_h), \mathcal{L}_h^* z_h \rangle_K`, local indicator
   `\eta_2^K = \langle \tau_K P^\perp(\mathcal{R}^* z_h), \mathcal{R} u_h \rangle_K + \langle
   \mathcal{L}_h^* z_h, \tau_K P^\perp(\mathcal{R} u_h) \rangle_K`, and global estimator
   `\eta_2 = \sum_K \eta_2^K`.
3. **Global equivalence `\eta_2 = \eta_1` and local/non-uniform discrepancy (Section 4.3)**:
   global identity `\eta_2 = \eta_1` when `\tau_K = \tau_0` is uniform across elements, alongside
   exact element-wise and non-uniform `\tau_K` discrepancy formulas showing why
   `\eta_1^K \neq \eta_2^K` locally.
4. **Discrete stabilized adjointness, stabilized QoI identity, and Verfürth's norms (Section 4.4)**:
   discrete adjoint identity `B^*_{\mathrm{stab}}(z_h, v_h) = B_{\mathrm{stab}}(v_h, z_h)` for
   uniform `\tau`, stabilized error representation
   `Q_{\mathrm{stab}}(u) - Q_{\mathrm{stab}}(u_h) = B_{\mathrm{stab}}(u - u_h, z - z_h)`, and
   Verfürth's norms `\|v\|_{B_2}` and `\|v\|_{B_1}` (with the corrected supremum denominator
   `\|w\|_{B_2}`) yielding `|B(u, v)| \le \|u\|_{B_1} \|v\|_{B_2}` and
   `|Q(u) - Q(u_h)| \le \|u - u_h\|_{B_1} \|z - z_h\|_{B_2}`.

## Main declarations

* `Papers.arxiv_2505_02946.primalSGSError`,
  `Papers.arxiv_2505_02946.cdrQoI_sub_eq_add_primalSGSError`,
  `Papers.arxiv_2505_02946.eta1Elem`, `Papers.arxiv_2505_02946.eta1ElemLp`,
  `Papers.arxiv_2505_02946.eta1Global`, `Papers.arxiv_2505_02946.eta1GlobalLp`,
  `Papers.arxiv_2505_02946.eta1GlobalLp_const_eq_inner_L2`.
* `Papers.arxiv_2505_02946.dualSGSError`,
  `Papers.arxiv_2505_02946.cdrQoI_sub_eq_cdrDualForm`,
  `Papers.arxiv_2505_02946.cdrQoI_sub_eq_cdrPrimalForm`,
  `Papers.arxiv_2505_02946.cdrQoI_sub_eq_cdrPrimalForm_sub_galerkin`,
  `Papers.arxiv_2505_02946.cdrQoI_sub_eq_weakResidual_add_pairing`,
  `Papers.arxiv_2505_02946.cdrQoI_sub_eq_osgsResidual_add_pairing`,
  `Papers.arxiv_2505_02946.cdrQoI_sub_eq_strongResidual_add_pairing`,
  `Papers.arxiv_2505_02946.cdrQoI_sub_eq_brokenStrongResidual_add_pairing`,
  `Papers.arxiv_2505_02946.eta2Elem`, `Papers.arxiv_2505_02946.eta2ElemLp`,
  `Papers.arxiv_2505_02946.eta2Global`, `Papers.arxiv_2505_02946.eta2GlobalLp`.
* `Papers.arxiv_2505_02946.eta2GlobalLp_const_eq_eta1GlobalLp`,
  `Papers.arxiv_2505_02946.eta2ElemLp_sub_eta1ElemLp`,
  `Papers.arxiv_2505_02946.eta2GlobalLp_sub_eta1GlobalLp`.
* `Papers.arxiv_2505_02946.osgsDualBilinearForm_const_eq_primal`,
  `Papers.arxiv_2505_02946.osgsDualLinearForm_sub_eq_osgsPrimalBilinearForm_sub`,
  `Papers.arxiv_2505_02946.osgsBrokenDualBilinearForm_const_eq_primal`,
  `Papers.arxiv_2505_02946.osgsBrokenDualLinearForm_sub_eq_osgsBrokenPrimalBilinearForm_sub`,
  `Papers.arxiv_2505_02946.verfurthB2Norm`, `Papers.arxiv_2505_02946.verfurthB1Norm`,
  `Papers.arxiv_2505_02946.abs_cdrPrimalForm_le_verfurthB1Norm_mul_verfurthB2Norm`,
  `Papers.arxiv_2505_02946.abs_cdrQoI_sub_le_verfurthB1Norm_mul_verfurthB2Norm`.

## Source correspondence

* `main.tex`:
  * Section 4.1 (Eqs. (36), (40)–(41)): `primalSGSError`, `eta1Elem`, `eta1Global`,
    `eta1ElemLp`, `eta1GlobalLp`.
  * Section 4.2 (Eq. (39)): `cdrQoI_sub_eq_osgsResidual_add_pairing`,
    `cdrQoI_sub_eq_brokenStrongResidual_add_pairing`, `eta2Elem`, `eta2Global`, `eta2ElemLp`,
    `eta2GlobalLp`.
  * Section 4.3 (Eq. (42)): `eta2GlobalLp_const_eq_eta1GlobalLp`,
    `eta2ElemLp_sub_eta1ElemLp`, `eta2GlobalLp_sub_eta1GlobalLp`.
  * Section 4.4 (lines 531–548):
    `osgsDualBilinearForm_const_eq_primal`,
    `osgsDualLinearForm_sub_eq_osgsPrimalBilinearForm_sub`,
    `osgsBrokenDualBilinearForm_const_eq_primal`,
    `osgsBrokenDualLinearForm_sub_eq_osgsBrokenPrimalBilinearForm_sub`, `verfurthB2Norm`,
    `verfurthB1Norm`, `abs_cdrPrimalForm_le_verfurthB1Norm_mul_verfurthB2Norm`,
    `abs_cdrQoI_sub_le_verfurthB1Norm_mul_verfurthB2Norm`.

## Formalization notes

* Section 4.3 (`main.tex`, lines 502–512, Eq. (42)) & Section 4.4 (`main.tex`, lines 523–530)
  (`arXiv:2505.02946v1`): `P_h` is the unweighted `L^2(\Omega)` orthogonal projection onto `V_h`,
  so `\eta_2 = \eta_1` and `B^*_{\mathrm{stab}}(z_h, v_h) = B_{\mathrm{stab}}(v_h, z_h)` hold
  when `\tau` is uniform across elements (or `P^\perp` is `\tau`-weighted) and differ by an
  explicit weighted commutator sum (`eta2GlobalLp_sub_eta1GlobalLp`) when `\tau_K` varies across
  elements.
* Section 4.4, display after line 543 (`arXiv:2505.02946v1`): the denominator in `\|v\|_{B_1}` is
  printed as `\|v\|_{B_2}` rather than `\|w\|_{B_2}`; `verfurthB1Norm` uses `\|w\|_{B_2}`
  (`w \neq 0`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Topology

/-! ### 1. Explicit VMS Goal-Oriented Error Estimator `\eta_1` -/

section ExplicitEstimator

section PointwiseExplicit

variable {ι : Type*}

/-- Pointwise unresolved primal subgrid-scale error
`e'_{\mathrm{p}} = u - u_h - u'_h` (`u = u_h + u'_h + e'_{\mathrm{p}}`). -/
@[nolint defsWithUnderscore]
def primalSGSError (u u_h u'_h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  u x - u_h x - u'_h x

/-- Definitional unfolding of `primalSGSError`. -/
theorem primalSGSError_def (u u_h u'_h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    primalSGSError u u_h u'_h x = u x - u_h x - u'_h x := by
  rfl

/-- Exact two-level decomposition `u(x) - u_h(x) = u'_h(x) + e'_{\mathrm{p}}(x)`. -/
theorem sub_eq_add_primalSGSError (u u_h u'_h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    u x - u_h x = u'_h x + primalSGSError u u_h u'_h x := by
  rw [primalSGSError_def]
  ring

/-- Element-wise explicit VMS goal-oriented error indicator
`\eta_1^K = \langle q, \tau_K P^\perp(\mathcal{R} u_h) \rangle_K` for pointwise functions. -/
@[nolint defsWithUnderscore]
def eta1Elem (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (q : EuclideanSpace ℝ ι → ℝ) {ιK : Type*} (τ : ιK → ℝ)
    (orthRes : EuclideanSpace ℝ ι → ℝ) (kIdx : ιK) : ℝ :=
  elemInner mu K q (osgsSubscale τ orthRes kIdx)

/-- Definitional unfolding of `eta1Elem`. -/
theorem eta1Elem_def (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (q : EuclideanSpace ℝ ι → ℝ) {ιK : Type*} (τ : ιK → ℝ)
    (orthRes : EuclideanSpace ℝ ι → ℝ) (kIdx : ιK) :
    eta1Elem mu K q τ orthRes kIdx = elemInner mu K q (osgsSubscale τ orthRes kIdx) := by
  rfl

/-- Factoring `\tau_K` out of `eta1Elem`: `\eta_1^K = \tau_K \langle q, P^\perp r \rangle_K`. -/
theorem eta1Elem_eq_tau_mul (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    (q : EuclideanSpace ℝ ι → ℝ) {ιK : Type*} (τ : ιK → ℝ)
    (orthRes : EuclideanSpace ℝ ι → ℝ) (kIdx : ιK) :
    eta1Elem mu K q τ orthRes kIdx = τ kIdx * elemInner mu K q orthRes := by
  rw [eta1Elem_def, show osgsSubscale τ orthRes kIdx = fun x ↦ τ kIdx * orthRes x from
    funext (osgsSubscale_def τ orthRes kIdx)]
  exact elemInner_smul_right mu K (τ kIdx) q orthRes

/-- Global explicit VMS goal-oriented error estimator `\eta_1 = \sum_K \eta_1^K` for pointwise
functions. -/
@[nolint defsWithUnderscore]
def eta1Global (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (q : EuclideanSpace ℝ ι → ℝ) (τ : ιK → ℝ)
    (orthRes : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ∑ K ∈ mesh, eta1Elem mu (cell K) q τ orthRes K

/-- Definitional unfolding of `eta1Global`. -/
theorem eta1Global_def (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (q : EuclideanSpace ℝ ι → ℝ) (τ : ιK → ℝ)
    (orthRes : EuclideanSpace ℝ ι → ℝ) :
    eta1Global mu mesh cell q τ orthRes = ∑ K ∈ mesh, eta1Elem mu (cell K) q τ orthRes K := by
  rfl

end PointwiseExplicit

section LpExplicit

variable {ι : Type*} {mu : Measure (EuclideanSpace ℝ ι)}
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- Exact two-level goal error decomposition `Q(u) - Q(u_h) = Q(u'_h) + Q(e'_{\mathrm{p}})`
in `H^1_0(\Omega)` where `e'_{\mathrm{p}} = u - u_h - u'_h`. -/
theorem cdrQoI_sub_eq_add_primalSGSError [Fintype ι] [mu.IsAddHaarMeasure]
    (q : Lp ℝ 2 (mu.restrict Omega)) (u u_h u'_h : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q u - cdrQoI q u_h = cdrQoI q u'_h + cdrQoI q (u - u_h - u'_h) := by
  rw [cdrQoI_sub, ← map_add, add_sub_cancel]

/-- Element-wise explicit OSGS goal-oriented error indicator in `L^2(\Omega)`:
`\eta_1^K = \tau_K \langle q, P^\perp r \rangle_K`. -/
@[nolint defsWithUnderscore]
def eta1ElemLp (mu : Measure (EuclideanSpace ℝ ι)) {Omega : Opens (EuclideanSpace ℝ ι)}
    (K : Set (EuclideanSpace ℝ ι)) {ιK : Type*} (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r : Lp ℝ 2 (mu.restrict Omega)) (kIdx : ιK) : ℝ :=
  τ kIdx * elemInner mu K q (osgsOrthProj W_h r)

/-- Definitional unfolding of `eta1ElemLp`. -/
theorem eta1ElemLp_def (mu : Measure (EuclideanSpace ℝ ι)) {Omega : Opens (EuclideanSpace ℝ ι)}
    (K : Set (EuclideanSpace ℝ ι)) {ιK : Type*} (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r : Lp ℝ 2 (mu.restrict Omega)) (kIdx : ιK) :
    eta1ElemLp mu K τ W_h q r kIdx = τ kIdx * elemInner mu K q (osgsOrthProj W_h r) := by
  rfl

/-- Agreement of `eta1ElemLp` with `eta1Elem` applied to `osgsOrthProj W_h r`. -/
theorem eta1ElemLp_eq_eta1Elem (mu : Measure (EuclideanSpace ℝ ι))
    {Omega : Opens (EuclideanSpace ℝ ι)} (K : Set (EuclideanSpace ℝ ι)) {ιK : Type*}
    (τ : ιK → ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r : Lp ℝ 2 (mu.restrict Omega)) (kIdx : ιK) :
    eta1ElemLp mu K τ W_h q r kIdx = eta1Elem mu K q τ (osgsOrthProj W_h r) kIdx :=
  (eta1Elem_eq_tau_mul mu K q τ (osgsOrthProj W_h r) kIdx).symm

/-- Global explicit OSGS goal-oriented error estimator in `L^2(\Omega)`:
`\eta_1 = \sum_{K \in \mathrm{mesh}} \langle q, \tau_K P^\perp r \rangle_K`. -/
@[nolint defsWithUnderscore]
def eta1GlobalLp (mu : Measure (EuclideanSpace ℝ ι)) {Omega : Opens (EuclideanSpace ℝ ι)}
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r : Lp ℝ 2 (mu.restrict Omega)) : ℝ :=
  osgsStabPairing mu mesh cell τ W_h r q

/-- Definitional unfolding of `eta1GlobalLp`. -/
theorem eta1GlobalLp_def (mu : Measure (EuclideanSpace ℝ ι))
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r : Lp ℝ 2 (mu.restrict Omega)) :
    eta1GlobalLp mu mesh cell τ W_h q r = osgsStabPairing mu mesh cell τ W_h r q := by
  rfl

/-- Element-sum decomposition `\eta_1 = \sum_{K \in \mathrm{mesh}} \eta_1^K`. -/
theorem eta1GlobalLp_eq_sum (mu : Measure (EuclideanSpace ℝ ι))
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r : Lp ℝ 2 (mu.restrict Omega)) :
    eta1GlobalLp mu mesh cell τ W_h q r = ∑ K ∈ mesh, eta1ElemLp mu (cell K) τ W_h q r K := by
  rw [eta1GlobalLp_def, osgsStabPairing_eq_sum_tau_mul]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [eta1ElemLp_def, elemInner_comm]

/-- Under a uniform stabilization parameter `\tau_K = \tau_0` across a measurable partition,
`\eta_1 = \tau_0 ⟪P^\perp q, P^\perp r⟫_{L^2(\Omega)}`. -/
theorem eta1GlobalLp_const_eq_inner_L2
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ₀ : ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r : Lp ℝ 2 (mu.restrict Omega)) :
    eta1GlobalLp mu mesh cell (fun _ ↦ τ₀) W_h q r =
      τ₀ * ⟪osgsOrthProj W_h q, osgsOrthProj W_h r⟫_ℝ := by
  rw [eta1GlobalLp_def, osgsStabPairing_const_eq_inner_L2 hpart,
    inner_osgsOrthProj_eq_inner_self, real_inner_comm]

end LpExplicit

end ExplicitEstimator

/-! ### 2. Implicit Duality-Based Error Estimator `\eta_2` and Exact Error Representations -/

section ImplicitEstimator

section DualityRepresentations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Left subtractivity of `cdrPrimalForm` on `H^1_0(\Omega)`. -/
theorem cdrPrimalForm_sub_left (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u₁ u₂ v : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s (u₁ - u₂) v = cdrPrimalForm k a s u₁ v - cdrPrimalForm k a s u₂ v := by
  have hmap := DFunLike.congr_fun
    ((cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound).map_sub u₁ u₂) v
  rw [sub_apply] at hmap
  simpa only [cdrPrimalFormL_apply] using hmap

private lemma cdrPrimalForm_add_right (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u v₁ v₂ : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s u (v₁ + v₂) = cdrPrimalForm k a s u v₁ + cdrPrimalForm k a s u v₂ := by
  have hmap :=
    (cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound u).map_add v₁ v₂
  simpa only [cdrPrimalFormL_apply] using hmap

private lemma cdrPrimalForm_sub_right (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u v₁ v₂ : TauCeti.W1p0 mu Omega 2) :
    cdrPrimalForm k a s u (v₁ - v₂) = cdrPrimalForm k a s u v₁ - cdrPrimalForm k a s u v₂ := by
  have hmap :=
    (cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound u).map_sub v₁ v₂
  simpa only [cdrPrimalFormL_apply] using hmap

omit [Fintype ι] [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- Pointwise unresolved dual subgrid-scale error
`e'_{\mathrm{d}} = z - z_h - z'_h` (`z = z_h + z'_h + e'_{\mathrm{d}}`). -/
@[nolint defsWithUnderscore]
def dualSGSError (z z_h z'_h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  z x - z_h x - z'_h x

omit [Fintype ι] [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- Definitional unfolding of `dualSGSError`. -/
theorem dualSGSError_def (z z_h z'_h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    dualSGSError z z_h z'_h x = z x - z_h x - z'_h x := by
  rfl

omit [Fintype ι] [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- Exact two-level dual decomposition `z(x) - z_h(x) = z'_h(x) + e'_{\mathrm{d}}(x)`. -/
theorem sub_eq_add_dualSGSError (z z_h z'_h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    z x - z_h x = z'_h x + dualSGSError z z_h z'_h x := by
  rw [dualSGSError_def]
  ring

/-- **Dual weak-form representation of goal error**: if `z \in H^1_0(\Omega)` solves the weak
dual problem `B^*(z, ·) = Q`, then `Q(u) - Q(u_h) = B^*(z, u - u_h)` for any
`u, u_h \in H^1_0(\Omega)`. -/
theorem cdrQoI_sub_eq_cdrDualForm (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {q : Lp ℝ 2 (mu.restrict Omega)} {z : TauCeti.W1p0 mu Omega 2}
    (hz : IsWeakDualCDR k a s q z) (u u_h : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q u - cdrQoI q u_h = cdrDualForm k a s z (u - u_h) := by
  rw [cdrQoI_sub, (isWeakDualCDR_def k a s q z).mp hz (u - u_h)]

/-- **Primal weak-form representation of goal error**: when `a` is essentially bounded and weakly
divergence-free on `\Omega` and `z` solves the weak dual problem `B^*(z, ·) = Q`,
`Q(u) - Q(u_h) = B(u - u_h, z)`. -/
theorem cdrQoI_sub_eq_cdrPrimalForm (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {q : Lp ℝ 2 (mu.restrict Omega)} {z : TauCeti.W1p0 mu Omega 2}
    (hz : IsWeakDualCDR k a s q z) (u u_h : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q u - cdrQoI q u_h = cdrPrimalForm k a s (u - u_h) z := by
  rw [cdrQoI_sub_eq_cdrDualForm k a s hz u u_h,
    cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z (u - u_h)]

/-- **Galerkin DWR goal-error representation**: when `u` solves the weak primal problem, `z`
solves the weak dual problem, `u_h` solves the Galerkin primal problem on `V_h`, and
`z_h \in V_h`, `Q(u) - Q(u_h) = B(u - u_h, z - z_h)`. -/
theorem cdrQoI_sub_eq_cdrPrimalForm_sub_galerkin
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} {u u_h z z_h : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z)
    (hu_h : IsGalerkinPrimalCDR V_h k a s f u_h) (hz_h : z_h ∈ V_h) :
    cdrQoI q u - cdrQoI q u_h = cdrPrimalForm k a s (u - u_h) (z - z_h) := by
  rw [cdrQoI_sub_eq_cdrPrimalForm k s ha_meas ha_bound hdiv hz u u_h,
    cdrPrimalForm_sub_right k s ha_meas ha_bound (u - u_h) z z_h,
    cdrPrimalForm_sub_left k s ha_meas ha_bound u u_h z_h,
    (isWeakPrimalCDR_def k a s f u).mp hu z_h,
    ((isGalerkinPrimalCDR_def V_h k a s f u_h).mp hu_h).2 z_h hz_h, sub_self, sub_zero]

/-- **Distributional OSGS residual-adjoint goal-error representation**: for any weak primal
solution `u`, weak dual solution `z`, stabilized OSGS primal solution `u_h \in V_h`, and
`z_h \in V_h`, `Q(u) - Q(u_h) = (L(z - z_h) - B(u_h, z - z_h)) + \sum_K \langle \tau_K
P^\perp(f - \mathcal{L}_h u_h), \mathcal{L}_h^* z_h \rangle_K`, without extra `H^2` regularity
on `u_h`. -/
theorem cdrQoI_sub_eq_weakResidual_add_pairing
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)}
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {u u_h z z_h : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z)
    (hosgs : IsOSGSPrimalSolution V_h k a s f mesh cell τ W_h L_h L_h_star u_h)
    (hz_h : z_h ∈ V_h) :
    cdrQoI q u - cdrQoI q u_h =
      (cdrForcing f (z - z_h) - cdrPrimalForm k a s u_h (z - z_h)) +
        osgsStabPairing mu mesh cell τ W_h (f - L_h u_h) (L_h_star z_h) := by
  have h1 : cdrQoI q u - cdrQoI q u_h = cdrForcing f z - cdrPrimalForm k a s u_h z := by
    rw [cdrQoI_sub_eq_cdrPrimalForm k (a := a) s ha_meas (beta := beta) ha_bound hdiv hz u u_h,
      cdrPrimalForm_sub_left k (a := a) s ha_meas (beta := beta) ha_bound u u_h z,
      (isWeakPrimalCDR_def k a s f u).mp hu z]
  have h2 : cdrForcing f (z - z_h) = cdrForcing f z - cdrForcing f z_h :=
    map_sub (cdrForcing f) z z_h
  have h3 : cdrPrimalForm k a s u_h (z - z_h) =
      cdrPrimalForm k a s u_h z - cdrPrimalForm k a s u_h z_h :=
    cdrPrimalForm_sub_right k (a := a) s ha_meas (beta := beta) ha_bound u_h z z_h
  have h4 : cdrPrimalForm k a s u_h z_h +
      osgsStabPairing mu mesh cell τ W_h (f - L_h u_h) (L_h_star z_h) = cdrForcing f z_h :=
    ((isOSGSPrimalSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hosgs).2 z_h hz_h
  linarith

omit [DecidableEq ι] in
private lemma setIntegral_sub_mul_w1pValue (f g : Lp ℝ 2 (mu.restrict Omega))
    (w : TauCeti.W1p0 mu Omega 2) :
    (∫ x in Omega, f x * TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu) -
        (∫ x in Omega, g x * TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu) =
      ∫ x in Omega, (f - g : Lp ℝ 2 (mu.restrict Omega)) x *
        TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu := by
  have hw := Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2))
  have hf : IntegrableOn (fun x ↦ f x *
      TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x) Omega mu :=
    (Lp.memLp f).integrable_mul hw
  have hg : IntegrableOn (fun x ↦ g x *
      TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x) Omega mu :=
    (Lp.memLp g).integrable_mul hw
  rw [← integral_sub hf hg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

/-- **Exact OSGS residual-adjoint goal-error representation**: when `u` solves the weak primal
problem `B(u, ·) = L`, `z` solves the weak dual problem `B^*(z, ·) = Q`, `u_h` solves the
stabilized OSGS primal problem on `V_h` and satisfies `B(u_h, v) = \int_\Omega (L_h u_h) v d\mu`
for all `v \in H^1_0(\Omega)`, and `z_h \in V_h`,
`Q(u) - Q(u_h) = \int_\Omega (f - \mathcal{L}_h u_h)(z - z_h) d\mu +
\sum_K \langle \tau_K P^\perp(f - \mathcal{L}_h u_h), \mathcal{L}_h^* z_h \rangle_K`. -/
theorem cdrQoI_sub_eq_osgsResidual_add_pairing
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)}
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {u u_h z z_h : TauCeti.W1p0 mu Omega 2}
    (hL_u_h : ∀ v : TauCeti.W1p0 mu Omega 2,
      cdrPrimalForm k a s u_h v =
        ∫ x in Omega, (L_h u_h) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu)
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z)
    (hosgs : IsOSGSPrimalSolution V_h k a s f mesh cell τ W_h L_h L_h_star u_h)
    (hz_h : z_h ∈ V_h) :
    cdrQoI q u - cdrQoI q u_h =
      (∫ x in Omega, (f - L_h u_h : Lp ℝ 2 (mu.restrict Omega)) x *
          TauCeti.W1p.value ((z - z_h : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu) +
        osgsStabPairing mu mesh cell τ W_h (f - L_h u_h) (L_h_star z_h) := by
  have hweak := cdrQoI_sub_eq_weakResidual_add_pairing V_h k s ha_meas ha_bound hdiv mesh cell τ W_h
    L_h L_h_star hu hz hosgs hz_h
  have hint_eq : cdrForcing f (z - z_h) - cdrPrimalForm k a s u_h (z - z_h) =
      ∫ x in Omega, (f - L_h u_h : Lp ℝ 2 (mu.restrict Omega)) x *
        TauCeti.W1p.value ((z - z_h : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu := by
    rw [cdrForcing_eq_setIntegral f (z - z_h), hL_u_h (z - z_h)]
    exact setIntegral_sub_mul_w1pValue f (L_h u_h) (z - z_h)
  linarith

/-- **Strong-representative OSGS residual-adjoint goal-error representation**: when `u_h` agrees
a.e. on `\Omega` with a `C^2(\Omega)` function `w_u` (`\Delta w_u \in L^2(\Omega)`) whose strong
operator `\mathcal{L} w_u` matches `L_h u_h` a.e.,
`Q(u) - Q(u_h) = \int_\Omega (f - \mathcal{L}_h u_h)(z - z_h) d\mu +
\sum_K \langle \tau_K P^\perp(f - \mathcal{L}_h u_h), \mathcal{L}_h^* z_h \rangle_K`. -/
theorem cdrQoI_sub_eq_strongResidual_add_pairing
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)}
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {u u_h z z_h : TauCeti.W1p0 mu Omega 2} {w_u : EuclideanSpace ℝ ι → ℝ}
    (hw_u : ContDiffOn ℝ 2 w_u Omega)
    (hu_ae : TauCeti.W1p.value (u_h : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict Omega] w_u)
    (hΔu : MemLp (Δ w_u) 2 (mu.restrict Omega))
    (hLu_ae : (L_h u_h : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] cdrStrongOp k a s w_u)
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z)
    (hosgs : IsOSGSPrimalSolution V_h k a s f mesh cell τ W_h L_h L_h_star u_h)
    (hz_h : z_h ∈ V_h) :
    cdrQoI q u - cdrQoI q u_h =
      (∫ x in Omega, (f - L_h u_h : Lp ℝ 2 (mu.restrict Omega)) x *
          TauCeti.W1p.value ((z - z_h : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu) +
        osgsStabPairing mu mesh cell τ W_h (f - L_h u_h) (L_h_star z_h) := by
  refine cdrQoI_sub_eq_osgsResidual_add_pairing V_h k s ha_meas ha_bound hdiv mesh cell τ W_h
    L_h L_h_star (fun v ↦ ?_) hu hz hosgs hz_h
  rw [cdrPrimalForm_eq_setIntegral_cdrStrongOp k a s hw_u hu_ae hΔu ha_meas ha_bound v]
  exact integral_congr_ae (hLu_ae.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- **Broken-`C^2` strong-residual OSGS goal-error representation**: for any globally `C^2(\Omega)`
representative `w_u` (`\Delta w_u \in L^2(\Omega)`) of a broken OSGS primal solution `u_h \in V_h`
and any broken-`C^2` dual test function `z_h \in V_h`,
`Q(u) - Q(u_h) = \int_\Omega (f - \mathcal{L}_{\mathrm{br}} u_h)(z - z_h) d\mu +
\sum_K \langle \tau_K P^\perp(f - \mathcal{L}_{\mathrm{br}} u_h),
\mathcal{L}^*_{\mathrm{br}} z_h \rangle_K`. -/
theorem cdrQoI_sub_eq_brokenStrongResidual_add_pairing
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    {ιK : Type*} {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {u u_h z z_h : TauCeti.W1p0 mu Omega 2} {w_u : EuclideanSpace ℝ ι → ℝ}
    (hw_u : ContDiffOn ℝ 2 w_u Omega)
    (hu_ae : TauCeti.W1p.value (u_h : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict Omega] w_u)
    (hΔu : MemLp (Δ w_u) 2 (mu.restrict Omega))
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z)
    (hosgs : IsBrokenOSGSPrimalSolution hpart V_h hVc2 k s ha_meas ha_bound f τ W_h u_h)
    (hu_mem : u_h ∈ V_h) (hz_h : z_h ∈ V_h) :
    cdrQoI q u - cdrQoI q u_h =
      (∫ x in Omega, (f - brokenCdrStrongOp hpart k s ha_meas ha_bound u_h (hVc2 hu_mem) :
            Lp ℝ 2 (mu.restrict Omega)) x *
          TauCeti.W1p.value ((z - z_h : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu) +
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))) τ W_h
          (f - brokenCdrStrongOp hpart k s ha_meas ha_bound u_h (hVc2 hu_mem))
          (brokenCdrAdjointOp hpart k s ha_meas ha_bound z_h (hVc2 hz_h)) := by
  let L_br := brokenCdrStrongOp hpart k s ha_meas ha_bound u_h (hVc2 hu_mem)
  have h1 : cdrQoI q u - cdrQoI q u_h = cdrForcing f z - cdrPrimalForm k a s u_h z := by
    rw [cdrQoI_sub_eq_cdrPrimalForm k (a := a) s ha_meas (beta := beta) ha_bound hdiv hz u u_h,
      cdrPrimalForm_sub_left k (a := a) s ha_meas (beta := beta) ha_bound u u_h z,
      (isWeakPrimalCDR_def k a s f u).mp hu z]
  have h2 := map_sub (cdrForcing f) z z_h
  have h3 := cdrPrimalForm_sub_right k (a := a) s ha_meas (beta := beta) ha_bound u_h z z_h
  have h4 := hosgs.2 z_h hz_h
  have hLu_ae : (L_br : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] cdrStrongOp k a s w_u :=
    ae_restrict_of_isMeasurablePartition hpart fun K hK ↦
      brokenCdrStrongOp_ae_eq_cell hpart k s ha_meas ha_bound u_h (hVc2 hu_mem) hK
        (hw_u.mono (hpart.subset_domain K hK))
        (hu_ae.filter_mono (ae_mono (Measure.restrict_mono (hpart.subset_domain K hK) le_rfl)))
  have hL_u_h : cdrPrimalForm k a s u_h (z - z_h) =
      ∫ x in Omega, L_br x * TauCeti.W1p.value ((z - z_h : TauCeti.W1p0 mu Omega 2) :
        TauCeti.W1p mu Omega 2) x ∂mu := by
    rw [cdrPrimalForm_eq_setIntegral_cdrStrongOp k a s hw_u hu_ae hΔu ha_meas ha_bound (z - z_h)]
    exact integral_congr_ae (hLu_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hint_eq := setIntegral_sub_mul_w1pValue f L_br (z - z_h)
  rw [← cdrForcing_eq_setIntegral f (z - z_h), ← hL_u_h] at hint_eq
  linarith

end DualityRepresentations

section Eta2PointwiseAndLp

variable {ι : Type*}

/-- Element-wise implicit duality-based VMS goal-oriented error indicator
`\eta_2^K = \langle \tau_K P^\perp(\mathcal{R}^* z_h), \mathcal{R} u_h \rangle_K +
\langle \mathcal{L}_h^* z_h, \tau_K P^\perp(\mathcal{R} u_h) \rangle_K`. -/
@[nolint defsWithUnderscore]
def eta2Elem (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    {ιK : Type*} (τ : ιK → ℝ)
    (dualOrthRes primalOrthRes dualOpZh primalResUh : EuclideanSpace ℝ ι → ℝ)
    (kIdx : ιK) : ℝ :=
  elemInner mu K (osgsSubscale τ dualOrthRes kIdx) primalResUh +
    elemInner mu K dualOpZh (osgsSubscale τ primalOrthRes kIdx)

/-- Definitional unfolding of `eta2Elem`. -/
theorem eta2Elem_def (mu : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι))
    {ιK : Type*} (τ : ιK → ℝ)
    (dualOrthRes primalOrthRes dualOpZh primalResUh : EuclideanSpace ℝ ι → ℝ)
    (kIdx : ιK) :
    eta2Elem mu K τ dualOrthRes primalOrthRes dualOpZh primalResUh kIdx =
      elemInner mu K (osgsSubscale τ dualOrthRes kIdx) primalResUh +
        elemInner mu K dualOpZh (osgsSubscale τ primalOrthRes kIdx) := by
  rfl

/-- Global implicit duality-based VMS goal-oriented error estimator
`\eta_2 = \sum_K \eta_2^K` for pointwise functions. -/
@[nolint defsWithUnderscore]
def eta2Global (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (dualOrthRes primalOrthRes dualOpZh primalResUh : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ∑ K ∈ mesh, eta2Elem mu (cell K) τ dualOrthRes primalOrthRes dualOpZh primalResUh K

/-- Definitional unfolding of `eta2Global`. -/
theorem eta2Global_def (mu : Measure (EuclideanSpace ℝ ι)) {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (dualOrthRes primalOrthRes dualOpZh primalResUh : EuclideanSpace ℝ ι → ℝ) :
    eta2Global mu mesh cell τ dualOrthRes primalOrthRes dualOpZh primalResUh =
      ∑ K ∈ mesh, eta2Elem mu (cell K) τ dualOrthRes primalOrthRes dualOpZh primalResUh K := by
  rfl

/-- Element-wise implicit duality-based OSGS goal-oriented error indicator in `L^2(\Omega)`:
`\eta_2^K = \tau_K \langle P^\perp r^*, r \rangle_K +
\tau_K \langle \mathcal{L}_h^* z_h, P^\perp r \rangle_K`. -/
@[nolint defsWithUnderscore]
def eta2ElemLp (mu : Measure (EuclideanSpace ℝ ι)) {Omega : Opens (EuclideanSpace ℝ ι)}
    (K : Set (EuclideanSpace ℝ ι)) {ιK : Type*} (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r_star r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) (kIdx : ιK) : ℝ :=
  τ kIdx * elemInner mu K (osgsOrthProj W_h r_star) r +
    τ kIdx * elemInner mu K Lstar_zh (osgsOrthProj W_h r)

/-- Definitional unfolding of `eta2ElemLp`. -/
theorem eta2ElemLp_def (mu : Measure (EuclideanSpace ℝ ι)) {Omega : Opens (EuclideanSpace ℝ ι)}
    (K : Set (EuclideanSpace ℝ ι)) {ιK : Type*} (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r_star r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) (kIdx : ιK) :
    eta2ElemLp mu K τ W_h r_star r Lstar_zh kIdx =
      τ kIdx * elemInner mu K (osgsOrthProj W_h r_star) r +
        τ kIdx * elemInner mu K Lstar_zh (osgsOrthProj W_h r) := by
  rfl

/-- Agreement of `eta2ElemLp` with `eta2Elem` applied to `osgsOrthProj W_h r_star` and
`osgsOrthProj W_h r`. -/
theorem eta2ElemLp_eq_eta2Elem (mu : Measure (EuclideanSpace ℝ ι))
    {Omega : Opens (EuclideanSpace ℝ ι)} (K : Set (EuclideanSpace ℝ ι)) {ιK : Type*}
    (τ : ιK → ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r_star r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) (kIdx : ιK) :
    eta2ElemLp mu K τ W_h r_star r Lstar_zh kIdx =
      eta2Elem mu K τ (osgsOrthProj W_h r_star) (osgsOrthProj W_h r) Lstar_zh r kIdx := by
  rw [eta2ElemLp_def, eta2Elem_def,
    show osgsSubscale τ (osgsOrthProj W_h r_star) kIdx =
      fun x ↦ τ kIdx * (osgsOrthProj W_h r_star) x from
      funext (osgsSubscale_def τ (osgsOrthProj W_h r_star) kIdx),
    show osgsSubscale τ (osgsOrthProj W_h r) kIdx =
      fun x ↦ τ kIdx * (osgsOrthProj W_h r) x from
      funext (osgsSubscale_def τ (osgsOrthProj W_h r) kIdx),
    elemInner_smul_left mu K (τ kIdx) _ r, elemInner_smul_right mu K (τ kIdx) Lstar_zh _]

/-- Global implicit duality-based OSGS goal-oriented error estimator in `L^2(\Omega)`:
`\eta_2 = \sum_{K \in \mathrm{mesh}} \eta_2^K`. -/
@[nolint defsWithUnderscore]
def eta2GlobalLp (mu : Measure (EuclideanSpace ℝ ι)) {Omega : Opens (EuclideanSpace ℝ ι)}
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r_star r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) : ℝ :=
  ∑ K ∈ mesh, eta2ElemLp mu (cell K) τ W_h r_star r Lstar_zh K

/-- Definitional unfolding of `eta2GlobalLp`. -/
theorem eta2GlobalLp_def (mu : Measure (EuclideanSpace ℝ ι))
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r_star r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) :
    eta2GlobalLp mu mesh cell τ W_h r_star r Lstar_zh =
      ∑ K ∈ mesh, eta2ElemLp mu (cell K) τ W_h r_star r Lstar_zh K := by
  rfl

/-- Decomposition of `\eta_2` into the sum of two OSGS stabilization pairings:
`\eta_2 = \sum_K \langle \tau_K P^\perp r^*, r \rangle_K +
\sum_K \langle \tau_K P^\perp r, \mathcal{L}_h^* z_h \rangle_K`. -/
theorem eta2GlobalLp_eq_stabPairing (mu : Measure (EuclideanSpace ℝ ι))
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} (mesh : Finset ιK)
    (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (r_star r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) :
    eta2GlobalLp mu mesh cell τ W_h r_star r Lstar_zh =
      osgsStabPairing mu mesh cell τ W_h r_star r +
        osgsStabPairing mu mesh cell τ W_h r Lstar_zh := by
  rw [eta2GlobalLp_def, osgsStabPairing_eq_sum_tau_mul, osgsStabPairing_eq_sum_tau_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [eta2ElemLp_def, elemInner_comm mu (cell K) Lstar_zh (osgsOrthProj W_h r)]

end Eta2PointwiseAndLp

end ImplicitEstimator

/-! ### 3. Global Equivalence `\eta_2 = \eta_1` and Element-Wise / Non-Uniform Discrepancy -/

section EstimatorEquivalence

variable {ι : Type*} {mu : Measure (EuclideanSpace ℝ ι)}
  {Omega : Opens (EuclideanSpace ℝ ι)}

private lemma elemInner_sub_lp'
    {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (u v w : Lp ℝ 2 (mu.restrict Omega)) {K : ιK} (hK : K ∈ mesh) :
    elemInner mu (cell K) (u - v : Lp ℝ 2 (mu.restrict Omega)) w =
      elemInner mu (cell K) u w - elemInner mu (cell K) v w := by
  have hae : (fun x ↦ (u - v : Lp ℝ 2 (mu.restrict Omega)) x * w x) =ᵐ[mu.restrict (cell K)]
      fun x ↦ u x * w x - v x * w x := by
    have hcoeK := (Lp.coeFn_sub u v).filter_mono
      (ae_mono (Measure.restrict_mono (hpart.subset_domain K hK) le_rfl))
    filter_upwards [hcoeK] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [elemInner_def, elemInner_def, elemInner_def, integral_congr_ae hae, integral_sub
    (hpart.integrableOn_mul_of_mem_L2 u w hK)
    (hpart.integrableOn_mul_of_mem_L2 v w hK)]

private lemma elemInner_orthProj_split
    {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (u v : Lp ℝ 2 (mu.restrict Omega)) {K : ιK} (hK : K ∈ mesh) :
    elemInner mu (cell K) (osgsOrthProj W_h u) v =
      elemInner mu (cell K) (osgsOrthProj W_h u) (osgsOrthProj W_h v) +
        elemInner mu (cell K) (osgsOrthProj W_h u) (osgsProj W_h v) := by
  have hae : (fun x ↦ (osgsOrthProj W_h u) x * v x) =ᵐ[mu.restrict (cell K)]
      fun x ↦ (osgsOrthProj W_h u) x * (osgsOrthProj W_h v) x +
        (osgsOrthProj W_h u) x * (osgsProj W_h v) x := by
    have h1 : (v : Lp ℝ 2 (mu.restrict Omega)) = osgsOrthProj W_h v + osgsProj W_h v := by
      rw [osgsOrthProj_apply]
      exact (sub_add_cancel v (osgsProj W_h v)).symm
    have h2 : (v : Lp ℝ 2 (mu.restrict Omega)) =ᵐ[mu.restrict Omega]
        fun x ↦ (osgsOrthProj W_h v) x + (osgsProj W_h v) x := by
      have hadd := Lp.coeFn_add (osgsOrthProj W_h v) (osgsProj W_h v)
      rw [← h1] at hadd
      exact hadd
    have hcoeK := h2.filter_mono
      (ae_mono (Measure.restrict_mono (hpart.subset_domain K hK) le_rfl))
    filter_upwards [hcoeK] with x hx
    rw [hx, mul_add]
  rw [elemInner_def, elemInner_def, elemInner_def, integral_congr_ae hae, integral_add
    (hpart.integrableOn_mul_of_mem_L2 (osgsOrthProj W_h u) (osgsOrthProj W_h v) hK)
    (hpart.integrableOn_mul_of_mem_L2 (osgsOrthProj W_h u) (osgsProj W_h v) hK)]

/-- **Global equivalence `\eta_2 = \eta_1` under uniform `\tau`**: when `r^* = q -
\mathcal{L}_h^* z_h` and `\tau_K = \tau_0` is constant across all elements `K \in \mathrm{mesh}`
partitioning `\Omega`, the implicit and explicit global goal-oriented error estimators coincide
identically: `\eta_2 = \eta_1`. -/
theorem eta2GlobalLp_const_eq_eta1GlobalLp
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ₀ : ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) :
    eta2GlobalLp mu mesh cell (fun _ ↦ τ₀) W_h (q - Lstar_zh) r Lstar_zh =
      eta1GlobalLp mu mesh cell (fun _ ↦ τ₀) W_h q r := by
  rw [eta2GlobalLp_eq_stabPairing, eta1GlobalLp_def,
    osgsStabPairing_const_symm hpart τ₀ W_h r Lstar_zh,
    ← osgsStabPairing_add_left hpart (fun _ ↦ τ₀) W_h (q - Lstar_zh) Lstar_zh r,
    sub_add_cancel, osgsStabPairing_const_symm hpart τ₀ W_h q r]

/-- **Element-wise non-equivalence identity for `\eta_2^K - \eta_1^K`**: on any single cell
`K \in \mathrm{mesh}` with `r^* = q - \mathcal{L}_h^* z_h`,
`\eta_2^K - \eta_1^K = \tau_K (\langle P_h r, P^\perp(q - \mathcal{L}_h^* z_h) \rangle_K -
\langle P^\perp r, P_h(q - \mathcal{L}_h^* z_h) \rangle_K)`. -/
theorem eta2ElemLp_sub_eta1ElemLp
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) {K : ιK} (hK : K ∈ mesh) :
    eta2ElemLp mu (cell K) τ W_h (q - Lstar_zh) r Lstar_zh K -
        eta1ElemLp mu (cell K) τ W_h q r K =
      τ K * (elemInner mu (cell K) (osgsProj W_h r) (osgsOrthProj W_h (q - Lstar_zh)) -
        elemInner mu (cell K) (osgsOrthProj W_h r) (osgsProj W_h (q - Lstar_zh))) := by
  have h1 : elemInner mu (cell K) (osgsOrthProj W_h (q - Lstar_zh)) r =
      elemInner mu (cell K) (osgsOrthProj W_h (q - Lstar_zh)) (osgsOrthProj W_h r) +
        elemInner mu (cell K) (osgsOrthProj W_h (q - Lstar_zh)) (osgsProj W_h r) :=
    elemInner_orthProj_split hpart W_h (q - Lstar_zh) r hK
  have h2 : elemInner mu (cell K) q (osgsOrthProj W_h r) =
      elemInner mu (cell K) (q - Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) (osgsOrthProj W_h r) +
        elemInner mu (cell K) Lstar_zh (osgsOrthProj W_h r) := by
    have hsub := elemInner_sub_lp' hpart q Lstar_zh (osgsOrthProj W_h r) hK
    linarith
  have h3 : elemInner mu (cell K) (q - Lstar_zh : Lp ℝ 2 (mu.restrict Omega))
        (osgsOrthProj W_h r) =
      elemInner mu (cell K) (osgsOrthProj W_h r) (osgsOrthProj W_h (q - Lstar_zh)) +
        elemInner mu (cell K) (osgsOrthProj W_h r) (osgsProj W_h (q - Lstar_zh)) := by
    rw [elemInner_comm]
    exact elemInner_orthProj_split hpart W_h r (q - Lstar_zh) hK
  rw [eta2ElemLp_def, eta1ElemLp_def, h1, h2, h3,
    elemInner_comm mu (cell K) (osgsOrthProj W_h (q - Lstar_zh)) (osgsOrthProj W_h r),
    elemInner_comm mu (cell K) (osgsOrthProj W_h (q - Lstar_zh)) (osgsProj W_h r)]
  ring

/-- **Global weighted-commutator discrepancy under element-dependent `\tau_K`**: for arbitrary
`\tau : ιK \to \mathbb{R}`,
`\eta_2 - \eta_1 = \sum_{K \in \mathrm{mesh}} \tau_K (\langle P_h r, P^\perp r^* \rangle_K -
\langle P^\perp r, P_h r^* \rangle_K)`. -/
theorem eta2GlobalLp_sub_eta1GlobalLp
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) :
    eta2GlobalLp mu mesh cell τ W_h (q - Lstar_zh) r Lstar_zh -
        eta1GlobalLp mu mesh cell τ W_h q r =
      ∑ K ∈ mesh, τ K *
        (elemInner mu (cell K) (osgsProj W_h r) (osgsOrthProj W_h (q - Lstar_zh)) -
          elemInner mu (cell K) (osgsOrthProj W_h r) (osgsProj W_h (q - Lstar_zh))) := by
  rw [eta2GlobalLp_def, eta1GlobalLp_eq_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun K hK ↦
    eta2ElemLp_sub_eta1ElemLp hpart τ W_h q r Lstar_zh hK

end EstimatorEquivalence

/-! ### 4. Stabilized Adjointness, Stabilized QoI Identity, and Verfürth's Norms -/

section StabilizedAdjointAndVerfurthNorms

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- **Discrete stabilized adjoint identity under uniform `\tau`**: when `a` is essentially bounded
and weakly divergence-free on `\Omega` and `\tau_K = \tau_0` is uniform across `mesh`,
`B^*_{\mathrm{stab}}(z_h, v_h) = B_{\mathrm{stab}}(v_h, z_h)` for all
`z_h, v_h \in H^1_0(\Omega)`. -/
theorem osgsDualBilinearForm_const_eq_primal [DecidableEq ι] (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ₀ : ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h_star L_h z_h v_h =
      osgsPrimalBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star v_h z_h := by
  rw [osgsDualBilinearForm_def, osgsPrimalBilinearForm_def,
    cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z_h v_h,
    osgsStabPairing_const_symm hpart τ₀ W_h (L_h_star z_h) (L_h v_h)]

/-- **Stabilized QoI error representation**: under uniform `\tau_K = \tau_0`, bounded weakly
divergence-free convection `a`, consistent exact solutions `u` (`B(u, ·) = L`, `\mathcal{L}_h u =
f`) and `z` (`B^*(z, ·) = Q`, `\mathcal{L}_h^* z = q`), and OSGS primal solution `u_h \in V_h`,
`Q_{\mathrm{stab}}(u) - Q_{\mathrm{stab}}(u_h) = B_{\mathrm{stab}}(u - u_h, z - z_h)` for every
`z_h \in V_h`. -/
theorem osgsDualLinearForm_sub_eq_osgsPrimalBilinearForm_sub [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)}
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ₀ : ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {u u_h z z_h : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakPrimalCDR k a s f u) (hu_strong : L_h u = f)
    (hz : IsWeakDualCDR k a s q z) (hz_strong : L_h_star z = q)
    (hosgs_u : IsOSGSPrimalSolution V_h k a s f mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star u_h)
    (hz_h : z_h ∈ V_h) :
    osgsDualLinearForm q mesh cell (fun _ ↦ τ₀) W_h L_h u -
        osgsDualLinearForm q mesh cell (fun _ ↦ τ₀) W_h L_h u_h =
      osgsPrimalBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star
        (u - u_h) (z - z_h) := by
  have hQsub : osgsDualLinearForm q mesh cell (fun _ ↦ τ₀) W_h L_h u -
      osgsDualLinearForm q mesh cell (fun _ ↦ τ₀) W_h L_h u_h =
      osgsDualLinearForm q mesh cell (fun _ ↦ τ₀) W_h L_h (u - u_h) := by
    rw [osgsDualLinearForm_def, osgsDualLinearForm_def, osgsDualLinearForm_def, ← cdrQoI_sub]
    have hLsub : osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h q (L_h (u - u_h)) =
        osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h q (L_h u) -
          osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h q (L_h u_h) :=
      (congrArg (osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h q) (L_h.map_sub u u_h)).trans
        (osgsStabPairing_sub_right hpart (fun _ ↦ τ₀) W_h q (L_h u) (L_h u_h))
    linarith
  have hdual_cons := osgsDualBilinearForm_eq_linear_of_exact k a s q mesh cell (fun _ ↦ τ₀)
    W_h L_h_star L_h hz hz_strong (u - u_h)
  have hadj := osgsDualBilinearForm_const_eq_primal k s ha_meas ha_bound hdiv hpart τ₀
    W_h L_h L_h_star z (u - u_h)
  have horth := osgsPrimalBilinearForm_sub_eq_zero V_h k (a := a) s ha_meas (beta := beta) ha_bound
    f hpart (fun _ ↦ τ₀) W_h L_h L_h_star hu hu_strong hosgs_u hz_h
  have hBsplit : osgsPrimalBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star (u - u_h) z =
      osgsPrimalBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star (u - u_h) (z - z_h) +
        osgsPrimalBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star (u - u_h) z_h := by
    have hz_eq : z = (z - z_h) + z_h := (sub_add_cancel z z_h).symm
    have hBadd : ∀ w₁ w₂ : TauCeti.W1p0 mu Omega 2,
        osgsPrimalBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star (u - u_h) (w₁ + w₂) =
          osgsPrimalBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star (u - u_h) w₁ +
            osgsPrimalBilinearForm k a s mesh cell (fun _ ↦ τ₀) W_h L_h L_h_star
              (u - u_h) w₂ := by
      intro w₁ w₂
      have h1 := cdrPrimalForm_add_right k (a := a) s ha_meas (beta := beta) ha_bound
        (u - u_h) w₁ w₂
      have h2 : osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (L_h (u - u_h))
            (L_h_star (w₁ + w₂)) =
          osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (L_h (u - u_h)) (L_h_star w₁) +
            osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (L_h (u - u_h)) (L_h_star w₂) := by
        have s1 := osgsStabPairing_const_symm hpart τ₀ W_h (L_h (u - u_h)) (L_h_star (w₁ + w₂))
        have s2 := osgsStabPairing_const_symm hpart τ₀ W_h (L_h (u - u_h)) (L_h_star w₁)
        have s3 := osgsStabPairing_const_symm hpart τ₀ W_h (L_h (u - u_h)) (L_h_star w₂)
        have s4 : osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (L_h_star (w₁ + w₂))
              (L_h (u - u_h)) =
            osgsStabPairing mu mesh cell (fun _ ↦ τ₀) W_h (L_h_star w₁ + L_h_star w₂)
              (L_h (u - u_h)) := by
          rw [L_h_star.map_add w₁ w₂]
        have s5 := osgsStabPairing_add_left hpart (fun _ ↦ τ₀) W_h (L_h_star w₁) (L_h_star w₂)
          (L_h (u - u_h))
        linarith
      simp only [osgsPrimalBilinearForm_def]
      linarith
    conv_lhs => rhs; rw [hz_eq]
    exact hBadd (z - z_h) z_h
  linarith

/-- **Broken-`C^2` discrete stabilized adjoint identity under uniform `\tau`**: when `a` is
essentially bounded and weakly divergence-free on `\Omega` and `\tau_K = \tau_0` is uniform
across `mesh`, `B^*_{\mathrm{stab}}(z_h, v_h) = B_{\mathrm{stab}}(v_h, z_h)` for all
broken-`C^2` functions `z_h, v_h \in H^1_0(\Omega)`. -/
theorem osgsBrokenDualBilinearForm_const_eq_primal [DecidableEq ι] {ιK : Type*}
    {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (τ₀ : ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (z_h v_h : TauCeti.W1p0 mu Omega 2)
    (hz : IsBrokenC2On mu mesh openCell z_h) (hv : IsBrokenC2On mu mesh openCell v_h) :
    osgsBrokenDualBilinearForm hpart k s ha_meas ha_bound (fun _ ↦ τ₀) W_h z_h v_h hz hv =
      osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound (fun _ ↦ τ₀) W_h
        v_h z_h hv hz := by
  rw [osgsBrokenDualBilinearForm_def, osgsBrokenPrimalBilinearForm_def,
    cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z_h v_h,
    osgsStabPairing_const_symm hpart τ₀ W_h
      (brokenCdrAdjointOp hpart k s ha_meas ha_bound z_h hz)
      (brokenCdrStrongOp hpart k s ha_meas ha_bound v_h hv)]

/-- **Broken-`C^2` stabilized QoI error representation**: under uniform `\tau_K = \tau_0`,
bounded weakly divergence-free convection `a`, consistent broken-`C^2` exact solutions `u`
(`B(u, ·) = L`, `\mathcal{L}_{\mathrm{br}} u = f`) and `z` (`B^*(z, ·) = Q`,
`\mathcal{L}^*_{\mathrm{br}} z = q`), and broken OSGS primal solution `u_h \in V_h`,
`Q_{\mathrm{stab}}(u) - Q_{\mathrm{stab}}(u_h) = B_{\mathrm{stab}}(u - u_h, z - z_h)` for
every `z_h \in V_h`. -/
theorem osgsBrokenDualLinearForm_sub_eq_osgsBrokenPrimalBilinearForm_sub [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    {ιK : Type*} {mesh : Finset ιK} {openCell : ιK → Opens (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι))))
    (hVc2 : V_h ≤ brokenC2Submodule mu Omega mesh openCell hpart.subset_domain)
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} (τ₀ : ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    {u u_h z z_h : TauCeti.W1p0 mu Omega 2}
    (hu_c2 : IsBrokenC2On mu mesh openCell u) (hz_c2 : IsBrokenC2On mu mesh openCell z)
    (hu : IsWeakPrimalCDR k a s f u)
    (hu_strong : brokenCdrStrongOp hpart k s ha_meas ha_bound u hu_c2 = f)
    (hz : IsWeakDualCDR k a s q z)
    (hz_strong : brokenCdrAdjointOp hpart k s ha_meas ha_bound z hz_c2 = q)
    (hosgs_u : IsBrokenOSGSPrimalSolution hpart V_h hVc2 k s ha_meas ha_bound f (fun _ ↦ τ₀)
      W_h u_h)
    (hu_mem : u_h ∈ V_h) (hz_h : z_h ∈ V_h) :
    osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q (fun _ ↦ τ₀) W_h u hu_c2 -
        osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q (fun _ ↦ τ₀) W_h u_h
          (hVc2 hu_mem) =
      osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound (fun _ ↦ τ₀) W_h
        (u - u_h) (z - z_h)
        (isBrokenC2On_sub hpart.subset_domain hu_c2 (hVc2 hu_mem))
        (isBrokenC2On_sub hpart.subset_domain hz_c2 (hVc2 hz_h)) := by
  let hu_sub := isBrokenC2On_sub hpart.subset_domain hu_c2 (hVc2 hu_mem)
  let hz_sub := isBrokenC2On_sub hpart.subset_domain hz_c2 (hVc2 hz_h)
  have hQsub : osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q (fun _ ↦ τ₀) W_h u hu_c2 -
      osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q (fun _ ↦ τ₀) W_h u_h
        (hVc2 hu_mem) =
      osgsBrokenDualLinearForm hpart k s ha_meas ha_bound q (fun _ ↦ τ₀) W_h (u - u_h) hu_sub := by
    have hdef1 := osgsBrokenDualLinearForm_def hpart k s ha_meas ha_bound q (fun _ ↦ τ₀) W_h
      u hu_c2
    have hdef2 := osgsBrokenDualLinearForm_def hpart k s ha_meas ha_bound q (fun _ ↦ τ₀) W_h
      u_h (hVc2 hu_mem)
    have hdef3 := osgsBrokenDualLinearForm_def hpart k s ha_meas ha_bound q (fun _ ↦ τ₀) W_h
      (u - u_h) hu_sub
    have hQ := cdrQoI_sub q u u_h
    have hL1 := congrArg (osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
      (fun _ ↦ τ₀) W_h q) (brokenCdrStrongOp_sub hpart k s ha_meas ha_bound u u_h hu_c2
      (hVc2 hu_mem))
    have hL2 := osgsStabPairing_sub_right hpart (fun _ ↦ τ₀) W_h q
      (brokenCdrStrongOp hpart k s ha_meas ha_bound u hu_c2)
      (brokenCdrStrongOp hpart k s ha_meas ha_bound u_h (hVc2 hu_mem))
    rw [hdef1, hdef2, hdef3]
    linarith
  have hdual_cons := osgsBrokenDualBilinearForm_eq_linear_of_exact hpart k s ha_meas ha_bound q
    (fun _ ↦ τ₀) W_h hz_c2 hz hz_strong (u - u_h) hu_sub
  have hadj := osgsBrokenDualBilinearForm_const_eq_primal hpart k s ha_meas ha_bound hdiv τ₀
    W_h z (u - u_h) hz_c2 hu_sub
  have horth := osgsBrokenPrimalBilinearForm_sub_eq_zero hpart V_h hVc2 k s ha_meas ha_bound f
    (fun _ ↦ τ₀) W_h hu_c2 hu hu_strong hosgs_u hu_mem hz_h
  have hBsplit : osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound (fun _ ↦ τ₀) W_h
        (u - u_h) z hu_sub hz_c2 =
      osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound (fun _ ↦ τ₀) W_h
          (u - u_h) (z - z_h) hu_sub hz_sub +
        osgsBrokenPrimalBilinearForm hpart k s ha_meas ha_bound (fun _ ↦ τ₀) W_h
          (u - u_h) z_h hu_sub (hVc2 hz_h) := by
    let Lu := brokenCdrStrongOp hpart k s ha_meas ha_bound (u - u_h) hu_sub
    let Lz₁ := brokenCdrAdjointOp hpart k s ha_meas ha_bound (z - z_h) hz_sub
    let Lz₂ := brokenCdrAdjointOp hpart k s ha_meas ha_bound z_h (hVc2 hz_h)
    have h1 := cdrPrimalForm_add_right k (a := a) s ha_meas (beta := beta) ha_bound
      (u - u_h) (z - z_h) z_h
    rw [sub_add_cancel] at h1
    have hLz : brokenCdrAdjointOp hpart k s ha_meas ha_bound z hz_c2 = Lz₁ + Lz₂ := by
      have hre : brokenCdrAdjointOp hpart k s ha_meas ha_bound z hz_c2 =
          brokenCdrAdjointOp hpart k s ha_meas ha_bound ((z - z_h) + z_h)
            (isBrokenC2On_add hpart.subset_domain hz_sub (hVc2 hz_h)) := by
        congr 1; exact (sub_add_cancel z z_h).symm
      exact hre.trans (brokenCdrAdjointOp_add hpart k s ha_meas ha_bound (z - z_h) z_h
        hz_sub (hVc2 hz_h))
    have h2 : osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
          (fun _ ↦ τ₀) W_h Lu (brokenCdrAdjointOp hpart k s ha_meas ha_bound z hz_c2) =
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
            (fun _ ↦ τ₀) W_h Lu Lz₁ +
          osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
            (fun _ ↦ τ₀) W_h Lu Lz₂ := by
      rw [hLz, osgsStabPairing_const_symm hpart τ₀ W_h Lu (Lz₁ + Lz₂),
        osgsStabPairing_const_symm hpart τ₀ W_h Lu Lz₁,
        osgsStabPairing_const_symm hpart τ₀ W_h Lu Lz₂]
      exact osgsStabPairing_add_left hpart (fun _ ↦ τ₀) W_h Lz₁ Lz₂ Lu
    simp only [osgsBrokenPrimalBilinearForm_def]
    change cdrPrimalForm k a s (u - u_h) z -
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
          (fun _ ↦ τ₀) W_h Lu (brokenCdrAdjointOp hpart k s ha_meas ha_bound z hz_c2) =
      (cdrPrimalForm k a s (u - u_h) (z - z_h) -
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
          (fun _ ↦ τ₀) W_h Lu Lz₁) +
      (cdrPrimalForm k a s (u - u_h) z_h -
        osgsStabPairing mu mesh (fun K ↦ (openCell K : Set (EuclideanSpace ℝ ι)))
          (fun _ ↦ τ₀) W_h Lu Lz₂)
    linarith
  linarith

/-- Verfürth's symmetric energy norm on `H^1_0(\Omega)`:
`\|v\|_{B_2} = \sqrt{k \|\nabla v\|_{L^2(\Omega)}^2 + s \|v\|_{L^2(\Omega)}^2}`. -/
@[nolint defsWithUnderscore]
def verfurthB2Norm (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (k s : ℝ) (v : TauCeti.W1p0 mu Omega 2) : ℝ :=
  Real.sqrt (k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
    s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2)

/-- Definitional unfolding of `verfurthB2Norm`. -/
theorem verfurthB2Norm_def (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (k s : ℝ) (v : TauCeti.W1p0 mu Omega 2) :
    verfurthB2Norm mu Omega k s v =
      Real.sqrt (k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2) := by
  rfl

/-- Nonnegativity of `verfurthB2Norm`. -/
theorem verfurthB2Norm_nonneg (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (k s : ℝ) (v : TauCeti.W1p0 mu Omega 2) :
    0 ≤ verfurthB2Norm mu Omega k s v :=
  Real.sqrt_nonneg _

/-- Squared identity `\|v\|_{B_2}^2 = k \|\nabla v\|_{L^2(\Omega)}^2 + s \|v\|_{L^2(\Omega)}^2`
for `k \ge 0` and `s \ge 0`. -/
theorem verfurthB2Norm_sq (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s)
    (v : TauCeti.W1p0 mu Omega 2) :
    verfurthB2Norm mu Omega k s v ^ 2 =
      k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
  rw [verfurthB2Norm_def, Real.sq_sqrt (by positivity)]

private lemma w1p_value_neg (v : TauCeti.W1p0 mu Omega 2) :
    TauCeti.W1p.value ((-v : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      -TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) := by
  have h0 : ((-v : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      -(v : TauCeti.W1p mu Omega 2) := rfl
  rw [h0, ← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]

private lemma w1p_gradient_neg (v : TauCeti.W1p0 mu Omega 2) :
    TauCeti.W1p.gradient ((-v : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      -TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) := by
  have h0 : ((-v : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      -(v : TauCeti.W1p mu Omega 2) := rfl
  rw [h0, ← TauCeti.W1p.gradientL_apply, map_neg, TauCeti.W1p.gradientL_apply]

private lemma w1p_value_zero :
    TauCeti.W1p.value ((0 : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) = 0 := by
  have h0 : ((0 : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) = 0 := rfl
  rw [h0, ← TauCeti.W1p.valueL_apply, map_zero]

private lemma w1p_gradient_zero :
    TauCeti.W1p.gradient ((0 : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) = 0 := by
  have h0 : ((0 : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) = 0 := rfl
  rw [h0, ← TauCeti.W1p.gradientL_apply, map_zero]

/-- Symmetry of `verfurthB2Norm` under negation: `\|-v\|_{B_2} = \|v\|_{B_2}`. -/
theorem verfurthB2Norm_neg (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (k s : ℝ) (v : TauCeti.W1p0 mu Omega 2) :
    verfurthB2Norm mu Omega k s (-v) = verfurthB2Norm mu Omega k s v := by
  rw [verfurthB2Norm_def, verfurthB2Norm_def, w1p_gradient_neg, w1p_value_neg, norm_neg, norm_neg]

/-- Strict positivity of `verfurthB2Norm` on nonzero functions in `H^1_0(\Omega)` whenever `k > 0`,
`s \ge 0`, and a Poincaré inequality holds on `H^1_0(\Omega)`. -/
theorem verfurthB2Norm_pos_of_ne_zero {k s P : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (hpoincare : ∀ v : TauCeti.W1p0 mu Omega 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ≤
        P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖)
    {v : TauCeti.W1p0 mu Omega 2} (hv : v ≠ 0) :
    0 < verfurthB2Norm mu Omega k s v := by
  rw [verfurthB2Norm_def, Real.sqrt_pos]
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hnorm_eq : ‖v‖ ^ 2 =
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (v : TauCeti.W1p mu Omega 2)
  have hp : ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 ≤
      P ^ 2 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
    have h1 := hpoincare v
    have h0 : 0 ≤ ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ := norm_nonneg _
    nlinarith
  have hg_pos : 0 < ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
    by_contra hg_le
    push Not at hg_le
    have hg0 : ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 = 0 :=
      le_antisymm hg_le (sq_nonneg _)
    rw [hg0, mul_zero] at hp
    have hv0 : ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 = 0 :=
      le_antisymm hp (sq_nonneg _)
    linarith
  have hs_nonneg : 0 ≤ s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 := by positivity
  linarith [mul_pos hk hg_pos]

/-- Set of dual convective Rayleigh quotients
`\{\langle a \cdot \nabla v, w \rangle_\Omega / \|w\|_{B_2} : w \in H^1_0(\Omega) \setminus \{0\}\}`
entering Verfürth's `\|v\|_{B_1}` norm. -/
@[nolint defsWithUnderscore]
def verfurthConvectiveQuotients (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (v : TauCeti.W1p0 mu Omega 2) : Set ℝ :=
  {r : ℝ | ∃ w : TauCeti.W1p0 mu Omega 2, w ≠ 0 ∧
    r = (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
      TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu) / verfurthB2Norm mu Omega k s w}

/-- Definitional unfolding of `verfurthConvectiveQuotients`. -/
theorem verfurthConvectiveQuotients_def (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (v : TauCeti.W1p0 mu Omega 2) :
    verfurthConvectiveQuotients mu Omega k a s v =
      {r : ℝ | ∃ w : TauCeti.W1p0 mu Omega 2, w ≠ 0 ∧
        r = (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu) /
            verfurthB2Norm mu Omega k s w} := by
  rfl

/-- Verfürth's dual-convection norm on `H^1_0(\Omega)`:
`\|v\|_{B_1} = \|v\|_{B_2} + \sup_{w \in H^1_0(\Omega) \setminus \{0\}}
\langle a \cdot \nabla v, w \rangle_\Omega / \|w\|_{B_2}`. -/
@[nolint defsWithUnderscore]
def verfurthB1Norm (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (s : ℝ) (v : TauCeti.W1p0 mu Omega 2) : ℝ :=
  verfurthB2Norm mu Omega k s v + sSup (verfurthConvectiveQuotients mu Omega k a s v)

/-- Definitional unfolding of `verfurthB1Norm`. -/
theorem verfurthB1Norm_def (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (s : ℝ) (v : TauCeti.W1p0 mu Omega 2) :
    verfurthB1Norm mu Omega k a s v =
      verfurthB2Norm mu Omega k s v + sSup (verfurthConvectiveQuotients mu Omega k a s v) := by
  rfl

private lemma abs_setIntegral_inner_grad_mul_le {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (u v : TauCeti.W1p0 mu Omega 2) :
    |∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu| ≤
      max beta 0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ *
        ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ := by
  have hu_g := Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2))
  have hv_v := Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))
  have hpt : ∀ᵐ x ∂mu.restrict Omega,
      ‖⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖ ≤
        max beta 0 * (‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
          ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖) := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((ha_bound x hx).trans (le_max_left beta 0))
          (norm_nonneg _)))
      (abs_nonneg _)
  have hint_norm : Integrable (fun x ↦
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
        ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖) (mu.restrict Omega) :=
    hu_g.norm.integrable_mul hv_v.norm
  have hnorm_int : ‖∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu‖ ≤
      ∫ x in Omega, max beta 0 * (‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
        ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖) ∂mu :=
    norm_integral_le_of_norm_le (hint_norm.const_mul (max beta 0)) hpt
  rw [Real.norm_eq_abs, integral_const_mul] at hnorm_int
  have hcs : ∫ x in Omega, ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
        ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖ ∂mu ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ *
        ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ := by
    let gLp := hu_g.norm.toLp (fun x ↦ ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖)
    let vLp := hv_v.norm.toLp (fun x ↦ ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖)
    have hle := (le_abs_self ⟪gLp, vLp⟫_ℝ).trans (abs_real_inner_le_norm gLp vLp)
    have hnorm1 : ‖gLp‖ = ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ := by
      rw [Lp.norm_toLp _ hu_g.norm, eLpNorm_norm]
      · rfl
      · exact Lp.aestronglyMeasurable _
    have hnorm2 : ‖vLp‖ = ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ := by
      rw [Lp.norm_toLp _ hv_v.norm, eLpNorm_norm]
      · rfl
      · exact Lp.aestronglyMeasurable _
    have hint_eq : ∫ x in Omega, ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
          ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖ ∂mu = ⟪gLp, vLp⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_g.norm.coeFn_toLp, hv_v.norm.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hint_eq]
    exact hle.trans_eq (by rw [hnorm1, hnorm2])
  exact hnorm_int.trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (le_max_right beta 0))

/-- Boundedness above of `verfurthConvectiveQuotients` whenever `k > 0`, `s \ge 0`, `a` is
essentially bounded, and a Poincaré inequality holds on `H^1_0(\Omega)`. -/
theorem bddAbove_verfurthConvectiveQuotients_of_poincare {k s P : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (hP : 0 ≤ P) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hpoincare : ∀ v : TauCeti.W1p0 mu Omega 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ≤
        P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖)
    (u : TauCeti.W1p0 mu Omega 2) :
    BddAbove (verfurthConvectiveQuotients mu Omega k a s u) := by
  refine ⟨max beta 0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ * (P / Real.sqrt k), ?_⟩
  rintro r ⟨w, hw, rfl⟩
  have hwB2 : 0 < verfurthB2Norm mu Omega k s w :=
    verfurthB2Norm_pos_of_ne_zero hk hs hpoincare hw
  rw [div_le_iff₀ hwB2]
  have habs := (le_abs_self _).trans (abs_setIntegral_inner_grad_mul_le ha_bound u w)
  have hval_le : ‖TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2)‖ ≤
      (P / Real.sqrt k) * verfurthB2Norm mu Omega k s w := by
    have hp := hpoincare w
    have hgrad_le : Real.sqrt k * ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2)‖ ≤
        verfurthB2Norm mu Omega k s w := by
      rw [verfurthB2Norm_def]
      have hsq : (Real.sqrt k * ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2)‖) ^ 2 ≤
          k * ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2)‖ ^ 2 +
            s * ‖TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hk.le]
        exact le_add_of_nonneg_right (by positivity)
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    calc
      ‖TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2)‖
          ≤ P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2)‖ := hp
      _ = (P / Real.sqrt k) *
            (Real.sqrt k * ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Omega 2)‖) := by
          field_simp [Real.sqrt_ne_zero'.mpr hk]
      _ ≤ (P / Real.sqrt k) * verfurthB2Norm mu Omega k s w :=
          mul_le_mul_of_nonneg_left hgrad_le (div_nonneg hP (Real.sqrt_nonneg k))
  have hbu : 0 ≤ max beta 0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ := by positivity
  calc
    ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu
        ≤ max beta 0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ *
            ‖TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2)‖ := habs
    _ ≤ max beta 0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ *
            ((P / Real.sqrt k) * verfurthB2Norm mu Omega k s w) :=
          mul_le_mul_of_nonneg_left hval_le hbu
    _ = max beta 0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ * (P / Real.sqrt k) *
            verfurthB2Norm mu Omega k s w := by ring

private lemma abs_diff_add_react_le_verfurthB2Norm {k s : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (u v : TauCeti.W1p0 mu Omega 2) :
    |(∫ x in Omega, k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
        (∫ x in Omega, s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu)| ≤
      verfurthB2Norm mu Omega k s u * verfurthB2Norm mu Omega k s v := by
  have hgrad_cs : |∫ x in Omega, k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu| ≤
      k * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖ *
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ := by
    rw [integral_const_mul, abs_mul, abs_of_pos hk]
    have hL2 : ∫ x in Omega, ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu =
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)⟫_ℝ := by
      rw [L2.inner_def]
    rw [hL2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hk.le
  have hval_cs : |∫ x in Omega, s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu| ≤
      s * ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)‖ *
        ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ := by
    have hpt : (fun x ↦ s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) =
        fun x ↦ s * (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) := by
      ext x; ring
    rw [hpt, integral_const_mul, abs_mul, abs_of_nonneg hs]
    have hL2 : ∫ x in Omega, TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu =
        ⟪TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2),
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hL2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hs
  let gu := ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2)‖
  let vu := ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)‖
  let gv := ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖
  let vv := ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖
  let a₁ := Real.sqrt k * gu
  let b₁ := Real.sqrt s * vu
  let a₂ := Real.sqrt k * gv
  let b₂ := Real.sqrt s * vv
  have hlin : k * gu * gv + s * vu * vv = a₁ * a₂ + b₁ * b₂ := by
    have hk_sq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
    have hs_sq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs
    dsimp [a₁, b₁, a₂, b₂]
    calc
      k * gu * gv + s * vu * vv
          = (Real.sqrt k * Real.sqrt k) * gu * gv + (Real.sqrt s * Real.sqrt s) * vu * vv := by
            rw [hk_sq, hs_sq]
      _ = (Real.sqrt k * gu) * (Real.sqrt k * gv) + (Real.sqrt s * vu) * (Real.sqrt s * vv) := by
            ring
  have hcs2 :
      a₁ * a₂ + b₁ * b₂ ≤ verfurthB2Norm mu Omega k s u * verfurthB2Norm mu Omega k s v := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)]
    have ha₁ : a₁ ^ 2 + b₁ ^ 2 = k * gu ^ 2 + s * vu ^ 2 := by
      dsimp [a₁, b₁]; rw [mul_pow, mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt hs]
    have ha₂ : a₂ ^ 2 + b₂ ^ 2 = k * gv ^ 2 + s * vv ^ 2 := by
      dsimp [a₂, b₂]; rw [mul_pow, mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt hs]
    rw [verfurthB2Norm_def, verfurthB2Norm_def, ← Real.sqrt_mul (by positivity)]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt (ha₁ ▸ ha₂ ▸ hsq))
  exact (abs_add_le _ _).trans ((add_le_add hgrad_cs hval_cs).trans (hlin ▸ hcs2))

/-- **Continuity bound for `cdrPrimalForm` in Verfürth's norms**: when `k > 0`, `s \ge 0`, `a` is
essentially bounded, and a Poincaré inequality holds on `H^1_0(\Omega)`,
`|B(u, v)| \le \|u\|_{B_1} \|v\|_{B_2}` for all `u, v \in H^1_0(\Omega)`. -/
theorem abs_cdrPrimalForm_le_verfurthB1Norm_mul_verfurthB2Norm [DecidableEq ι]
    {k s P : ℝ} (hk : 0 < k) (hs : 0 ≤ s) (hP : 0 ≤ P)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hpoincare : ∀ v : TauCeti.W1p0 mu Omega 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ≤
        P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖)
    (u v : TauCeti.W1p0 mu Omega 2) :
    |cdrPrimalForm k a s u v| ≤
      verfurthB1Norm mu Omega k a s u * verfurthB2Norm mu Omega k s v := by
  by_cases hv : v = 0
  · subst hv
    have hzero : cdrPrimalForm k a s u 0 = 0 := by
      have hmap := (cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound u).map_zero
      simpa only [cdrPrimalFormL_apply] using hmap
    have hB2_zero : verfurthB2Norm mu Omega k s 0 = 0 := by
      rw [verfurthB2Norm_def, w1p_gradient_zero, w1p_value_zero]
      simp
    rw [hzero, abs_zero, hB2_zero, mul_zero]
  · have hvB2 : 0 < verfurthB2Norm mu Omega k s v :=
      verfurthB2Norm_pos_of_ne_zero hk hs hpoincare hv
    have hbdd := bddAbove_verfurthConvectiveQuotients_of_poincare hk hs hP ha_bound
      hpoincare u
    have hconv_pos :
        (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) ≤
          sSup (verfurthConvectiveQuotients mu Omega k a s u) * verfurthB2Norm mu Omega k s v := by
      rw [← div_le_iff₀ hvB2]
      exact le_csSup hbdd ⟨v, hv, rfl⟩
    have hconv_neg :
        -(∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) ≤
          sSup (verfurthConvectiveQuotients mu Omega k a s u) * verfurthB2Norm mu Omega k s v := by
      have hneg_mem :
          -((∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
              TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) /
              verfurthB2Norm mu Omega k s v) ∈ verfurthConvectiveQuotients mu Omega k a s u := by
        refine ⟨-v, neg_ne_zero.mpr hv, ?_⟩
        rw [verfurthB2Norm_neg]
        have hint_neg : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
              TauCeti.W1p.value ((-v : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu =
            -(∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
              TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) := by
          rw [w1p_value_neg, ← integral_neg]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_neg (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))] with x hx
          rw [hx, Pi.neg_apply, mul_neg]
        rw [hint_neg, neg_div]
      have hdiv_le : -((∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) /
            verfurthB2Norm mu Omega k s v) ≤
          sSup (verfurthConvectiveQuotients mu Omega k a s u) :=
        le_csSup hbdd hneg_mem
      rw [← neg_div, div_le_iff₀ hvB2] at hdiv_le
      exact hdiv_le
    have hconv_abs :
        |∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu| ≤
          sSup (verfurthConvectiveQuotients mu Omega k a s u) * verfurthB2Norm mu Omega k s v :=
      abs_le.mpr ⟨by linarith, hconv_pos⟩
    have hu_g := Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2))
    have hv_g := Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2))
    have hu_v := Lp.memLp (TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2))
    have hv_v := Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))
    have hint1 : IntegrableOn (fun x ↦ k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ) Omega mu := by
      refine (hu_g.norm.integrable_mul hv_g.norm).const_mul |k| |>.mono'
        (((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)).const_mul k) ?_
      filter_upwards with x
      change |k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ| ≤
        |k| * (‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
          ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x‖)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg k)
    have hint2 : IntegrableOn (fun x ↦
        ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu := by
      refine (hu_g.norm.integrable_mul hv_v.norm).const_mul (max beta 0) |>.mono'
        ((ha_meas.inner (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      change |⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x| ≤
        max beta 0 * (‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x‖ *
          ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x‖)
      rw [abs_mul, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((ha_bound x hx).trans (le_max_left beta 0))
            (norm_nonneg _)))
        (abs_nonneg _)
    have hint3 : IntegrableOn (fun x ↦ s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) Omega mu :=
      ((hu_v.integrable_mul hv_v).const_mul s).congr
        (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, mul_assoc])
    have hsplit : cdrPrimalForm k a s u v =
        ((∫ x in Omega, k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ ∂mu) +
          (∫ x in Omega, s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu)) +
          (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) x⟫_ℝ *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu) := by
      have h12 := integral_add hint1 hint2
      have h123 := integral_add (hint1.add hint2) hint3
      rw [cdrPrimalForm_eq_setIntegral]
      change (∫ x in Omega,
          ((fun y ↦ k * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) y,
              TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) y⟫_ℝ) +
            (fun y ↦ ⟪a y, TauCeti.W1p.gradient (u : TauCeti.W1p mu Omega 2) y⟫_ℝ *
              TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) y)) x +
          (s * TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu) = _
      rw [h123]
      simp only [Pi.add_apply]
      rw [h12]
      ring
    have hsymm_cs := abs_diff_add_react_le_verfurthB2Norm hk hs u v
    rw [hsplit, verfurthB1Norm_def, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hsymm_cs hconv_abs)

/-- **Verfürth's goal-oriented Galerkin error estimate**: when `u` solves the weak primal CDR
problem, `z` solves the weak dual CDR problem, `u_h` solves the Galerkin primal problem on `V_h`,
and `z_h` solves the Galerkin dual problem on `V_h`,
`|Q(u) - Q(u_h)| \le \|u - u_h\|_{B_1} \|z - z_h\|_{B_2}`. -/
theorem abs_cdrQoI_sub_le_verfurthB1Norm_mul_verfurthB2Norm [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    {k s P : ℝ} (hk : 0 < k) (hs : 0 ≤ s) (hP : 0 ≤ P)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    (hpoincare : ∀ v : TauCeti.W1p0 mu Omega 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ≤
        P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖)
    {f q : Lp ℝ 2 (mu.restrict Omega)} {u u_h z z_h : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z)
    (hu_h : IsGalerkinPrimalCDR V_h k a s f u_h)
    (hz_h : IsGalerkinDualCDR V_h k a s q z_h) :
    |cdrQoI q u - cdrQoI q u_h| ≤
      verfurthB1Norm mu Omega k a s (u - u_h) * verfurthB2Norm mu Omega k s (z - z_h) := by
  rw [cdrQoI_sub_eq_cdrPrimalForm_sub_galerkin V_h k s ha_meas ha_bound hdiv hu hz hu_h
    ((isGalerkinDualCDR_def V_h k a s q z_h).mp hz_h).1]
  exact abs_cdrPrimalForm_le_verfurthB1Norm_mul_verfurthB2Norm hk hs hP ha_meas ha_bound
    hpoincare (u - u_h) (z - z_h)

end StabilizedAdjointAndVerfurthNorms

end Papers.arxiv_2505_02946

end
