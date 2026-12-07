module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Papers.arxiv_2504_04331.Defs
public import Papers.arxiv_2504_04331.DiagCurvature
public import Papers.arxiv_2504_04331.DiagMetric
public import Papers.arxiv_2504_04331.DiagSymmetry
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

/-!
# Section 2: Spacetime Symmetries, Horizon-Detecting Invariants, and Curvature Obstruction

Formalization of Section 2 of Övgün and Fathi (`arXiv:2504.04331v2`, Eqs. `(1)`, `(7)`–`(17)`):
Killing symmetries (`∂_t`, `∂_φ`), Schwarzschild limit `A₀² = 1` as an explicit local isometry,
horizon/lapse monotonicity, 2D `(t, r)` induced invariants `K`, `Σ I₅`, `Σ I₃` (`Eqs. (8)–(16)`),
4D LGT/Schwarzschild curvature invariants (`Eq. (17)`), no-local-isometry & rescaling obstruction
(`A₀² ≠ 1`), the Erratum 1 counterexample (`main.tex:329`), and exterior Lorentzian non-vacuity.
-/

public section
open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace TauCeti
  TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Topology
noncomputable section
namespace Papers.arxiv_2504_04331
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section CurvatureInfrastructure
variable {n : ℕ}
/-- Smoothness of the Levi-Civita connection of a smooth nondegenerate diagonal metric. -/
scoped instance instContMDiffCovariantDerivativeDiagMetric (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U)
    (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) :
    ContMDiffCovariantDerivative (diagMetric U d hd hnz).leviCivitaConnection ∞ :=
  (diagMetric U d hd hnz).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
    le_rfl
/-- Smoothness of the Levi-Civita connection of `lgtMetric4D`. -/
scoped instance instContMDiffCovariantDerivativeLgtMetric4D (A₀ mS mP : ℝ) :
    ContMDiffCovariantDerivative (lgtMetric4D A₀ mS mP).leviCivitaConnection ∞ :=
  (lgtMetric4D A₀ mS mP).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
    le_rfl
/-- Smoothness of the Levi-Civita connection of `schwMetric4D`. -/
scoped instance instContMDiffCovariantDerivativeSchwMetric4D (M : ℝ) :
    ContMDiffCovariantDerivative (schwMetric4D M).leviCivitaConnection ∞ :=
  (schwMetric4D M).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
/-- Smoothness of the Levi-Civita connection of `lgtInducedMetric2D`. -/
scoped instance instContMDiffCovariantDerivativeLgtInducedMetric2D (A₀ mS mP : ℝ) :
    ContMDiffCovariantDerivative (lgtInducedMetric2D A₀ mS mP).leviCivitaConnection ∞ :=
  (lgtInducedMetric2D A₀ mS mP).isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl
private theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | 0 => h0 | 1 => h1
private theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
private theorem fin2_iff {P : Fin 2 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ↦ fin2_forall h0 h1⟩
private theorem fin4_iff {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ ↦ fin4_forall h0 h1 h2 h3⟩
private def tab2 {α : Type*} (a₀ a₁ : α) : Fin 2 → α | 0 => a₀ | 1 => a₁
@[simp] private theorem tab2_0 {α} (a₀ a₁ : α) : tab2 a₀ a₁ 0 = a₀ := rfl
@[simp] private theorem tab2_1 {α} (a₀ a₁ : α) : tab2 a₀ a₁ 1 = a₁ := rfl
private def tab4 {α : Type*} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
@[simp] private theorem tab4_0 {α} (a₀ a₁ a₂ a₃ : α) : tab4 a₀ a₁ a₂ a₃ 0 = a₀ := rfl
@[simp] private theorem tab4_1 {α} (a₀ a₁ a₂ a₃ : α) : tab4 a₀ a₁ a₂ a₃ 1 = a₁ := rfl
@[simp] private theorem tab4_2 {α} (a₀ a₁ a₂ a₃ : α) : tab4 a₀ a₁ a₂ a₃ 2 = a₂ := rfl
@[simp] private theorem tab4_3 {α} (a₀ a₁ a₂ a₃ : α) : tab4 a₀ a₁ a₂ a₃ 3 = a₃ := rfl
private def z4 : Fin 4 → ℝ := tab4 0 0 0 0
@[simp] private theorem z4_apply : ∀ i : Fin 4, z4 i = 0 := fin4_forall rfl rfl rfl rfl
private theorem fin4_ne02 : (0 : Fin 4) ≠ 2 := by decide
private theorem fin4_ne03 : (0 : Fin 4) ≠ 3 := by decide
private theorem fin4_ne12 : (1 : Fin 4) ≠ 2 := by decide
private theorem fin4_ne13 : (1 : Fin 4) ≠ 3 := by decide
private theorem fin4_ne23 : (2 : Fin 4) ≠ 3 := by decide
private theorem diffAt_of_cd {U : Opens (E n)} {φ : E n → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    {x : E n} (hx : x ∈ U) : DifferentiableAt ℝ φ x :=
  (hφ.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
private theorem hasDerivAt_shift {g : ℝ → ℝ} {g' r : ℝ} (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s : ℝ ↦ g (r + s)) g' 0 :=
  ((add_zero r ▸ hg).comp 0 ((hasDerivAt_id 0).const_add r)).congr_deriv (mul_one g')
private theorem contDiffOn_comp_coord {U : Opens (E n)} (j : Fin n) {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ U, ContDiffAt ℝ ∞ φ (x j)) : ContDiffOn ℝ ∞ (fun x : E n ↦ φ (x j)) U :=
  fun x hx ↦ (funext fun y ↦ congrArg φ (coordProj_apply n j y) : φ ∘ coordProj n j =
    fun y : E n ↦ φ (y j)) ▸ (((coordProj_apply n j x).symm ▸ hφ x hx).comp x
      ((coordProj n j).contDiff (n := ∞)).contDiffAt).contDiffWithinAt
private theorem fderiv_coordBasis_of_line {U : Opens (E n)} {φ : E n → ℝ} {x : E n}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ∈ U) {j : Fin n} {g : ℝ → ℝ} {v : ℝ}
    (hev : ∀ s : ℝ, x + s • coordBasis n j ∈ U → φ (x + s • coordBasis n j) = g s)
    (hg : HasDerivAt g v 0) : fderiv ℝ φ x (coordBasis n j) = v :=
  fderiv_apply_coordBasis_eq_of_hasDerivAt hφ <| hg.congr_of_eventuallyEq <|
    Filter.Eventually.mono ((continuousAt_const.add (continuousAt_id.smul
      continuousAt_const)).preimage_mem_nhds (by simpa using U.isOpen.mem_nhds hx)) hev
private theorem fderiv_coord_on_eq {U : Opens (E n)} {φ : E n → ℝ} {x : E n}
    (hφ : DifferentiableAt ℝ φ x) (hx : x ∈ U) (k : Fin n) {g : ℝ → ℝ}
    (heq : ∀ y ∈ U, φ y = g (y k)) {v : ℝ} (hd : HasDerivAt g v (x k)) (j : Fin n) :
    fderiv ℝ φ x (coordBasis n j) = if j = k then v else 0 := by
  by_cases hjk : j = k
  · subst hjk; simpa using fderiv_coordBasis_of_line hφ hx (g := fun s ↦ g (x j + s))
      (fun _ hs ↦ by rw [heq _ hs]; simp [coordBasis_apply]) (hasDerivAt_shift hd)
  · simp only [hjk, ↓reduceIte]; exact fderiv_coordBasis_of_line hφ hx (g := fun _ ↦ g (x k))
      (fun _ hs ↦ by rw [heq _ hs]; simp [coordBasis_apply, hjk]) (hasDerivAt_const 0 _)
private theorem openTangentEquiv_mfderiv_linear {m : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin m))}
    {f : U → V} (hf : CMDiff ∞ f) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hcomp : Subtype.val ∘ f = A ∘ Subtype.val) (x : U)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    openTangentEquiv (f x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f x u) = A (openTangentEquiv x u) := by
  have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (Subtype.val ∘ f) x u =
      tangentSpaceOpenEquiv (f x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f x u) := by
    rw [mfderiv_comp_apply x (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      (hf.mdifferentiable (by simp) x), TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (A ∘ Subtype.val) x u =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (⇑A) x.1
        (tangentSpaceOpenEquiv x u) := by
    rw [mfderiv_comp_apply x A.differentiableAt.mdifferentiableAt
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  rw [openTangentEquiv_apply, openTangentEquiv_apply, ← h1, hcomp, h2,
    A.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl
private theorem kretschmannScalar_eq_diagMetric_of_eq {U : Opens (E n)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := U))
    {d₁ d₂ : Fin n → E n → ℝ} (hd : d₁ = d₂) {hc₁ hn₁} (hg : g = diagMetric U d₁ hc₁ hn₁)
    (hc₂ : ∀ i, ContDiffOn ℝ ∞ (d₂ i) U) (hn₂ : ∀ i, ∀ x ∈ U, d₂ i x ≠ 0) {cov}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (x : U) :
    kretschmannScalar g cov x = ∑ a, ∑ b, ∑ c, ∑ m, (d₂ a x.1)⁻¹ * (d₂ b x.1)⁻¹ *
      (d₂ c x.1)⁻¹ * d₂ m x.1 * (diagRiem d₂ x.1 m c a b) ^ 2 := by
  subst hg hd; exact diagMetric_kretschmannScalar U d₁ hc₂ hn₂ hcov x
private theorem contDiffOn_diagChristoffel_local {U : Opens (E n)} {d : Fin n → E n → ℝ}
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) (k i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ diagChristoffel d y k i j) U := by
  have hfd (p q : Fin n) := (((contDiffOn_infty_iff_fderiv_of_isOpen U.isOpen).1 (hd p)).2)
    |>.clm_apply (contDiffOn_const (c := coordBasis n q))
  have hite (p q : Fin n) {φ : E n → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) :
      ContDiffOn ℝ ∞ (fun y ↦ if p = q then φ y else 0) U := if h : p = q then
    hφ.congr fun _ _ ↦ by simp [h]
  else (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by simp [h]
  simp_rw [diagChristoffel_def]
  exact (((hite j k (hfd k i)).add (hite i k (hfd k j))).sub (hite i j (hfd i k))).div
    (contDiffOn_const.mul (hd k)) fun y hy ↦ mul_ne_zero two_ne_zero (hnz k y hy)
private theorem contDiffOn_diagRiem_local {U : Opens (E n)} {d : Fin n → E n → ℝ}
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) (m c a b : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ diagRiem d y m c a b) U := by
  have hcd := contDiffOn_diagChristoffel_local hd hnz
  have hder k i j q := (((contDiffOn_infty_iff_fderiv_of_isOpen U.isOpen).1 (hcd k i j)).2)
    |>.clm_apply (contDiffOn_const (c := coordBasis n q))
  simp_rw [diagRiem_def]; exact ((hder m c b a).sub (hder m c a b)).add <|
    ContDiffOn.sum fun l _ ↦ ((hcd l c b).mul (hcd m l a)).sub ((hcd l c a).mul (hcd m l b))
private theorem diagRiem_antisymm (d : Fin n → E n → ℝ) (x : E n) (m c a b : Fin n) :
    diagRiem d x m c b a = -diagRiem d x m c a b := by
  simp only [diagRiem_def, Finset.sum_sub_distrib]; ring
private theorem diagRiem_self (d : Fin n → E n → ℝ) (x : E n) (m c a : Fin n) :
    diagRiem d x m c a a = 0 := by linarith [diagRiem_antisymm d x m c a a]
/-- Covariant derivative `∇_m R_{abce}` of `R_{abce} = g(R(∂_a, ∂_b) ∂_c, ∂_e)`. -/
def diagCovDerivRiemann04 (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U)
    (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) (x : U) (m a b c e : Fin n) : ℝ :=
  let g := diagMetric U d hd hnz; let cov := g.leviCivitaConnection; let v := coordVec U
  let R04 (y : U) u₁ u₂ u₃ u₄ := g y (cov.curvatureTensor y u₁ u₂ u₃) u₄
  mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y : U ↦ R04 y (v a y) (v b y) (v c y) (v e y)) x
    (v m x) - R04 x (cov (v a) x (v m x)) (v b x) (v c x) (v e x) - R04 x (v a x)
    (cov (v b) x (v m x)) (v c x) (v e x) - R04 x (v a x) (v b x) (cov (v c) x (v m x)) (v e x)
    - R04 x (v a x) (v b x) (v c x) (cov (v e) x (v m x))
/-- Unfolding identity for `diagCovDerivRiemann04`. -/
theorem diagCovDerivRiemann04_def (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U)
    (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) (x : U) (m a b c e : Fin n) :
    diagCovDerivRiemann04 U d hd hnz x m a b c e =
      let g := diagMetric U d hd hnz; let cov := g.leviCivitaConnection; let v := coordVec U
      let R04 (y : U) u₁ u₂ u₃ u₄ := g y (cov.curvatureTensor y u₁ u₂ u₃) u₄
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y : U ↦ R04 y (v a y) (v b y) (v c y) (v e y))
        x (v m x) - R04 x (cov (v a) x (v m x)) (v b x) (v c x) (v e x) - R04 x (v a x)
        (cov (v b) x (v m x)) (v c x) (v e x) - R04 x (v a x) (v b x) (cov (v c) x (v m x))
        (v e x) - R04 x (v a x) (v b x) (v c x) (cov (v e) x (v m x)) := by rfl
private theorem diagRiem04_coordVec {U : Opens (E n)} {d : Fin n → E n → ℝ}
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) (y : U)
    (a b c e : Fin n) : (diagMetric U d hd hnz) y ((diagMetric U d hd hnz).leviCivitaConnection
      |>.curvatureTensor y (coordVec U a y) (coordVec U b y) (coordVec U c y)) (coordVec U e y) =
      d e y.1 * diagRiem d y.1 e c a b := by
  rw [diagMetric_curvatureTensor_coordVec U d hd hnz (diagMetric U d hd hnz
      |>.isLeviCivitaConnection_leviCivitaConnection) y a b c, map_sum, sum_apply]
  simp [diagMetric_coordVec U d hd hnz y, mul_comm]
/-- Coordinate formula for `diagCovDerivRiemann04` via Christoffel symbols and derivatives. -/
theorem diagCovDerivRiemann04_eq (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U)
    (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) (x : U) (m a b c e : Fin n) :
    diagCovDerivRiemann04 U d hd hnz x m a b c e =
      fderiv ℝ (fun y ↦ d e y * diagRiem d y e c a b) x.1 (coordBasis n m) -
        ∑ l : Fin n, diagChristoffel d x.1 l m a * (d e x.1 * diagRiem d x.1 e c l b) -
        ∑ l : Fin n, diagChristoffel d x.1 l m b * (d e x.1 * diagRiem d x.1 e c a l) -
        ∑ l : Fin n, diagChristoffel d x.1 l m c * (d e x.1 * diagRiem d x.1 e l a b) -
        ∑ l : Fin n, diagChristoffel d x.1 l m e * (d l x.1 * diagRiem d x.1 l c a b) := by
  have hΓ p := diagMetric_leviCivita_coordVec U d hd hnz x m p
  rw [diagCovDerivRiemann04_def]; dsimp only
  rw [show (fun y : U ↦ (diagMetric U d hd hnz) y ((diagMetric U d hd hnz).leviCivitaConnection
      |>.curvatureTensor y (coordVec U a y) (coordVec U b y) (coordVec U c y)) (coordVec U e y)) =
      fun y : U ↦ d e y.1 * diagRiem d y.1 e c a b from
      funext fun y ↦ diagRiem04_coordVec hd hnz ..,
    mvfderiv_comp_subtypeVal (diffAt_of_cd ((hd e).mul (contDiffOn_diagRiem_local hd hnz e c a b))
      x.2), openTangentEquiv_coordVec, hΓ a, hΓ b, hΓ c, hΓ e]
  simp only [map_sum, LinearMap.sum_apply, sum_apply, map_smul, LinearMap.smul_apply, smul_apply,
    smul_eq_mul, diagRiem04_coordVec hd hnz x]
end CurvatureInfrastructure

section SymmetriesAndSchwarzschildLimit
private theorem fderiv_lgtDiag4D_coord0_or_3 (A₀ mS mP : ℝ) (i : Fin 4) {k : Fin 4}
    (hk : k = 0 ∨ k = 3) (y : lgtDomain4D A₀ mS mP) :
    fderiv ℝ (lgtDiag4D A₀ mS mP i) y.1 (coordBasis 4 k) = 0 :=
  fderiv_coordBasis_of_line (diffAt_of_cd (contDiffOn_lgtDiag4D A₀ mS mP i) y.2) y.2
    (g := fun _ ↦ lgtDiag4D A₀ mS mP i y.1) (fun _ _ ↦ by
      rcases hk with rfl | rfl <;> fin_cases i <;> simp [coordBasis_apply]) (hasDerivAt_const 0 _)
/-- The static time coordinate vector field `∂_t` is a Killing field of `lgtMetric4D`. -/
theorem lgtMetric4D_isKillingField_coordVec0 (A₀ mS mP : ℝ) :
    (lgtMetric4D A₀ mS mP).IsKillingField (lgtMetric4D A₀ mS mP).leviCivitaConnection
      (coordVec (lgtDomain4D A₀ mS mP) 0) :=
  (lgtMetric4D_def A₀ mS mP).symm ▸ diagMetric_isKillingField_coordVec _ _ (contDiffOn_lgtDiag4D
    A₀ mS mP) (lgtDiag4D_ne_zero A₀ mS mP) 0 fun i y ↦ fderiv_lgtDiag4D_coord0_or_3 A₀ mS mP i
    (Or.inl rfl) y
/-- The azimuthal coordinate vector field `∂_φ` is a Killing field of `lgtMetric4D`. -/
theorem lgtMetric4D_isKillingField_coordVec3 (A₀ mS mP : ℝ) :
    (lgtMetric4D A₀ mS mP).IsKillingField (lgtMetric4D A₀ mS mP).leviCivitaConnection
      (coordVec (lgtDomain4D A₀ mS mP) 3) :=
  (lgtMetric4D_def A₀ mS mP).symm ▸ diagMetric_isKillingField_coordVec _ _ (contDiffOn_lgtDiag4D
    A₀ mS mP) (lgtDiag4D_ne_zero A₀ mS mP) 3 fun i y ↦ fderiv_lgtDiag4D_coord0_or_3 A₀ mS mP i
    (Or.inr rfl) y
/-- For `A₀² > 1`, the LGT event horizon exceeds the Schwarzschild horizon `2 M`. -/
theorem lgtHorizon_gt_schw_of_one_lt_sq {A₀ mS mP : ℝ} (hA : 1 < A₀ ^ 2) (hmS : 0 < mS)
    (hmP : mP ≠ 0) : 2 * lgtMass mS mP < lgtHorizon A₀ mS mP := by
  rw [lgtHorizon_eq_mass]; nlinarith [lgtMass_pos hmS hmP]
/-- For `A₀² < 1`, the LGT event horizon is smaller than the Schwarzschild horizon `2 M`. -/
theorem lgtHorizon_lt_schw_of_sq_lt_one {A₀ mS mP : ℝ} (hA : A₀ ^ 2 < 1) (hmS : 0 < mS)
    (hmP : mP ≠ 0) : lgtHorizon A₀ mS mP < 2 * lgtMass mS mP := by
  rw [lgtHorizon_eq_mass]; nlinarith [lgtMass_pos hmS hmP]
/-- For `A₀² > 1`, the LGT lapse function is strictly smaller than the Schwarzschild lapse. -/
theorem lgtLapse_lt_schwLapse_of_one_lt_sq {A₀ mS mP r : ℝ} (hA : 1 < A₀ ^ 2) :
    lgtLapse A₀ mS mP r < schwLapse (lgtMass mS mP) r := by
  rw [lgtLapse_eq_mass, schwLapse_def]; linarith [(div_lt_one (by linarith)).mpr hA]
/-- For `0 < A₀² < 1`, the Schwarzschild lapse is strictly smaller than the LGT lapse. -/
theorem schwLapse_lt_lgtLapse_of_sq_lt_one {A₀ mS mP r : ℝ} (hA0 : A₀ ≠ 0) (hA : A₀ ^ 2 < 1) :
    schwLapse (lgtMass mS mP) r < lgtLapse A₀ mS mP r := by
  rw [lgtLapse_eq_mass, schwLapse_def]; linarith [(one_lt_div (sq_pos_of_ne_zero hA0)).mpr hA]
/-- When `A₀² = 1`, the inclusion of `lgtDomain4D A₀ mS mP` into `schwDomain4D (lgtMass mS mP)`
is an explicit local isometry from `lgtMetric4D A₀ mS mP` to `schwMetric4D (lgtMass mS mP)`. -/
theorem lgtMetric4D_isLocalIsometry_schwMetric4D {A₀ mS mP : ℝ} (hA : A₀ ^ 2 = 1) :
    (lgtMetric4D A₀ mS mP).IsLocalIsometry (schwMetric4D (lgtMass mS mP))
      (Opens.inclusion (le_of_eq (lgtDomain4D_eq_schwDomain4D_of_sq_eq_one hA))) where
  contMDiff := contMDiff_inclusion _
  isInvertible_mfderiv x := ⟨ContinuousLinearEquiv.refl ℝ _, by ext v; exact
    (mfderiv_inclusion_apply (le_of_eq (lgtDomain4D_eq_schwDomain4D_of_sq_eq_one hA)) x v).symm⟩
  apply_mfderiv x v w := by
    have heq (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
      openTangentEquiv_mfderiv_linear (contMDiff_inclusion (le_of_eq
        (lgtDomain4D_eq_schwDomain4D_of_sq_eq_one hA))) (ContinuousLinearMap.id ℝ _) rfl x u
    rw [schwMetric4D_def, lgtMetric4D_def, diagMetric_apply, diagMetric_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [heq v, heq w]; fin_cases i <;> simp [lgtLapse_eq_schwLapse_of_sq_eq_one hA]
end SymmetriesAndSchwarzschildLimit

section InducedHypersurfaceInvariants
/-- Diagonal coefficients `(F(r), F(r)⁻¹)` for a general 2D induced `(t, r)` metric `(7)`. -/
def diag2DInducedDiag (F : ℝ → ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, x => F (x 1) | 1, x => (F (x 1))⁻¹
@[simp] theorem diag2DInducedDiag_zero (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diag2DInducedDiag F 0 x = F (x 1) := by rfl
@[simp] theorem diag2DInducedDiag_one (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diag2DInducedDiag F 1 x = (F (x 1))⁻¹ := by rfl
theorem contDiffOn_diag2DInducedDiag (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) :
    ∀ i, ContDiffOn ℝ ∞ (diag2DInducedDiag F i) U :=
  have hF0 := contDiffOn_comp_coord 1 hF; fin2_forall hF0 (hF0.inv hnz)
theorem diag2DInducedDiag_ne_zero (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hnz : ∀ x ∈ U, F (x 1) ≠ 0) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ U) :
    diag2DInducedDiag F i x ≠ 0 := by
  revert i; exact fin2_forall (hnz x hx) (inv_ne_zero (hnz x hx))
/-- Smooth 2D `(t, r)` induced metric `ds² = F(r) dt² + F(r)⁻¹ dr²` from Eq. `(7)`. -/
def diag2DInduced (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := U) :=
  diagMetric U (diag2DInducedDiag F) (contDiffOn_diag2DInducedDiag U F hF hnz)
    (diag2DInducedDiag_ne_zero U F hnz)
theorem diag2DInduced_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) :
    diag2DInduced U F hF hnz = diagMetric U (diag2DInducedDiag F)
      (contDiffOn_diag2DInducedDiag U F hF hnz) (diag2DInducedDiag_ne_zero U F hnz) := by rfl
/-- Smoothness of the Levi-Civita connection of `diag2DInduced`. -/
scoped instance instContMDiffCovariantDerivativeDiag2DInduced
    (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) :
    ContMDiffCovariantDerivative (diag2DInduced U F hF hnz).leviCivitaConnection ∞ :=
  (diag2DInduced U F hF hnz).isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl
private def inducedGamma (F : ℝ → ℝ) (r : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  tab2 (tab2 (tab2 0 (deriv F r / (2 * F r))) (tab2 (deriv F r / (2 * F r)) 0))
    (tab2 (tab2 (-(F r * deriv F r / 2)) 0) (tab2 0 (-(deriv F r / (2 * F r)))))

section Diag2DHelpers
variable {U : Opens (EuclideanSpace ℝ (Fin 2))} {F : ℝ → ℝ}
  (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0)
include hF hnz
private theorem fderiv_diag2DInducedDiag {x : E 2} (hx : x ∈ U) : ∀ i j : Fin 2,
    fderiv ℝ (diag2DInducedDiag F i) x (coordBasis 2 j) =
      tab2 (tab2 0 (deriv F (x 1))) (tab2 0 (-deriv F (x 1) / (F (x 1)) ^ 2)) i j := by
  have hFd := ((hF x hx).differentiableAt (by simp)).hasDerivAt
  have hd k := diffAt_of_cd (contDiffOn_diag2DInducedDiag U F hF hnz k) hx
  have h0 := fderiv_coord_on_eq (hd 0) hx 1 (g := F) (fun _ _ ↦ rfl) hFd
  have h1 := fderiv_coord_on_eq (hd 1) hx 1 (g := (F ·)⁻¹) (fun _ _ ↦ rfl)
    (hFd.fun_inv (hnz x hx))
  refine fin2_forall (fin2_forall ?_ ?_) (fin2_forall ?_ ?_) <;> simp [h0, h1, neg_div]
private theorem diagChristoffel_diag2DInducedDiag {x : E 2} (hx : x ∈ U) : ∀ k i j : Fin 2,
    diagChristoffel (diag2DInducedDiag F) x k i j = inducedGamma F (x 1) k i j := by
  have hfx := hnz x hx
  simp only [fin2_iff, diagChristoffel_def, fderiv_diag2DInducedDiag hF hnz hx, inducedGamma,
    diag2DInducedDiag_zero, diag2DInducedDiag_one, tab2_0, tab2_1, ↓reduceIte, zero_ne_one,
    one_ne_zero, add_zero, zero_add, sub_zero, div_eq_mul_inv, mul_inv_rev, inv_inv, true_and,
    and_true]
  repeat' apply And.intro
  all_goals (field_simp; ring)
private theorem fderiv_diagChristoffel_2D_0 {x : E 2} (hx : x ∈ U) (m c b : Fin 2) :
    fderiv ℝ (fun y ↦ diagChristoffel (diag2DInducedDiag F) y m c b) x (coordBasis 2 0) = 0 :=
  fderiv_coordBasis_of_line (diffAt_of_cd (contDiffOn_diagChristoffel_local
    (contDiffOn_diag2DInducedDiag U F hF hnz) (diag2DInducedDiag_ne_zero U F hnz) m c b) hx) hx
    (g := fun _ ↦ inducedGamma F (x 1) m c b) (fun _ hs ↦ by
      rw [diagChristoffel_diag2DInducedDiag hF hnz hs]; simp [coordBasis_apply])
    (hasDerivAt_const 0 _)
private theorem fderiv_diagChristoffel_2D_10 {x : E 2} (hx : x ∈ U) : ∀ m c : Fin 2,
    fderiv ℝ (fun y ↦ diagChristoffel (diag2DInducedDiag F) y m c 0) x (coordBasis 2 1) =
      tab2 (tab2 0 ((deriv (deriv F) (x 1) * F (x 1) - (deriv F (x 1)) ^ 2) /
          (2 * F (x 1) ^ 2)))
        (tab2 (-((deriv F (x 1)) ^ 2 + F (x 1) * deriv (deriv F) (x 1)) / 2) 0) m c := by
  have hFd := ((hF x hx).differentiableAt (by simp)).hasDerivAt
  have hFdd := (((hF x hx).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hstep (m c : Fin 2) {v : ℝ}
      (hd : HasDerivAt (fun r ↦ inducedGamma F r m c 0) v (x 1)) :
      fderiv ℝ (fun y ↦ diagChristoffel (diag2DInducedDiag F) y m c 0) x (coordBasis 2 1) = v :=
    (fderiv_coord_on_eq (diffAt_of_cd (contDiffOn_diagChristoffel_local
      (contDiffOn_diag2DInducedDiag U F hF hnz) (diag2DInducedDiag_ne_zero U F hnz) m c 0) hx)
      hx 1 (fun _ hy ↦ diagChristoffel_diag2DInducedDiag hF hnz hy m c 0) hd 1).trans (by simp)
  intro m c; revert m c; simp only [fin2_iff, tab2_0, tab2_1]; repeat' apply And.intro
  all_goals
    refine hstep _ _ ?_
    simp only [inducedGamma, tab2_0, tab2_1]
    first
    | exact hasDerivAt_const _ _
    | (refine (hFdd.div (hFd.const_mul 2) (mul_ne_zero two_ne_zero (hnz x hx))).congr_deriv ?_;
        field_simp [hnz x hx])
    | (refine ((hFd.mul hFdd).div_const 2).neg.congr_deriv ?_; ring)
private theorem diagRiem_diag2DInducedDiag {x : E 2} (hx : x ∈ U) (m c a b : Fin 2) :
    diagRiem (diag2DInducedDiag F) x m c a b = if a = b then 0 else (if a = 0 then 1 else -1) *
      tab2 (tab2 0 (-deriv (deriv F) (x 1) / (2 * F (x 1))))
        (tab2 (F (x 1) * deriv (deriv F) (x 1) / 2) 0) m c := by
  have hfx := hnz x hx
  have h01 m' c' : diagRiem (diag2DInducedDiag F) x m' c' 0 1 = tab2 (tab2 0 (-deriv (deriv F)
      (x 1) / (2 * F (x 1)))) (tab2 (F (x 1) * deriv (deriv F) (x 1) / 2) 0) m' c' := by
    revert m' c'; simp only [fin2_iff, diagRiem_def, Fin.sum_univ_two,
      fderiv_diagChristoffel_2D_0 hF hnz hx, fderiv_diagChristoffel_2D_10 hF hnz hx,
      diagChristoffel_diag2DInducedDiag hF hnz hx, inducedGamma, tab2_0, tab2_1, mul_zero,
      zero_mul, add_zero, sub_zero, zero_sub]; repeat' apply And.intro
    all_goals (first | (field_simp; done) | (field_simp; ring))
  revert a b; exact fin2_forall (fin2_forall (by simp [diagRiem_self]) (by simp [h01 m c]))
    (fin2_forall (by rw [diagRiem_antisymm, h01 m c]; simp) (by simp [diagRiem_self]))
private theorem diag2DInduced_kretschmann_sum {x : E 2} (hx : x ∈ U) :
    (∑ a, ∑ b, ∑ c, ∑ m, (diag2DInducedDiag F a x)⁻¹ * (diag2DInducedDiag F b x)⁻¹ *
      (diag2DInducedDiag F c x)⁻¹ * diag2DInducedDiag F m x *
      (diagRiem (diag2DInducedDiag F) x m c a b) ^ 2) = (deriv (deriv F) (x 1)) ^ 2 := by
  have hfx := hnz x hx
  simp only [Fin.sum_univ_two, diag2DInducedDiag_zero, diag2DInducedDiag_one,
    diagRiem_diag2DInducedDiag hF hnz hx, tab2_0, tab2_1, ↓reduceIte, zero_ne_one, one_ne_zero]
  field_simp; ring
end Diag2DHelpers

/-- Eq. `(8)`: Kretschmann scalar of `diag(F(r), F(r)⁻¹)` equals `(F''(r))²`. -/
theorem diag2DInduced_kretschmannScalar (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) (x : U) :
    kretschmannScalar (diag2DInduced U F hF hnz)
        (diag2DInduced U F hF hnz).leviCivitaConnection x = (deriv (deriv F) (x.1 1)) ^ 2 := by
  rw [kretschmannScalar_eq_diagMetric_of_eq _ rfl (diag2DInduced_def U F hF hnz)
      (contDiffOn_diag2DInducedDiag U F hF hnz) (diag2DInducedDiag_ne_zero U F hnz)
      (diag2DInduced U F hF hnz).isLeviCivitaConnection_leviCivitaConnection x,
    diag2DInduced_kretschmann_sum hF hnz x.2]
/-- Eq. `(9)`: gradient norm `Σ I₅ = ∇_a K ∇^a K` of `K` on `diag(F(r), F(r)⁻¹)`. -/
def diagInducedI5 (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) (x : U) : ℝ :=
  ∑ a : Fin 2, (diag2DInducedDiag F a x.1)⁻¹ * (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (fun y : U ↦ kretschmannScalar (diag2DInduced U F hF hnz)
      (diag2DInduced U F hF hnz).leviCivitaConnection y) x (coordVec U a x)) ^ 2
theorem diagInducedI5_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) (x : U) :
    diagInducedI5 U F hF hnz x = ∑ a : Fin 2, (diag2DInducedDiag F a x.1)⁻¹ *
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y : U ↦ kretschmannScalar
        (diag2DInduced U F hF hnz) (diag2DInduced U F hF hnz).leviCivitaConnection y)
        x (coordVec U a x)) ^ 2 := by rfl
/-- Eq. `(9)`: closed form `Σ I₅ = 4 (F''(r))² (F'''(r))² F(r)`. -/
theorem diagInducedI5_eq (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) (x : U) :
    diagInducedI5 U F hF hnz x =
      4 * (deriv (deriv F) (x.1 1)) ^ 2 * (deriv (deriv (deriv F)) (x.1 1)) ^ 2 * F (x.1 1) := by
  have hF2 y hy := ((hF y hy).derivWithin (m := ∞) (by simp)).derivWithin (m := ∞) (by simp)
  have hdiff := diffAt_of_cd (contDiffOn_comp_coord 1 fun y hy ↦ (hF2 y hy).pow 2) x.2
  rw [diagInducedI5_def, show (fun y : U ↦ kretschmannScalar (diag2DInduced U F hF hnz)
      (diag2DInduced U F hF hnz).leviCivitaConnection y) = fun y : U ↦ (deriv (deriv F)
      (y.1 1)) ^ 2 from funext fun y ↦ diag2DInduced_kretschmannScalar U F hF hnz y,
    Fin.sum_univ_two, mvfderiv_comp_subtypeVal hdiff, mvfderiv_comp_subtypeVal hdiff,
    openTangentEquiv_coordVec, openTangentEquiv_coordVec]
  simp only [fderiv_coord_on_eq hdiff x.2 1 (g := fun r ↦ (deriv (deriv F) r) ^ 2)
    (fun _ _ ↦ rfl) (((hF2 x.1 x.2).differentiableAt (by simp)).hasDerivAt.pow 2),
    diag2DInducedDiag_zero, diag2DInducedDiag_one, zero_ne_one, ↓reduceIte, inv_inv]; ring
/-- Eq. `(10)`: covariant-derivative Riemann contraction `Σ I₃ = ∇_m R_{abce} ∇^m R^{abce}`
on `diag(F(r), F(r)⁻¹)`. -/
def diagInducedI3 (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) (x : U) : ℝ :=
  let d := diag2DInducedDiag F
  ∑ m, ∑ a, ∑ b, ∑ c, ∑ e, (d m x.1)⁻¹ * (d a x.1)⁻¹ * (d b x.1)⁻¹ * (d c x.1)⁻¹ *
    (d e x.1)⁻¹ * (diagCovDerivRiemann04 U d (contDiffOn_diag2DInducedDiag U F hF hnz)
      (diag2DInducedDiag_ne_zero U F hnz) x m a b c e) ^ 2
theorem diagInducedI3_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) (x : U) :
    diagInducedI3 U F hF hnz x = ∑ m, ∑ a, ∑ b, ∑ c, ∑ e, (diag2DInducedDiag F m x.1)⁻¹ *
      (diag2DInducedDiag F a x.1)⁻¹ * (diag2DInducedDiag F b x.1)⁻¹ *
      (diag2DInducedDiag F c x.1)⁻¹ * (diag2DInducedDiag F e x.1)⁻¹ * (diagCovDerivRiemann04 U
        (diag2DInducedDiag F) (contDiffOn_diag2DInducedDiag U F hF hnz)
        (diag2DInducedDiag_ne_zero U F hnz) x m a b c e) ^ 2 := by rfl
private def sgn2 (a b c e : Fin 2) : ℝ := if a = b then 0 else
  (if a = 0 then 1 else -1) * if c = 1 ∧ e = 0 then -1 else if c = 0 ∧ e = 1 then 1 else 0

section Diag2DRiem04Helpers
variable {U : Opens (EuclideanSpace ℝ (Fin 2))} {F : ℝ → ℝ}
  (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0)
include hF hnz
private theorem diag2DInduced_riem04_eq {x : E 2} (hx : x ∈ U) : ∀ a b c e : Fin 2,
    diag2DInducedDiag F e x * diagRiem (diag2DInducedDiag F) x e c a b =
      sgn2 a b c e * (deriv (deriv F) (x 1) / 2) := by
  have hfx := hnz x hx
  simp only [fin2_iff, diagRiem_diag2DInducedDiag hF hnz hx, diag2DInducedDiag_zero,
    diag2DInducedDiag_one, sgn2, tab2_0, tab2_1, ↓reduceIte, zero_ne_one, one_ne_zero, and_self,
    and_false, and_true, neg_mul, one_mul, mul_neg, mul_zero, zero_mul, true_and]
  repeat' apply And.intro
  all_goals field_simp
private theorem fderiv_diag2DRiem04 (x : U) (m a b c e : Fin 2) :
    fderiv ℝ (fun y ↦ diag2DInducedDiag F e y * diagRiem (diag2DInducedDiag F) y e c a b) x.1
      (coordBasis 2 m) = if m = 0 then 0 else
      sgn2 a b c e * (deriv (deriv (deriv F)) (x.1 1) / 2) := by
  have hF2 := ((hF x.1 x.2).derivWithin (m := ∞) (by simp)).derivWithin (m := ∞) (by simp)
  rw [fderiv_coord_on_eq (diffAt_of_cd ((contDiffOn_diag2DInducedDiag U F hF hnz e).mul
      (contDiffOn_diagRiem_local (contDiffOn_diag2DInducedDiag U F hF hnz)
        (diag2DInducedDiag_ne_zero U F hnz) e c a b)) x.2) x.2 1
      (g := fun r ↦ sgn2 a b c e * (deriv (deriv F) r / 2))
      (fun _ hs ↦ diag2DInduced_riem04_eq hF hnz hs a b c e)
      (((hF2.differentiableAt (by simp)).hasDerivAt.div_const 2).const_mul _) m]
  revert m; exact fin2_forall (by simp) (by simp)
private theorem diagCovDerivRiemann04_diag2DInduced (x : U) : ∀ m a b c e : Fin 2,
    diagCovDerivRiemann04 U (diag2DInducedDiag F) (contDiffOn_diag2DInducedDiag U F hF hnz)
      (diag2DInducedDiag_ne_zero U F hnz) x m a b c e =
      if m = 0 then 0 else sgn2 a b c e * (deriv (deriv (deriv F)) (x.1 1) / 2) := by
  have hfx := hnz x.1 x.2
  simp only [fin2_iff, diagCovDerivRiemann04_eq, fderiv_diag2DRiem04 hF hnz x, Fin.sum_univ_two,
    diagChristoffel_diag2DInducedDiag hF hnz x.2, diagRiem_diag2DInducedDiag hF hnz x.2,
    diag2DInducedDiag_zero, diag2DInducedDiag_one, inducedGamma, sgn2, tab2_0, tab2_1, ↓reduceIte,
    zero_ne_one, one_ne_zero, and_self, and_false, and_true, one_mul, neg_one_mul, mul_zero,
    zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, sub_self, true_and]
  repeat' apply And.intro
  all_goals ring1
end Diag2DRiem04Helpers

/-- Eq. `(10)`: closed form `Σ I₃ = (F'''(r))² F(r)`. -/
theorem diagInducedI3_eq (U : Opens (EuclideanSpace ℝ (Fin 2))) (F : ℝ → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F (x 1)) (hnz : ∀ x ∈ U, F (x 1) ≠ 0) (x : U) :
    diagInducedI3 U F hF hnz x = (deriv (deriv (deriv F)) (x.1 1)) ^ 2 * F (x.1 1) := by
  have hfx := hnz x.1 x.2; rw [diagInducedI3_def]
  simp_rw [diagCovDerivRiemann04_diag2DInduced hF hnz x]
  simp only [Fin.sum_univ_two, diag2DInducedDiag_zero, diag2DInducedDiag_one, sgn2, ↓reduceIte,
    zero_ne_one, one_ne_zero, and_false, and_true, inv_inv]; field_simp; ring
/-- Smoothness of `lgtLapse` along `x 1` on `lgtInducedDomain2D`. -/
theorem contDiffAt_lgtLapse_of_mem_lgtInducedDomain2D (A₀ mS mP : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ lgtInducedDomain2D A₀ mS mP) :
    ContDiffAt ℝ ∞ (lgtLapse A₀ mS mP) (x 1) :=
  (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).contDiffAt
    (isOpen_Ioi.mem_nhds ((mem_lgtInducedDomain2D_iff A₀ mS mP x).mp hx).1)
/-- Nonvanishing of `lgtLapse` along `x 1` on `lgtInducedDomain2D`. -/
theorem lgtLapse_ne_zero_of_mem_lgtInducedDomain2D (A₀ mS mP : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ lgtInducedDomain2D A₀ mS mP) :
    lgtLapse A₀ mS mP (x 1) ≠ 0 := ((mem_lgtInducedDomain2D_iff A₀ mS mP x).mp hx).2
/-- Eq. `(11)`: Kretschmann scalar of the 2D `(t, r)` LGT induced metric. -/
theorem lgtInduced2D_kretschmannScalar (A₀ mS mP : ℝ) (x : lgtInducedDomain2D A₀ mS mP) :
    kretschmannScalar (lgtInducedMetric2D A₀ mS mP)
        (lgtInducedMetric2D A₀ mS mP).leviCivitaConnection x =
      mS ^ 2 / (4 * Real.pi ^ 2 * mP ^ 4 * (x.1 1) ^ 6) := by
  have hc := contDiffAt_lgtLapse_of_mem_lgtInducedDomain2D A₀ mS mP
  have hn := lgtLapse_ne_zero_of_mem_lgtInducedDomain2D A₀ mS mP
  rw [kretschmannScalar_eq_diagMetric_of_eq _ (by funext i y; fin_cases i <;> simp)
      (lgtInducedMetric2D_def A₀ mS mP) (contDiffOn_diag2DInducedDiag _ _ hc hn)
      (diag2DInducedDiag_ne_zero _ _ hn)
      (lgtInducedMetric2D A₀ mS mP).isLeviCivitaConnection_leviCivitaConnection x,
    diag2DInduced_kretschmann_sum hc hn x.2, lgtLapse_deriv2 A₀ mS mP
      ((mem_lgtInducedDomain2D_iff A₀ mS mP x.1).mp x.2).1.ne']; ring
/-- Horizon-detecting invariant `Σ I₅` specialized to `lgtInducedMetric2D`. -/
def lgtInduced2D_I5 (A₀ mS mP : ℝ) (x : lgtInducedDomain2D A₀ mS mP) : ℝ :=
  diagInducedI5 (lgtInducedDomain2D A₀ mS mP) (lgtLapse A₀ mS mP)
    (contDiffAt_lgtLapse_of_mem_lgtInducedDomain2D A₀ mS mP)
    (lgtLapse_ne_zero_of_mem_lgtInducedDomain2D A₀ mS mP) x
theorem lgtInduced2D_I5_def (A₀ mS mP : ℝ) (x : lgtInducedDomain2D A₀ mS mP) :
    lgtInduced2D_I5 A₀ mS mP x = diagInducedI5 (lgtInducedDomain2D A₀ mS mP) (lgtLapse A₀ mS mP)
      (contDiffAt_lgtLapse_of_mem_lgtInducedDomain2D A₀ mS mP)
      (lgtLapse_ne_zero_of_mem_lgtInducedDomain2D A₀ mS mP) x := by rfl
/-- Eq. `(12)`: explicit rational expression for `lgtInduced2D_I5`. -/
theorem lgtInduced2D_I5_eq (A₀ mS mP : ℝ) (x : lgtInducedDomain2D A₀ mS mP) :
    lgtInduced2D_I5 A₀ mS mP x = (9 * mS ^ 4 / (4 * Real.pi ^ 4 * mP ^ 8 * (x.1 1) ^ 14)) *
      (1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * x.1 1)) := by
  have hr := ((mem_lgtInducedDomain2D_iff A₀ mS mP x.1).mp x.2).1.ne'
  rw [lgtInduced2D_I5_def, diagInducedI5_eq, lgtLapse_deriv2 A₀ mS mP hr,
    lgtLapse_deriv3 A₀ mS mP hr, lgtLapse_def]; ring
/-- Horizon-detecting invariant `Σ I₃` specialized to `lgtInducedMetric2D`. -/
def lgtInduced2D_I3 (A₀ mS mP : ℝ) (x : lgtInducedDomain2D A₀ mS mP) : ℝ :=
  diagInducedI3 (lgtInducedDomain2D A₀ mS mP) (lgtLapse A₀ mS mP)
    (contDiffAt_lgtLapse_of_mem_lgtInducedDomain2D A₀ mS mP)
    (lgtLapse_ne_zero_of_mem_lgtInducedDomain2D A₀ mS mP) x
theorem lgtInduced2D_I3_def (A₀ mS mP : ℝ) (x : lgtInducedDomain2D A₀ mS mP) :
    lgtInduced2D_I3 A₀ mS mP x = diagInducedI3 (lgtInducedDomain2D A₀ mS mP) (lgtLapse A₀ mS mP)
      (contDiffAt_lgtLapse_of_mem_lgtInducedDomain2D A₀ mS mP)
      (lgtLapse_ne_zero_of_mem_lgtInducedDomain2D A₀ mS mP) x := by rfl
/-- Eq. `(13)`: explicit rational expression for `lgtInduced2D_I3`. -/
theorem lgtInduced2D_I3_eq (A₀ mS mP : ℝ) (x : lgtInducedDomain2D A₀ mS mP) :
    lgtInduced2D_I3 A₀ mS mP x = (9 * mS ^ 2 / (4 * Real.pi ^ 2 * mP ^ 4 * (x.1 1) ^ 8)) *
      (1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * x.1 1)) := by
  have hr := ((mem_lgtInducedDomain2D_iff A₀ mS mP x.1).mp x.2).1.ne'
  rw [lgtInduced2D_I3_def, diagInducedI3_eq, lgtLapse_deriv3 A₀ mS mP hr, lgtLapse_def]; ring
/-- Algebraic radial formula for `Σ I₅` on `0 < r`. -/
def lgtInduced2DI5Radial (A₀ mS mP r : ℝ) : ℝ :=
  (9 * mS ^ 4 / (4 * Real.pi ^ 4 * mP ^ 8 * r ^ 14)) *
    (1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * r))
theorem lgtInduced2DI5Radial_def (A₀ mS mP r : ℝ) :
    lgtInduced2DI5Radial A₀ mS mP r = (9 * mS ^ 4 / (4 * Real.pi ^ 4 * mP ^ 8 * r ^ 14)) *
      (1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * r)) := by rfl
/-- Algebraic radial formula for `Σ I₃` on `0 < r`. -/
def lgtInduced2DI3Radial (A₀ mS mP r : ℝ) : ℝ :=
  (9 * mS ^ 2 / (4 * Real.pi ^ 2 * mP ^ 4 * r ^ 8)) *
    (1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * r))
theorem lgtInduced2DI3Radial_def (A₀ mS mP r : ℝ) :
    lgtInduced2DI3Radial A₀ mS mP r = (9 * mS ^ 2 / (4 * Real.pi ^ 2 * mP ^ 4 * r ^ 8)) *
      (1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * r)) := by rfl
private theorem lgt2D_pref_pos {mS mP r : ℝ} (hmS : mS ≠ 0) (hmP : mP ≠ 0) (hr : 0 < r) :
    0 < 9 * mS ^ 4 / (4 * Real.pi ^ 4 * mP ^ 8 * r ^ 14) ∧ 0 < 9 * mS ^ 2 / (4 * Real.pi ^ 2 *
      mP ^ 4 * r ^ 8) := have := Real.pi_pos; have := sq_pos_of_ne_zero hmS; ⟨by positivity, by
  positivity⟩
/-- Eq. `(16)` for `Σ I₅`: `Σ I₅ = 0` iff `r = r_h = A₀² m_S / (4 π m_P²)`. -/
theorem lgtInduced2DI5Radial_eq_zero_iff {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) (hr : 0 < r) :
    lgtInduced2DI5Radial A₀ mS mP r = 0 ↔ r = lgtHorizon A₀ mS mP := by
  rw [lgtInduced2DI5Radial_def, mul_eq_zero, or_iff_right (lgt2D_pref_pos hmS hmP hr).1.ne',
    ← lgtLapse_def, lgtLapse_eq_zero_iff hA hmS hmP hr.ne']
/-- Eq. `(16)` for `Σ I₃`: `Σ I₃ = 0` iff `r = r_h = A₀² m_S / (4 π m_P²)`. -/
theorem lgtInduced2DI3Radial_eq_zero_iff {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) (hr : 0 < r) :
    lgtInduced2DI3Radial A₀ mS mP r = 0 ↔ r = lgtHorizon A₀ mS mP := by
  rw [lgtInduced2DI3Radial_def, mul_eq_zero, or_iff_right (lgt2D_pref_pos hmS hmP hr).2.ne',
    ← lgtLapse_def, lgtLapse_eq_zero_iff hA hmS hmP hr.ne']
private theorem lgt2D_I_sign {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (x : lgtInducedDomain2D A₀ mS mP) : ((0 < lgtInduced2D_I5 A₀ mS mP x ↔ lgtHorizon A₀ mS mP <
      x.1 1) ∧ (lgtInduced2D_I5 A₀ mS mP x < 0 ↔ x.1 1 < lgtHorizon A₀ mS mP)) ∧
    ((0 < lgtInduced2D_I3 A₀ mS mP x ↔ lgtHorizon A₀ mS mP < x.1 1) ∧
      (lgtInduced2D_I3 A₀ mS mP x < 0 ↔ x.1 1 < lgtHorizon A₀ mS mP)) := by
  have hr := ((mem_lgtInducedDomain2D_iff A₀ mS mP x.1).mp x.2).1
  have sgn {p} (h0 : 0 < p) : (0 < p * lgtLapse A₀ mS mP (x.1 1) ↔ lgtHorizon A₀ mS mP < x.1 1)
      ∧ (p * lgtLapse A₀ mS mP (x.1 1) < 0 ↔ x.1 1 < lgtHorizon A₀ mS mP) :=
    ⟨(mul_pos_iff_of_pos_left h0).trans (lgtLapse_pos_iff hA hmP hr), Iff.trans ⟨fun h ↦
      (mul_neg_iff.mp h).elim And.right (fun h' ↦ absurd h0 h'.1.asymm), fun hb ↦
      mul_neg_of_pos_of_neg h0 hb⟩ (lgtLapse_neg_iff hA hmP hr)⟩
  rw [lgtInduced2D_I5_eq, lgtInduced2D_I3_eq, ← lgtLapse_def]
  exact ⟨sgn (lgt2D_pref_pos hmS hmP hr).1, sgn (lgt2D_pref_pos hmS hmP hr).2⟩
/-- Outside the horizon (`r > r_h`), `lgtInduced2D_I5 > 0`. -/
theorem lgtInduced2D_I5_pos_iff {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (x : lgtInducedDomain2D A₀ mS mP) :
    0 < lgtInduced2D_I5 A₀ mS mP x ↔ lgtHorizon A₀ mS mP < x.1 1 :=
  (lgt2D_I_sign hA hmS hmP x).1.1
/-- Inside the horizon (`r < r_h`), `lgtInduced2D_I5 < 0`. -/
theorem lgtInduced2D_I5_neg_iff {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (x : lgtInducedDomain2D A₀ mS mP) :
    lgtInduced2D_I5 A₀ mS mP x < 0 ↔ x.1 1 < lgtHorizon A₀ mS mP :=
  (lgt2D_I_sign hA hmS hmP x).1.2
/-- Outside the horizon (`r > r_h`), `lgtInduced2D_I3 > 0`. -/
theorem lgtInduced2D_I3_pos_iff {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (x : lgtInducedDomain2D A₀ mS mP) :
    0 < lgtInduced2D_I3 A₀ mS mP x ↔ lgtHorizon A₀ mS mP < x.1 1 :=
  (lgt2D_I_sign hA hmS hmP x).2.1
/-- Inside the horizon (`r < r_h`), `lgtInduced2D_I3 < 0`. -/
theorem lgtInduced2D_I3_neg_iff {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (x : lgtInducedDomain2D A₀ mS mP) :
    lgtInduced2D_I3 A₀ mS mP x < 0 ↔ x.1 1 < lgtHorizon A₀ mS mP :=
  (lgt2D_I_sign hA hmS hmP x).2.2
end InducedHypersurfaceInvariants

section SphericallySymmetricCurvature4D
/-- Diagonal coefficients `(-f(r), f(r)⁻¹, r², r² sin² θ)` of a static spherically symmetric
4D metric. -/
def sphDiag4D (f : ℝ → ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ
  | 0, x => -f (x 1) | 1, x => (f (x 1))⁻¹
  | 2, x => (x 1) ^ 2 | 3, x => (x 1) ^ 2 * (Real.sin (x 2)) ^ 2
@[simp] theorem sphDiag4D_zero (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sphDiag4D f 0 x = -f (x 1) := by rfl
@[simp] theorem sphDiag4D_one (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sphDiag4D f 1 x = (f (x 1))⁻¹ := by rfl
@[simp] theorem sphDiag4D_two (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sphDiag4D f 2 x = (x 1) ^ 2 := by rfl
@[simp] theorem sphDiag4D_three (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sphDiag4D f 3 x = (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 := by rfl
private theorem contDiffOn_sphDiag4D (U : Opens (E 4)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hf0 : ∀ x ∈ U, f (x 1) ≠ 0) :
    ∀ i, ContDiffOn ℝ ∞ (sphDiag4D f i) U :=
  have hfU := contDiffOn_comp_coord 1 hf
  have hx1 := contDiffOn_comp_coord (U := U) 1 fun _ _ ↦ contDiffAt_id
  fin4_forall hfU.neg (hfU.inv hf0) (hx1.pow 2) ((hx1.pow 2).mul ((Real.contDiff_sin
    |>.comp_contDiffOn (contDiffOn_comp_coord (U := U) 2 fun _ _ ↦ contDiffAt_id)).pow 2))
private theorem sphDiag4D_ne_zero (U : Opens (E 4)) (f : ℝ → ℝ) (hr : ∀ x ∈ U, x 1 ≠ 0)
    (hf0 : ∀ x ∈ U, f (x 1) ≠ 0) (hs : ∀ x ∈ U, Real.sin (x 2) ≠ 0) (i : Fin 4) (x : E 4)
    (hx : x ∈ U) : sphDiag4D f i x ≠ 0 := by
  revert i; exact fin4_forall (neg_ne_zero.mpr (hf0 x hx)) (inv_ne_zero (hf0 x hx))
    (pow_ne_zero 2 (hr x hx)) (mul_ne_zero (pow_ne_zero 2 (hr x hx)) (pow_ne_zero 2 (hs x hx)))
private theorem fderiv_sphDiag4D {U : Opens (E 4)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hf0 : ∀ x ∈ U, f (x 1) ≠ 0) {x : E 4} (hx : x ∈ U) :
    ∀ i j : Fin 4, fderiv ℝ (sphDiag4D f i) x (coordBasis 4 j) =
      tab4 (tab4 0 (-deriv f (x 1)) 0 0) (tab4 0 (-deriv f (x 1) / (f (x 1)) ^ 2) 0 0)
        (tab4 0 (2 * x 1) 0 0) (tab4 0 (2 * x 1 * (Real.sin (x 2)) ^ 2)
          (2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)) 0) i j := by
  have hd k := diffAt_of_cd (contDiffOn_sphDiag4D U f hf hf0 k) hx
  have hfd := ((hf x hx).differentiableAt (by simp)).hasDerivAt
  have hsc := contDiffOn_comp_coord (U := U) 2 fun _ _ ↦ Real.contDiff_sin.contDiffAt.pow 2
  have h2 := fderiv_coord_on_eq (hd 2) hx 1 (g := (· ^ 2)) (fun _ _ ↦ rfl) (hasDerivAt_pow 2 (x 1))
  have hs := fderiv_coord_on_eq (diffAt_of_cd hsc hx) hx 2 (g := (Real.sin · ^ 2))
    (fun _ _ ↦ rfl) ((Real.hasDerivAt_sin (x 2)).pow 2)
  have h3 j : fderiv ℝ (sphDiag4D f 3) x (coordBasis 4 j) = (if j = 1 then 2 * x 1 else 0) *
      (Real.sin (x 2)) ^ 2 + (x 1) ^ 2 * (if j = 2 then 2 * Real.sin (x 2) * Real.cos (x 2)
      else 0) := by
    rw [show sphDiag4D f 3 = sphDiag4D f 2 * fun y ↦ (Real.sin (y 2)) ^ 2 from rfl,
      fderiv_mul (hd 2) (diffAt_of_cd hsc hx)]; simp [h2 j, hs j, sphDiag4D_two]; split_ifs <;> ring
  simp only [fin4_iff, fderiv_coord_on_eq (hd 0) hx 1 (g := (-f ·)) (fun _ _ ↦ rfl) hfd.neg,
    fderiv_coord_on_eq (hd 1) hx 1 (g := (f ·)⁻¹) (fun _ _ ↦ rfl) (hfd.fun_inv (hf0 x hx)), h2,
    h3, tab4_0, tab4_1, tab4_2, tab4_3, ↓reduceIte, zero_ne_one, fin4_ne02, fin4_ne12,
    fin4_ne12.symm, fin4_ne13.symm, fin4_ne23.symm, mul_zero, zero_mul, add_zero, zero_add,
    neg_div, true_and, and_true]
  repeat' apply And.intro
  all_goals ring
private def sphGamma (f : ℝ → ℝ) (r θ : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  tab4 (tab4 (tab4 0 (deriv f r / (2 * f r)) 0 0) (tab4 (deriv f r / (2 * f r)) 0 0 0) z4 z4)
    (tab4 (tab4 (f r * deriv f r / 2) 0 0 0) (tab4 0 (-deriv f r / (2 * f r)) 0 0)
      (tab4 0 0 (-(r * f r)) 0) (tab4 0 0 0 (-(r * f r * (Real.sin θ) ^ 2))))
    (tab4 z4 (tab4 0 0 r⁻¹ 0) (tab4 0 r⁻¹ 0 0) (tab4 0 0 0 (-(Real.sin θ * Real.cos θ))))
    (tab4 z4 (tab4 0 0 0 r⁻¹) (tab4 0 0 0 (Real.cos θ / Real.sin θ))
      (tab4 0 r⁻¹ (Real.cos θ / Real.sin θ) 0))
private theorem diagChristoffel_sphDiag4D {U : Opens (E 4)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hr : ∀ x ∈ U, x 1 ≠ 0)
    (hf0 : ∀ x ∈ U, f (x 1) ≠ 0) (hs : ∀ x ∈ U, Real.sin (x 2) ≠ 0) {x : E 4} (hx : x ∈ U) :
    ∀ k i j : Fin 4, diagChristoffel (sphDiag4D f) x k i j = sphGamma f (x 1) (x 2) k i j := by
  have := hr x hx; have := hf0 x hx; have := hs x hx
  simp only [fin4_iff, diagChristoffel_def, fderiv_sphDiag4D hf hf0 hx, sphGamma, sphDiag4D_zero,
    sphDiag4D_one, sphDiag4D_two, sphDiag4D_three, tab4_0, tab4_1, tab4_2, tab4_3, z4_apply,
    ↓reduceIte, zero_ne_one, one_ne_zero, fin4_ne02, fin4_ne02.symm, fin4_ne03, fin4_ne03.symm,
    fin4_ne12, fin4_ne12.symm, fin4_ne13, fin4_ne13.symm, fin4_ne23, fin4_ne23.symm, add_zero,
    zero_add, sub_zero, zero_div, true_and, and_true]
  repeat' apply And.intro
  all_goals (first | (field_simp; done) | (field_simp; ring1))
private def pairMat (a b : Fin 4) (u v : ℝ) (m c : Fin 4) : ℝ :=
  if m = a ∧ c = b then u else if m = b ∧ c = a then v else 0
private def sphPairK (f : ℝ → ℝ) (x : E 4) (a b : Fin 4) : ℝ :=
  ∑ c : Fin 4, ∑ m : Fin 4, (sphDiag4D f a x)⁻¹ * (sphDiag4D f b x)⁻¹ * (sphDiag4D f c x)⁻¹ *
    sphDiag4D f m x * (diagRiem (sphDiag4D f) x m c a b) ^ 2
private theorem sphPairK_self (f : ℝ → ℝ) (x : E 4) (a : Fin 4) : sphPairK f x a a = 0 := by
  simp [sphPairK, diagRiem_self]
private theorem sphPairK_swap (f : ℝ → ℝ) (x : E 4) (a b : Fin 4) : sphPairK f x b a =
    sphPairK f x a b := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
  rw [diagRiem_antisymm, neg_sq]; ring
private theorem sphPairK_pairMat {f : ℝ → ℝ} {x : E 4} {a b : Fin 4} (hab : a ≠ b)
    (ha : sphDiag4D f a x ≠ 0) (hb : sphDiag4D f b x ≠ 0) {u v : ℝ}
    (hT : ∀ m c, diagRiem (sphDiag4D f) x m c a b = pairMat a b u v m c) :
    sphPairK f x a b = (sphDiag4D f b x)⁻¹ ^ 2 * u ^ 2 + (sphDiag4D f a x)⁻¹ ^ 2 * v ^ 2 := by
  simp only [sphPairK, hT, pairMat]
  have hs (c m : Fin 4) : (sphDiag4D f a x)⁻¹ * (sphDiag4D f b x)⁻¹ * (sphDiag4D f c x)⁻¹ *
      sphDiag4D f m x * (if m = a ∧ c = b then u else if m = b ∧ c = a then v else 0) ^ 2 =
      (if m = a then if c = b then (sphDiag4D f b x)⁻¹ ^ 2 * u ^ 2 else 0 else 0) +
      (if m = b then if c = a then (sphDiag4D f a x)⁻¹ ^ 2 * v ^ 2 else 0 else 0) := by
    by_cases h1 : m = a ∧ c = b <;> by_cases h2 : m = b ∧ c = a
    · exact absurd (h1.1.symm.trans h2.1) hab
    · obtain ⟨rfl, rfl⟩ := h1; simp [hab]; field_simp; simp
    · obtain ⟨rfl, rfl⟩ := h2; simp [hab, hab.symm]; field_simp; simp
    · simp [h1, h2]; split_ifs <;> simp_all
  simp_rw [hs, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

section SphDerivs
variable {U : Opens (EuclideanSpace ℝ (Fin 4))} {f : ℝ → ℝ}
  (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hr : ∀ x ∈ U, x 1 ≠ 0)
  (hf0 : ∀ x ∈ U, f (x 1) ≠ 0) (hs : ∀ x ∈ U, Real.sin (x 2) ≠ 0)
include hf hr hf0 hs
private theorem fg_line {x : E 4} (hx : x ∈ U) {a m c b : Fin 4} {g : ℝ → ℝ} {v : ℝ}
    (hev : ∀ s : ℝ, x + s • coordBasis 4 a ∈ U →
      sphGamma f ((x + s • coordBasis 4 a) 1) ((x + s • coordBasis 4 a) 2) m c b = g s)
    (hv : HasDerivAt g v 0) :
    fderiv ℝ (fun y ↦ diagChristoffel (sphDiag4D f) y m c b) x (coordBasis 4 a) = v :=
  fderiv_coordBasis_of_line (diffAt_of_cd (contDiffOn_diagChristoffel_local
    (contDiffOn_sphDiag4D U f hf hf0) (sphDiag4D_ne_zero U f hr hf0 hs) m c b) hx) hx
    (fun s hsU ↦ by rw [diagChristoffel_sphDiag4D hf hr hf0 hs hsU]; exact hev s hsU) hv
private theorem fg_03 {x : E 4} (hx : x ∈ U) {a : Fin 4} (ha : a = 0 ∨ a = 3) (m c b : Fin 4) :
    fderiv ℝ (fun y ↦ diagChristoffel (sphDiag4D f) y m c b) x (coordBasis 4 a) = 0 :=
  fg_line hf hr hf0 hs hx (g := fun _ ↦ sphGamma f (x 1) (x 2) m c b)
    (fun _ _ ↦ by rcases ha with rfl | rfl <;> simp [coordBasis_apply]) (hasDerivAt_const 0 _)
private theorem fg_2_01 {x : E 4} (hx : x ∈ U) {b : Fin 4} (hb : b = 0 ∨ b = 1) (m c : Fin 4) :
    fderiv ℝ (fun y ↦ diagChristoffel (sphDiag4D f) y m c b) x (coordBasis 4 2) = 0 :=
  fg_line hf hr hf0 hs hx (g := fun s ↦ sphGamma f (x 1) (x 2 + s) m c b)
    (fun _ _ ↦ by simp [coordBasis_apply]) <| by
    rcases hb with rfl | rfl <;> revert m c <;> simp only [fin4_iff, sphGamma, tab4_0, tab4_1,
      tab4_2, tab4_3, z4_apply] <;> repeat' apply And.intro
    all_goals exact hasDerivAt_const 0 _
private theorem fg_1 {x : E 4} (hx : x ∈ U) :
    let q := (deriv (deriv f) (x 1) * f (x 1) - (deriv f (x 1)) ^ 2) / (2 * f (x 1) ^ 2)
    let p := ((deriv f (x 1)) ^ 2 + f (x 1) * deriv (deriv f) (x 1)) / 2
    let w := -(f (x 1) + x 1 * deriv f (x 1))
    (∀ m c, fderiv ℝ (fun y ↦ diagChristoffel (sphDiag4D f) y m c 0) x (coordBasis 4 1) =
      tab4 (tab4 0 q 0 0) (tab4 p 0 0 0) z4 z4 m c) ∧
    (∀ m c, fderiv ℝ (fun y ↦ diagChristoffel (sphDiag4D f) y m c 2) x (coordBasis 4 1) =
      tab4 z4 (tab4 0 0 w 0) (tab4 0 (-((x 1) ^ 2)⁻¹) 0 0) z4 m c) ∧
    (∀ m c, fderiv ℝ (fun y ↦ diagChristoffel (sphDiag4D f) y m c 3) x (coordBasis 4 1) =
      tab4 z4 (tab4 0 0 0 (w * (Real.sin (x 2)) ^ 2)) z4
        (tab4 0 (-((x 1) ^ 2)⁻¹) 0 0) m c) := by
  have hs0 := hasDerivAt_shift ((hf x hx).differentiableAt (by simp)).hasDerivAt
  have hs1 := hasDerivAt_shift (((hf x hx).derivWithin (m := ∞) (by simp)).differentiableAt
    (by simp)).hasDerivAt
  have hid := (hasDerivAt_id 0).const_add (x 1)
  have h2f : 2 * f (x 1 + 0) ≠ 0 := by simpa using mul_ne_zero two_ne_zero (hf0 x hx)
  have hx1 : x 1 + id 0 ≠ 0 := by simpa using hr x hx
  have fg1 b m c {v} (hv : HasDerivAt (fun s ↦ sphGamma f (x 1 + s) (x 2) m c b) v 0) :=
    fg_line hf hr hf0 hs hx (a := 1) (m := m) (c := c) (b := b)
      (g := fun s ↦ sphGamma f (x 1 + s) (x 2) m c b) (fun _ _ ↦ by simp [coordBasis_apply]) hv
  refine ⟨fun m c ↦ fg1 0 m c ?_, fun m c ↦ fg1 2 m c ?_, fun m c ↦ fg1 3 m c ?_⟩
  all_goals revert m c; simp only [fin4_iff, sphGamma, tab4_0, tab4_1, tab4_2, tab4_3, z4_apply]
  all_goals repeat' apply And.intro
  all_goals
    first
    | exact hasDerivAt_const 0 _
    | (refine (hs1.div (hs0.const_mul 2) h2f).congr_deriv ?_; simp; field_simp)
    | (refine ((hs0.mul hs1).div_const 2).congr_deriv ?_; simp only [add_zero]; ring)
    | (refine (hid.mul hs0).neg.congr_deriv ?_; simp)
    | (refine ((hid.mul hs0).mul_const ((Real.sin (x 2)) ^ 2)).neg.congr_deriv ?_; simp; ring)
    | (refine (hid.fun_inv hx1).congr_deriv ?_; simp [neg_div])
private theorem fg_2_3 {x : E 4} (hx : x ∈ U) : ∀ m c : Fin 4,
    fderiv ℝ (fun y ↦ diagChristoffel (sphDiag4D f) y m c 3) x (coordBasis 4 2) =
      tab4 z4 (tab4 0 0 0 (-(2 * x 1 * f (x 1) * Real.sin (x 2) * Real.cos (x 2))))
        (tab4 0 0 0 ((Real.sin (x 2)) ^ 2 - (Real.cos (x 2)) ^ 2))
        (tab4 0 0 (-1 / (Real.sin (x 2)) ^ 2) 0) m c := by
  have hsin := hasDerivAt_shift (Real.hasDerivAt_sin (x 2))
  have hcos := hasDerivAt_shift (Real.hasDerivAt_cos (x 2))
  intro m c; refine fg_line hf hr hf0 hs hx (g := fun s ↦ sphGamma f (x 1) (x 2 + s) m c 3)
    (fun _ _ ↦ by simp [coordBasis_apply]) ?_
  revert m c; simp only [fin4_iff, sphGamma, tab4_0, tab4_1, tab4_2, tab4_3, z4_apply]
  repeat' apply And.intro
  all_goals
    first
    | exact hasDerivAt_const 0 _
    | exact ((hsin.pow 2).const_mul (x 1 * f (x 1))).neg.congr_deriv (by simp; ring)
    | exact (hsin.mul hcos).neg.congr_deriv (by simp; ring)
    | refine (hcos.div hsin (by simpa using hs x hx)).congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq (x 2); simp only [add_zero]
  rw [show -Real.sin (x 2) * Real.sin (x 2) - Real.cos (x 2) * Real.cos (x 2) =
    -(Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) by ring, hsc]
private theorem diagRiem_sphDiag4D {x : E 4} (hx : x ∈ U) :
    (∀ m c, diagRiem (sphDiag4D f) x m c 0 1 = pairMat 0 1 (-deriv (deriv f) (x 1) /
      (2 * f (x 1))) (-(f (x 1) * deriv (deriv f) (x 1)) / 2) m c) ∧
    (∀ m c, diagRiem (sphDiag4D f) x m c 0 2 = pairMat 0 2 (-(x 1 * deriv f (x 1)) / 2)
      (-(f (x 1) * deriv f (x 1)) / (2 * x 1)) m c) ∧
    (∀ m c, diagRiem (sphDiag4D f) x m c 0 3 = pairMat 0 3 (-(x 1 * deriv f (x 1) *
      (Real.sin (x 2)) ^ 2) / 2) (-(f (x 1) * deriv f (x 1)) / (2 * x 1)) m c) ∧
    (∀ m c, diagRiem (sphDiag4D f) x m c 1 2 = pairMat 1 2 (-(x 1 * deriv f (x 1)) / 2)
      (deriv f (x 1) / (2 * x 1 * f (x 1))) m c) ∧
    (∀ m c, diagRiem (sphDiag4D f) x m c 1 3 = pairMat 1 3 (-(x 1 * deriv f (x 1) *
      (Real.sin (x 2)) ^ 2) / 2) (deriv f (x 1) / (2 * x 1 * f (x 1))) m c) ∧
    (∀ m c, diagRiem (sphDiag4D f) x m c 2 3 = pairMat 2 3
      ((1 - f (x 1)) * (Real.sin (x 2)) ^ 2) (f (x 1) - 1) m c) := by
  have := hr x hx; have := hf0 x hx; have := hs x hx
  have hsc : (Real.cos (x 2)) ^ 2 = 1 - (Real.sin (x 2)) ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq (x 2))
  have h1 := fg_1 hf hr hf0 hs hx; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [fin4_iff, diagRiem_def, Fin.sum_univ_four,
    fg_03 hf hr hf0 hs hx (Or.inl rfl), fg_03 hf hr hf0 hs hx (Or.inr rfl),
    fg_2_01 hf hr hf0 hs hx (Or.inl rfl), fg_2_01 hf hr hf0 hs hx (Or.inr rfl), h1.1, h1.2.1,
    h1.2.2, fg_2_3 hf hr hf0 hs hx, diagChristoffel_sphDiag4D hf hr hf0 hs hx, sphGamma, pairMat,
    tab4_0, tab4_1, tab4_2, tab4_3, z4_apply, ↓reduceIte, zero_ne_one, one_ne_zero, fin4_ne02,
    fin4_ne02.symm, fin4_ne03, fin4_ne03.symm, fin4_ne12, fin4_ne12.symm, fin4_ne13,
    fin4_ne13.symm, fin4_ne23, fin4_ne23.symm, and_false, and_true]
  all_goals repeat' apply And.intro
  all_goals (first | ring1 | (field_simp; (try simp only [hsc]); ring))
private theorem sphDiag4D_scalarCurvature_sum {x : E 4} (hx : x ∈ U) :
    (∑ b : Fin 4, (sphDiag4D f b x)⁻¹ * ∑ a : Fin 4, diagRiem (sphDiag4D f) x a b a b) =
      -deriv (deriv f) (x 1) - 4 * deriv f (x 1) / x 1 + 2 * (1 - f (x 1)) / (x 1) ^ 2 := by
  have := hr x hx; have := hf0 x hx; have := hs x hx
  have hR := diagRiem_sphDiag4D hf hr hf0 hs hx
  simp only [Fin.sum_univ_four, diagRiem_self, diagRiem_antisymm (sphDiag4D f) x 1 0 0 1,
    diagRiem_antisymm (sphDiag4D f) x 2 0 0 2, diagRiem_antisymm (sphDiag4D f) x 3 0 0 3,
    diagRiem_antisymm (sphDiag4D f) x 2 1 1 2, diagRiem_antisymm (sphDiag4D f) x 3 1 1 3,
    diagRiem_antisymm (sphDiag4D f) x 3 2 2 3, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1,
    hR.2.2.2.2.2, pairMat, ↓reduceIte, zero_ne_one, one_ne_zero, fin4_ne02, fin4_ne02.symm,
    fin4_ne03, fin4_ne03.symm, fin4_ne12, fin4_ne12.symm, fin4_ne13, fin4_ne13.symm, fin4_ne23,
    fin4_ne23.symm, and_self, sphDiag4D_zero, sphDiag4D_one, sphDiag4D_two, sphDiag4D_three,
    div_eq_mul_inv, mul_inv_rev, inv_inv]; field_simp; ring
private theorem sphDiag4D_kretschmann_sum {x : E 4} (hx : x ∈ U) :
    (∑ a, ∑ b, ∑ c, ∑ m, (sphDiag4D f a x)⁻¹ * (sphDiag4D f b x)⁻¹ * (sphDiag4D f c x)⁻¹ *
      sphDiag4D f m x * (diagRiem (sphDiag4D f) x m c a b) ^ 2) =
      (deriv (deriv f) (x 1)) ^ 2 + 4 * (deriv f (x 1)) ^ 2 / (x 1) ^ 2 +
        4 * (1 - f (x 1)) ^ 2 / (x 1) ^ 4 := by
  have := hr x hx; have := hf0 x hx; have := hs x hx
  have hd i := sphDiag4D_ne_zero U f hr hf0 hs i x hx
  obtain ⟨hR01, hR02, hR03, hR12, hR13, hR23⟩ := diagRiem_sphDiag4D hf hr hf0 hs hx
  change (∑ a : Fin 4, ∑ b : Fin 4, sphPairK f x a b) = _
  simp only [Fin.sum_univ_four, sphPairK_self, sphPairK_swap, sphPairK_pairMat (by decide) (hd 0)
      (hd 1) hR01, sphPairK_pairMat (by decide) (hd 0) (hd 2) hR02, sphPairK_pairMat (by decide)
      (hd 0) (hd 3) hR03, sphPairK_pairMat (by decide) (hd 1) (hd 2) hR12, sphPairK_pairMat
      (by decide) (hd 1) (hd 3) hR13, sphPairK_pairMat (by decide) (hd 2) (hd 3) hR23,
    sphDiag4D_zero, sphDiag4D_one, sphDiag4D_two, sphDiag4D_three]; field_simp; ring
end SphDerivs

private theorem sphMetric4D_curvatures {U : Opens (EuclideanSpace ℝ (Fin 4))}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U))
    {d : Fin 4 → E 4 → ℝ} {f : ℝ → ℝ} (hd : d = sphDiag4D f) {hc hn}
    (hg : g = diagMetric U d hc hn) (hcd : ContDiffOn ℝ ∞ f (Ioi 0))
    (hmem : ∀ x ∈ U, 0 < x 1 ∧ f (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0) {cov}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) (x : U) :
    g.scalarCurvature cov x = -deriv (deriv f) (x.1 1) - 4 * deriv f (x.1 1) / x.1 1 +
        2 * (1 - f (x.1 1)) / (x.1 1) ^ 2 ∧
      kretschmannScalar g cov x = (deriv (deriv f) (x.1 1)) ^ 2 +
        4 * (deriv f (x.1 1)) ^ 2 / (x.1 1) ^ 2 + 4 * (1 - f (x.1 1)) ^ 2 / (x.1 1) ^ 4 := by
  have hf y hy := hcd.contDiffAt (isOpen_Ioi.mem_nhds (hmem y hy).1)
  have hr y hy := (hmem y hy).1.ne'; have hf0 y hy := (hmem y hy).2.1
  have hs y hy := (hmem y hy).2.2
  have hc' := contDiffOn_sphDiag4D U f hf hf0; have hn' := sphDiag4D_ne_zero U f hr hf0 hs
  subst hg hd; exact ⟨(diagMetric_scalarCurvature U _ hc' hn' hcov x).trans
    (sphDiag4D_scalarCurvature_sum hf hr hf0 hs x.2), (diagMetric_kretschmannScalar U _ hc' hn'
    hcov x).trans (sphDiag4D_kretschmann_sum hf hr hf0 hs x.2)⟩
private theorem schw4D_curv (M : ℝ) (x : schwDomain4D M) :
    (schwMetric4D M).scalarCurvature (schwMetric4D M).leviCivitaConnection x = 0 ∧
      kretschmannScalar (schwMetric4D M) (schwMetric4D M).leviCivitaConnection x =
        48 * M ^ 2 / (x.1 1) ^ 6 := by
  have hrx := ((mem_schwDomain4D_iff M x.1).mp x.2).1.ne'
  have h := sphMetric4D_curvatures (schwMetric4D M) (by funext i y; fin_cases i <;> simp)
    (schwMetric4D_def M) (contDiffOn_schwLapse M fun _ h ↦ h.ne')
    (fun y ↦ (mem_schwDomain4D_iff M y).mp)
    (schwMetric4D M).isLeviCivitaConnection_leviCivitaConnection x
  rw [schwLapse_deriv M hrx, schwLapse_deriv2 M hrx, schwLapse_def] at h
  exact ⟨by rw [h.1]; field_simp; ring, by rw [h.2]; field_simp; ring⟩
private theorem lgt4D_curv (A₀ mS mP : ℝ) (x : lgtDomain4D A₀ mS mP) :
    (lgtMetric4D A₀ mS mP).scalarCurvature (lgtMetric4D A₀ mS mP).leviCivitaConnection x =
        2 * (1 - 1 / A₀ ^ 2) / (x.1 1) ^ 2 ∧
      kretschmannScalar (lgtMetric4D A₀ mS mP) (lgtMetric4D A₀ mS mP).leviCivitaConnection x =
        mS ^ 2 / (2 * Real.pi ^ 2 * mP ^ 4 * (x.1 1) ^ 6) +
          (4 / (x.1 1) ^ 4) * (1 - 1 / A₀ ^ 2 + mS / (4 * Real.pi * mP ^ 2 * x.1 1)) ^ 2 := by
  have hrx := ((mem_lgtDomain4D_iff A₀ mS mP x.1).mp x.2).1.ne'
  have h := sphMetric4D_curvatures (lgtMetric4D A₀ mS mP) (by funext i y; fin_cases i <;> simp)
    (lgtMetric4D_def A₀ mS mP) (contDiffOn_lgtLapse A₀ mS mP fun _ h ↦ h.ne')
    (fun y ↦ (mem_lgtDomain4D_iff A₀ mS mP y).mp)
    (lgtMetric4D A₀ mS mP).isLeviCivitaConnection_leviCivitaConnection x
  rw [lgtLapse_deriv A₀ mS mP hrx, lgtLapse_deriv2 A₀ mS mP hrx, lgtLapse_def] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩
/-- The 4D Schwarzschild spacetime is scalar-flat (`R = 0`). -/
theorem schwMetric4D_scalarCurvature (M : ℝ) (x : schwDomain4D M) :
    (schwMetric4D M).scalarCurvature (schwMetric4D M).leviCivitaConnection x = 0 :=
  (schw4D_curv M x).1
/-- The 4D Schwarzschild Kretschmann scalar equals `48 M² / r⁶`. -/
theorem schwMetric4D_kretschmannScalar (M : ℝ) (x : schwDomain4D M) :
    kretschmannScalar (schwMetric4D M) (schwMetric4D M).leviCivitaConnection x =
      48 * M ^ 2 / (x.1 1) ^ 6 := (schw4D_curv M x).2
/-- The 4D LGT scalar curvature equals `2 (1 - 1 / A₀²) / r²`. -/
theorem lgtMetric4D_scalarCurvature (A₀ mS mP : ℝ) (x : lgtDomain4D A₀ mS mP) :
    (lgtMetric4D A₀ mS mP).scalarCurvature (lgtMetric4D A₀ mS mP).leviCivitaConnection x =
      2 * (1 - 1 / A₀ ^ 2) / (x.1 1) ^ 2 := (lgt4D_curv A₀ mS mP x).1
/-- Eq. `(17)`: the 4D LGT Kretschmann scalar equals
`m_S² / (2 π² m_P⁴ r⁶) + (4 / r⁴) (1 - 1 / A₀² + m_S / (4 π m_P² r))²`. -/
theorem lgtMetric4D_kretschmannScalar (A₀ mS mP : ℝ) (x : lgtDomain4D A₀ mS mP) :
    kretschmannScalar (lgtMetric4D A₀ mS mP) (lgtMetric4D A₀ mS mP).leviCivitaConnection x =
      mS ^ 2 / (2 * Real.pi ^ 2 * mP ^ 4 * (x.1 1) ^ 6) +
        (4 / (x.1 1) ^ 4) * (1 - 1 / A₀ ^ 2 + mS / (4 * Real.pi * mP ^ 2 * x.1 1)) ^ 2 :=
  (lgt4D_curv A₀ mS mP x).2
end SphericallySymmetricCurvature4D

section NoLocalIsometryAndErratum1
/-- When `A₀² ≠ 1`, no map from `lgtDomain4D A₀ mS mP` into `schwDomain4D M'` is a local isometry
from `lgtMetric4D A₀ mS mP` to `schwMetric4D M'` for any Schwarzschild mass `M'`. -/
theorem lgtMetric4D_not_isLocalIsometry_schwMetric4D {A₀ mS mP : ℝ}
    (hA0 : A₀ ≠ 0) (hA1 : A₀ ^ 2 ≠ 1) (hmS : 0 < mS) (hmP : mP ≠ 0)
    (M' : ℝ) (f : lgtDomain4D A₀ mS mP → schwDomain4D M') :
    ¬ (lgtMetric4D A₀ mS mP).IsLocalIsometry (schwMetric4D M') f := by
  intro hf; let r₀ := 2 * lgtHorizon A₀ mS mP
  let x₀ : E 4 := WithLp.toLp 2 ![0, r₀, Real.pi / 2, 0]
  have hr₀ : 0 < r₀ := mul_pos two_pos (lgtHorizon_pos hA0 hmS hmP)
  have hx₀ : x₀ ∈ lgtDomain4D A₀ mS mP := (mem_lgtDomain4D_iff A₀ mS mP x₀).mpr ⟨hr₀,
    ((lgtLapse_pos_iff hA0 hmP hr₀).mpr (lt_two_mul_self (lgtHorizon_pos hA0 hmS hmP))).ne',
    by change Real.sin (Real.pi / 2) ≠ 0; simp⟩
  have hR := isLocalIsometry_scalarCurvature_map hf (lgtMetric4D A₀ mS mP
    |>.isLeviCivitaConnection_leviCivitaConnection) (schwMetric4D M'
    |>.isLeviCivitaConnection_leviCivitaConnection) ⟨x₀, hx₀⟩
  rw [schwMetric4D_scalarCurvature, lgtMetric4D_scalarCurvature] at hR
  exact div_ne_zero (mul_ne_zero two_ne_zero fun h ↦ hA1 <| inv_eq_one.mp
    (by simpa [one_div] using (sub_eq_zero.mp h).symm)) (pow_ne_zero 2 hr₀.ne') hR.symm
/-- Algebraic rescaling identity linking `lgtLapse` to a rescaled `schwLapse`. -/
theorem lgtLapse_rescaling {A₀ : ℝ} (hA : A₀ ≠ 0) (mS mP r : ℝ) :
    lgtLapse A₀ mS mP r = (1 / A₀ ^ 2) * schwLapse (A₀ ^ 3 * lgtMass mS mP) (A₀ * r) := by
  rw [lgtLapse_def, schwLapse_def, lgtMass_def]; field_simp; ring
private def rescale2DEquiv {A₀ : ℝ} (hA : A₀ ≠ 0) : E 2 ≃L[ℝ] E 2 :=
  let e : E 2 ≃ₗ[ℝ] E 2 :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 / A₀, A₀ * x 1]
      invFun := fun y ↦ WithLp.toLp 2 ![A₀ * y 0, y 1 / A₀]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_div, mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_div_assoc]; ring
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp <;> field_simp [hA]
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp <;> field_simp [hA] }
  { toLinearEquiv := e, continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
/-- In the 2D `(t, r)` sector, `(t, r) ↦ (t / A₀, A₀ r)` is a local isometry from
`lgtInducedMetric2D A₀ mS mP` to `lgtInducedMetric2D 1 (A₀³ m_S) m_P` (`A₀ > 0`). -/
theorem lgtInducedMetric2D_rescaling_isLocalIsometry {A₀ mS mP : ℝ} (hA : 0 < A₀) :
    ∃ f : lgtInducedDomain2D A₀ mS mP → lgtInducedDomain2D 1 (A₀ ^ 3 * mS) mP,
      (∀ x, (f x).1 0 = x.1 0 / A₀ ∧ (f x).1 1 = A₀ * x.1 1) ∧
        (lgtInducedMetric2D A₀ mS mP).IsLocalIsometry (lgtInducedMetric2D 1 (A₀ ^ 3 * mS) mP)
          f := by
  let L := rescale2DEquiv hA.ne'
  have hlapse r : lgtLapse 1 (A₀ ^ 3 * mS) mP (A₀ * r) = A₀ ^ 2 * lgtLapse A₀ mS mP r := by
    rw [lgtLapse_def, lgtLapse_def, one_pow, div_one]; field_simp
  let f : lgtInducedDomain2D A₀ mS mP → lgtInducedDomain2D 1 (A₀ ^ 3 * mS) mP := fun x ↦
    ⟨L x.1, (mem_lgtInducedDomain2D_iff ..).mpr <| by
      obtain ⟨hr, hf⟩ := (mem_lgtInducedDomain2D_iff A₀ mS mP x.1).mp x.2
      change 0 < A₀ * x.1 1 ∧ lgtLapse 1 (A₀ ^ 3 * mS) mP (A₀ * x.1 1) ≠ 0
      rw [hlapse]; exact ⟨mul_pos hA hr, mul_ne_zero (pow_ne_zero 2 hA.ne') hf⟩⟩
  have hcmd : CMDiff ∞ f := fun x ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f
    Set.univ x).1 ((L.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_subtype_val) x)
  have hmf x u := openTangentEquiv_mfderiv_linear hcmd L.toContinuousLinearMap rfl x u
  refine ⟨f, fun _ ↦ ⟨rfl, rfl⟩, hcmd, fun x ↦ ⟨((openTangentEquiv x).trans L).trans
      (openTangentEquiv (f x)).symm, ?_⟩, fun x v w ↦ ?_⟩
  · ext u; exact (openTangentEquiv (f x)).injective
      (((openTangentEquiv (f x)).apply_symm_apply _).trans (hmf x u).symm)
  · have hf0 := ((mem_lgtInducedDomain2D_iff A₀ mS mP x.1).mp x.2).2
    rw [lgtInducedMetric2D_def, lgtInducedMetric2D_def, diagMetric_apply, diagMetric_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hmf x v, hmf x w]
    simp only [lgtInducedDiag2D_zero, lgtInducedDiag2D_one, show (f x).1 1 = A₀ * x.1 1 from rfl,
      hlapse, show ∀ y : E 2, L.toContinuousLinearMap y 0 = y 0 / A₀ from fun _ ↦ rfl,
      show ∀ y : E 2, L.toContinuousLinearMap y 1 = A₀ * y 1 from fun _ ↦ rfl]; field_simp
/-- Any radial rescaling `r ↦ A₀ r` or `r ↦ r / A₀` distorts the two-sphere area factor `r²`
whenever `A₀² ≠ 1` and `r ≠ 0`. -/
theorem lgtSphericalArea_rescaling_distortion {A₀ r : ℝ} (hA : A₀ ^ 2 ≠ 1) (hr : r ≠ 0) :
    (A₀ * r) ^ 2 ≠ r ^ 2 ∧ (r / A₀) ^ 2 ≠ r ^ 2 := by
  refine ⟨fun h ↦ hA <| sub_eq_zero.mp ((mul_eq_zero.mp (show (A₀ ^ 2 - 1) * r ^ 2 = 0 by
    linear_combination h)).resolve_right (pow_ne_zero 2 hr)), fun h ↦ hA ?_⟩
  by_cases hA0 : A₀ = 0
  · subst hA0; simp at h; exact absurd (sq_eq_zero_iff.mp h.symm) hr
  · field_simp [hA0, hr] at h; exact h.symm
/-- No diagonal coordinate rescaling `(t, r, θ, φ) ↦ (α t, β r, θ, φ)` on `r > r_h` can map
`lgtDiag4D A₀ mS mP` to `schwDiag4D M'` unless `α² = 1`, `β² = 1`, and `A₀² = 1`. -/
theorem lgtDiag4D_diagonal_rescaling_obstruction {A₀ mS mP M' α β : ℝ}
    (hA0 : A₀ ≠ 0) (hmS : 0 < mS) (hmP : mP ≠ 0)
    (hdiag : ∀ r : ℝ, lgtHorizon A₀ mS mP < r →
      α ^ 2 * schwLapse M' (β * r) = lgtLapse A₀ mS mP r ∧
      β ^ 2 * (schwLapse M' (β * r))⁻¹ = (lgtLapse A₀ mS mP r)⁻¹ ∧ (β * r) ^ 2 = r ^ 2) :
    α ^ 2 = 1 ∧ β ^ 2 = 1 ∧ A₀ ^ 2 = 1 := by
  have hrpos := lgtHorizon_pos hA0 hmS hmP
  set r₁ := 2 * lgtHorizon A₀ mS mP; set r₂ := 3 * lgtHorizon A₀ mS mP
  have hβ2 : β ^ 2 = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp (show (β ^ 2 - 1) * r₁ ^ 2 = 0 by
    linear_combination (hdiag r₁ (by linarith)).2.2)).resolve_right (pow_ne_zero 2 (by linarith))
  have hl r (hr : lgtHorizon A₀ mS mP < r) : schwLapse M' (β * r) = lgtLapse A₀ mS mP r :=
    inv_injective <| by simpa [hβ2] using (hdiag r hr).2.1
  have hm r (hr : lgtHorizon A₀ mS mP < r) : r - 2 * M' / β = r / A₀ ^ 2 - 2 * lgtMass mS mP := by
    have hβ : β ≠ 0 := fun h ↦ by norm_num [h] at hβ2
    have hr0 : r ≠ 0 := by linarith
    have he := hl r hr; rw [schwLapse_def, lgtLapse_eq_mass] at he
    exact (div_left_inj₀ hr0).mp (by field_simp; field_simp at he; linear_combination he)
  have h1 := hm r₁ (by linarith); have h2 := hm r₂ (by linarith)
  have hinv1 : 1 / A₀ ^ 2 = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp (show
    (r₂ - r₁) * (1 / A₀ ^ 2 - 1) = 0 by linear_combination h1 - h2)).resolve_left
    (by dsimp [r₁, r₂]; linarith)
  exact ⟨mul_right_cancel₀ ((lgtLapse_pos_iff hA0 hmP (mul_pos two_pos hrpos)).mpr
      (by linarith)).ne' (by simpa [hl r₁ (by linarith)] using (hdiag r₁ (by linarith)).1),
    hβ2, inv_eq_one.mp (one_div (A₀ ^ 2) ▸ hinv1)⟩
/-- **Erratum 1 counterexample (`main.tex:329`)**: for `A₀ = 2, m_S = 8 π, m_P = 1` at
`x = (0, 2, π / 2, 0)`, the 4D scalar curvature is `3 / 8`, disproving `2 (1 - A₀²) / r²`
(`-3 / 2`). -/
theorem erratum1_scalarCurvature_counterexample :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 2, Real.pi / 2, 0]
    ∃ hx : x ∈ lgtDomain4D 2 (8 * Real.pi) 1,
      (lgtMetric4D 2 (8 * Real.pi) 1).scalarCurvature
          (lgtMetric4D 2 (8 * Real.pi) 1).leviCivitaConnection ⟨x, hx⟩ = 3 / 8 ∧
        (lgtMetric4D 2 (8 * Real.pi) 1).scalarCurvature
            (lgtMetric4D 2 (8 * Real.pi) 1).leviCivitaConnection ⟨x, hx⟩ ≠
          2 * (1 - (2 : ℝ) ^ 2) / (2 : ℝ) ^ 2 := by
  intro x; have := Real.pi_ne_zero
  refine ⟨(mem_lgtDomain4D_iff ..).mpr ⟨by change (0 : ℝ) < 2; norm_num,
      by rw [show x 1 = 2 from rfl, lgtLapse_def]; field_simp; norm_num,
      by change Real.sin (Real.pi / 2) ≠ 0; simp⟩, ?_, ?_⟩ <;> rw [lgtMetric4D_scalarCurvature]
  · change 2 * (1 - 1 / (2 : ℝ) ^ 2) / (2 : ℝ) ^ 2 = 3 / 8; norm_num
  · change 2 * (1 - 1 / (2 : ℝ) ^ 2) / (2 : ℝ) ^ 2 ≠ 2 * (1 - (2 : ℝ) ^ 2) / (2 : ℝ) ^ 2
    norm_num
/-- Joint non-vacuity check in the exterior LGT domain: at `A₀ = 2, m_S = 8 π, m_P = 1`,
`x = (0, 10, π / 2, 0)` lies in `lgtExterior4D` (`f(10) = 1 / 20 > 0`) and has Lorentzian
signature `(3, 1)`. -/
theorem lgtExterior4D_nonvacuity_witness :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 10, Real.pi / 2, 0]
    x ∈ lgtExterior4D 2 (8 * Real.pi) 1 ∧ ∃ hxDom : x ∈ lgtDomain4D 2 (8 * Real.pi) 1,
      0 < lgtLapse 2 (8 * Real.pi) 1 (x 1) ∧
        (lgtMetric4D 2 (8 * Real.pi) 1).signature ⟨x, hxDom⟩ = (3, 1) := by
  intro x; have := Real.pi_ne_zero
  have hfpos : 0 < lgtLapse 2 (8 * Real.pi) 1 (x 1) := by
    rw [show x 1 = 10 from rfl, lgtLapse_def]; field_simp; norm_num
  have hsin : Real.sin (x 2) ≠ 0 := by change Real.sin (Real.pi / 2) ≠ 0; simp
  have hxDom := (mem_lgtDomain4D_iff 2 (8 * Real.pi) 1 x).mpr
    ⟨by change (0 : ℝ) < 10; norm_num, hfpos.ne', hsin⟩
  exact ⟨(mem_lgtExterior4D_iff 2 (8 * Real.pi) 1 x).mpr ⟨by change (0 : ℝ) < 10; norm_num,
    hfpos, hsin⟩, hxDom, hfpos, (isLorentzianMetric_iff 3 (lgtMetric4D 2 (8 * Real.pi) 1)).mp
      (lgtMetric4D_isLorentzianMetric 2 (8 * Real.pi) 1) ⟨x, hxDom⟩⟩
end NoLocalIsometryAndErratum1
end Papers.arxiv_2504_04331
