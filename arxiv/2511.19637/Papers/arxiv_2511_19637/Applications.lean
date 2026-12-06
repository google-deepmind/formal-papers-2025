module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2511_19637.Foundations
public import Papers.arxiv_2511_19637.LyapunovConvergence

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Extended ADMM (Section 6.1 of `arXiv:2511.19637v2`)

Formalization under standard Lean axioms of Section 6.1 (Algorithm 2 and Algorithm 3) of Max
Nilsson, Anton Åkerman, and Pontus Giselsson,
"Extending Douglas-Rachford Splitting for Convex Optimization" (`arXiv:2511.19637v2`).

## Main declarations

- **ADMM formulation and dual proximal–argmin calculus**: `infPostcomp`, `admmDualF`, `admmDualG`,
  `augSubproblemObj`, `mem_argmin_augSubproblem_imp_proximalOp`,
  `subdifferential_fenchelConjugate_comp_neg_adjoint_eq`,
  `subdifferential_fenchelConjugate_comp_neg_adjoint_eq_of_intrinsicInterior`,
  `proximalOp_fenchelConjugate_comp_neg_adjoint_iff`,
  `proximalOp_fenchelConjugate_comp_neg_adjoint_iff_of_intrinsicInterior` (reusing canonical
  `ADMM.admmAugLagrangian` from `PaperLib.Optimization.ADMM.Basic`).
- **Extended ADMM step, equivalence, and convergence**: `IsExtADMMNext`, `IsSimpleExtADMMNext`,
  `IsLiteralExtADMMNext`, `admm_edr_equivalence`, `extendedADMM_param_mem_union_iff`,
  `extendedADMM_convergence`, `extendedADMM_convergence_finiteDimensional`, and the Algorithm 3
  discrepancy witness `exists_literalExtADMM_vacuous_counterexample`.

## Source correspondence

Anchored to `sections/6_ADMM_and_CP.tex`:
- Section 6.1: `infPostcomp`, `ADMM.admmAugLagrangian`, `admmDualF`, `admmDualG`,
  `augSubproblemObj`, `subdifferential_fenchelConjugate_comp_neg_adjoint_eq`,
  `subdifferential_fenchelConjugate_comp_neg_adjoint_eq_of_intrinsicInterior`,
  `proximalOp_fenchelConjugate_comp_neg_adjoint_iff`,
  `proximalOp_fenchelConjugate_comp_neg_adjoint_iff_of_intrinsicInterior`, `IsExtADMMNext`,
  `IsSimpleExtADMMNext`, `IsLiteralExtADMMNext`, `admm_edr_equivalence`, `extendedADMM_convergence`,
  `extendedADMM_convergence_finiteDimensional`.

## Formalization Notes

See `README.md#formalization-notes` for the literal `L_\alpha(\theta x^{k+1}, y, u^k)` domain
discrepancy in Algorithm 3 (`sections/6_ADMM_and_CP.tex`, line 71).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Shared Convex, Proximal, and Weak-Convergence Helpers -/

section Helpers

private lemma exists_coe_eq {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) : ∃ r : ℝ, (r : EReal) = u :=
  ⟨u.toReal, EReal.coe_toReal ht hb⟩

private lemma flip_innerₗ_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (innerₗ H).flip = innerₗ H := by ext x y; exact real_inner_comm x y

private lemma lowerSemicontinuous_ereal_add_of_ne_bot {X : Type*} [TopologicalSpace X]
    {f g : X → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) :=
  hf.add' hg fun x ↦ EReal.continuousAt_add (Or.inr (hg_bot x)) (Or.inl (hf_bot x))

private lemma inGamma0_comp_clm {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {φ : H₁ → EReal} (hφ : VariationalAnalysis.InGamma0 φ) (L : H₂ →L[ℝ] H₁)
    (hdom : ∃ x₀ : H₂, φ (L x₀) ≠ ⊤) : VariationalAnalysis.InGamma0 (fun x ↦ φ (L x)) := by
  refine VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun x ↦ hφ.ne_bot (L x), hdom⟩, hφ.lowerSemicontinuous.comp L.continuous, ?_⟩
  let P : H₂ × ℝ →ₗ[ℝ] H₁ × ℝ := L.toLinearMap.prodMap LinearMap.id
  rw [show {p : H₂ × ℝ | φ (L p.1) ≤ p.2} = P ⁻¹' {p : H₁ × ℝ | φ p.1 ≤ p.2} by
    ext ⟨x, r⟩; simp [P]]
  exact hφ.convex_epigraph.linear_preimage P

private lemma inGamma0_add_inner_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hφ : VariationalAnalysis.InGamma0 φ) (c : H) :
    VariationalAnalysis.InGamma0 (fun u ↦ φ u + (⟪c, u⟫_ℝ : EReal)) := by
  obtain ⟨u₀, hu₀⟩ := hφ.exists_ne_top
  refine VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hφ.ne_bot u, EReal.coe_ne_bot _⟩,
      u₀, EReal.add_ne_top hu₀ (EReal.coe_ne_top _)⟩, ?_, ?_⟩
  · exact lowerSemicontinuous_ereal_add_of_ne_bot hφ.lowerSemicontinuous
      (continuous_coe_real_ereal.comp (continuous_const.inner continuous_id)).lowerSemicontinuous
      hφ.ne_bot (fun _ ↦ EReal.coe_ne_bot _)
  · simpa only [innerₗ_apply_apply, real_inner_comm, add_zero] using
      (TauCeti.convex_epigraph_add_affine_iff (innerₗ H) (f := φ) c 0).mpr hφ.convex_epigraph

private lemma mem_subdifferential_add_inner_const_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → EReal) (c u v : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ φ w + (⟪c, w⟫_ℝ : EReal)) u ↔
      v - c ∈ TauCeti.subdifferential (innerₗ H) φ u := by
  simpa only [innerₗ_apply_apply, real_inner_comm, add_zero] using
    TauCeti.mem_subdifferential_add_affine_iff (innerₗ H) (f := φ) (x := u) (y := v) c 0

private lemma proximalOp_add_inner_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 φ) {α : ℝ} (hα : 0 < α) (c u : H) :
    VariationalAnalysis.proximalOp (fun w ↦ φ w + (⟪c, w⟫_ℝ : EReal)) ⟨α, hα.le⟩ u =
      VariationalAnalysis.proximalOp φ ⟨α, hα.le⟩ (u - α • c) := by
  have hφc := inGamma0_add_inner_const hφ c
  let τ : ℝ≥0 := ⟨α, hα.le⟩
  have hpos : (0 : ℝ≥0) < τ := hα
  rw [eq_comm, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφc.isProperPotential
    hφc.convex_epigraph hφc.lowerSemicontinuous hpos, mem_subdifferential_add_inner_const_iff]
  have hsub : (τ : ℝ)⁻¹ • (u - VariationalAnalysis.proximalOp φ τ (u - α • c)) - c =
      (τ : ℝ)⁻¹ • ((u - α • c) - VariationalAnalysis.proximalOp φ τ (u - α • c)) := by
    change α⁻¹ • (u - VariationalAnalysis.proximalOp φ τ (u - α • c)) - c =
      α⁻¹ • ((u - α • c) - VariationalAnalysis.proximalOp φ τ (u - α • c))
    rw [smul_sub, smul_sub, smul_sub, inv_smul_smul₀ hα.ne']; abel
  rw [hsub]
  exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hφ.isProperPotential
    hφ.convex_epigraph hφ.lowerSemicontinuous hpos (u - α • c)

private lemma isMinOn_add_const_iff {H : Type*} {f : H → EReal} {c : ℝ} {x : H} :
    IsMinOn (fun z ↦ f z + (c : EReal)) Set.univ x ↔ IsMinOn f Set.univ x := by
  simp only [isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
  have hsub := EReal.sub_le_sub h (le_rfl : (c : EReal) ≤ (c : EReal))
  cases hfx : f x with
  | bot => simp
  | top =>
    rw [hfx, EReal.top_add_coe, EReal.top_sub_coe] at hsub
    cases hfz : f z <;> simp_all
  | coe r =>
    cases hfz : f z with
    | bot => simp [hfz, hfx] at h
    | top => simp
    | coe s =>
      rw [hfx, hfz, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      rw [EReal.coe_le_coe_iff]; linarith

end Helpers

/-! ### Section 6.1: Extended Alternating Direction Method of Multipliers -/

section ExtendedADMM

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- The *infimal postcomposition* $(A \rhd f)(z) := \inf\{f(x) \mid A x = z\}$. -/
@[expose] noncomputable def infPostcomp (A : H₁ →L[ℝ] H₃) (f : H₁ → EReal) (z : H₃) : EReal :=
  ⨅ x : {x : H₁ // A x = z}, f x.1

/-- Definitional unfolding of `infPostcomp`. -/
theorem infPostcomp_def (A : H₁ →L[ℝ] H₃) (f : H₁ → EReal) (z : H₃) :
    infPostcomp A f z = ⨅ x : {x : H₁ // A x = z}, f x.1 := rfl

/-- Upper bound on `infPostcomp A f z` from any preimage `A x = z`. -/
theorem infPostcomp_le_of_eq (A : H₁ →L[ℝ] H₃) (f : H₁ → EReal) {x : H₁} {z : H₃}
    (hx : A x = z) : infPostcomp A f z ≤ f x :=
  iInf_le (fun w : {w : H₁ // A w = z} ↦ f w.1) ⟨x, hx⟩

/-- Lower-bound characterization of `infPostcomp`. -/
theorem le_infPostcomp_iff {A : H₁ →L[ℝ] H₃} {f : H₁ → EReal} {z : H₃} {c : EReal} :
    c ≤ infPostcomp A f z ↔ ∀ x : H₁, A x = z → c ≤ f x := by
  rw [infPostcomp_def, le_iInf_iff]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.1 x.2⟩

/-- Equivalence between the constrained ADMM problem $\inf_{Ax + By = c} (f(x) + g(y))$ and the
unconstrained infimal-postcomposition reformulation
$\inf_{z \in H_3} ((A \rhd f)(z) + (B \rhd g)(c - z))$, assuming no $\bot + \top$ collision in the
infimal postcompositions. -/
theorem iInf_admm_primal_eq_iInf_infPostcomp {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃}
    {f : H₁ → EReal} {g : H₂ → EReal} (c : H₃)
    (hno₁ : ∀ z : H₃, infPostcomp A f z ≠ ⊥ ∨ infPostcomp B g (c - z) ≠ ⊤)
    (hno₂ : ∀ z : H₃, infPostcomp A f z ≠ ⊤ ∨ infPostcomp B g (c - z) ≠ ⊥) :
    (⨅ p : {p : H₁ × H₂ // A p.1 + B p.2 = c}, f p.1.1 + g p.1.2) =
      ⨅ z : H₃, (infPostcomp A f z + infPostcomp B g (c - z)) := by
  refine le_antisymm (le_iInf fun z ↦ ?_) (le_iInf fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_)
  · refine EReal.le_add_of_forall_gt (hno₁ z) (hno₂ z) fun a ha b hb ↦ ?_
    obtain ⟨⟨x, hx⟩, hax⟩ := iInf_lt_iff.mp ha
    obtain ⟨⟨y, hy⟩, hby⟩ := iInf_lt_iff.mp hb
    have hsum : A x + B y = c := by rw [hx, hy, add_sub_cancel]
    exact (iInf_le (fun p : {p : H₁ × H₂ // A p.1 + B p.2 = c} ↦ f p.1.1 + g p.1.2)
      ⟨(x, y), hsum⟩).trans (add_le_add hax.le hby.le)
  · dsimp only at hxy
    have heq : B y = c - A x := eq_sub_of_add_eq' hxy
    exact (iInf_le (fun z : H₃ ↦ infPostcomp A f z + infPostcomp B g (c - z)) (A x)).trans
      (add_le_add (infPostcomp_le_of_eq A f rfl) (infPostcomp_le_of_eq B g heq))

/-- First ADMM dual objective $\tilde{f}(u) := f^\star(-A^* u)$. -/
@[expose] noncomputable def admmDualF [CompleteSpace H₁] [CompleteSpace H₃] (f : H₁ → EReal)
    (A : H₁ →L[ℝ] H₃) (u : H₃) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H₁) f (-A.adjoint u)

/-- Definitional unfolding of `admmDualF`. -/
theorem admmDualF_def [CompleteSpace H₁] [CompleteSpace H₃] (f : H₁ → EReal) (A : H₁ →L[ℝ] H₃)
    (u : H₃) :
    admmDualF f A u = TauCeti.fenchelConjugate (innerₗ H₁) f (-A.adjoint u) := rfl

/-- Second ADMM dual objective $\tilde{g}(u) := g^\star(-B^* u) + \langle c, u \rangle$. -/
@[expose] noncomputable def admmDualG [CompleteSpace H₂] [CompleteSpace H₃] (g : H₂ → EReal)
    (B : H₂ →L[ℝ] H₃) (c : H₃) (u : H₃) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H₂) g (-B.adjoint u) + (⟪c, u⟫_ℝ : EReal)

/-- Definitional unfolding of `admmDualG`. -/
theorem admmDualG_def [CompleteSpace H₂] [CompleteSpace H₃] (g : H₂ → EReal) (B : H₂ →L[ℝ] H₃)
    (c : H₃) (u : H₃) :
    admmDualG g B c u =
      TauCeti.fenchelConjugate (innerₗ H₂) g (-B.adjoint u) + (⟪c, u⟫_ℝ : EReal) := rfl

/-- When $f \in \Gamma_0(H_1)$ and $\tilde{f}$ is finite at some $u_0$, `admmDualF f A` belongs to
$\Gamma_0(H_3)$. -/
theorem inGamma0_admmDualF [CompleteSpace H₁] [CompleteSpace H₃] {f : H₁ → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (A : H₁ →L[ℝ] H₃)
    (hdom : ∃ u₀ : H₃, admmDualF f A u₀ ≠ ⊤) :
    VariationalAnalysis.InGamma0 (admmDualF f A) :=
  inGamma0_comp_clm hf.fenchelConjugate (-A.adjoint) hdom

/-- When $g \in \Gamma_0(H_2)$ and $g^\star \circ (-B^*)$ is finite at some $u_0$,
`admmDualG g B c` belongs to $\Gamma_0(H_3)$. -/
theorem inGamma0_admmDualG [CompleteSpace H₂] [CompleteSpace H₃] {g : H₂ → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (B : H₂ →L[ℝ] H₃) (c : H₃)
    (hdom : ∃ u₀ : H₃, TauCeti.fenchelConjugate (innerₗ H₂) g (-B.adjoint u₀) ≠ ⊤) :
    VariationalAnalysis.InGamma0 (admmDualG g B c) :=
  inGamma0_add_inner_const
    (inGamma0_comp_clm hg.fenchelConjugate (-B.adjoint) hdom) c

/-- Augmented subproblem objective $x \mapsto h(x) + \langle u, C x \rangle +
\frac{\alpha}{2}\|C x\|^2$. -/
@[expose] noncomputable def augSubproblemObj (h : H₁ → EReal) (C : H₁ →L[ℝ] H₃) (α : ℝ) (u : H₃)
    (x : H₁) : EReal :=
  h x + ((⟪u, C x⟫_ℝ + (α / 2) * ‖C x‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `augSubproblemObj`. -/
theorem augSubproblemObj_def (h : H₁ → EReal) (C : H₁ →L[ℝ] H₃) (α : ℝ) (u : H₃) (x : H₁) :
    augSubproblemObj h C α u x = h x + ((⟪u, C x⟫_ℝ + (α / 2) * ‖C x‖ ^ 2 : ℝ) : EReal) := rfl

private lemma augSubproblemObj_isMinOn_imp_subdifferential [CompleteSpace H₁] [CompleteSpace H₃]
    {h : H₁ → EReal} (hh : VariationalAnalysis.InGamma0 h) (C : H₁ →L[ℝ] H₃) {α : ℝ} (hα : 0 ≤ α)
    {u : H₃} {x : H₁} (hmin : IsMinOn (augSubproblemObj h C α u) Set.univ x) :
    -C.adjoint (u + α • C x) ∈ TauCeti.subdifferential (innerₗ H₁) h x := by
  let φ : H₁ → ℝ := fun z ↦ ⟪u, C z⟫_ℝ + (α / 2) * ‖C z‖ ^ 2
  have hx_top : h x ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
    have hle := hmin (Set.mem_univ x₀)
    intro hxt
    rw [augSubproblemObj_def, hxt, EReal.top_add_coe] at hle
    exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _) (top_le_iff.mp hle)
  have hprop : VariationalAnalysis.IsProperPotential (fun z ↦ h z + (φ z : EReal)) :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hh.ne_bot z, EReal.coe_ne_bot _⟩,
      x, EReal.add_ne_top hx_top (EReal.coe_ne_top _)⟩
  have h0 : (0 : H₁) ∈ TauCeti.subdifferential (innerₗ H₁) (fun z ↦ h z + (φ z : EReal)) x :=
    (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H₁) hprop).mpr hmin
  have hφ_conv : Convex ℝ {p : H₁ × ℝ | (φ p.1 : EReal) ≤ p.2} := by
    have hcv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, φ]
      have hlin : ⟪u, C (a • z₁ + b • z₂)⟫_ℝ = a * ⟪u, C z₁⟫_ℝ + b * ⟪u, C z₂⟫_ℝ := by
        simp [map_add, map_smul, inner_add_right, inner_smul_right]
      have hnorm_le : ‖a • C z₁ + b • C z₂‖ ≤ a * ‖C z₁‖ + b * ‖C z₂‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hsq1 : (a * ‖C z₁‖ + b * ‖C z₂‖) ^ 2 ≤ a * ‖C z₁‖ ^ 2 + b * ‖C z₂‖ ^ 2 := by
        have hdiff : a * ‖C z₁‖ ^ 2 + b * ‖C z₂‖ ^ 2 - (a * ‖C z₁‖ + b * ‖C z₂‖) ^ 2 =
            a * b * (‖C z₁‖ - ‖C z₂‖) ^ 2 := by
          have h1 : a * b * (‖C z₁‖ - ‖C z₂‖) ^ 2 =
              (a + b) * (a * ‖C z₁‖ ^ 2 + b * ‖C z₂‖ ^ 2) - (a * ‖C z₁‖ + b * ‖C z₂‖) ^ 2 := by ring
          rw [h1, hab, one_mul]
        nlinarith [mul_nonneg ha hb, sq_nonneg (‖C z₁‖ - ‖C z₂‖)]
      have hnorm : ‖C (a • z₁ + b • z₂)‖ ^ 2 ≤ a * ‖C z₁‖ ^ 2 + b * ‖C z₂‖ ^ 2 := by
        rw [map_add, map_smul, map_smul]
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm_le).trans hsq1
      nlinarith
    convert hcv.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [EReal.coe_le_coe_iff]
  have hcont_φ : Continuous φ :=
    (continuous_const.inner C.continuous).add
      (continuous_const.mul ((continuous_norm.comp C.continuous).pow 2))
  have hqual : ∃ x₀ : H₁, h x₀ ≠ ⊤ ∧ ((φ x₀ : EReal) ≠ ⊤) ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (φ w : EReal) ≤ (M : EReal) := by
    refine ⟨x, hx_top, EReal.coe_ne_top _, φ x + 1, ?_⟩
    filter_upwards [hcont_φ.continuousAt.eventually_lt continuousAt_const (lt_add_one (φ x))]
      with w hw
    exact EReal.coe_le_coe_iff.mpr hw.le
  have hsum := TauCeti.subdifferential_innerₗ_add_eq hh.convex_epigraph hφ_conv
    hh.ne_bot (fun _ ↦ EReal.coe_ne_bot _) hqual x
  change (0 : H₁) ∈ TauCeti.subdifferential (innerₗ H₁) (h + fun z ↦ (φ z : EReal)) x at h0
  rw [hsum, Set.mem_add] at h0
  obtain ⟨ξ, hξ, η, hη, hsum0⟩ := h0
  have hη_eq : η = C.adjoint (u + α • C x) := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H₁) φ] at hη
    have hdiff_id : ∀ d : H₁, φ (x + d) - φ x =
        ⟪C.adjoint (u + α • C x), d⟫_ℝ + (α / 2) * ‖C d‖ ^ 2 := fun d ↦ by
      simp only [φ]
      rw [ContinuousLinearMap.adjoint_inner_left, map_add, inner_add_right, norm_add_sq_real,
        inner_add_left, real_inner_smul_left]
      ring
    have hle0 : ∀ d : H₁, ⟪d, η - C.adjoint (u + α • C x)⟫_ℝ ≤ 0 := fun d ↦ by
      by_contra hpos
      push Not at hpos
      set c : ℝ := ⟪d, η - C.adjoint (u + α • C x)⟫_ℝ
      set M : ℝ := (α / 2) * ‖C d‖ ^ 2 + 1
      have hM : 0 < M := by positivity
      set t : ℝ := min 1 (c / (2 * M))
      have ht : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
      have hineq := hη (x + t • d)
      have hsub2 : t * ⟪d, η⟫_ℝ ≤ φ (x + t • d) - φ x := by
        rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hineq
        linarith
      have hCtd : C (t • d) = t • C d := map_smul C t d
      rw [hdiff_id (t • d), hCtd, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        real_inner_smul_right] at hsub2
      have hc_eq : c = ⟪d, η⟫_ℝ - ⟪C.adjoint (u + α • C x), d⟫_ℝ := by
        simp only [c, inner_sub_right, real_inner_comm d (C.adjoint (u + α • C x))]
      have hsub_pos : t * c ≤ t * ((α / 2) * t * ‖C d‖ ^ 2) := by nlinarith
      have hdiv : c ≤ (α / 2) * t * ‖C d‖ ^ 2 := (mul_le_mul_iff_right₀ ht).mp hsub_pos
      have hle_M : (α / 2) * ‖C d‖ ^ 2 ≤ M := by simp only [M]; linarith
      have htm : t * M ≤ c / 2 := by
        have htM :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp (min_le_right 1 (c / (2 * M)))
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hle_M ht.le]
    have hzero : ⟪η - C.adjoint (u + α • C x), η - C.adjoint (u + α • C x)⟫_ℝ = 0 := by
      refine le_antisymm (hle0 _) ?_
      have hneg := hle0 (-(η - C.adjoint (u + α • C x)))
      rwa [inner_neg_left, neg_nonpos] at hneg
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  rw [hη_eq] at hsum0
  rwa [← eq_neg_of_add_eq_zero_left hsum0]

/-- For any closed proper convex $h : H_1 \to \overline{\mathbb{R}}$, bounded linear
$C : H_1 \to_L H_3$, and $\alpha > 0$, any minimizer $x$ of
$z \mapsto h(z) + \langle u, C z \rangle + \frac{\alpha}{2}\|C z\|^2$ forces
$h^\star \circ (-C^*)$ to be closed, proper, and convex and satisfies
$u + \alpha C x = \mathrm{prox}_{\alpha (h^\star \circ (-C^*))}(u)$. -/
theorem mem_argmin_augSubproblem_imp_proximalOp [CompleteSpace H₁] [CompleteSpace H₃]
    {h : H₁ → EReal} (hh : VariationalAnalysis.InGamma0 h) (C : H₁ →L[ℝ] H₃) {α : ℝ} (hα : 0 < α)
    {u : H₃} {x : H₁} (hmin : IsMinOn (augSubproblemObj h C α u) Set.univ x) :
    VariationalAnalysis.InGamma0
        (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w)) ∧
      u + α • C x =
        VariationalAnalysis.proximalOp
          (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w)) (⟨α, hα.le⟩ : ℝ≥0) u := by
  have hsub := augSubproblemObj_isMinOn_imp_subdifferential hh C hα.le hmin
  set v : H₃ := u + α • C x
  have hconj_sub : x ∈ TauCeti.subdifferential (innerₗ H₁)
      (TauCeti.fenchelConjugate (innerₗ H₁) h) (-C.adjoint v) := by
    simpa only [flip_innerₗ_eq] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H₁) hsub
  have hv_top : TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint v) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hconj_sub
  have hdual : VariationalAnalysis.InGamma0
      (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w)) :=
    inGamma0_comp_clm hh.fenchelConjugate (-C.adjoint) ⟨v, hv_top⟩
  refine ⟨hdual, ?_⟩
  let τ : ℝ≥0 := ⟨α, hα.le⟩
  have hpos : (0 : ℝ≥0) < τ := hα
  change v = VariationalAnalysis.proximalOp
    (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w)) τ u
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hdual.isProperPotential
    hdual.convex_epigraph hdual.lowerSemicontinuous hpos, TauCeti.mem_subdifferential_iff]
  refine ⟨hdual.ne_bot v, hv_top, fun w ↦ ?_⟩
  have hle := ((TauCeti.mem_subdifferential_iff (innerₗ H₁)).mp hconj_sub).2.2 (-C.adjoint w)
  have hinner : (τ : ℝ)⁻¹ • (u - v) = -C x := by
    change α⁻¹ • (u - (u + α • C x)) = -C x
    rw [sub_add_cancel_left, smul_neg, inv_smul_smul₀ hα.ne']
  have hin : innerₗ H₃ (w - v) ((τ : ℝ)⁻¹ • (u - v)) =
      innerₗ H₁ (-C.adjoint w - (-C.adjoint v)) x := by
    rw [hinner, innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right,
      ← ContinuousLinearMap.adjoint_inner_left C x (w - v), map_sub, inner_sub_left,
      inner_sub_left, inner_neg_left, inner_neg_left]
    ring
  simpa only [hin] using hle

private lemma convex_epigraph_zero (H : Type*) [AddCommMonoid H] [SMul ℝ H] :
    Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb _
  simp only [Pi.zero_apply, Set.mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private lemma subdifferential_zero_eq_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w : H) :
    TauCeti.subdifferential (innerₗ H) (0 : H → EReal) w = {0} := by
  ext ξ; rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, hle⟩ ↦ ?_, fun h ↦ h ▸ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, by simp⟩⟩
  have h0' := hle (w + ξ)
  simp only [Pi.zero_apply, zero_add, add_sub_cancel_left, innerₗ_apply_apply,
    EReal.coe_nonpos] at h0'
  exact inner_self_eq_zero.mp (le_antisymm h0' real_inner_self_nonneg)

/-- **Hilbert-space Moreau–Rockafellar chain rule for $h^\star \circ (-C^*)$**: under Rockafellar's
interior qualification on $h^\star$ along $\mathrm{ran}(-C^*)$,
$\partial(h^\star \circ (-C^*))(w) = (-C)\bigl(\partial h^\star(-C^* w)\bigr)$. -/
theorem subdifferential_fenchelConjugate_comp_neg_adjoint_eq [CompleteSpace H₁] [CompleteSpace H₃]
    {h : H₁ → EReal} (hh : VariationalAnalysis.InGamma0 h) (C : H₁ →L[ℝ] H₃)
    (hqual : ∃ w₀ : H₃, TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ ξ in 𝓝 (-C.adjoint w₀), TauCeti.fenchelConjugate (innerₗ H₁) h ξ ≤ M)
    (w : H₃) :
    TauCeti.subdifferential (innerₗ H₃)
        (fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint z)) w =
      (-C) '' TauCeti.subdifferential (innerₗ H₁)
        (TauCeti.fenchelConjugate (innerₗ H₁) h) (-C.adjoint w) := by
  obtain ⟨w₀, hw₀, hM⟩ := hqual
  have hchain := TauCeti.subdifferential_innerₗ_add_comp_eq (-C.adjoint)
    (convex_epigraph_zero H₃) hh.fenchelConjugate.convex_epigraph
    (fun _ ↦ EReal.coe_ne_bot 0) hh.fenchelConjugate.ne_bot
    ⟨w₀, EReal.coe_ne_top 0, hw₀, hM⟩ w
  have hzero_fun : (fun z ↦ (0 : H₃ → EReal) z +
      TauCeti.fenchelConjugate (innerₗ H₁) h ((-C.adjoint) z)) =
      fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint z) := by ext z; simp
  have hadj : ContinuousLinearMap.adjoint (-C.adjoint) = -C := by
    rw [map_neg, ContinuousLinearMap.adjoint_adjoint]
  rw [hzero_fun, subdifferential_zero_eq_singleton w, Set.singleton_add, hadj] at hchain
  simpa using hchain

private lemma proximalOp_fenchelConjugate_comp_neg_adjoint_iff_of_chain
    [CompleteSpace H₁] [CompleteSpace H₃] {h : H₁ → EReal} (hh : VariationalAnalysis.InGamma0 h)
    (C : H₁ →L[ℝ] H₃) {α : ℝ} (hα : 0 < α)
    (hdom : ∃ w₀ : H₃, TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w₀) ≠ ⊤)
    (hchain : ∀ w : H₃, TauCeti.subdifferential (innerₗ H₃)
        (fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint z)) w =
      (-C) '' TauCeti.subdifferential (innerₗ H₁)
        (TauCeti.fenchelConjugate (innerₗ H₁) h) (-C.adjoint w))
    (u v : H₃) :
    v = VariationalAnalysis.proximalOp
        (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w)) (⟨α, hα.le⟩ : ℝ≥0) u ↔
      ∃ x : H₁, IsMinOn (augSubproblemObj h C α u) Set.univ x ∧ v = u + α • C x := by
  constructor
  · intro hv
    have hdual := inGamma0_comp_clm hh.fenchelConjugate (-C.adjoint) hdom
    have hpos : (0 : ℝ≥0) < ⟨α, hα.le⟩ := hα
    have hmem : α⁻¹ • (u - v) ∈ TauCeti.subdifferential (innerₗ H₃)
        (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w)) v := by
      rw [hv]
      exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hdual.isProperPotential
        hdual.convex_epigraph hdual.lowerSemicontinuous hpos u
    rw [hchain v] at hmem
    rcases hmem with ⟨x, hx_sub, hCx⟩
    have hv_eq : v = u + α • C x := by
      have h2 : -(C x) = α⁻¹ • (u - v) := by simpa using hCx
      have h3 : -(α • C x) = u - v := by rw [← smul_neg, h2, smul_inv_smul₀ hα.ne']
      rw [← sub_eq_zero, show v - (u + α • C x) = -(u - v) - α • C x by abel, ← h3]; abel
    have hbiconj : TauCeti.fenchelConjugate (innerₗ H₁).flip
        (TauCeti.fenchelConjugate (innerₗ H₁) h) x = h x := by
      rw [flip_innerₗ_eq]
      exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
        hh.convex_epigraph hh.lowerSemicontinuous hh.ne_bot) x
    have hx_h : -C.adjoint v ∈ TauCeti.subdifferential (innerₗ H₁) h x :=
      (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H₁) hbiconj).mp
        (by simpa only [flip_innerₗ_eq] using hx_sub)
    refine ⟨x, ?_, hv_eq⟩
    rw [isMinOn_univ_iff]; intro z
    have hsub_ineq := ((TauCeti.mem_subdifferential_iff (innerₗ H₁)).mp hx_h).2.2 z
    have hx_top : h x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hx_h
    rcases eq_or_ne (h z) ⊤ with hz_top | hz_top
    · dsimp only [augSubproblemObj]; rw [hz_top, EReal.top_add_coe]; exact le_top
    obtain ⟨rx, hrx⟩ := exists_coe_eq (hh.ne_bot x) hx_top
    obtain ⟨rz, hrz⟩ := exists_coe_eq (hh.ne_bot z) hz_top
    rw [augSubproblemObj_def, augSubproblemObj_def, ← hrx, ← hrz, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [← hrx, ← hrz, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, hv_eq,
      inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub, inner_add_right,
      real_inner_smul_right, real_inner_comm u (C z - C x),
      real_inner_comm (C x) (C z - C x), inner_sub_right] at hsub_ineq
    have hsq : ‖C z‖ ^ 2 - ‖C x‖ ^ 2 = 2 * ⟪C x, C z - C x⟫_ℝ + ‖C z - C x‖ ^ 2 := by
      have hCz : C z = C x + (C z - C x) := by abel
      calc ‖C z‖ ^ 2 - ‖C x‖ ^ 2 = ‖C x + (C z - C x)‖ ^ 2 - ‖C x‖ ^ 2 := by rw [← hCz]
        _ = 2 * ⟪C x, C z - C x⟫_ℝ + ‖C z - C x‖ ^ 2 := by rw [norm_add_sq_real]; ring
    nlinarith [sq_nonneg ‖C z - C x‖]
  · rintro ⟨x, hmin, rfl⟩
    exact (mem_argmin_augSubproblem_imp_proximalOp hh C hα hmin).2

/-- **Hilbert-space proximal–argmin equivalence**: for closed proper convex
$h : H_1 \to \overline{\mathbb{R}}$, bounded linear $C : H_1 \to_L H_3$, and $\alpha > 0$, under
Rockafellar's interior qualification on $h^\star$ along $\mathrm{ran}(-C^*)$,
$v = \mathrm{prox}_{\alpha(h^\star \circ (-C^*))}(u)$ if and only if there exists
$x \in \mathrm{Argmin}(h + \langle u, C \cdot \rangle + \frac{\alpha}{2}\|C \cdot\|^2)$ with
$v = u + \alpha C x$. -/
theorem proximalOp_fenchelConjugate_comp_neg_adjoint_iff [CompleteSpace H₁] [CompleteSpace H₃]
    {h : H₁ → EReal} (hh : VariationalAnalysis.InGamma0 h) (C : H₁ →L[ℝ] H₃) {α : ℝ} (hα : 0 < α)
    (hqual : ∃ w₀ : H₃, TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ ξ in 𝓝 (-C.adjoint w₀), TauCeti.fenchelConjugate (innerₗ H₁) h ξ ≤ M)
    (u v : H₃) :
    v = VariationalAnalysis.proximalOp
        (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w)) (⟨α, hα.le⟩ : ℝ≥0) u ↔
      ∃ x : H₁, IsMinOn (augSubproblemObj h C α u) Set.univ x ∧ v = u + α • C x :=
  let ⟨w₀, hw₀, _⟩ := hqual
  proximalOp_fenchelConjugate_comp_neg_adjoint_iff_of_chain hh C hα ⟨w₀, hw₀⟩
    (subdifferential_fenchelConjugate_comp_neg_adjoint_eq hh C hqual) u v

private lemma subdifferential_comp_eq_of_intrinsicInterior
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₃]
    {g : H₁ → EReal} (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_bot : ∀ ξ, g ξ ≠ ⊥)
    (L : H₃ →L[ℝ] H₁)
    (hri : (intrinsicInterior ℝ (funEffectiveDomain g) ∩ Set.range L).Nonempty)
    (w : H₃) :
    TauCeti.subdifferential (innerₗ H₃) (fun z ↦ g (L z)) w =
      L.adjoint '' TauCeti.subdifferential (innerₗ H₁) g (L w) := by
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨_, hLw₀_ri, w₀, rfl⟩ := hri
    let S : Set H₁ := funEffectiveDomain g
    let V : Submodule ℝ H₁ := (affineSpan ℝ S).direction
    let W : Submodule ℝ H₃ := V.comap L.toLinearMap
    have hmemV : ∀ {ξ₁ ξ₂ : H₁}, ξ₁ ∈ S → ξ₂ ∈ S → ξ₁ - ξ₂ ∈ V := fun h₁ h₂ ↦ by
      dsimp only [V]
      rw [direction_affineSpan]
      simpa only [vsub_eq_sub] using vsub_mem_vectorSpan ℝ h₁ h₂
    have hgLw_bot : g (L w) ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₃) hy
    have hgLw_top : g (L w) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₃) hy
    have hwW_mem : w - w₀ ∈ W := by
      change L (w - w₀) ∈ V
      rw [map_sub]
      exact hmemV hgLw_top (intrinsicInterior_subset hLw₀_ri)
    let wW : W := ⟨w - w₀, hwW_mem⟩
    let LV : W →L[ℝ] V :=
      { toLinearMap :=
          { toFun := fun z ↦ ⟨L z.1, z.2⟩
            map_add' := fun z₁ z₂ ↦ Subtype.ext (L.map_add z₁.1 z₂.1)
            map_smul' := fun r z ↦ Subtype.ext (L.map_smul r z.1) }
        cont := (L.continuous.comp continuous_subtype_val).subtype_mk _ }
    let gV : V → EReal := fun v ↦ g (L w₀ + v.1)
    have hgV_conv : Convex ℝ {p : V × ℝ | gV p.1 ≤ p.2} := by
      rintro ⟨v₁, r₁⟩ h₁ ⟨v₂, r₂⟩ h₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, gV] at h₁ h₂ ⊢
      have hlin : L w₀ + (a • v₁ + b • v₂).1 = a • (L w₀ + v₁.1) + b • (L w₀ + v₂.1) := by
        calc L w₀ + (a • v₁ + b • v₂).1
            = (a + b) • L w₀ + (a • v₁ + b • v₂).1 := by rw [hab, one_smul]
          _ = a • (L w₀ + v₁.1) + b • (L w₀ + v₂.1) := by
                rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]; module
      rw [hlin]
      exact hg_conv (x := (L w₀ + v₁.1, r₁)) h₁ (y := (L w₀ + v₂.1, r₂)) h₂ ha hb hab
    have hgV_bot : ∀ v : V, gV v ≠ ⊥ := fun v ↦ hg_bot _
    let UV : Set V := {v : V | L w₀ + v.1 ∈ S}
    have hUV_nhds : UV ∈ 𝓝 (0 : V) :=
      TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hLw₀_ri
    have h0_int : (0 : V) ∈ interior UV := mem_interior_iff_mem_nhds.mpr hUV_nhds
    have hUV_eq : {v : V | gV v ≠ ⊤} = UV := rfl
    have hgV_real_conv : ConvexOn ℝ UV (fun v : V ↦ (gV v).toReal) :=
      hUV_eq ▸ TauCeti.convexOn_toReal hgV_conv hgV_bot
    have hgV_cont : ContinuousAt (fun v : V ↦ (gV v).toReal) 0 :=
      hgV_real_conv.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds h0_int)
    have hM_ev : ∀ᶠ v : V in 𝓝 0, gV v ≤ (((gV 0).toReal + 1 : ℝ) : EReal) := by
      have hlt_ev : ∀ᶠ v : V in 𝓝 0, (gV v).toReal < (gV 0).toReal + 1 :=
        hgV_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one _))
      filter_upwards [hUV_nhds, hlt_ev] with v hvU hvlt
      have hv_top : gV v ≠ ⊤ := hvU
      rw [← EReal.coe_toReal hv_top (hgV_bot v), EReal.coe_le_coe_iff]
      exact hvlt.le
    have hgV_LV : ∀ z : W, gV (LV z) = g (L (w₀ + z.1)) := fun z ↦ by
      change g (L w₀ + L z.1) = g (L (w₀ + z.1))
      rw [map_add]
    have hLV_wW : L w₀ + (LV wW).1 = L w := by
      change L w₀ + L (w - w₀) = L w
      rw [map_sub, add_sub_cancel]
    let yW : W := W.orthogonalProjectionOnto y
    have hyW_sub : yW ∈ TauCeti.subdifferential (innerₗ W)
        (fun z : W ↦ (0 : W → EReal) z + gV (LV z)) wW := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨by simp [hgV_LV, show w₀ + wW.1 = w by dsimp [wW]; abel, hgLw_bot],
        by simp [hgV_LV, show w₀ + wW.1 = w by dsimp [wW]; abel, hgLw_top], fun z ↦ ?_⟩
      simp only [Pi.zero_apply, zero_add, hgV_LV, show w₀ + wW.1 = w by dsimp [wW]; abel]
      have hinner : innerₗ W (z - wW) yW = innerₗ H₃ ((w₀ + z.1) - w) y := by
        rw [innerₗ_apply_apply, innerₗ_apply_apply]
        change ⟪z - wW, W.orthogonalProjectionOnto y⟫_ℝ = ⟪(w₀ + z.1) - w, y⟫_ℝ
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
        congr 1
        simp only [Submodule.coe_sub, wW]
        abel
      rw [hinner]
      exact TauCeti.add_le_of_mem_subdifferential (innerₗ H₃) hy (w₀ + z.1)
    have hLV0 : LV 0 = 0 := map_zero LV
    have hqualV : ∃ z₀ : W, (0 : W → EReal) z₀ ≠ ⊤ ∧ gV (LV z₀) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ v : V in 𝓝 (LV z₀), gV v ≤ M := by
      refine ⟨0, EReal.coe_ne_top 0, ?_, (gV 0).toReal + 1, ?_⟩
      · rw [hLV0]
        dsimp only [gV]
        rw [Submodule.coe_zero, add_zero]
        exact intrinsicInterior_subset hLw₀_ri
      · rwa [hLV0]
    have hchain := TauCeti.subdifferential_innerₗ_add_comp_eq LV
      (convex_epigraph_zero W) hgV_conv (fun _ ↦ EReal.coe_ne_bot 0) hgV_bot hqualV wW
    rw [hchain, subdifferential_zero_eq_singleton wW, Set.singleton_add] at hyW_sub
    rcases hyW_sub with ⟨-, ⟨ηV, hηV_sub, rfl⟩, hyW_eq⟩
    have hLV_adj : LV.adjoint ηV = yW := by simpa using hyW_eq
    have hηV_g : (ηV : H₁) ∈ TauCeti.subdifferential (innerₗ H₁) g (L w) := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hg_bot (L w), hgLw_top, fun ξ ↦ ?_⟩
      rcases eq_or_ne (g ξ) ⊤ with hξ_top | hξ_top
      · rw [hξ_top]; exact le_top
      have hv_mem : ξ - L w₀ ∈ V := hmemV hξ_top (intrinsicInterior_subset hLw₀_ri)
      let v : V := ⟨ξ - L w₀, hv_mem⟩
      have hineq := TauCeti.add_le_of_mem_subdifferential (innerₗ V) hηV_sub v
      have h1 : gV (LV wW) = g (L w) := by dsimp [gV]; rw [hLV_wW]
      have h2 : gV v = g ξ := by dsimp [gV, v]; rw [add_sub_cancel]
      have h3 : innerₗ V (v - LV wW) ηV = innerₗ H₁ (ξ - L w) (ηV : H₁) := by
        rw [innerₗ_apply_apply, innerₗ_apply_apply, Submodule.coe_inner, Submodule.coe_sub]
        congr 1
        have hLVwW : (LV wW).1 = L w - L w₀ := by
          change L (w - w₀) = L w - L w₀; exact map_sub L w w₀
        rw [show (v : H₁) = ξ - L w₀ from rfl, hLVwW]
        abel
      rwa [h1, h2, h3] at hineq
    have hr_orth : y - L.adjoint (ηV : H₁) ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      let uW : W := ⟨u, hu⟩
      rw [inner_sub_right]
      have h1 : ⟪u, y⟫_ℝ = ⟪uW, yW⟫_ℝ :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left uW y).symm
      have h2 : ⟪u, L.adjoint (ηV : H₁)⟫_ℝ = ⟪uW, yW⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_right, ← hLV_adj,
          ContinuousLinearMap.adjoint_inner_right]
        rfl
      rw [h1, h2, sub_self]
    let K : Submodule ℝ H₃ := Vᗮ.map L.adjoint.toLinearMap
    have hK_orth : Kᗮ = W := by
      ext u
      rw [Submodule.mem_orthogonal]
      constructor
      · intro hu
        change L u ∈ V
        rw [← Submodule.orthogonal_orthogonal V, Submodule.mem_orthogonal]
        intro ζ hζ
        have h0 := hu (L.adjoint ζ) (Submodule.mem_map_of_mem hζ)
        rwa [ContinuousLinearMap.adjoint_inner_left] at h0
      · intro hu z hz
        rcases Submodule.mem_map.mp hz with ⟨ζ, hζ, rfl⟩
        change ⟪L.adjoint ζ, u⟫_ℝ = 0
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact (Submodule.mem_orthogonal Vᗮ (L u)).mp
          ((Submodule.orthogonal_orthogonal V).symm ▸ hu) ζ hζ
    have hW_orth : Wᗮ = K := by rw [← hK_orth, Submodule.orthogonal_orthogonal]
    rw [hW_orth] at hr_orth
    rcases Submodule.mem_map.mp hr_orth with ⟨ζ, hζ, hζ_eq⟩
    refine ⟨(ηV : H₁) + ζ, ?_, ?_⟩
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hg_bot (L w), hgLw_top, fun ξ ↦ ?_⟩
      rcases eq_or_ne (g ξ) ⊤ with hξ_top | hξ_top
      · rw [hξ_top]; exact le_top
      have hξ_V : ξ - L w ∈ V := hmemV hξ_top hgLw_top
      have hζ_zero : ⟪ξ - L w, ζ⟫_ℝ = 0 := (Submodule.mem_orthogonal V ζ).mp hζ (ξ - L w) hξ_V
      have hin_eq : innerₗ H₁ (ξ - L w) ((ηV : H₁) + ζ) = innerₗ H₁ (ξ - L w) (ηV : H₁) := by
        rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_add_right, hζ_zero, add_zero]
      rw [hin_eq]
      exact TauCeti.add_le_of_mem_subdifferential (innerₗ H₁) hηV_g ξ
    · rw [map_add, show L.adjoint ζ = y - L.adjoint (ηV : H₁) from hζ_eq, add_sub_cancel]
  · refine TauCeti.image_subdifferential_comp_subset (innerₗ H₃) (innerₗ H₁)
      (L : H₃ →ₗ[ℝ] H₁) (L.adjoint : H₁ →ₗ[ℝ] H₃) ?_ g w
    intro x y
    simp only [innerₗ_apply_apply, ContinuousLinearMap.coe_coe]
    exact ContinuousLinearMap.adjoint_inner_right L x y

/-- **Finite-dimensional relative-interior chain rule for $h^\star \circ (-C^*)$**: when $H_1$ and
$H_3$ are finite-dimensional and $\mathrm{relint}(\mathrm{dom}\, h^\star) \cap \mathrm{ran}(-C^*)
\ne \emptyset$, $\partial(h^\star \circ (-C^*))(w) = (-C)\bigl(\partial h^\star(-C^* w)\bigr)$ for
every $w \in H_3$. -/
theorem subdifferential_fenchelConjugate_comp_neg_adjoint_eq_of_intrinsicInterior
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₃]
    {h : H₁ → EReal} (hh : VariationalAnalysis.InGamma0 h) (C : H₁ →L[ℝ] H₃)
    (hri : (intrinsicInterior ℝ (funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H₁) h)) ∩
      Set.range (-C.adjoint)).Nonempty)
    (w : H₃) :
    TauCeti.subdifferential (innerₗ H₃)
        (fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint z)) w =
      (-C) '' TauCeti.subdifferential (innerₗ H₁)
        (TauCeti.fenchelConjugate (innerₗ H₁) h) (-C.adjoint w) := by
  have hchain := subdifferential_comp_eq_of_intrinsicInterior
    hh.fenchelConjugate.convex_epigraph hh.fenchelConjugate.ne_bot (-C.adjoint) hri w
  have hadj : ContinuousLinearMap.adjoint (-C.adjoint) = -C := by
    rw [map_neg, ContinuousLinearMap.adjoint_adjoint]
  have hfun : (fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) h ((-C.adjoint) z)) =
      fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint z) := by
    ext z; rw [neg_apply]
  rw [hadj, hfun, neg_apply] at hchain
  exact hchain

/-- **Finite-dimensional proximal–argmin equivalence under relative-interior qualification**: when
$H_1$ and $H_3$ are finite-dimensional, $h : H_1 \to \overline{\mathbb{R}}$ is closed, proper, and
convex, $\alpha > 0$, and $\mathrm{relint}(\mathrm{dom}\, h^\star) \cap \mathrm{ran}(-C^*) \ne
\emptyset$, $v = \mathrm{prox}_{\alpha(h^\star \circ (-C^*))}(u)$ if and only if there exists
$x \in \mathrm{Argmin}(h + \langle u, C \cdot \rangle + \frac{\alpha}{2}\|C \cdot\|^2)$ with
$v = u + \alpha C x$. -/
theorem proximalOp_fenchelConjugate_comp_neg_adjoint_iff_of_intrinsicInterior
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₃]
    {h : H₁ → EReal} (hh : VariationalAnalysis.InGamma0 h) (C : H₁ →L[ℝ] H₃) {α : ℝ} (hα : 0 < α)
    (hri : (intrinsicInterior ℝ (funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H₁) h)) ∩
      Set.range (-C.adjoint)).Nonempty)
    (u v : H₃) :
    v = VariationalAnalysis.proximalOp
        (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w)) (⟨α, hα.le⟩ : ℝ≥0) u ↔
      ∃ x : H₁, IsMinOn (augSubproblemObj h C α u) Set.univ x ∧ v = u + α • C x := by
  have hdom : ∃ w₀ : H₃, TauCeti.fenchelConjugate (innerₗ H₁) h (-C.adjoint w₀) ≠ ⊤ := by
    obtain ⟨ξ₀, hξ₀_ri, w₀, hw₀_eq⟩ := hri
    refine ⟨w₀, ?_⟩
    rw [← neg_apply, hw₀_eq]
    exact intrinsicInterior_subset hξ₀_ri
  exact proximalOp_fenchelConjugate_comp_neg_adjoint_iff_of_chain hh C hα hdom
    (subdifferential_fenchelConjugate_comp_neg_adjoint_eq_of_intrinsicInterior hh C hri) u v

/-- **Derived Extended ADMM step relation** (using $\theta A x'$ inside the $y$-subproblem linear
and quadratic terms, avoiding $f(\theta x')$): relates `(y, u)` to `(x', y', u')`. -/
@[expose] def IsExtADMMNext (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃)
    (c : H₃) (α β θ : ℝ) (y : H₂) (u : H₃) (x' : H₁) (y' : H₂) (u' : H₃) : Prop :=
  IsMinOn (fun x ↦ ADMM.admmAugLagrangian f g A B c β x y (u + (α * (1 - θ)) • (B y - c)))
      Set.univ x' ∧
    IsMinOn (fun z ↦ g z + ((⟪u, B z⟫_ℝ + (α / 2) * ‖θ • A x' + B z - c‖ ^ 2 : ℝ) : EReal))
      Set.univ y' ∧
    u' = u + (θ * α) • (A x' + B y' - c)

/-- Definitional unfolding of `IsExtADMMNext`. -/
theorem isExtADMMNext_def (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃)
    (B : H₂ →L[ℝ] H₃) (c : H₃) (α β θ : ℝ) (y : H₂) (u : H₃) (x' : H₁) (y' : H₂)
    (u' : H₃) :
    IsExtADMMNext f g A B c α β θ y u x' y' u' =
      (IsMinOn (fun x ↦ ADMM.admmAugLagrangian f g A B c β x y (u + (α * (1 - θ)) • (B y - c)))
          Set.univ x' ∧
        IsMinOn
          (fun z ↦ g z + ((⟪u, B z⟫_ℝ + (α / 2) * ‖θ • A x' + B z - c‖ ^ 2 : ℝ) : EReal))
          Set.univ y' ∧
        u' = u + (θ * α) • (A x' + B y' - c)) := rfl

/-- **Unrelaxed ($\theta = 1$) Extended ADMM step relation**. -/
@[expose] def IsSimpleExtADMMNext (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃)
    (B : H₂ →L[ℝ] H₃) (c : H₃) (α β : ℝ) (y : H₂) (u : H₃) (x' : H₁) (y' : H₂)
    (u' : H₃) : Prop :=
  IsMinOn (fun x ↦ ADMM.admmAugLagrangian f g A B c β x y u) Set.univ x' ∧
    IsMinOn (fun z ↦ ADMM.admmAugLagrangian f g A B c α x' z u) Set.univ y' ∧
    u' = u + α • (A x' + B y' - c)

/-- **Literal Extended ADMM step relation** evaluating $L_\alpha(\theta x', z, u)$ directly in
the $y$-subproblem. -/
@[expose] def IsLiteralExtADMMNext (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃)
    (B : H₂ →L[ℝ] H₃) (c : H₃) (α β θ : ℝ) (y : H₂) (u : H₃) (x' : H₁) (y' : H₂)
    (u' : H₃) : Prop :=
  IsMinOn (fun x ↦ ADMM.admmAugLagrangian f g A B c β x y (u + (α * (1 - θ)) • (B y - c)))
      Set.univ x' ∧
    IsMinOn (fun z ↦ ADMM.admmAugLagrangian f g A B c α (θ • x') z u) Set.univ y' ∧
    u' = u + (θ * α) • (A x' + B y' - c)

/-- When $f(\theta x')$ is finite, `IsLiteralExtADMMNext` and `IsExtADMMNext` coincide. -/
theorem isLiteralExtADMMNext_iff_isExtADMMNext_of_ne_top {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {α β θ : ℝ} {y : H₂} {u : H₃}
    {x' : H₁} {y' : H₂} {u' : H₃} (hf_bot : f (θ • x') ≠ ⊥) (hf_top : f (θ • x') ≠ ⊤) :
    IsLiteralExtADMMNext f g A B c α β θ y u x' y' u' ↔
      IsExtADMMNext f g A B c α β θ y u x' y' u' := by
  obtain ⟨rf, hrf⟩ := exists_coe_eq hf_bot hf_top
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have heq : (fun z ↦ ADMM.admmAugLagrangian f g A B c α (θ • x') z u) =
      fun z ↦ (g z + ((⟪u, B z⟫_ℝ + (α / 2) * ‖θ • A x' + B z - c‖ ^ 2 : ℝ) : EReal)) +
        ((rf + ⟪u, θ • A x' - c⟫_ℝ : ℝ) : EReal) := by
    ext z
    simp only [ADMM.admmAugLagrangian_eq, ← hrf, map_smul]
    have hsplit : θ • A x' + B z - c = (θ • A x' - c) + B z := by abel
    have hin : ⟪u, (θ • A x' - c) + B z⟫_ℝ = ⟪u, θ • A x' - c⟫_ℝ + ⟪u, B z⟫_ℝ :=
      inner_add_right _ _ _
    rw [hsplit, hin, EReal.coe_add, EReal.coe_add]
    cases hgz : g z with
    | bot => simp [EReal.bot_add]
    | top => norm_cast
    | coe rg => norm_cast; ring
  rw [heq, isMinOn_add_const_iff]

/-- At $\theta = 1$, `IsSimpleExtADMMNext` agrees unconditionally with `IsExtADMMNext` whenever
$f$ is proper (since $x'$ minimizes the first subproblem, forcing $f(x') \ne \top$). -/
theorem isSimpleExtADMMNext_iff_isExtADMMNext {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    {α β : ℝ} {y : H₂} {u : H₃} (hg_y : g y ≠ ⊤) (hg_y_bot : g y ≠ ⊥)
    {x' : H₁} {y' : H₂} {u' : H₃} :
    IsSimpleExtADMMNext f g A B c α β y u x' y' u' ↔
      IsExtADMMNext f g A B c α β 1 y u x' y' u' := by
  have hx_simp : u + (α * (1 - 1)) • (B y - c) = u := by simp
  refine ⟨fun ⟨hx, hy, hu⟩ ↦ ?_, fun ⟨hx, hy, hu⟩ ↦ ?_⟩
  · have hfx_top : f x' ≠ ⊤ := by
      obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
      obtain ⟨rg, hrg⟩ := exists_coe_eq hg_y_bot hg_y
      have hle := hx (Set.mem_univ x₀)
      intro hxt
      dsimp only [Set.mem_ofPred_eq] at hle
      rw [ADMM.admmAugLagrangian_eq, ADMM.admmAugLagrangian_eq, hxt, ← hrg, EReal.top_add_coe,
        EReal.top_add_coe] at hle
      exact EReal.add_ne_top (EReal.add_ne_top hx₀ (EReal.coe_ne_top _)) (EReal.coe_ne_top _)
        (top_le_iff.mp hle)
    have hlit : IsLiteralExtADMMNext f g A B c α β 1 y u x' y' u' :=
      ⟨by rwa [hx_simp], by simpa using hy, by simpa using hu⟩
    exact (isLiteralExtADMMNext_iff_isExtADMMNext_of_ne_top (by simpa using hf.ne_bot x')
      (by simpa using hfx_top)).mp hlit
  · have hx' : IsMinOn (fun x ↦ ADMM.admmAugLagrangian f g A B c β x y u) Set.univ x' := by
      simpa [hx_simp] using hx
    have hfx_top : f x' ≠ ⊤ := by
      obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
      obtain ⟨rg, hrg⟩ := exists_coe_eq hg_y_bot hg_y
      have hle := hx' (Set.mem_univ x₀)
      intro hxt
      dsimp only [Set.mem_ofPred_eq] at hle
      rw [ADMM.admmAugLagrangian_eq, ADMM.admmAugLagrangian_eq, hxt, ← hrg, EReal.top_add_coe,
        EReal.top_add_coe] at hle
      exact EReal.add_ne_top (EReal.add_ne_top hx₀ (EReal.coe_ne_top _)) (EReal.coe_ne_top _)
        (top_le_iff.mp hle)
    have hlit := (isLiteralExtADMMNext_iff_isExtADMMNext_of_ne_top
      (by simpa using hf.ne_bot x') (by simpa using hfx_top)).mpr ⟨hx, hy, hu⟩
    exact ⟨hx', by simpa using hlit.2.1, by simpa using hlit.2.2⟩

private lemma admm_xSubproblem_eq_augSubproblem {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {β : ℝ} {y : H₂} {v : H₃}
    (hg_bot : g y ≠ ⊥) (hg_top : g y ≠ ⊤) {x' : H₁} :
    IsMinOn (fun x ↦ ADMM.admmAugLagrangian f g A B c β x y v) Set.univ x' ↔
      IsMinOn (augSubproblemObj f A β (v + β • (B y - c))) Set.univ x' := by
  obtain ⟨rg, hrg⟩ := exists_coe_eq hg_bot hg_top
  have heq : (fun x ↦ ADMM.admmAugLagrangian f g A B c β x y v) =
      fun x ↦ augSubproblemObj f A β (v + β • (B y - c)) x +
        ((rg + ⟪v, B y - c⟫_ℝ + (β / 2) * ‖B y - c‖ ^ 2 : ℝ) : EReal) := by
    ext x
    simp only [ADMM.admmAugLagrangian_eq, augSubproblemObj_def, ← hrg]
    have hsplit : A x + B y - c = A x + (B y - c) := by abel
    have hin1 : ⟪v, A x + (B y - c)⟫_ℝ = ⟪v, A x⟫_ℝ + ⟪v, B y - c⟫_ℝ := inner_add_right _ _ _
    have hin2 : ⟪v + β • (B y - c), A x⟫_ℝ = ⟪v, A x⟫_ℝ + β * ⟪B y - c, A x⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left]
    have hnorm : ‖A x + (B y - c)‖ ^ 2 = ‖A x‖ ^ 2 + 2 * ⟪A x, B y - c⟫_ℝ + ‖B y - c‖ ^ 2 :=
      norm_add_sq_real _ _
    rw [hsplit, hin1, hin2, hnorm, real_inner_comm (A x) (B y - c)]
    cases hfx : f x with
    | bot => simp [EReal.bot_add]
    | top => norm_cast
    | coe rf => norm_cast; ring
  rw [heq, isMinOn_add_const_iff]

private lemma admm_ySubproblem_eq_augSubproblem {g : H₂ → EReal}
    {B : H₂ →L[ℝ] H₃} {c : H₃} {α : ℝ} {ax u : H₃} {y' : H₂} :
    IsMinOn (fun z ↦ g z + ((⟪u, B z⟫_ℝ + (α / 2) * ‖ax + B z - c‖ ^ 2 : ℝ) : EReal))
        Set.univ y' ↔
      IsMinOn (augSubproblemObj g B α (u + α • (ax - c))) Set.univ y' := by
  have heq : (fun z ↦ g z + ((⟪u, B z⟫_ℝ + (α / 2) * ‖ax + B z - c‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ augSubproblemObj g B α (u + α • (ax - c)) z +
        (((α / 2) * ‖ax - c‖ ^ 2 : ℝ) : EReal) := by
    ext z
    simp only [augSubproblemObj_def]
    have hsplit : ax + B z - c = (ax - c) + B z := by abel
    have hnorm : ‖(ax - c) + B z‖ ^ 2 =
        ‖ax - c‖ ^ 2 + 2 * ⟪ax - c, B z⟫_ℝ + ‖B z‖ ^ 2 := norm_add_sq_real _ _
    have hin : ⟪u + α • (ax - c), B z⟫_ℝ = ⟪u, B z⟫_ℝ + α * ⟪ax - c, B z⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left]
    rw [hsplit, hnorm, hin]
    cases hgz : g z with
    | bot => simp [EReal.bot_add]
    | top => norm_cast
    | coe rg => norm_cast; ring
  rw [heq, isMinOn_add_const_iff]

/-- **Equivalence between Extended ADMM and Extended Douglas–Rachford**:
for closed proper convex $f, g$, $\alpha, \beta > 0$, $\theta \in \mathbb{R}$, and any sequence
$(x^k, y^k, u^k)$ generated by `IsExtADMMNext` starting from $y^0 \in \mathrm{dom}\, g$, setting
$\psi^k := u^k + \theta \alpha A x^{k+1}$ realizes $(\psi^k)$ as the exact Extended
Douglas–Rachford sequence `edrZSeq` applied to $(\partial\tilde{g}, \partial\tilde{f})$ with
parameters $(\alpha, \beta, \theta\alpha/\beta)$. -/
theorem admm_edr_equivalence [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    {uSeq : ℕ → H₃} (hy0 : g (ySeq 0) ≠ ⊤)
    (hstep : ∀ k : ℕ, IsExtADMMNext f g A B c α β θ (ySeq k) (uSeq k)
      (xSeq (k + 1)) (ySeq (k + 1)) (uSeq (k + 1))) :
    let ATilde := TauCeti.subdifferential (innerₗ H₃) (admmDualG g B c)
    let BTilde := TauCeti.subdifferential (innerₗ H₃) (admmDualF f A)
    let ψ₀ := uSeq 0 + (θ * α) • A (xSeq 1)
    let ψSeq := fun k ↦ uSeq k + (θ * α) • A (xSeq (k + 1))
    VariationalAnalysis.InGamma0 (admmDualF f A) ∧
      VariationalAnalysis.InGamma0 (admmDualG g B c) ∧
      (∀ k : ℕ, edrZSeq ATilde BTilde ψ₀ α β (θ * α / β) k = ψSeq k) ∧
      (∀ k : ℕ, edrX1Seq ATilde BTilde ψ₀ α β (θ * α / β) k =
        ψSeq k + α • (B (ySeq (k + 1)) - c)) ∧
      (∀ k : ℕ, edrX2Seq ATilde BTilde ψ₀ α β (θ * α / β) k =
        ψSeq k + (α + β) • (B (ySeq (k + 1)) - c) + β • A (xSeq (k + 2))) ∧
      (∀ k : ℕ, uSeq (k + 1) =
        (1 - θ) • ψSeq k + θ • edrX1Seq ATilde BTilde ψ₀ α β (θ * α / β) k) := by
  intro ATilde BTilde ψ₀ ψSeq
  let τα : ℝ≥0 := ⟨α, hα.le⟩
  let τβ : ℝ≥0 := ⟨β, hβ.le⟩
  have hgy_top : ∀ k : ℕ, g (ySeq k) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact hy0
    | succ k =>
      obtain ⟨-, hy_min, -⟩ := hstep k
      obtain ⟨y₀, hy₀⟩ := hg.exists_ne_top
      have hle := hy_min (Set.mem_univ y₀)
      intro htop
      dsimp only at hle
      rw [htop, EReal.top_add_coe] at hle
      exact EReal.add_ne_top hy₀ (EReal.coe_ne_top _) (top_le_iff.mp hle)
  have hx1_min : IsMinOn (augSubproblemObj f A β
      (uSeq 0 + (α * (1 - θ)) • (B (ySeq 0) - c) + β • (B (ySeq 0) - c))) Set.univ (xSeq 1) :=
    (admm_xSubproblem_eq_augSubproblem (hg.ne_bot _) (hgy_top 0)).mp (hstep 0).1
  have hdualF : VariationalAnalysis.InGamma0 (admmDualF f A) :=
    (mem_argmin_augSubproblem_imp_proximalOp hf A hβ hx1_min).1
  have hy1_min : IsMinOn (augSubproblemObj g B α (ψSeq 0 - α • c)) Set.univ (ySeq 1) := by
    have hy := (admm_ySubproblem_eq_augSubproblem (ax := θ • A (xSeq 1)) (u := uSeq 0)).mp
      (hstep 0).2.1
    have hu_eq : uSeq 0 + α • (θ • A (xSeq 1) - c) = ψSeq 0 - α • c := by
      simp only [ψSeq, smul_sub, smul_smul, mul_comm α θ]; abel
    rwa [hu_eq] at hy
  have hdualG_aux := (mem_argmin_augSubproblem_imp_proximalOp hg B hα hy1_min).1
  have hdualG : VariationalAnalysis.InGamma0 (admmDualG g B c) :=
    inGamma0_admmDualG hg B c hdualG_aux.exists_ne_top
  have hprox_G : ∀ ψ : H₃, MonotoneOperator.resolvent ATilde α ψ =
      VariationalAnalysis.proximalOp
        (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₂) g (-B.adjoint w)) τα (ψ - α • c) := by
    intro ψ
    rw [resolvent_subdifferential_eq_proximalOp_of_inGamma0 hdualG hα ψ]
    exact proximalOp_add_inner_const hdualG_aux hα c ψ
  have hprox_F : ∀ ψ : H₃, MonotoneOperator.resolvent BTilde β ψ =
      VariationalAnalysis.proximalOp (admmDualF f A) τβ ψ := fun ψ ↦
    resolvent_subdifferential_eq_proximalOp_of_inGamma0 hdualF hβ ψ
  have hx1_eq : ∀ k : ℕ,
      edrX1 ATilde α (ψSeq k) = ψSeq k + α • (B (ySeq (k + 1)) - c) := fun k ↦ by
    rw [edrX1_def, hprox_G (ψSeq k)]
    have hy_min : IsMinOn (augSubproblemObj g B α (ψSeq k - α • c)) Set.univ (ySeq (k + 1)) := by
      have hy := (admm_ySubproblem_eq_augSubproblem (ax := θ • A (xSeq (k + 1)))
        (u := uSeq k)).mp (hstep k).2.1
      have hu_eq : uSeq k + α • (θ • A (xSeq (k + 1)) - c) = ψSeq k - α • c := by
        simp only [ψSeq, smul_sub, smul_smul, mul_comm α θ]; abel
      rwa [hu_eq] at hy
    have hres := (mem_argmin_augSubproblem_imp_proximalOp hg B hα hy_min).2.symm
    change VariationalAnalysis.proximalOp
        (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₂) g (-B.adjoint w)) τα (ψSeq k - α • c) =
      ψSeq k + α • (B (ySeq (k + 1)) - c)
    rw [hres, show ψSeq k - α • c + α • B (ySeq (k + 1)) =
      ψSeq k + α • (B (ySeq (k + 1)) - c) by rw [smul_sub]; abel]
  have hx2_eq : ∀ k : ℕ,
      edrX2 ATilde BTilde α β (ψSeq k) =
        ψSeq k + (α + β) • (B (ySeq (k + 1)) - c) + β • A (xSeq (k + 2)) := fun k ↦ by
    rw [edrX2_def, hprox_F, hx1_eq k]
    have hx_next := (admm_xSubproblem_eq_augSubproblem (hg.ne_bot _) (hgy_top (k + 1))).mp
      (hstep (k + 1)).1
    have hu_next : uSeq (k + 1) = ψSeq k + (θ * α) • (B (ySeq (k + 1)) - c) := by
      rw [(hstep k).2.2]; simp only [ψSeq, smul_add, smul_sub]; abel
    have harg : uSeq (k + 1) + (α * (1 - θ)) • (B (ySeq (k + 1)) - c) +
          β • (B (ySeq (k + 1)) - c) =
        (1 + β / α) • (ψSeq k + α • (B (ySeq (k + 1)) - c)) - (β / α) • ψSeq k := by
      rw [hu_next, smul_add, add_smul, one_smul, smul_smul,
        show (1 + β / α) * α = α + β by field_simp [hα.ne']]
      module
    rw [harg] at hx_next
    have hres : VariationalAnalysis.proximalOp (admmDualF f A) τβ
        ((1 + β / α) • (ψSeq k + α • (B (ySeq (k + 1)) - c)) - (β / α) • ψSeq k) =
        ((1 + β / α) • (ψSeq k + α • (B (ySeq (k + 1)) - c)) - (β / α) • ψSeq k) +
          β • A (xSeq (k + 2)) :=
      (mem_argmin_augSubproblem_imp_proximalOp hf A hβ hx_next).2.symm
    change VariationalAnalysis.proximalOp (admmDualF f A) τβ
        ((1 + β / α) • (ψSeq k + α • (B (ySeq (k + 1)) - c)) - (β / α) • ψSeq k) =
      ψSeq k + (α + β) • (B (ySeq (k + 1)) - c) + β • A (xSeq (k + 2))
    rw [hres]
    have hcoef2 : (1 + β / α) * α = α + β := by field_simp [hα.ne']
    rw [smul_add, add_smul, one_smul, smul_smul, hcoef2]; abel
  have hz_eq : ∀ k : ℕ, edrZSeq ATilde BTilde ψ₀ α β (θ * α / β) k = ψSeq k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [edrZSeq_succ_eq, edrX1Seq_def, edrX2Seq_def, ih, hx1_eq k,
        show edrX2 ATilde BTilde α β (ψSeq k) =
          ψSeq k + (α + β) • (B (ySeq (k + 1)) - c) + β • A (xSeq (k + 2)) from hx2_eq k]
      have hdiff : ψSeq k + (α + β) • (B (ySeq (k + 1)) - c) + β • A (xSeq (k + 2)) -
          (ψSeq k + α • (B (ySeq (k + 1)) - c)) =
          β • (B (ySeq (k + 1)) - c + A (xSeq (k + 2))) := by
        rw [smul_add, add_smul]; abel
      rw [hdiff, smul_smul, div_mul_cancel₀ _ hβ.ne']
      dsimp only [ψSeq]
      rw [(hstep k).2.2]
      module
  refine ⟨hdualF, hdualG, hz_eq, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [edrX1Seq_def, hz_eq k, hx1_eq k]
  · rw [edrX2Seq_def, hz_eq k, hx2_eq k]
  · rw [edrX1Seq_def, hz_eq k, hx1_eq k]
    dsimp only [ψSeq]
    rw [(hstep k).2.2]
    module

/-- Exact equivalence between the Extended ADMM parameter condition
`0 < α ∧ 0 < β ∧ 0 < θ ∧ θ < min 2 (2 * β / α)` and membership of `(α, β, θ * α / β)` in
`paramRegionS1 ∪ paramRegionS2`. -/
theorem extendedADMM_param_mem_union_iff {α β θ : ℝ} :
    (α, β, θ * α / β) ∈ paramRegionS1 ∪ paramRegionS2 ↔
      0 < α ∧ 0 < β ∧ 0 < θ ∧ θ < min 2 (2 * β / α) := by
  rw [mem_paramRegionS1_union_paramRegionS2_iff]
  constructor
  · rintro ⟨hα, hβ, hθ_edr, hlt⟩
    have hθ_pos : 0 < θ := pos_of_mul_pos_left (by simpa [mul_div_assoc] using hθ_edr)
      (div_pos hα hβ).le
    refine ⟨hα, hβ, hθ_pos, lt_min ?_ ?_⟩
    · exact (mul_lt_mul_iff_left₀ (div_pos hα hβ)).mp
        (by simpa [mul_div_assoc] using lt_of_lt_of_le hlt (min_le_right _ _))
    · have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
      rwa [mul_div_assoc, ← lt_div_iff₀ (div_pos hα hβ), div_div_eq_mul_div] at h1
  · rintro ⟨hα, hβ, hθ, hlt⟩
    refine ⟨hα, hβ, div_pos (mul_pos hθ hα) hβ, lt_min ?_ ?_⟩
    · have hθr := (lt_div_iff₀ hα).mp (lt_of_lt_of_le hlt (min_le_right _ _))
      rw [div_lt_iff₀ hβ]; linarith
    · rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt (min_le_left _ _)) (div_pos hα hβ)

/-- At $\theta = 1$, `(α, β, α / β) ∈ paramRegionS1 ∪ paramRegionS2 ↔ 0 < α ∧ α < 2 * β`. -/
theorem simpleExtADMM_param_mem_union_iff {α β : ℝ} :
    (α, β, α / β) ∈ paramRegionS1 ∪ paramRegionS2 ↔ 0 < α ∧ 0 < β ∧ α < 2 * β := by
  have h := extendedADMM_param_mem_union_iff (α := α) (β := β) (θ := 1)
  rw [one_mul, iff_iff_eq] at h
  rw [h]; simp only [zero_lt_one, true_and, lt_min_iff, one_lt_two]
  exact ⟨fun ⟨hα, hβ, hlt⟩ ↦ ⟨hα, hβ, (one_lt_div hα).mp hlt⟩,
    fun ⟨hα, hβ, hlt⟩ ↦ ⟨hα, hβ, (one_lt_div hα).mpr hlt⟩⟩

/-- **Convergence of Extended ADMM**: for any $\alpha, \beta, \theta > 0$
with $\theta < \min\{2, 2\beta / \alpha\}$ and any dual zero-set solution, the iterates converge
weakly to a dual minimizer with vanishing primal feasibility residual. -/
theorem extendedADMM_convergence
    [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hlt : θ < min 2 (2 * β / α))
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} {uSeq : ℕ → H₃} (hy0 : g (ySeq 0) ≠ ⊤)
    (hstep : ∀ k : ℕ, IsExtADMMNext f g A B c α β θ (ySeq k) (uSeq k)
      (xSeq (k + 1)) (ySeq (k + 1)) (uSeq (k + 1)))
    (hzer : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ H₃) (admmDualG g B c))
        (TauCeti.subdifferential (innerₗ H₃) (admmDualF f A)))).Nonempty) :
    ∃ uStar ψStar : H₃,
      uStar ∈ argminSet (fun u ↦ admmDualG g B c u + admmDualF f A u) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₃ (uSeq k)) atTop
        (𝓝 (toWeakSpace ℝ H₃ ((1 - θ) • ψStar + θ • uStar))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₃ (B (ySeq (k + 1)) - c)) atTop
        (𝓝 (toWeakSpace ℝ H₃ (α⁻¹ • (uStar - ψStar)))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₃ (A (xSeq (k + 1)))) atTop
        (𝓝 (toWeakSpace ℝ H₃ (α⁻¹ • (ψStar - uStar)))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₃ (A (xSeq (k + 1)) + B (ySeq (k + 1)) - c)) atTop
        (𝓝 (toWeakSpace ℝ H₃ 0)) := by
  obtain ⟨hdualF, hdualG, hz_eq, hx1_eq, -, hu_eq⟩ :=
    admm_edr_equivalence hf hg A B c hα hβ hy0 hstep
  set ATilde := TauCeti.subdifferential (innerₗ H₃) (admmDualG g B c)
  set BTilde := TauCeti.subdifferential (innerₗ H₃) (admmDualF f A)
  set ψ₀ := uSeq 0 + (θ * α) • A (xSeq 1)
  have hmem : (ATilde, BTilde) ∈ subdifferentialOpSet H₃ ×ˢ subdifferentialOpSet H₃ :=
    ⟨⟨admmDualG g B c, hdualG, rfl⟩, ⟨admmDualF f A, hdualF, rfl⟩⟩
  have hU : (α, β, θ * α / β) ∈
      uncondConvRegion (subdifferentialOpSet H₃ ×ˢ maximalMonotoneSet H₃) :=
    convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union
      (extendedADMM_param_mem_union_iff.mpr ⟨hα, hβ, hθ, hlt⟩)
  rcases uncondConvRegion_anti
      (Set.prod_mono Subset.rfl (subdifferentialOpSet_subset_maximalMonotoneSet H₃)) hU with
    ⟨-, -, -, huncond_all⟩
  obtain ⟨uStar, ψStar, hfix, hweak⟩ := huncond_all ψ₀ ATilde BTilde hmem hzer
  rw [tendstoWeakTriple_iff] at hweak
  obtain ⟨hx1_weak, -, hz_weak⟩ := hweak
  dsimp only [edrTripleSeq_def] at hx1_weak hz_weak
  have huStar_zer : uStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd ATilde BTilde) :=
    (mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix
      (isMaximalMonotone_subdifferential_of_inGamma0 hdualG)
      (isMaximalMonotone_subdifferential_of_inGamma0 hdualF) hα hβ uStar).mpr ⟨ψStar, hfix⟩
  have huStar_min : uStar ∈ argminSet (fun u ↦ admmDualG g B c u + admmDualF f A u) := by
    rw [mem_argminSet_iff_isMinOn]
    rcases huStar_zer with ⟨u₁, hu₁, u₂, hu₂, hsum0⟩
    refine (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H₃)
      ⟨fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hdualG.ne_bot u, hdualF.ne_bot u⟩, uStar,
        EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential (innerₗ H₃) hu₁)
          (TauCeti.ne_top_of_mem_subdifferential (innerₗ H₃) hu₂)⟩).mp ?_
    rw [TauCeti.mem_subdifferential_iff]
    have h₁ := ((TauCeti.mem_subdifferential_iff (innerₗ H₃)).mp hu₁).2.2
    have h₂ := ((TauCeti.mem_subdifferential_iff (innerₗ H₃)).mp hu₂).2.2
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hdualG.ne_bot uStar, hdualF.ne_bot uStar⟩,
      EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential (innerₗ H₃) hu₁)
        (TauCeti.ne_top_of_mem_subdifferential (innerₗ H₃) hu₂), fun z ↦ ?_⟩
    have hsum_in : (innerₗ H₃ (z - uStar)) u₁ + (innerₗ H₃ (z - uStar)) u₂ = 0 := by
      simp only [innerₗ_apply_apply, ← inner_add_right, hsum0, inner_zero_right]
    have hle_sum := add_le_add (h₁ z) (h₂ z)
    rw [add_add_add_comm, ← EReal.coe_add, hsum_in, EReal.coe_zero, add_zero] at hle_sum
    simpa using hle_sum
  have hψ_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₃ (uSeq k + (θ * α) • A (xSeq (k + 1))))
      atTop (𝓝 (toWeakSpace ℝ H₃ ψStar)) := by simpa only [hz_eq] using hz_weak
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₃ (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ H₃ ((1 - θ) • ψStar + θ • uStar))) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    have hlin : (fun k ↦ toWeakSpace ℝ H₃ (uSeq (k + 1))) = fun k ↦
        (1 - θ) • toWeakSpace ℝ H₃ (uSeq k + (θ * α) • A (xSeq (k + 1))) +
          θ • toWeakSpace ℝ H₃ (edrX1Seq ATilde BTilde ψ₀ α β (θ * α / β) k) := by
      ext k; rw [hu_eq k, map_add, map_smul, map_smul]
    rw [hlin]
    simpa only [map_add, map_smul] using
      (hψ_weak.const_smul (1 - θ)).add (hx1_weak.const_smul θ)
  have hBy_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₃ (B (ySeq (k + 1)) - c)) atTop
      (𝓝 (toWeakSpace ℝ H₃ (α⁻¹ • (uStar - ψStar)))) := by
    rw [show (fun k ↦ toWeakSpace ℝ H₃ (B (ySeq (k + 1)) - c)) = fun k ↦ α⁻¹ •
        (toWeakSpace ℝ H₃ (edrX1Seq ATilde BTilde ψ₀ α β (θ * α / β) k) -
          toWeakSpace ℝ H₃ (uSeq k + (θ * α) • A (xSeq (k + 1)))) by
      ext k; rw [← map_sub, ← map_smul, hx1_eq k, add_sub_cancel_left, inv_smul_smul₀ hα.ne']]
    simpa only [← map_sub, ← map_smul] using (hx1_weak.sub hψ_weak).const_smul α⁻¹
  have hAx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₃ (A (xSeq (k + 1)))) atTop
      (𝓝 (toWeakSpace ℝ H₃ (α⁻¹ • (ψStar - uStar)))) := by
    have hθa : θ * α ≠ 0 := mul_ne_zero hθ.ne' hα.ne'
    have hlim_eq : (θ * α)⁻¹ • (ψStar - ((1 - θ) • ψStar + θ • uStar)) =
        α⁻¹ • (ψStar - uStar) := by
      rw [show ψStar - ((1 - θ) • ψStar + θ • uStar) = θ • (ψStar - uStar) by module,
        smul_smul]
      congr 1; field_simp [hθ.ne', hα.ne']
    rw [show (fun k ↦ toWeakSpace ℝ H₃ (A (xSeq (k + 1)))) = fun k ↦ (θ * α)⁻¹ •
        (toWeakSpace ℝ H₃ (uSeq k + (θ * α) • A (xSeq (k + 1))) - toWeakSpace ℝ H₃ (uSeq k)) by
      ext k; rw [← map_sub, ← map_smul, add_sub_cancel_left, inv_smul_smul₀ hθa]]
    simpa only [← map_sub, ← map_smul, hlim_eq] using
      (hψ_weak.sub hu_weak).const_smul (θ * α)⁻¹
  have hres_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₃ (A (xSeq (k + 1)) + B (ySeq (k + 1)) - c))
      atTop (𝓝 (toWeakSpace ℝ H₃ 0)) := by
    have hlim0 : α⁻¹ • (ψStar - uStar) + α⁻¹ • (uStar - ψStar) = (0 : H₃) := by
      rw [← smul_add, show ψStar - uStar + (uStar - ψStar) = 0 by abel, smul_zero]
    simpa only [show ∀ k : ℕ, A (xSeq (k + 1)) + B (ySeq (k + 1)) - c =
        A (xSeq (k + 1)) + (B (ySeq (k + 1)) - c) from fun _ ↦ by abel,
      ← map_add, hlim0] using hAx_weak.add hBy_weak
  exact ⟨uStar, ψStar, huStar_min, hu_weak, hBy_weak, hAx_weak, hres_weak⟩

/-- **Finite-dimensional strong convergence of Extended ADMM**. -/
theorem extendedADMM_convergence_finiteDimensional
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃]
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (c : H₃)
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hlt : θ < min 2 (2 * β / α))
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂} {uSeq : ℕ → H₃} (hy0 : g (ySeq 0) ≠ ⊤)
    (hstep : ∀ k : ℕ, IsExtADMMNext f g A B c α β θ (ySeq k) (uSeq k)
      (xSeq (k + 1)) (ySeq (k + 1)) (uSeq (k + 1)))
    (hzer : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ H₃) (admmDualG g B c))
        (TauCeti.subdifferential (innerₗ H₃) (admmDualF f A)))).Nonempty) :
    ∃ uStar ψStar : H₃,
      uStar ∈ argminSet (fun u ↦ admmDualG g B c u + admmDualF f A u) ∧
      Tendsto uSeq atTop (𝓝 ((1 - θ) • ψStar + θ • uStar)) ∧
      Tendsto (fun k ↦ B (ySeq (k + 1)) - c) atTop (𝓝 (α⁻¹ • (uStar - ψStar))) ∧
      Tendsto (fun k ↦ A (xSeq (k + 1))) atTop (𝓝 (α⁻¹ • (ψStar - uStar))) ∧
      Tendsto (fun k ↦ A (xSeq (k + 1)) + B (ySeq (k + 1)) - c) atTop (𝓝 0) := by
  obtain ⟨uStar, ψStar, hmin, hu, hBy, hAx, hres⟩ :=
    extendedADMM_convergence hf hg A B c hα hβ hθ hlt hy0 hstep hzer
  exact ⟨uStar, ψStar, hmin,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hu,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hBy,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hAx,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hres⟩

/-- **Discrepancy witness for literal Extended ADMM (`L_\alpha(\theta x^{k+1}, y, u^k)`)**:
on `ℝ` with `f = δ_{1}`, `g(y) = y^2 / 2`, `A = B = id`, `c = 1`, `α = β = 1`, `θ = 1 / 2`,
every standing assumption and dual zero-set solvability holds, yet `f(θ • x¹) = f(1 / 2) = ⊤`
makes the literal subproblem `L_α(θ x¹, ·, u⁰)` identically `⊤`, so `y^{k+1} = k + 1` satisfies
`IsLiteralExtADMMNext` while failing `IsExtADMMNext` and residual convergence. -/
theorem exists_literalExtADMM_vacuous_counterexample :
    ∃ (f g : ℝ → EReal) (A B : ℝ →L[ℝ] ℝ) (c α β θ : ℝ) (xSeq ySeq uSeq : ℕ → ℝ),
      VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      0 < α ∧ 0 < β ∧ 0 < θ ∧ θ < min 2 (2 * β / α) ∧ g (ySeq 0) ≠ ⊤ ∧
      (MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd
          (TauCeti.subdifferential (innerₗ ℝ) (admmDualG g B c))
          (TauCeti.subdifferential (innerₗ ℝ) (admmDualF f A)))).Nonempty ∧
      (∀ k : ℕ, IsLiteralExtADMMNext f g A B c α β θ (ySeq k) (uSeq k)
        (xSeq (k + 1)) (ySeq (k + 1)) (uSeq (k + 1))) ∧
      ¬ IsExtADMMNext f g A B c α β θ (ySeq 0) (uSeq 0) (xSeq 1) (ySeq 1) (uSeq 1) ∧
      ¬ Tendsto (fun k ↦ A (xSeq (k + 1)) + B (ySeq (k + 1)) - c) atTop (𝓝 0) := by
  let f : ℝ → EReal := VariationalAnalysis.charIndicator ({1} : Set ℝ)
  let g : ℝ → EReal := fun y ↦ ((y ^ 2 / 2 : ℝ) : EReal)
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let B : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hf : VariationalAnalysis.InGamma0 f := inGamma0_charIndicator_singleton 1
  have hg : VariationalAnalysis.InGamma0 g := by
    have hcv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2 / 2) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simp only [smul_eq_mul]
        have : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
          have h1 : a * b * (x - y) ^ 2 =
              (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by ring
          rw [h1, hab, one_mul]
        nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]⟩
    exact VariationalAnalysis.inGamma0_iff.mpr
      ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
        (continuous_coe_real_ereal.comp ((continuous_id.pow 2).div_const 2)).lowerSemicontinuous,
        by convert hcv.convex_epigraph using 1; ext ⟨y, r⟩; simp [g, EReal.coe_le_coe_iff]⟩
  have hzer : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ ℝ) (admmDualG g B 1))
        (TauCeti.subdifferential (innerₗ ℝ) (admmDualF f A)))).Nonempty := by
    have hf0 : admmDualF f A 0 = 0 := by
      rw [admmDualF_def, TauCeti.fenchelConjugate_apply]
      refine le_antisymm (iSup_le fun x ↦ by
        by_cases hx : x = 1
        · subst hx; simp [f]
        · dsimp only [f]
          rw [VariationalAnalysis.charIndicator_of_notMem (by simp [hx])]
          simp)
        ((le_iSup (fun x : ℝ ↦ (innerₗ ℝ x (-(A.adjoint 0)) : EReal) - f x) 1).trans' (by simp [f]))
    have hg0 : admmDualG g B 1 0 = 0 := by
      rw [admmDualG_def, TauCeti.fenchelConjugate_apply]
      simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero]
      refine le_antisymm (iSup_le fun y ↦ by
        simp only [g, map_zero, neg_zero, inner_zero_right, EReal.coe_zero, zero_sub,
          ← EReal.coe_neg, EReal.coe_nonpos]
        exact neg_nonpos.mpr (by positivity))
        ((le_iSup (fun y : ℝ ↦ (innerₗ ℝ y (-(B.adjoint 0)) : EReal) - g y) 0).trans' (by simp [g]))
    have hsubG : (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (admmDualG g B 1) 0 := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨by simp [hg0], by simp [hg0], fun z ↦ ?_⟩
      have hsup : (0 : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) g (-B.adjoint z) := by
        rw [TauCeti.fenchelConjugate_apply]
        exact (le_iSup (fun y : ℝ ↦ (innerₗ ℝ y (-B.adjoint z) : EReal) - g y) 0).trans'
          (by simp [g])
      rw [hg0, admmDualG_def]
      simpa [innerₗ_apply_apply, zero_add] using add_le_add_left hsup ((z : ℝ) : EReal)
    have hsubF : (-1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (admmDualF f A) 0 := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨by simp [hf0], by simp [hf0], fun z ↦ ?_⟩
      rw [hf0, admmDualF_def, TauCeti.fenchelConjugate_apply]
      exact (le_iSup (fun x : ℝ ↦ (innerₗ ℝ x (-A.adjoint z) : EReal) - f x) 1).trans'
        (by simp [f, A, innerₗ_apply_apply, ContinuousLinearMap.adjoint_id])
    exact ⟨0, 1, hsubG, -1, hsubF, by norm_num⟩
  let xSeq : ℕ → ℝ := fun _ ↦ 1
  let ySeq : ℕ → ℝ := fun k ↦ (k : ℝ)
  let uSeq : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, ((1 / 2 : ℝ) * (i + 1 : ℝ))
  refine ⟨f, g, A, B, 1, 1, 1, 1 / 2, xSeq, ySeq, uSeq, hf, hg, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, by simp [g, ySeq], hzer, fun k ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [isMinOn_univ_iff]; intro x
    by_cases hx : x = 1
    · subst hx; rfl
    · have h1 : f (xSeq (k + 1)) = 0 := VariationalAnalysis.charIndicator_of_mem (by simp [xSeq])
      have h2 : f x = ⊤ := VariationalAnalysis.charIndicator_of_notMem (by simp [hx])
      rw [ADMM.admmAugLagrangian_eq, ADMM.admmAugLagrangian_eq, h1, h2]
      simp only [g]; norm_cast; rw [EReal.top_add_coe, EReal.top_add_coe]; exact le_top
  · rw [isMinOn_univ_iff]; intro z
    have hhalf : f ((1 / 2 : ℝ) • xSeq (k + 1)) = ⊤ :=
      VariationalAnalysis.charIndicator_of_notMem (by simp [xSeq])
    rw [ADMM.admmAugLagrangian_eq, ADMM.admmAugLagrangian_eq, hhalf]; simp only [g]; norm_cast
  · simp [xSeq, ySeq, uSeq, A, B, Finset.sum_range_succ]
  · rintro ⟨-, hy, -⟩
    have hle := hy (Set.mem_univ (0 : ℝ))
    simp only [xSeq, ySeq, uSeq, A, B, g] at hle; norm_cast at hle; norm_num at hle
  · intro hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tendsto_zero_iff_norm_tendsto_zero.mp hlim)).2 1 zero_lt_one)
    have hge := hN (N + 1) (Nat.le_succ N)
    have hval : ‖A (xSeq (N + 1 + 1)) + B (ySeq (N + 1 + 1)) - 1‖ = ((N + 1 + 1 : ℕ) : ℝ) := by
      simp only [xSeq, ySeq, A, B, ContinuousLinearMap.id_apply, add_sub_cancel_left,
        Real.norm_eq_abs, Nat.cast_add, Nat.cast_one]
      exact abs_of_nonneg (by positivity)
    rw [hval] at hge
    have : (1 : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ) := by norm_cast; omega
    linarith

end ExtendedADMM

end Papers.arxiv_2511_19637
end
