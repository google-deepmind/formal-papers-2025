module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Hoppe, Léo Baty, Louis Bouvier, Axel
   Parmentier, Maximilian Schiffer, "Structured Reinforcement Learning for Combinatorial
   Decision-Making", arXiv:2505.19053 (v2), https://arxiv.org/abs/2505.19053. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19053.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Data.EReal.Operations

/-!
# Simplex–Polytope Duality, Fenchel–Young Losses, and Boundary Extensions (`arXiv:2505.19053v2`)

Simplex-to-moment-polytope convex duality, Fenchel–Young loss optimality, deterministic
primal-dual updates, and negentropy boundary extensions for *Structured Reinforcement Learning for
Combinatorial Decision-Making* (`arXiv:2505.19053v2`), proved under standard Lean axioms.

## Main declarations

- **Action operators and empirical distributions**: `inner_scoreLiftOp_eq_inner_actionMatrixOp`,
  `adjoint_actionMatrixOp`, `image_actionMatrixOp_probSimplex`, `sum_sampleMultiplicity`,
  `empiricalSimplexDist_mem_probSimplex`, `actionMatrixOp_empiricalSimplexDist`.
- **Fenchel–Young losses**: `fenchelYoungLoss_eq_add_sub`, `fenchelYoungLoss_eq_iSup_sub`,
  `fenchelYoungLoss_nonneg`, `convex_epigraph_fenchelYoungLoss_left`,
  `fenchelYoungLoss_eq_zero_iff_mem_subdifferential`, `fenchelYoungLoss_eq_zero_iff_isMaxOn`,
  `fenchelYoungLoss_eq_zero_iff_isMaxOn_of_inGamma0`,
  `mem_subdifferential_iff_isMinOn_fenchelYoungLoss`.
- **Moment-polytope regularizer and policy duality**: `momentPolytopeReg_eq_top_of_notMem`,
  `exists_eq_momentPolytopeReg`, `momentPolytopeReg_ne_top_iff`, `inGamma0_momentPolytopeReg`,
  `inGamma0_momentPolytopeReg_of_eq_top`, `fenchelConjugate_momentPolytopeReg`,
  `fenchelConjugate_ne_top_of_dom_subset_probSimplex`,
  `unique_maximizer_eq_gradient_fenchelConjugate`, `regularizedActorPolicy_eq_gradient`,
  `IsDeterministicPrimalDualStep.mem_momentPolytope_and_isMinOn`.
- **Negentropy and boundary extensions**: `inGamma0_simplexNegentropy`,
  `fenchelConjugate_simplexNegentropy`, `simplexSoftmax_eq_finset_softmax`,
  `simplexSoftmax_mem_probSimplexInt`, `simplexSoftmax_mem_probSimplex`,
  `hasGradientAt_simplexLogPartition`, `gradient_simplexLogPartition`,
  `mem_subdifferential_simplexNegentropy_iff_exists_const`,
  `extendedGradNegentropyConj_mem_probSimplex`, `extendedGradNegentropyConj_eq_div_sum_of_log`,
  `extendedGradNegentropyConj_coe`, `mem_extendedSubdiffNegentropy_iff_exists_const`,
  `extendedSubdiffNegentropy_nonempty`,
  `extendedGradNegentropyConj_eq_of_mem_extendedSubdiffNegentropy`.

## Source correspondence

Anchored to `neurips_2025.tex` (`arXiv:2505.19053v2`):
- `\label{eq:FYloss_def}`, `\label{prop:relation_primal_dual_static}`: Fenchel–Young loss
  identities, nonnegativity, convexity, zero-loss optimality, and dual update equivalence.
- `\label{subsec:policy_structured_simplex}`, `\label{eq:policy_simplex}`,
  `\label{eq:primal_dual_theta}`, `\label{eq:md_primal}`, `\label{eq:md_dual}`,
  `\label{eq:primal_dual_empirical_dist}`: simplex–moment-polytope operators, induced regularizer,
  conjugate composition, regularized simplex policy duality, and deterministic primal-dual step.
- `\label{app:proofs}`, `\label{eq:exponentialFamily}`, `\label{eq:extension_nabla}`,
  `\label{eq:extension_partial}`: negentropy conjugate, softmax gradient, and boundary extensions.
-/

public section

open Filter Set Topology
open TauCeti (fenchelConjugate subdifferential)
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2505_19053

/-! ### Private `EReal` and finite-support helpers -/

private lemma ereal_add_coe_sub_coe (x : EReal) (r s : ℝ) :
    x + (r : EReal) - (s : EReal) = x - ((s - r : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_sub_coe]
  | coe t => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma ereal_add_coe_sub_coe_eq_add_coe (x : EReal) (r s : ℝ) :
    x + (r : EReal) - (s : EReal) = x + ((-s + r : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_add_coe]
  | coe t => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma ereal_add_coe_le_add_coe_iff {x y : EReal} (r : ℝ) :
    x + (r : EReal) ≤ y + (r : EReal) ↔ x ≤ y := by
  induction x with
  | bot => simp
  | top => cases y <;> simp [← EReal.coe_add]
  | coe t =>
    cases y with
    | bot => rw [← EReal.coe_add]; simp
    | top => simp
    | coe s =>
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_coe_sub_le_iff {r : ℝ} {x y : EReal} :
    (r : EReal) - x ≤ y ↔ (r : EReal) - y ≤ x := by
  induction x with
  | bot =>
    cases y with
    | bot => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]
    | coe s => simp [sub_eq_add_neg]
  | top => simp
  | coe t =>
    cases y with
    | bot => simp [sub_eq_add_neg]
    | top => simp
    | coe s =>
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma nonempty_of_mem_probSimplex {E : Type*} {𝒜 : Finset E}
    {q : EuclideanSpace ℝ 𝒜} (hq : q ∈ Convex.probSimplex 𝒜) : 𝒜.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  have hsum := (Convex.mem_probSimplex_iff.mp hq).2
  simp at hsum

private lemma exists_pos_of_mem_probSimplex {E : Type*} {𝒜 : Finset E}
    {q : EuclideanSpace ℝ 𝒜} (hq : q ∈ Convex.probSimplex 𝒜) : ∃ a : 𝒜, 0 < q a := by
  by_contra! hle
  linarith [Finset.sum_nonpos (fun a (_ : a ∈ Finset.univ) ↦ hle a),
    (Convex.mem_probSimplex_iff.mp hq).2]

private lemma sum_subtype_of_mem_finset {E : Type*} {𝒜 ℬ : Finset E}
    (hsub : ∀ x ∈ ℬ, x ∈ 𝒜) (f : 𝒜 → ℝ) (hzero : ∀ a : 𝒜, (a : E) ∉ ℬ → f a = 0) :
    ∑ b : ℬ, f ⟨b.1, hsub b.1 b.2⟩ = ∑ a : 𝒜, f a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset 𝒜) (fun a : 𝒜 ↦ (a : E) ∈ ℬ),
    Finset.sum_eq_zero (fun a ha ↦ hzero a (Finset.mem_filter.mp ha).2), add_zero]
  exact Finset.sum_bij (fun (b : ℬ) _ ↦ (⟨b.1, hsub b.1 b.2⟩ : 𝒜))
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### 1. Wide Action Operator, Adjoint Score Lift, and Empirical Simplex Distributions -/

section EmpiricalSimplex

variable {E : Type*}

/-- Sample multiplicities across all feasible actions in `𝒜` sum to the sample count `m`. -/
theorem sum_sampleMultiplicity {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜) :
    ∑ a : 𝒜, sampleMultiplicity samples a = m := by
  classical
  have hcard (a : 𝒜) : sampleMultiplicity samples a =
      (Finset.univ.filter (fun i : Fin m ↦ samples i = a)).card := by
    rw [sampleMultiplicity_def, show {i : Fin m | samples i = a} =
        ((Finset.univ.filter (fun i : Fin m ↦ samples i = a)) : Set (Fin m)) by ext; simp,
      Set.ncard_coe_finset]
  simp_rw [hcard]
  simpa using (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset 𝒜))
    (f := samples) (fun i _ ↦ Finset.mem_univ (samples i))).symm

/-- For any positive sample size `m`, `empiricalSimplexDist samples` lies in
`Convex.probSimplex 𝒜`. -/
theorem empiricalSimplexDist_mem_probSimplex {𝒜 : Finset E} {m : ℕ} [NeZero m]
    (samples : Fin m → 𝒜) : empiricalSimplexDist samples ∈ Convex.probSimplex 𝒜 := by
  rw [Convex.mem_probSimplex_iff]
  refine ⟨fun a ↦ by rw [empiricalSimplexDist_apply]; positivity, ?_⟩
  simp_rw [empiricalSimplexDist_apply, ← Finset.mul_sum, ← Nat.cast_sum, sum_sampleMultiplicity]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))

end EmpiricalSimplex

section ActionOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adjointness identity $\langle A^\top \theta, q \rangle = \langle \theta, A q \rangle$ between
`scoreLiftOp 𝒜` and `actionMatrixOp 𝒜`. -/
theorem inner_scoreLiftOp_eq_inner_actionMatrixOp (𝒜 : Finset E) (θ : E)
    (q : EuclideanSpace ℝ 𝒜) :
    ⟪scoreLiftOp 𝒜 θ, q⟫_ℝ = ⟪θ, actionMatrixOp 𝒜 q⟫_ℝ := by
  rw [actionMatrixOp_apply, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, scoreLiftOp_apply, inner_smul_right, mul_comm]

/-- On a Hilbert action space `E`, `(actionMatrixOp 𝒜).adjoint = scoreLiftOp 𝒜`. -/
theorem adjoint_actionMatrixOp [CompleteSpace E] (𝒜 : Finset E) :
    (actionMatrixOp 𝒜).adjoint = scoreLiftOp 𝒜 := by
  apply ContinuousLinearMap.ext
  intro θ
  refine ext_inner_right ℝ fun q ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_scoreLiftOp_eq_inner_actionMatrixOp]

/-- The image of `Convex.probSimplex 𝒜` under `actionMatrixOp 𝒜` equals `momentPolytope 𝒜`. -/
theorem image_actionMatrixOp_probSimplex (𝒜 : Finset E) :
    actionMatrixOp 𝒜 '' Convex.probSimplex 𝒜 = momentPolytope 𝒜 := by
  rw [momentPolytope_def]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [Convex.mem_probSimplex_iff] at hq
    rw [actionMatrixOp_apply]
    exact (convex_convexHull ℝ (𝒜 : Set E)).sum_mem (fun a _ ↦ hq.1 a) hq.2
      (fun a _ ↦ subset_convexHull ℝ (𝒜 : Set E) a.2)
  · refine convexHull_min (fun x hx ↦ ?_)
      ((Convex.convex_probSimplex 𝒜).linear_image (actionMatrixOp 𝒜).toLinearMap)
    classical
    let a₀ : 𝒜 := ⟨x, hx⟩
    refine ⟨EuclideanSpace.single a₀ 1, Convex.mem_probSimplex_iff.mpr ⟨fun b ↦ ?_, by simp⟩,
      by simp [actionMatrixOp_apply, a₀]⟩
    by_cases hb : b = a₀ <;> simp [hb]

/-- Applying `actionMatrixOp 𝒜` to `empiricalSimplexDist samples` yields the sample mean action
$\frac{1}{m} \sum_{i=1}^m a_i$. -/
theorem actionMatrixOp_empiricalSimplexDist {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜) :
    actionMatrixOp 𝒜 (empiricalSimplexDist samples) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, (samples i : E) := by
  classical
  rw [actionMatrixOp_apply]
  simp_rw [empiricalSimplexDist_apply, mul_smul, ← Finset.smul_sum]
  congr 1
  have hterm (a : 𝒜) : (sampleMultiplicity samples a : ℝ) • (a : E) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ samples i = a), (samples i : E) := by
    have hcard : sampleMultiplicity samples a =
        (Finset.univ.filter (fun i : Fin m ↦ samples i = a)).card := by
      rw [sampleMultiplicity_def, show {i : Fin m | samples i = a} =
          ((Finset.univ.filter (fun i : Fin m ↦ samples i = a)) : Set (Fin m)) by ext; simp,
        Set.ncard_coe_finset]
    rw [hcard, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hterm]
  exact Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) samples (fun i ↦ (samples i : E))

end ActionOperators

/-! ### 2. Fenchel–Young Loss Theory -/

section FenchelYoungLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Additive formula $\mathcal{L}_\Omega(\theta; \widehat{a}) = \Omega^*(\theta) +
\Omega(\widehat{a}) - \langle \theta, \widehat{a} \rangle$. -/
theorem fenchelYoungLoss_eq_add_sub (Ω : E → EReal) (θ aHat : E) :
    fenchelYoungLoss Ω θ aHat =
      fenchelConjugate (innerₗ E) Ω θ + Ω aHat - (⟪θ, aHat⟫_ℝ : EReal) := by
  rw [fenchelYoungLoss_def, VariationalAnalysis.fenchelYoungGap_apply, add_comm (Ω aHat),
    innerₗ_apply_apply, real_inner_comm]

/-- Regularized-prediction supremum formula for `fenchelYoungLoss` when $\Omega(\widehat{a})$ is
finite. -/
theorem fenchelYoungLoss_eq_iSup_sub {Ω : E → EReal} {aHat : E} (hbot : Ω aHat ≠ ⊥)
    (htop : Ω aHat ≠ ⊤) (θ : E) :
    fenchelYoungLoss Ω θ aHat =
      (⨆ a : E, ((⟪θ, a⟫_ℝ : EReal) - Ω a)) - ((⟪θ, aHat⟫_ℝ : EReal) - Ω aHat) := by
  let r : ℝ := (Ω aHat).toReal
  have hcoe : Ω aHat = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  have hconj : fenchelConjugate (innerₗ E) Ω θ = ⨆ a : E, ((⟪θ, a⟫_ℝ : EReal) - Ω a) := by
    rw [TauCeti.fenchelConjugate_apply]
    exact iSup_congr fun a ↦ by rw [innerₗ_apply_apply, real_inner_comm]
  rw [fenchelYoungLoss_eq_add_sub, hconj, hcoe, ereal_add_coe_sub_coe, EReal.coe_sub]

/-- Nonnegativity of `fenchelYoungLoss Ω θ aHat` for any proper potential $\Omega$. -/
theorem fenchelYoungLoss_nonneg {Ω : E → EReal} (hΩ : VariationalAnalysis.IsProperPotential Ω)
    (θ aHat : E) : 0 ≤ fenchelYoungLoss Ω θ aHat := by
  rw [fenchelYoungLoss_def]
  exact VariationalAnalysis.fenchelYoungGap_nonneg (innerₗ E) hΩ aHat θ

/-- Epigraph convexity of $\theta \mapsto \mathcal{L}_\Omega(\theta; \widehat{a})$ when
$\Omega(\widehat{a})$ is finite. -/
theorem convex_epigraph_fenchelYoungLoss_left {Ω : E → EReal} {aHat : E} (hbot : Ω aHat ≠ ⊥)
    (htop : Ω aHat ≠ ⊤) :
    Convex ℝ {p : E × ℝ | fenchelYoungLoss Ω p.1 aHat ≤ (p.2 : EReal)} := by
  let r : ℝ := (Ω aHat).toReal
  have hcoe : Ω aHat = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  have heq (θ : E) : fenchelYoungLoss Ω θ aHat =
      fenchelConjugate (innerₗ E) Ω θ + ((innerₗ E θ (-aHat) + r : ℝ) : EReal) := by
    rw [fenchelYoungLoss_eq_add_sub, hcoe, ereal_add_coe_sub_coe_eq_add_coe,
      innerₗ_apply_apply, inner_neg_right]
  simp_rw [heq]
  exact (TauCeti.convex_epigraph_add_affine_iff (innerₗ E) (-aHat) r).mpr
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) Ω)

/-- Zero-loss characterization $\mathcal{L}_\Omega(\theta; \widehat{a}) = 0 \iff \theta \in
\partial \Omega(\widehat{a})$. -/
theorem fenchelYoungLoss_eq_zero_iff_mem_subdifferential (Ω : E → EReal) (θ aHat : E) :
    fenchelYoungLoss Ω θ aHat = 0 ↔ θ ∈ subdifferential (innerₗ E) Ω aHat := by
  rw [fenchelYoungLoss_def]
  exact VariationalAnalysis.fenchelYoungGap_eq_zero_iff_mem_subdifferential (innerₗ E) Ω aHat θ

/-- When $\Omega(\widehat{a})$ is finite, $\mathcal{L}_\Omega(\theta; \widehat{a}) = 0$ if and only
if $\widehat{a}$ maximizes the regularized prediction objective
$a \mapsto \langle \theta, a \rangle - \Omega(a)$. -/
theorem fenchelYoungLoss_eq_zero_iff_isMaxOn {Ω : E → EReal} {aHat : E} (hbot : Ω aHat ≠ ⊥)
    (htop : Ω aHat ≠ ⊤) (θ : E) :
    fenchelYoungLoss Ω θ aHat = 0 ↔
      IsMaxOn (fun a : E ↦ ((⟪θ, a⟫_ℝ : EReal) - Ω a)) Set.univ aHat := by
  let r : ℝ := (Ω aHat).toReal
  have hcoe : Ω aHat = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [fenchelYoungLoss_eq_iSup_sub hbot htop θ, isMaxOn_univ_iff]
  change (⨆ a : E, ((⟪θ, a⟫_ℝ : EReal) - Ω a)) - ((⟪θ, aHat⟫_ℝ : EReal) - Ω aHat) = 0 ↔
    ∀ a : E, (⟪θ, a⟫_ℝ : EReal) - Ω a ≤ (⟪θ, aHat⟫_ℝ : EReal) - Ω aHat
  rw [hcoe, ← EReal.coe_sub, EReal.sub_coe_eq_iff_eq_add_coe, zero_add]
  refine ⟨fun hsup a ↦ hsup ▸ le_iSup (fun b : E ↦ ((⟪θ, b⟫_ℝ : EReal) - Ω b)) a, fun hmax ↦ ?_⟩
  refine le_antisymm (iSup_le hmax) ?_
  have hle := le_iSup (fun b : E ↦ ((⟪θ, b⟫_ℝ : EReal) - Ω b)) aHat
  rwa [hcoe, ← EReal.coe_sub] at hle

/-- For $\Omega \in \Gamma_0(E)$ (proper, convex, and lower semicontinuous),
$\mathcal{L}_\Omega(\theta; \widehat{a}) = 0$ if and only if $\widehat{a}$ maximizes the
regularized prediction objective $a \mapsto \langle \theta, a \rangle - \Omega(a)$. -/
theorem fenchelYoungLoss_eq_zero_iff_isMaxOn_of_inGamma0 {Ω : E → EReal}
    (hΩ : VariationalAnalysis.InGamma0 Ω) (θ aHat : E) :
    fenchelYoungLoss Ω θ aHat = 0 ↔
      IsMaxOn (fun a : E ↦ ((⟪θ, a⟫_ℝ : EReal) - Ω a)) Set.univ aHat := by
  by_cases htop : Ω aHat = ⊤
  · refine ⟨fun h0 ↦ False.elim ?_, fun hmax ↦ False.elim ?_⟩
    · have hc_bot : fenchelConjugate (innerₗ E) Ω θ ≠ ⊥ := by
        obtain ⟨a₀, ha₀⟩ := hΩ.exists_ne_top
        exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) ha₀ θ
      rw [fenchelYoungLoss_eq_add_sub, htop] at h0
      have htop_sum : fenchelConjugate (innerₗ E) Ω θ + ⊤ = ⊤ :=
        EReal.add_top_of_ne_bot hc_bot
      rw [htop_sum, EReal.top_sub_coe] at h0
      exact EReal.top_ne_zero h0
    · obtain ⟨a₀, ha₀_top⟩ := hΩ.exists_ne_top
      have ha₀_bot := hΩ.ne_bot a₀
      have hle := hmax (Set.mem_univ a₀)
      simp only [htop, EReal.sub_top, le_bot_iff, Set.mem_ofPred_eq] at hle
      let r₀ : ℝ := (Ω a₀).toReal
      have hcoe : Ω a₀ = (r₀ : EReal) := (EReal.coe_toReal ha₀_top ha₀_bot).symm
      rw [hcoe, ← EReal.coe_sub] at hle
      exact EReal.coe_ne_bot _ hle
  · exact fenchelYoungLoss_eq_zero_iff_isMaxOn (hΩ.ne_bot aHat) htop θ

/-- **Dual update equivalence**: for $\Omega \in \Gamma_0(E)$ on a Hilbert space `E` and any point
$\mu \in E$ with $\Omega(\mu) \ne \top$, $\theta \in \partial \Omega(\mu)$ is equivalent to global
minimization of $\theta' \mapsto \mathcal{L}_\Omega(\theta'; \mu)$ at $\theta$. -/
theorem mem_subdifferential_iff_isMinOn_fenchelYoungLoss [CompleteSpace E] {Ω : E → EReal}
    (hΩ : VariationalAnalysis.InGamma0 Ω) {μ : E} (hμ : Ω μ ≠ ⊤) (θ : E) :
    θ ∈ subdifferential (innerₗ E) Ω μ ↔
      IsMinOn (fun θ' : E ↦ fenchelYoungLoss Ω θ' μ) Set.univ θ := by
  let r : ℝ := (Ω μ).toReal
  have hcoe : Ω μ = (r : EReal) := (EReal.coe_toReal hμ (hΩ.ne_bot μ)).symm
  have hlhs : θ ∈ subdifferential (innerₗ E) Ω μ ↔
      ∀ θ' : E, fenchelConjugate (innerₗ E) Ω θ + (innerₗ E θ (-μ) : EReal) ≤
        fenchelConjugate (innerₗ E) Ω θ' + (innerₗ E θ' (-μ) : EReal) := by
    rw [← hΩ.mem_subdifferential_fenchelConjugate_iff]
    conv_lhs => rw [show (μ : E) = -(-μ) by simp]
    rw [← VariationalAnalysis.isMinOn_add_pairing_iff_neg_mem_subdifferential (innerₗ E)
      hΩ.fenchelConjugate.isProperPotential θ (-μ), isMinOn_univ_iff]
  rw [hlhs, isMinOn_univ_iff]
  have hshift (θ' : E) : fenchelYoungLoss Ω θ' μ =
      (fenchelConjugate (innerₗ E) Ω θ' + (innerₗ E θ' (-μ) : EReal)) + (r : EReal) := by
    rw [fenchelYoungLoss_eq_add_sub, hcoe, ereal_add_coe_sub_coe_eq_add_coe,
      innerₗ_apply_apply, inner_neg_right]
    induction fenchelConjugate (innerₗ E) Ω θ' with
    | bot => simp
    | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
    | coe t => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  simp_rw [hshift, ereal_add_coe_le_add_coe_iff]

end FenchelYoungLoss

/-! ### 3. Induced Moment-Polytope Regularizer and Conjugate Composition -/

section MomentPolytopeRegularizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Outside `momentPolytope 𝒜`, `momentPolytopeReg 𝒜 Ω μ` equals `⊤`. -/
theorem momentPolytopeReg_eq_top_of_notMem {𝒜 : Finset E} (Ω : EuclideanSpace ℝ 𝒜 → EReal)
    {μ : E} (hμ : μ ∉ momentPolytope 𝒜) :
    momentPolytopeReg 𝒜 Ω μ = ⊤ := by
  rw [momentPolytopeReg_def, iInf_eq_top]
  intro q
  rw [iInf_eq_top]
  rintro ⟨hq, rfl⟩
  exact False.elim (hμ (image_actionMatrixOp_probSimplex 𝒜 ▸ mem_image_of_mem _ hq))

/-- Attainment of the fiber infimum defining `momentPolytopeReg 𝒜 Ω μ` on compact simplex fibers
when $\Omega$ is lower semicontinuous and $\mu \in \mathcal{C}$. -/
theorem exists_eq_momentPolytopeReg {𝒜 : Finset E} {Ω : EuclideanSpace ℝ 𝒜 → EReal}
    (hΩ : LowerSemicontinuous Ω) {μ : E} (hμ : μ ∈ momentPolytope 𝒜) :
    ∃ q ∈ Convex.probSimplex 𝒜, actionMatrixOp 𝒜 q = μ ∧ momentPolytopeReg 𝒜 Ω μ = Ω q := by
  let K : Set (EuclideanSpace ℝ 𝒜) := Convex.probSimplex 𝒜 ∩ (actionMatrixOp 𝒜) ⁻¹' {μ}
  have hKne : K.Nonempty := by
    rw [← image_actionMatrixOp_probSimplex 𝒜] at hμ
    rcases hμ with ⟨q₀, hq₀, hAq₀⟩
    exact ⟨q₀, hq₀, hAq₀⟩
  have hKcomp : IsCompact K :=
    (Convex.isCompact_probSimplex 𝒜).inter_right
      (isClosed_singleton.preimage (actionMatrixOp 𝒜).continuous)
  obtain ⟨q, hqK, hmin⟩ := (hΩ.lowerSemicontinuousOn K).exists_isMinOn hKne hKcomp
  refine ⟨q, hqK.1, hqK.2, ?_⟩
  rw [momentPolytopeReg_def]
  exact le_antisymm (iInf₂_le q hqK) (le_iInf₂ fun q' hq' ↦ hmin hq')

/-- When $\Omega$ is finite across `Convex.probSimplex 𝒜`, the effective domain of
`momentPolytopeReg 𝒜 Ω` equals `momentPolytope 𝒜`. -/
theorem momentPolytopeReg_ne_top_iff {𝒜 : Finset E} {Ω : EuclideanSpace ℝ 𝒜 → EReal}
    (hdom : ∀ q ∈ Convex.probSimplex 𝒜, Ω q ≠ ⊤) {μ : E} :
    momentPolytopeReg 𝒜 Ω μ ≠ ⊤ ↔ μ ∈ momentPolytope 𝒜 := by
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (momentPolytopeReg_eq_top_of_notMem Ω hnot),
    fun hμ ↦ ?_⟩
  rw [← image_actionMatrixOp_probSimplex 𝒜] at hμ
  rcases hμ with ⟨q, hq, rfl⟩
  rw [momentPolytopeReg_def]
  exact ne_top_of_le_ne_top (hdom q hq) (iInf₂_le q ⟨hq, rfl⟩)

/-- If $\Omega \in \Gamma_0(\mathbb{R}^{\mathcal{A}})$ is finite at some point of
`Convex.probSimplex 𝒜`, then `momentPolytopeReg 𝒜 Ω` belongs to $\Gamma_0(E)$. -/
theorem inGamma0_momentPolytopeReg {𝒜 : Finset E} {Ω : EuclideanSpace ℝ 𝒜 → EReal}
    (hΩ : VariationalAnalysis.InGamma0 Ω)
    (hdom : ∃ q₀ ∈ Convex.probSimplex 𝒜, Ω q₀ ≠ ⊤) :
    VariationalAnalysis.InGamma0 (momentPolytopeReg 𝒜 Ω) := by
  rcases hdom with ⟨q₀, hq₀_mem, hq₀_top⟩
  obtain ⟨qMin, _, hqMin_min⟩ :=
    (hΩ.lowerSemicontinuous.lowerSemicontinuousOn (Convex.probSimplex 𝒜)).exists_isMinOn
      ⟨q₀, hq₀_mem⟩ (Convex.isCompact_probSimplex 𝒜)
  have hne_bot (μ : E) : momentPolytopeReg 𝒜 Ω μ ≠ ⊥ := by
    refine ne_bot_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (hΩ.ne_bot qMin)) ?_)
    rw [momentPolytopeReg_def]
    exact le_iInf₂ fun q hq ↦ hqMin_min hq.1
  have hex_ne_top : ∃ μ₀ : E, momentPolytopeReg 𝒜 Ω μ₀ ≠ ⊤ := by
    refine ⟨actionMatrixOp 𝒜 q₀, ne_top_of_le_ne_top hq₀_top ?_⟩
    rw [momentPolytopeReg_def]
    exact iInf₂_le q₀ ⟨hq₀_mem, rfl⟩
  refine ⟨⟨hne_bot, hex_ne_top⟩, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | top => convert isClosed_univ using 1; ext μ; simp
    | bot =>
      convert isClosed_empty using 1
      ext μ
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, le_bot_iff]
      exact hne_bot μ
    | coe r =>
      have hpre : momentPolytopeReg 𝒜 Ω ⁻¹' Iic (r : EReal) =
          actionMatrixOp 𝒜 '' (Convex.probSimplex 𝒜 ∩ Ω ⁻¹' Iic (r : EReal)) := by
        ext μ
        simp only [mem_preimage, mem_Iic, mem_image, mem_inter_iff]
        refine ⟨fun hle ↦ ?_, fun ⟨q, ⟨hq_mem, hq_le⟩, hAq⟩ ↦ ?_⟩
        · have hμ : μ ∈ momentPolytope 𝒜 := by_contra fun hnot ↦
            EReal.coe_ne_top r (top_le_iff.mp (momentPolytopeReg_eq_top_of_notMem Ω hnot ▸ hle))
          obtain ⟨q, hq_mem, hAq, hreg⟩ := exists_eq_momentPolytopeReg hΩ.lowerSemicontinuous hμ
          exact ⟨q, ⟨hq_mem, hreg ▸ hle⟩, hAq⟩
        · subst hAq; rw [momentPolytopeReg_def]; exact (iInf₂_le q ⟨hq_mem, rfl⟩).trans hq_le
      rw [hpre]
      exact ((Convex.isCompact_probSimplex 𝒜).inter_right
        (lowerSemicontinuous_iff_isClosed_preimage.mp hΩ.lowerSemicontinuous (r : EReal))
        |>.image (actionMatrixOp 𝒜).continuous).isClosed
  · rintro ⟨μ₁, t₁⟩ hp₁ ⟨μ₂, t₂⟩ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp₁ hp₂ ⊢
    have hμ₁ : μ₁ ∈ momentPolytope 𝒜 := by_contra fun hnot ↦
      EReal.coe_ne_top t₁ (top_le_iff.mp (momentPolytopeReg_eq_top_of_notMem Ω hnot ▸ hp₁))
    have hμ₂ : μ₂ ∈ momentPolytope 𝒜 := by_contra fun hnot ↦
      EReal.coe_ne_top t₂ (top_le_iff.mp (momentPolytopeReg_eq_top_of_notMem Ω hnot ▸ hp₂))
    obtain ⟨q₁, hq₁_mem, rfl, hreg₁⟩ := exists_eq_momentPolytopeReg hΩ.lowerSemicontinuous hμ₁
    obtain ⟨q₂, hq₂_mem, rfl, hreg₂⟩ := exists_eq_momentPolytopeReg hΩ.lowerSemicontinuous hμ₂
    rw [hreg₁] at hp₁; rw [hreg₂] at hp₂
    have hepi := hΩ.convex_epigraph (x := (q₁, t₁)) (y := (q₂, t₂)) hp₁ hp₂ ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hepi
    rw [momentPolytopeReg_def]
    exact (iInf₂_le (a • q₁ + b • q₂)
      ⟨Convex.convex_probSimplex 𝒜 hq₁_mem hq₂_mem ha hb hab, by simp [map_add, map_smul]⟩).trans
      hepi

/-- Corollary of `inGamma0_momentPolytopeReg` when $\Omega$ equals `⊤` outside
`Convex.probSimplex 𝒜`. -/
theorem inGamma0_momentPolytopeReg_of_eq_top {𝒜 : Finset E} {Ω : EuclideanSpace ℝ 𝒜 → EReal}
    (hΩ : VariationalAnalysis.InGamma0 Ω)
    (hsupp : ∀ q ∉ Convex.probSimplex 𝒜, Ω q = ⊤) :
    VariationalAnalysis.InGamma0 (momentPolytopeReg 𝒜 Ω) := by
  obtain ⟨q₀, hq₀⟩ := hΩ.exists_ne_top
  exact inGamma0_momentPolytopeReg hΩ ⟨q₀, by_contra fun hnot ↦ hq₀ (hsupp q₀ hnot), hq₀⟩

/-- **Conjugate composition**: when $\Omega$ equals `⊤` outside `Convex.probSimplex 𝒜`,
$\Omega_{\mathcal{C}}^*(\theta) = \Omega^*(A^\top \theta)$ for every $\theta \in E$. -/
theorem fenchelConjugate_momentPolytopeReg {𝒜 : Finset E} {Ω : EuclideanSpace ℝ 𝒜 → EReal}
    (hsupp : ∀ q ∉ Convex.probSimplex 𝒜, Ω q = ⊤) (θ : E) :
    fenchelConjugate (innerₗ E) (momentPolytopeReg 𝒜 Ω) θ =
      fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω (scoreLiftOp 𝒜 θ) := by
  have hpair (q : EuclideanSpace ℝ 𝒜) : innerₗ E (actionMatrixOp 𝒜 q) θ =
      innerₗ (EuclideanSpace ℝ 𝒜) q (scoreLiftOp 𝒜 θ) := by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_comm,
      ← inner_scoreLiftOp_eq_inner_actionMatrixOp, real_inner_comm]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun μ ↦ ?_)
    (TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ 𝒜)) fun q ↦ ?_)
  · rw [ereal_coe_sub_le_iff, momentPolytopeReg_def]
    refine le_iInf₂ fun q ⟨_, hAq⟩ ↦ ereal_coe_sub_le_iff.mp ?_
    subst hAq; rw [hpair q]
    exact TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω q (scoreLiftOp 𝒜 θ)
  · by_cases hq : q ∈ Convex.probSimplex 𝒜
    · rw [← hpair q]
      have hle : momentPolytopeReg 𝒜 Ω (actionMatrixOp 𝒜 q) ≤ Ω q := by
        rw [momentPolytopeReg_def]; exact iInf₂_le q ⟨hq, rfl⟩
      exact (EReal.sub_le_sub le_rfl hle).trans
        (TauCeti.sub_le_fenchelConjugate (innerₗ E) (momentPolytopeReg 𝒜 Ω) _ θ)
    · rw [hsupp q hq, EReal.sub_top]; exact bot_le

end MomentPolytopeRegularizer

/-! ### 4. Regularized Policy Duality and Deterministic Primal-Dual Step -/

section SimplexConjugateDuality

variable {E : Type*}

/-- Global finiteness of $\Omega^*(\gamma)$ when $\Omega \in \Gamma_0(\mathbb{R}^{\mathcal{A}})$
equals `⊤` outside `Convex.probSimplex 𝒜`. -/
theorem fenchelConjugate_ne_top_of_dom_subset_probSimplex {𝒜 : Finset E}
    {Ω : EuclideanSpace ℝ 𝒜 → EReal} (hΩ : VariationalAnalysis.InGamma0 Ω)
    (hsupp : ∀ q ∉ Convex.probSimplex 𝒜, Ω q = ⊤) (γ : EuclideanSpace ℝ 𝒜) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω γ ≠ ⊤ ∧
      fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω γ ≠ ⊥ := by
  obtain ⟨q₀, hq₀⟩ := hΩ.exists_ne_top
  have hq₀_mem : q₀ ∈ Convex.probSimplex 𝒜 := by_contra fun hnot ↦ hq₀ (hsupp q₀ hnot)
  refine ⟨?_, TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ 𝒜)) hq₀ γ⟩
  obtain ⟨qMin, _, hqMin_min⟩ :=
    (hΩ.lowerSemicontinuous.lowerSemicontinuousOn (Convex.probSimplex 𝒜)).exists_isMinOn
      ⟨q₀, hq₀_mem⟩ (Convex.isCompact_probSimplex 𝒜)
  let r : ℝ := (Ω qMin).toReal
  have hqMin_coe : Ω qMin = (r : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top hq₀ (hqMin_min hq₀_mem)) (hΩ.ne_bot qMin)).symm
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (‖γ‖ - r))
    (TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ 𝒜)) fun q ↦ ?_)
  by_cases hq : q ∈ Convex.probSimplex 𝒜
  · have hq' := Convex.mem_probSimplex_iff.mp hq
    have hinner : innerₗ (EuclideanSpace ℝ 𝒜) q γ ≤ ‖γ‖ := by
      rw [innerₗ_apply_apply, PiLp.inner_apply]
      calc ∑ a : 𝒜, ⟪q a, γ a⟫_ℝ
          = ∑ a : 𝒜, q a * γ a := Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
        _ ≤ ∑ a : 𝒜, q a * ‖γ‖ := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            ((le_abs_self (γ a)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le γ a))
            (hq'.1 a)
        _ = ‖γ‖ := by rw [← Finset.sum_mul, hq'.2, one_mul]
    calc (innerₗ (EuclideanSpace ℝ 𝒜) q γ : EReal) - Ω q
        ≤ (‖γ‖ : EReal) - Ω qMin :=
          EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr hinner) (hqMin_min hq)
      _ = ((‖γ‖ - r : ℝ) : EReal) := by rw [hqMin_coe, EReal.coe_sub]
  · rw [hsupp q hq, EReal.sub_top]; exact bot_le

/-- **Regularized simplex policy duality**: when $\Omega \in \Gamma_0(\mathbb{R}^{\mathcal{A}})$
equals `⊤` outside `Convex.probSimplex 𝒜` and $\Omega^*$ has gradient $g$ at $\gamma$, $g$ lies in
`Convex.probSimplex 𝒜` and uniquely maximizes $q' \mapsto \langle \gamma, q' \rangle - \Omega(q')$
over `Convex.probSimplex 𝒜`. -/
theorem unique_maximizer_eq_gradient_fenchelConjugate {𝒜 : Finset E}
    {Ω : EuclideanSpace ℝ 𝒜 → EReal} (hΩ : VariationalAnalysis.InGamma0 Ω)
    (hsupp : ∀ q ∉ Convex.probSimplex 𝒜, Ω q = ⊤) {γ g : EuclideanSpace ℝ 𝒜}
    (hgrad : HasGradientAt
      (fun γ' ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω γ').toReal) g γ) :
    g ∈ Convex.probSimplex 𝒜 ∧
      ∀ q : EuclideanSpace ℝ 𝒜,
        (IsMaxOn (fun q' ↦ ((⟪γ, q'⟫_ℝ : EReal) - Ω q')) (Convex.probSimplex 𝒜) q ∧
          q ∈ Convex.probSimplex 𝒜) ↔ q = g := by
  let Ωstar := fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω
  have hfin := fenchelConjugate_ne_top_of_dom_subset_probSimplex hΩ hsupp
  have hg_sub : g ∈ subdifferential (innerₗ (EuclideanSpace ℝ 𝒜)) Ωstar γ := by
    rw [← hgrad.gradient]
    exact TauCeti.gradient_toReal_mem_subdifferential
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ _) Ω)
      (fun γ' ↦ (hfin γ').2) (hfin γ).1 hgrad.differentiableAt
  have hγ_sub : γ ∈ subdifferential (innerₗ (EuclideanSpace ℝ 𝒜)) Ω g :=
    hΩ.mem_subdifferential_fenchelConjugate_iff.mp hg_sub
  have hg_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ 𝒜)) hγ_sub
  have hg_mem : g ∈ Convex.probSimplex 𝒜 := by_contra fun hnot ↦ hg_top (hsupp g hnot)
  refine ⟨hg_mem, fun q ↦ ⟨fun ⟨hmax, _⟩ ↦ ?_, fun hqg ↦ ?_⟩⟩
  · let r : ℝ := (Ω g).toReal
    have hΩg_coe : Ω g = (r : EReal) := (EReal.coe_toReal hg_top (hΩ.ne_bot g)).symm
    have hΩq_top : Ω q ≠ ⊤ := fun htop ↦ by
      have hle : ((⟪γ, g⟫_ℝ : EReal) - Ω g) ≤ ((⟪γ, q⟫_ℝ : EReal) - Ω q) := hmax hg_mem
      rw [htop, EReal.sub_top, hΩg_coe, ← EReal.coe_sub, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    have hmax_univ : IsMaxOn (fun q' ↦ ((⟪γ, q'⟫_ℝ : EReal) - Ω q')) Set.univ q := by
      rw [isMaxOn_univ_iff]
      intro q'
      by_cases hq' : q' ∈ Convex.probSimplex 𝒜
      · exact hmax hq'
      · rw [hsupp q' hq', EReal.sub_top]; exact bot_le
    have hq_sub : q ∈ subdifferential (innerₗ (EuclideanSpace ℝ 𝒜)) Ωstar γ :=
      hΩ.mem_subdifferential_fenchelConjugate_iff.mpr <|
        (fenchelYoungLoss_eq_zero_iff_mem_subdifferential Ω γ q).mp <|
          (fenchelYoungLoss_eq_zero_iff_isMaxOn (hΩ.ne_bot q) hΩq_top γ).mpr hmax_univ
    exact (TauCeti.gradient_toReal_eq_of_mem_subdifferential hq_sub
      (Eventually.of_forall fun γ' ↦ (hfin γ').1) hgrad.differentiableAt).symm.trans hgrad.gradient
  · subst hqg
    have hmax_univ := (fenchelYoungLoss_eq_zero_iff_isMaxOn (hΩ.ne_bot q) hg_top γ).mp <|
      (fenchelYoungLoss_eq_zero_iff_mem_subdifferential Ω γ q).mpr hγ_sub
    exact ⟨hmax_univ.of_subset (subset_univ _), hg_mem⟩

end SimplexConjugateDuality

section RegularizedPolicyDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Regularized actor policy characterization**: at $\gamma_\theta = A^\top \theta$, the gradient
$g = \nabla \Omega^*(A^\top \theta)$ belongs to `Convex.probSimplex 𝒜` and uniquely maximizes
$q' \mapsto \langle A^\top \theta, q' \rangle - \Omega(q')$ over `Convex.probSimplex 𝒜`. -/
theorem regularizedActorPolicy_eq_gradient {𝒜 : Finset E} {Ω : EuclideanSpace ℝ 𝒜 → EReal}
    (hΩ : VariationalAnalysis.InGamma0 Ω) (hsupp : ∀ q ∉ Convex.probSimplex 𝒜, Ω q = ⊤)
    (θ : E) {g : EuclideanSpace ℝ 𝒜}
    (hgrad : HasGradientAt
      (fun γ' ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω γ').toReal) g
      (scoreLiftOp 𝒜 θ)) :
    g ∈ Convex.probSimplex 𝒜 ∧
      ∀ q : EuclideanSpace ℝ 𝒜,
        (IsMaxOn (fun q' ↦ ((⟪scoreLiftOp 𝒜 θ, q'⟫_ℝ : EReal) - Ω q')) (Convex.probSimplex 𝒜) q ∧
          q ∈ Convex.probSimplex 𝒜) ↔ q = g :=
  unique_maximizer_eq_gradient_fenchelConjugate hΩ hsupp hgrad

/-- In a deterministic primal-dual step (`IsDeterministicPrimalDualStep`) on a Hilbert space `E`,
differentiability of $\Omega^*$ at $A^\top \theta^{(t)} + \tau^{-1} \gamma_\beta$ yields
$\mu^{(t+1)} = A g \in \mathcal{C}$ and global optimality of $\theta^{(t+1)}$ for
$\theta \mapsto \mathcal{L}_{\Omega_{\mathcal{C}}}(\theta; \mu^{(t+1)})$. -/
theorem IsDeterministicPrimalDualStep.mem_momentPolytope_and_isMinOn [CompleteSpace E]
    {𝒜 : Finset E} {Ω : EuclideanSpace ℝ 𝒜 → EReal} {γCritic g : EuclideanSpace ℝ 𝒜} {τ : ℝ}
    {θCurr μNext θNext : E}
    (hstep : IsDeterministicPrimalDualStep 𝒜 Ω γCritic τ θCurr μNext θNext)
    (hΩ : VariationalAnalysis.InGamma0 Ω) (hsupp : ∀ q ∉ Convex.probSimplex 𝒜, Ω q = ⊤)
    (hgrad : HasGradientAt
      (fun γ' ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω γ').toReal) g
      (scoreLiftOp 𝒜 θCurr + τ⁻¹ • γCritic)) :
    μNext = actionMatrixOp 𝒜 g ∧
      μNext ∈ momentPolytope 𝒜 ∧
      IsMinOn (fun θ ↦ fenchelYoungLoss (momentPolytopeReg 𝒜 Ω) θ μNext) Set.univ θNext := by
  rcases isDeterministicPrimalDualStep_iff.mp hstep with ⟨hμ_eq, hθ_sub⟩
  rw [hgrad.gradient] at hμ_eq
  have hg_mem := (unique_maximizer_eq_gradient_fenchelConjugate hΩ hsupp hgrad).1
  have hμ_mem : μNext ∈ momentPolytope 𝒜 :=
    hμ_eq ▸ image_actionMatrixOp_probSimplex 𝒜 ▸ mem_image_of_mem (actionMatrixOp 𝒜) hg_mem
  have hΓ0 := inGamma0_momentPolytopeReg_of_eq_top hΩ hsupp
  have hμ_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hθ_sub
  exact ⟨hμ_eq, hμ_mem,
    (mem_subdifferential_iff_isMinOn_fenchelYoungLoss hΓ0 hμ_top θNext).mp hθ_sub⟩

end RegularizedPolicyDuality

/-! ### 5. Negentropy Regularizer and Boundary Extensions -/

section NegentropyAndBoundary

variable {E : Type*}

/-- For any nonempty finite action set $\mathcal{A}$, `simplexNegentropy 𝒜` belongs to
$\Gamma_0(\mathbb{R}^{\mathcal{A}})$. -/
theorem inGamma0_simplexNegentropy {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) :
    VariationalAnalysis.InGamma0 (simplexNegentropy 𝒜) := by
  have : Nonempty 𝒜 := h𝒜.to_subtype
  rw [simplexNegentropy_def]
  exact VariationalAnalysis.inGamma0_extendedIndicatorCost
    ⟨Convex.simplexBarycenter 𝒜, Convex.simplexBarycenter_mem_probSimplex⟩
    (Convex.isClosed_probSimplex 𝒜)
    ((Convex.strongConvexOn_negEntropy_probSimplex 𝒜).convexOn (fun _ ↦ by positivity))
    (Convex.continuous_negEntropy 𝒜).continuousOn

/-- Pointwise bridge between `simplexSoftmax 𝒜 γ` and `Finset.univ.softmax`. -/
theorem simplexSoftmax_eq_finset_softmax (𝒜 : Finset E) (γ : EuclideanSpace ℝ 𝒜) (a : 𝒜) :
    simplexSoftmax 𝒜 γ a = (Finset.univ : Finset 𝒜).softmax (fun b ↦ γ b) a := by
  have hs : (Finset.univ : Finset 𝒜).Nonempty := ⟨a, Finset.mem_univ a⟩
  rw [simplexSoftmax_apply, Real.exp_sub, simplexLogPartition_def, Finset.exp_logSumExp hs,
    Finset.softmax_apply]

/-- For nonempty `𝒜`, `simplexSoftmax 𝒜 γ` belongs to `Convex.probSimplexInt 𝒜`. -/
theorem simplexSoftmax_mem_probSimplexInt {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (γ : EuclideanSpace ℝ 𝒜) : simplexSoftmax 𝒜 γ ∈ Convex.probSimplexInt 𝒜 := by
  have hs : (Finset.univ : Finset 𝒜).Nonempty := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  have hw := Finset.isSimplexWeightOn_iff.mp (Finset.isSimplexWeightOn_softmax hs (fun b ↦ γ b))
  rw [Convex.mem_probSimplexInt_iff, Convex.mem_probSimplex_iff]
  simp_rw [simplexSoftmax_eq_finset_softmax]
  exact ⟨⟨fun a ↦ hw.1 a (Finset.mem_univ a), hw.2⟩, fun a ↦ Finset.softmax_pos hs _ a⟩

/-- For nonempty `𝒜`, `simplexSoftmax 𝒜 γ` belongs to `Convex.probSimplex 𝒜`. -/
theorem simplexSoftmax_mem_probSimplex {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (γ : EuclideanSpace ℝ 𝒜) : simplexSoftmax 𝒜 γ ∈ Convex.probSimplex 𝒜 :=
  Convex.probSimplexInt_subset_probSimplex 𝒜 (simplexSoftmax_mem_probSimplexInt h𝒜 γ)

/-- For nonempty `𝒜`, the Fenchel conjugate of `simplexNegentropy 𝒜` is `simplexLogPartition 𝒜`. -/
theorem fenchelConjugate_simplexNegentropy {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (γ : EuclideanSpace ℝ 𝒜) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) (simplexNegentropy 𝒜) γ =
      (simplexLogPartition 𝒜 γ : EReal) := by
  have hinner (q : EuclideanSpace ℝ 𝒜) : (∑ a : 𝒜, ⟪q a, γ a⟫_ℝ) = ∑ a : 𝒜, q a * γ a :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ 𝒜)) fun q ↦ ?_) ?_
  · rw [simplexNegentropy_def]
    by_cases hq : q ∈ Convex.probSimplex 𝒜
    · have hq' := Convex.mem_probSimplex_iff.mp hq
      rw [VariationalAnalysis.extendedIndicatorCost_of_mem hq, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, innerₗ_apply_apply, PiLp.inner_apply, hinner q,
        Convex.negEntropy_def, simplexLogPartition_def]
      exact Finset.sum_mul_sub_sum_mul_log_le_logSumExp
        (Finset.isSimplexWeightOn_iff.mpr ⟨fun a _ ↦ hq'.1 a, hq'.2⟩) (fun a ↦ γ a)
    · rw [VariationalAnalysis.extendedIndicatorCost_of_notMem hq, EReal.sub_top]; exact bot_le
  · let q := simplexSoftmax 𝒜 γ
    have hq := simplexSoftmax_mem_probSimplex h𝒜 γ
    have hq' := Convex.mem_probSimplex_iff.mp hq
    have hatt : ∑ a : 𝒜, q a * γ a - ∑ a : 𝒜, q a * Real.log (q a) = simplexLogPartition 𝒜 γ := by
      rw [simplexLogPartition_def]
      exact (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
        (Finset.isSimplexWeightOn_iff.mpr ⟨fun a _ ↦ hq'.1 a, hq'.2⟩) (fun a ↦ γ a)).mpr
        fun a _ ↦ simplexSoftmax_eq_finset_softmax 𝒜 γ a
    have hval : (simplexLogPartition 𝒜 γ : EReal) =
        (innerₗ (EuclideanSpace ℝ 𝒜) q γ : EReal) - simplexNegentropy 𝒜 q := by
      rw [simplexNegentropy_def, VariationalAnalysis.extendedIndicatorCost_of_mem hq,
        ← EReal.coe_sub, innerₗ_apply_apply, PiLp.inner_apply, hinner q, Convex.negEntropy_def,
        hatt]
    rw [hval]
    exact TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) (simplexNegentropy 𝒜) q γ

/-- **Exponential-family gradient identity**: for nonempty `𝒜`, `simplexLogPartition 𝒜` has
gradient `simplexSoftmax 𝒜 γ` at `γ`. -/
theorem hasGradientAt_simplexLogPartition {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (γ : EuclideanSpace ℝ 𝒜) :
    HasGradientAt (simplexLogPartition 𝒜) (simplexSoftmax 𝒜 γ) γ := by
  have hs : (Finset.univ : Finset 𝒜).Nonempty := Finset.univ_nonempty_iff.mpr h𝒜.to_subtype
  have hterm (a : 𝒜) : HasFDerivAt (fun γ' : EuclideanSpace ℝ 𝒜 ↦ Real.exp (γ' a))
      (Real.exp (γ a) • EuclideanSpace.proj (𝕜 := ℝ) a) γ :=
    ((Real.hasDerivAt_exp (γ a)).comp_hasFDerivAt γ
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum := HasFDerivAt.fun_sum fun a (_ : a ∈ (Finset.univ : Finset 𝒜)) ↦ hterm a
  have hpos : 0 < ∑ a : 𝒜, Real.exp (γ a) := Finset.sum_exp_pos hs (fun a ↦ γ a)
  have hlog := ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt γ hsum).congr_of_eventuallyEq
    (Eventually.of_forall fun γ' ↦ by rw [Function.comp_apply, ← Finset.logSumExp_def,
      ← simplexLogPartition_def])
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hlog.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, PiLp.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [simplexSoftmax_eq_finset_softmax, Finset.softmax_apply, div_eq_inv_mul]
  ring

/-- For nonempty `𝒜`, `gradient (simplexLogPartition 𝒜) γ = simplexSoftmax 𝒜 γ`. -/
theorem gradient_simplexLogPartition {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    (γ : EuclideanSpace ℝ 𝒜) :
    gradient (simplexLogPartition 𝒜) γ = simplexSoftmax 𝒜 γ :=
  (hasGradientAt_simplexLogPartition h𝒜 γ).gradient

/-- At any $q \in \mathrm{ri}(\Delta^{\mathcal{A}})$ (`Convex.probSimplexInt 𝒜`),
$\gamma \in \partial \Omega_\Delta(q)$ if and only if $\gamma_a = \log q_a + c$ for a constant
$c \in \mathbb{R}$. -/
theorem mem_subdifferential_simplexNegentropy_iff_exists_const {𝒜 : Finset E}
    {q γ : EuclideanSpace ℝ 𝒜} (hq : q ∈ Convex.probSimplexInt 𝒜) :
    γ ∈ subdifferential (innerₗ (EuclideanSpace ℝ 𝒜)) (simplexNegentropy 𝒜) q ↔
      ∃ c : ℝ, ∀ a : 𝒜, γ a = Real.log (q a) + c := by
  obtain ⟨hq_mem, hq_pos⟩ := Convex.mem_probSimplexInt_iff.mp hq
  have h𝒜 := nonempty_of_mem_probSimplex hq_mem
  have hΓ0 := inGamma0_simplexNegentropy h𝒜
  have hsupp : ∀ q' ∉ Convex.probSimplex 𝒜, simplexNegentropy 𝒜 q' = ⊤ := fun q' hq' ↦ by
    rw [simplexNegentropy_def, VariationalAnalysis.extendedIndicatorCost_of_notMem hq']
  have hgrad : HasGradientAt
      (fun γ' ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) (simplexNegentropy 𝒜) γ').toReal)
      (simplexSoftmax 𝒜 γ) γ := by
    convert hasGradientAt_simplexLogPartition h𝒜 γ with γ'
    rw [fenchelConjugate_simplexNegentropy h𝒜, EReal.toReal_coe]
  have hq_top : simplexNegentropy 𝒜 q ≠ ⊤ := by
    rw [simplexNegentropy_def]
    exact VariationalAnalysis.extendedIndicatorCost_ne_top_iff.mpr hq_mem
  have hsub_iff : γ ∈ subdifferential (innerₗ (EuclideanSpace ℝ 𝒜)) (simplexNegentropy 𝒜) q ↔
      q = simplexSoftmax 𝒜 γ := by
    rw [← fenchelYoungLoss_eq_zero_iff_mem_subdifferential,
      fenchelYoungLoss_eq_zero_iff_isMaxOn (hΓ0.ne_bot q) hq_top]
    refine ⟨fun hmax ↦ ((unique_maximizer_eq_gradient_fenchelConjugate hΓ0 hsupp hgrad).2 q).mp
      ⟨hmax.of_subset (subset_univ _), hq_mem⟩, fun hq_eq ↦ ?_⟩
    have hmax_s := (((unique_maximizer_eq_gradient_fenchelConjugate hΓ0 hsupp hgrad).2 q).mpr
      hq_eq).1
    rw [isMaxOn_univ_iff]
    intro q'
    by_cases hq' : q' ∈ Convex.probSimplex 𝒜
    · exact hmax_s hq'
    · rw [hsupp q' hq', EReal.sub_top]; exact bot_le
  rw [hsub_iff]
  refine ⟨fun hq_eq ↦ ⟨simplexLogPartition 𝒜 γ, fun a ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hlog := congrArg Real.log (hq_eq.symm ▸ simplexSoftmax_apply 𝒜 γ a)
    rw [Real.log_exp] at hlog; linarith
  · ext a
    rw [simplexSoftmax_eq_finset_softmax, show (fun b : 𝒜 ↦ γ b) =
        fun b : 𝒜 ↦ Real.log (q b) + c from funext hc,
      Finset.softmax_add_const, Finset.softmax_apply, Real.exp_log (hq_pos a),
      show (∑ b : 𝒜, Real.exp (Real.log (q b))) = ∑ b : 𝒜, q b from
        Finset.sum_congr rfl fun b _ ↦ Real.exp_log (hq_pos b),
      (Convex.mem_probSimplex_iff.mp hq_mem).2, div_one]

/-- When `effectiveActionFinset 𝒜 γ` is nonempty, `extendedGradNegentropyConj 𝒜 γ` belongs to
`Convex.probSimplex 𝒜`. -/
theorem extendedGradNegentropyConj_mem_probSimplex {𝒜 : Finset E} {γ : 𝒜 → EReal}
    (hne : (effectiveActionFinset 𝒜 γ).Nonempty) :
    extendedGradNegentropyConj 𝒜 γ ∈ Convex.probSimplex 𝒜 := by
  have hsoft := Convex.mem_probSimplex_iff.mp
    (simplexSoftmax_mem_probSimplex hne (restrictScoreToSupport 𝒜 γ))
  rw [Convex.mem_probSimplex_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · by_cases ha : (a : E) ∈ effectiveActionFinset 𝒜 γ
    · rw [extendedGradNegentropyConj_apply_of_mem ha]; exact hsoft.1 ⟨a.1, ha⟩
    · rw [extendedGradNegentropyConj_apply_of_notMem ha]
  · rw [← sum_subtype_of_mem_finset (fun _ hx ↦ (mem_effectiveActionFinset_iff.mp hx).1)
      (fun a ↦ extendedGradNegentropyConj 𝒜 γ a)
      (fun _ ha ↦ extendedGradNegentropyConj_apply_of_notMem ha), ← hsoft.2]
    exact Finset.sum_congr rfl fun b _ ↦ extendedGradNegentropyConj_apply_of_mem b.2

/-- **Weighted-log evaluation of `extendedGradNegentropyConj`**: if nonnegative weights
`w : 𝒜 → ℝ` with at least one positive entry satisfy `γ a = ⊥` when `w a = 0` and
`γ a = c + log (w a)` when `0 < w a`, then `extendedGradNegentropyConj 𝒜 γ` belongs to
`Convex.probSimplex 𝒜` and equals `w a / ∑ b, w b` at every `a : 𝒜`. -/
theorem extendedGradNegentropyConj_eq_div_sum_of_log {𝒜 : Finset E} {w : 𝒜 → ℝ} {γ : 𝒜 → EReal}
    {c : ℝ} (hw_nonneg : ∀ a : 𝒜, 0 ≤ w a) (hw_pos : ∃ a : 𝒜, 0 < w a)
    (hbot : ∀ a : 𝒜, w a = 0 → γ a = ⊥)
    (hlog : ∀ a : 𝒜, 0 < w a → γ a = ((c + Real.log (w a) : ℝ) : EReal)) :
    0 < ∑ b : 𝒜, w b ∧
      extendedGradNegentropyConj 𝒜 γ ∈ Convex.probSimplex 𝒜 ∧
      ∀ a : 𝒜, extendedGradNegentropyConj 𝒜 γ a = w a / ∑ b : 𝒜, w b := by
  have hmem_iff (a : 𝒜) : (a : E) ∈ effectiveActionFinset 𝒜 γ ↔ 0 < w a := by
    rw [mem_effectiveActionFinset_iff]
    refine ⟨fun ⟨_, hlt⟩ ↦ (hw_nonneg a).eq_or_lt.resolve_left fun h0 ↦ ?_, fun hp ↦ ⟨a.2, ?_⟩⟩
    · rw [hbot a h0.symm] at hlt; exact lt_irrefl ⊥ hlt
    · rw [hlog a hp]; exact EReal.bot_lt_coe _
  rcases hw_pos with ⟨a₀, ha₀_pos⟩
  have hsum_pos : 0 < ∑ b : 𝒜, w b :=
    lt_of_lt_of_le ha₀_pos (Finset.single_le_sum (fun b _ ↦ hw_nonneg b) (Finset.mem_univ a₀))
  have hsum_eq : ∑ b : effectiveActionFinset 𝒜 γ,
      w ⟨b.1, (mem_effectiveActionFinset_iff.mp b.2).1⟩ = ∑ b : 𝒜, w b :=
    sum_subtype_of_mem_finset (fun _ hx ↦ (mem_effectiveActionFinset_iff.mp hx).1) w
      fun b hb ↦ by linarith [hw_nonneg b, (hmem_iff b).not.mp hb]
  refine ⟨hsum_pos, extendedGradNegentropyConj_mem_probSimplex ⟨a₀.1, (hmem_iff a₀).mpr ha₀_pos⟩,
    fun a ↦ ?_⟩
  by_cases ha : (a : E) ∈ effectiveActionFinset 𝒜 γ
  · rw [extendedGradNegentropyConj_apply_of_mem ha, simplexSoftmax_eq_finset_softmax]
    have hres : (fun b : effectiveActionFinset 𝒜 γ ↦ restrictScoreToSupport 𝒜 γ b) =
        fun b ↦ Real.log (w ⟨b.1, (mem_effectiveActionFinset_iff.mp b.2).1⟩) + c := by
      ext b
      have hb_pos := (hmem_iff ⟨b.1, (mem_effectiveActionFinset_iff.mp b.2).1⟩).mp b.2
      rw [restrictScoreToSupport_apply, hlog _ hb_pos, EReal.toReal_coe, add_comm]
    rw [hres, Finset.softmax_add_const, Finset.softmax_apply, Real.exp_log ((hmem_iff a).mp ha),
      show (∑ b : effectiveActionFinset 𝒜 γ,
          Real.exp (Real.log (w ⟨b.1, (mem_effectiveActionFinset_iff.mp b.2).1⟩))) =
        ∑ b : effectiveActionFinset 𝒜 γ, w ⟨b.1, (mem_effectiveActionFinset_iff.mp b.2).1⟩ from
        Finset.sum_congr rfl fun b _ ↦
          Real.exp_log ((hmem_iff ⟨b.1, (mem_effectiveActionFinset_iff.mp b.2).1⟩).mp b.2),
      hsum_eq]
  · have hwa : w a = 0 := by linarith [hw_nonneg a, (hmem_iff a).not.mp ha]
    rw [extendedGradNegentropyConj_apply_of_notMem ha, hwa, zero_div]

/-- On finite real score vectors, `extendedGradNegentropyConj` coincides with `simplexSoftmax`. -/
theorem extendedGradNegentropyConj_coe (𝒜 : Finset E) (γ : EuclideanSpace ℝ 𝒜) :
    extendedGradNegentropyConj 𝒜 (fun a ↦ (γ a : EReal)) = simplexSoftmax 𝒜 γ := by
  ext a
  have ha : (a : E) ∈ effectiveActionFinset 𝒜 (fun b ↦ (γ b : EReal)) :=
    mem_effectiveActionFinset_iff.mpr ⟨a.2, EReal.bot_lt_coe _⟩
  rw [extendedGradNegentropyConj_apply_of_mem ha, simplexSoftmax_eq_finset_softmax,
    simplexSoftmax_eq_finset_softmax, Finset.softmax_apply, Finset.softmax_apply,
    restrictScoreToSupport_apply, EReal.toReal_coe]
  congr 1
  have heq := sum_subtype_of_mem_finset
    (ℬ := effectiveActionFinset 𝒜 (fun d ↦ (γ d : EReal)))
    (fun _ hx ↦ (mem_effectiveActionFinset_iff.mp hx).1) (fun d ↦ Real.exp (γ d))
    (fun d hd ↦ absurd (mem_effectiveActionFinset_iff.mpr ⟨d.2, EReal.bot_lt_coe _⟩) hd)
  exact (Finset.sum_congr rfl fun b _ ↦ by
    rw [restrictScoreToSupport_apply, EReal.toReal_coe]).trans heq

private lemma restrictDistToSupport_mem_probSimplexInt {𝒜 : Finset E} {q : EuclideanSpace ℝ 𝒜}
    (hq : q ∈ Convex.probSimplex 𝒜) :
    restrictDistToSupport 𝒜 q ∈ Convex.probSimplexInt (supportActionFinset 𝒜 q) := by
  have hq' := Convex.mem_probSimplex_iff.mp hq
  have hpos (b : supportActionFinset 𝒜 q) : 0 < restrictDistToSupport 𝒜 q b := by
    rw [restrictDistToSupport_apply]; exact (mem_supportActionFinset_iff.mp b.2).2
  refine Convex.mem_probSimplexInt_iff.mpr
    ⟨Convex.mem_probSimplex_iff.mpr ⟨fun b ↦ (hpos b).le, ?_⟩, hpos⟩
  have hsum := sum_subtype_of_mem_finset (ℬ := supportActionFinset 𝒜 q)
    (fun _ hx ↦ (mem_supportActionFinset_iff.mp hx).1) (fun a ↦ q a)
    (fun a ha ↦ by
      have hnot : ¬ 0 < q a := fun hp ↦ ha (mem_supportActionFinset_iff.mpr ⟨a.2, hp⟩)
      linarith [hq'.1 a])
  exact (Finset.sum_congr rfl fun b _ ↦ restrictDistToSupport_apply 𝒜 q b).trans
    (hsum.trans hq'.2)

/-- **Boundary-extended subdifferential characterization**: for $q \in \Delta^{\mathcal{A}}$,
$\gamma \in \partial \Omega_\Delta(q)$ (`extendedSubdiffNegentropy 𝒜 q`) if and only if
$\gamma_a = -\infty$ whenever $q_a = 0$ and $\gamma_a = \log q_a + c$ on $\{a \mid q_a > 0\}$ for
some constant $c \in \mathbb{R}$. -/
theorem mem_extendedSubdiffNegentropy_iff_exists_const {𝒜 : Finset E} {q : EuclideanSpace ℝ 𝒜}
    (hq : q ∈ Convex.probSimplex 𝒜) {γ : 𝒜 → EReal} :
    γ ∈ extendedSubdiffNegentropy 𝒜 q ↔
      (∀ a : 𝒜, q a = 0 → γ a = ⊥) ∧
        ∃ c : ℝ, ∀ a : 𝒜, 0 < q a → γ a = ((Real.log (q a) + c : ℝ) : EReal) := by
  have hq' := Convex.mem_probSimplex_iff.mp hq
  have hsupp_iff (a : 𝒜) : (a : E) ∈ supportActionFinset 𝒜 q ↔ 0 < q a :=
    ⟨fun ha ↦ (mem_supportActionFinset_iff.mp ha).2,
      fun hp ↦ mem_supportActionFinset_iff.mpr ⟨a.2, hp⟩⟩
  have hnot_iff (a : 𝒜) : (a : E) ∉ supportActionFinset 𝒜 q ↔ q a = 0 := by
    rw [hsupp_iff]; exact ⟨fun hnot ↦ by linarith [hq'.1 a], fun h0 hp ↦ by linarith⟩
  have hqHat := restrictDistToSupport_mem_probSimplexInt hq
  rw [mem_extendedSubdiffNegentropy_iff]
  refine ⟨fun ⟨hbot, γHat, hγHat_sub, hγHat_eq⟩ ↦
      ⟨fun a h0 ↦ hbot a ((hnot_iff a).mpr h0), ?_⟩,
    fun ⟨hbot, c, hc⟩ ↦ ⟨fun a hnot ↦ hbot a ((hnot_iff a).mp hnot), ?_⟩⟩
  · obtain ⟨c, hc⟩ := (mem_subdifferential_simplexNegentropy_iff_exists_const hqHat).mp hγHat_sub
    refine ⟨c, fun a hp ↦ ?_⟩
    have ha := (hsupp_iff a).mpr hp
    rw [hγHat_eq a ha, hc ⟨a.1, ha⟩, restrictDistToSupport_apply]
  · refine ⟨WithLp.toLp 2 (fun b ↦ Real.log (restrictDistToSupport 𝒜 q b) + c),
      (mem_subdifferential_simplexNegentropy_iff_exists_const hqHat).mpr ⟨c, fun _ ↦ rfl⟩,
      fun a ha ↦ ?_⟩
    rw [hc a ((hsupp_iff a).mp ha)]
    simp [restrictDistToSupport_apply]

/-- For every $q \in \Delta^{\mathcal{A}}$, `extendedSubdiffNegentropy 𝒜 q` is nonempty. -/
theorem extendedSubdiffNegentropy_nonempty {𝒜 : Finset E} {q : EuclideanSpace ℝ 𝒜}
    (hq : q ∈ Convex.probSimplex 𝒜) :
    (extendedSubdiffNegentropy 𝒜 q).Nonempty := by
  classical
  refine ⟨fun a ↦ if 0 < q a then ((Real.log (q a) : ℝ) : EReal) else ⊥, ?_⟩
  rw [mem_extendedSubdiffNegentropy_iff_exists_const hq]
  exact ⟨fun a h0 ↦ by simp [h0], 0, fun a hp ↦ by simp [hp]⟩

/-- Applying `extendedGradNegentropyConj 𝒜` to any $\gamma \in \partial \Omega_\Delta(q)$
(`extendedSubdiffNegentropy 𝒜 q`) recovers $q \in \Delta^{\mathcal{A}}$. -/
theorem extendedGradNegentropyConj_eq_of_mem_extendedSubdiffNegentropy {𝒜 : Finset E}
    {q : EuclideanSpace ℝ 𝒜} (hq : q ∈ Convex.probSimplex 𝒜) {γ : 𝒜 → EReal}
    (hγ : γ ∈ extendedSubdiffNegentropy 𝒜 q) :
    extendedGradNegentropyConj 𝒜 γ = q := by
  have hq' := Convex.mem_probSimplex_iff.mp hq
  obtain ⟨hbot, c, hc⟩ := (mem_extendedSubdiffNegentropy_iff_exists_const hq).mp hγ
  have hdiv := (extendedGradNegentropyConj_eq_div_sum_of_log hq'.1
    (exists_pos_of_mem_probSimplex hq) hbot (fun a hp ↦ by rw [hc a hp, add_comm])).2.2
  ext a
  rw [hdiv a, hq'.2, div_one]

end NegentropyAndBoundary

end Papers.arxiv_2505_19053
