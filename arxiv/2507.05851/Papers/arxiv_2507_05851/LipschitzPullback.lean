module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gol'dshtein, Yaroslav Kopylov,
   Roman Panenko, "Some Poincaré--Sobolev inequalities for differential forms",
   arXiv:2507.05851v1, https://arxiv.org/abs/2507.05851. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FormSobolev.Pointwise
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sets.Opens

import PaperLib.Analysis.Sobolev.FormSobolev.Mollification
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Calculus.DifferentialForm.Pullback
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Pullback of Differential Forms by Lipschitz Maps and Right-Inverse Transfer

Formalization of Section 3 (`GKP2025.tex`, lines 654–987) of Gol'dshtein, Kopylov, and Panenko,
*Some Poincaré--Sobolev inequalities for differential forms*, `arXiv:2507.05851v1`:

1. **Pointwise pullback and Lemma 3.1 (L656–754)**: `linearPullback`, `pullbackForm`, the
   orthonormal-basis Jacobian minor expansion `pullbackForm_apply_basis`, the pointwise bound
   `norm_pullbackForm_le_of_norm_fderiv_le`, and the a.e. Rademacher bound
   `norm_pullbackForm_ae_le`.
2. **Measure pushforward bound**: `volume_image_le_pow_mul_of_lipschitzOnWith` and
   `map_restrict_le_pow_smul_of_biLipschitz` via normalized Euclidean Hausdorff measure.
3. **Lemma 3.2 (L782–884), Corollary 3.1 (L901–906), and functoriality**: `pullbackLp`,
   `opNorm_pullbackLp_le`, `opNorm_pullbackLp_inv_le`, `opNorm_pullbackLp_biLipschitz_le`,
   `pullbackLp_comp_inv`, and `pullbackLp_inv_comp`.
4. **Distributional commutation**: `hasDistributionalExtDerivOn_pullbackForm` and
   `hasDistributionalExtDerivOn_pullbackLp` (`d(β^* θ) = β^*(dθ)`), proved under standard Lean
   axioms by double Friedrichs mollification, plus `pullbackLp_mem_exactFormLp`,
   `pullbackLp_mem_closedFormLp`, and `pullbackExactLp`.
5. **Theorem 3.1 (`GKP2025.tex:908–987`)**: `transferRightInverse`,
   `transferRightInverseCLM`, `exists_rightInverse_of_biLipschitz`,
   `exists_rightInverseCLM_of_biLipschitz`, and the `1 ≤ k ≤ n` wrappers
   `transferRightInverseOfOneLe`, `norm_transferRightInverseOfOneLe_le`, and
   `exists_rightInverse_of_biLipschitz_of_one_le`.

## Source correspondence

* `GKP2025.tex`, Section 3 (L654–987):
  minor formula (L704–706), Lemma 3.1 (L710–754), diagram Eq. (4) (L775–780),
  Lemma 3.2 (L782–884), Corollary 3.1 (L901–906), Theorem 3.1 (L908–987).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05851

open ContinuousLinearMap Filter FormSobolev MeasureTheory Metric Module Set TauCeti
  TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Pointwise Pullback and Lemma 3.1 -/

section PointwisePullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fiberwise pullback of an exterior `k`-vector `α ∈ ⋀^k E` along `L : E →L[ℝ] E`,
transported across `TauCeti.alternatingFormEquiv`. -/
@[expose, nolint defsWithUnderscore]
def linearPullback (k : ℕ) (L : E →L[ℝ] E) (α : ⋀[ℝ]^k E) : ⋀[ℝ]^k E :=
  (alternatingFormEquiv E k).symm ((alternatingFormEquiv E k α).compContinuousLinearMap L)

@[simp] theorem alternatingFormEquiv_linearPullback (k : ℕ) (L : E →L[ℝ] E) (α : ⋀[ℝ]^k E) :
    alternatingFormEquiv E k (linearPullback k L α) =
      (alternatingFormEquiv E k α).compContinuousLinearMap L :=
  (alternatingFormEquiv E k).apply_symm_apply _

@[simp] theorem linearPullback_zero (k : ℕ) (L : E →L[ℝ] E) :
    linearPullback k L (0 : ⋀[ℝ]^k E) = 0 :=
  (alternatingFormEquiv E k).injective (by ext v; simp)

theorem linearPullback_add (k : ℕ) (L : E →L[ℝ] E) (α β : ⋀[ℝ]^k E) :
    linearPullback k L (α + β) = linearPullback k L α + linearPullback k L β :=
  (alternatingFormEquiv E k).injective (by ext v; simp)

theorem linearPullback_sub (k : ℕ) (L : E →L[ℝ] E) (α β : ⋀[ℝ]^k E) :
    linearPullback k L (α - β) = linearPullback k L α - linearPullback k L β :=
  (alternatingFormEquiv E k).injective (by ext v; simp)

theorem linearPullback_smul (k : ℕ) (L : E →L[ℝ] E) (c : ℝ) (α : ⋀[ℝ]^k E) :
    linearPullback k L (c • α) = c • linearPullback k L α :=
  (alternatingFormEquiv E k).injective (by ext v; simp)

@[simp] theorem linearPullback_id (k : ℕ) (α : ⋀[ℝ]^k E) :
    linearPullback k (ContinuousLinearMap.id ℝ E) α = α :=
  (alternatingFormEquiv E k).injective (by ext v; simp)

theorem linearPullback_comp (k : ℕ) (L₁ L₂ : E →L[ℝ] E) (α : ⋀[ℝ]^k E) :
    linearPullback k L₁ (linearPullback k L₂ α) = linearPullback k (L₂.comp L₁) α :=
  (alternatingFormEquiv E k).injective (by ext v; simp [Function.comp_def])

/-- Pointwise pullback `φ^* ω` of a differential `k`-form `ω : E → ⋀^k E` along `φ : E → E`,
defined via `fderiv ℝ φ x` (matching the classical derivative a.e. by Rademacher's theorem). -/
@[expose, nolint defsWithUnderscore]
def pullbackForm (k : ℕ) (φ : E → E) (ω : E → ⋀[ℝ]^k E) (x : E) : ⋀[ℝ]^k E :=
  (alternatingFormEquiv E k).symm
    ((alternatingFormEquiv E k (ω (φ x))).compContinuousLinearMap (fderiv ℝ φ x))

theorem pullbackForm_apply_eq_linearPullback (k : ℕ) (φ : E → E) (ω : E → ⋀[ℝ]^k E) (x : E) :
    pullbackForm k φ ω x = linearPullback k (fderiv ℝ φ x) (ω (φ x)) := rfl

@[simp] theorem pullbackForm_zero (k : ℕ) (φ : E → E) (x : E) :
    pullbackForm k φ (0 : E → ⋀[ℝ]^k E) x = 0 := linearPullback_zero k (fderiv ℝ φ x)

theorem pullbackForm_add (k : ℕ) (φ : E → E) (ω₁ ω₂ : E → ⋀[ℝ]^k E) (x : E) :
    pullbackForm k φ (ω₁ + ω₂) x = pullbackForm k φ ω₁ x + pullbackForm k φ ω₂ x :=
  linearPullback_add k (fderiv ℝ φ x) (ω₁ (φ x)) (ω₂ (φ x))

theorem pullbackForm_sub (k : ℕ) (φ : E → E) (ω₁ ω₂ : E → ⋀[ℝ]^k E) (x : E) :
    pullbackForm k φ (ω₁ - ω₂) x = pullbackForm k φ ω₁ x - pullbackForm k φ ω₂ x :=
  linearPullback_sub k (fderiv ℝ φ x) (ω₁ (φ x)) (ω₂ (φ x))

theorem pullbackForm_smul (k : ℕ) (φ : E → E) (c : ℝ) (ω : E → ⋀[ℝ]^k E) (x : E) :
    pullbackForm k φ (c • ω) x = c • pullbackForm k φ ω x :=
  linearPullback_smul k (fderiv ℝ φ x) c (ω (φ x))

private lemma orthonormalBasis_exteriorPower_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (J : Set.powersetCard ι k) :
    b.exteriorPower k J = exteriorPower.ιMulti ℝ k (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J) := by
  rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]

/-- Orthonormal-basis Jacobian minor expansion for fiberwise pullback `linearPullback`. -/
theorem linearPullback_apply_basis {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) {k : ℕ} (L : E →L[ℝ] E) (α : ⋀[ℝ]^k E) (I : Fin k → ι) :
    alternatingFormEquiv E k (linearPullback k L α) (b ∘ I) =
      ∑ J : Set.powersetCard ι k,
        alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J) *
          (Matrix.of fun a b' : Fin k ↦
            ⟪b (Set.powersetCard.ofFinEmbEquiv.symm J a), L (b (I b'))⟫_ℝ).det := by
  rw [alternatingFormEquiv_linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    alternatingFormEquiv_apply, ← (b.exteriorPower k).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [orthonormalBasis_exteriorPower_eq b k J, ← alternatingFormEquiv_apply α,
    exteriorPower.inner_ιMulti_ιMulti, ← Matrix.det_transpose]
  congr 2

/-- Coordinate minor expansion of `pullbackForm` in an orthonormal basis
(`GKP2025.tex`, L704–706). -/
theorem pullbackForm_apply_basis {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) {k : ℕ} (φ : E → E) (ω : E → ⋀[ℝ]^k E) (x : E)
    (I : Fin k → ι) :
    alternatingFormEquiv E k (pullbackForm k φ ω x) (b ∘ I) =
      ∑ J : Set.powersetCard ι k,
        alternatingFormEquiv E k (ω (φ x)) (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J) *
          (Matrix.of fun a b' : Fin k ↦
            ⟪b (Set.powersetCard.ofFinEmbEquiv.symm J a), fderiv ℝ φ x (b (I b'))⟫_ℝ).det :=
  linearPullback_apply_basis b (fderiv ℝ φ x) (ω (φ x)) I

private lemma contDiff_linearPullback (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (E →L[ℝ] E) × ⋀[ℝ]^k E ↦ linearPullback k p.1 p.2) := by
  let b := stdOrthonormalBasis ℝ E
  let B := b.exteriorPower k
  have hrepr : (fun p : (E →L[ℝ] E) × ⋀[ℝ]^k E ↦ linearPullback k p.1 p.2) =
      fun p ↦ ∑ I : Set.powersetCard (Fin (Module.finrank ℝ E)) k,
        (alternatingFormEquiv E k (linearPullback k p.1 p.2)
          (b ∘ Set.powersetCard.ofFinEmbEquiv.symm I)) • B I := funext fun p ↦ by
    conv_lhs => rw [← B.sum_repr' (linearPullback k p.1 p.2)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [real_inner_comm, orthonormalBasis_exteriorPower_eq b k I, ← alternatingFormEquiv_apply]
  rw [hrepr]
  refine ContDiff.sum fun I _ ↦ ?_
  have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun p : (E →L[ℝ] E) × ⋀[ℝ]^k E ↦
      alternatingFormEquiv E k (linearPullback k p.1 p.2)
        (b ∘ Set.powersetCard.ofFinEmbEquiv.symm I)) := by
    simp_rw [linearPullback_apply_basis b]
    refine ContDiff.sum fun J _ ↦ ContDiff.mul ?_ ?_
    · have heq : (fun α : ⋀[ℝ]^k E ↦ alternatingFormEquiv E k α
          (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J)) =
          ⇑(innerSL ℝ (exteriorPower.ιMulti ℝ k
            (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J))) :=
        funext fun α ↦ by rw [alternatingFormEquiv_apply, real_inner_comm]; rfl
      exact (heq ▸ (innerSL ℝ (exteriorPower.ιMulti ℝ k
        (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J))).contDiff).comp contDiff_snd
    · simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const ?_
      refine contDiff_prod fun a _ ↦ ?_
      exact ((innerSL ℝ (b (Set.powersetCard.ofFinEmbEquiv.symm J (σ a)))).comp
        (ContinuousLinearMap.apply ℝ E
          (b (Set.powersetCard.ofFinEmbEquiv.symm I a)))).contDiff.comp contDiff_fst
  exact hcoeff.smul contDiff_const

private lemma continuous_linearPullback (k : ℕ) :
    Continuous (fun p : (E →L[ℝ] E) × ⋀[ℝ]^k E ↦ linearPullback k p.1 p.2) :=
  (contDiff_linearPullback k).continuous

private lemma abs_det_le_factorial_mul_pow {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) {C : ℝ}
    (hM : ∀ a b : Fin k, |M a b| ≤ C) :
    |M.det| ≤ (k.factorial : ℝ) * C ^ k := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ a : Fin k, M (σ a) a|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ a : Fin k, M (σ a) a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), C ^ k := Finset.sum_le_sum fun σ _ ↦ by
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |(↑(Equiv.Perm.sign σ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ a : Fin k, |M (σ a) a| ≤ ∏ _a : Fin k, C := by gcongr with a _; exact hM (σ a) a
          _ = C ^ k := by simp
    _ = (k.factorial : ℝ) * C ^ k := by simp [Fintype.card_perm]

/-- **Lemma 3.1 (fiberwise bound)**: for any linear map `L : E →L[ℝ] E` with `‖L‖ ≤ C` and any
`α ∈ ⋀^k E`, `‖linearPullback k L α‖ ≤ (n! * C^k / (n - k)!) * ‖α‖`, proved by the Jacobian minor
and Cauchy–Schwarz estimate (`GKP2025.tex`, L722–754). -/
theorem norm_linearPullback_le (k : ℕ) (L : E →L[ℝ] E) {C : ℝ} (hL : ‖L‖ ≤ C) (α : ⋀[ℝ]^k E) :
    ‖linearPullback k L α‖ ≤
      ((Module.finrank ℝ E).factorial : ℝ) * C ^ k / ((Module.finrank ℝ E - k).factorial : ℝ) *
        ‖α‖ := by
  set n := Module.finrank ℝ E
  have hC : 0 ≤ C := (norm_nonneg L).trans hL
  rcases lt_or_ge n k with hk | hk
  · obtain rfl : α = 0 := exteriorPower_eq_zero_of_finrank_lt hk α; simp
  · let b := stdOrthonormalBasis ℝ E
    have hcard : Fintype.card (Set.powersetCard (Fin n) k) = n.choose k := by
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hnorm_sq : ∀ x : ⋀[ℝ]^k E, ‖x‖ ^ 2 = ∑ I : Set.powersetCard (Fin n) k,
        alternatingFormEquiv E k x (b ∘ Set.powersetCard.ofFinEmbEquiv.symm I) ^ 2 := fun x ↦ by
      rw [← alternatingFormNorm_alternatingFormEquiv k x,
        alternatingFormNorm_sq_eq_alternatingFormInner, alternatingFormInner_eq_sum b]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    have hentry : ∀ i j : Fin n, |⟪b j, L (b i)⟫_ℝ| ≤ C := fun i j ↦
      (abs_real_inner_le_norm _ _).trans <| by
        rw [b.orthonormal.1 j, one_mul]
        exact (L.le_opNorm (b i)).trans <| by rw [b.orthonormal.1 i, mul_one]; exact hL
    have hsq_coord : ∀ I : Set.powersetCard (Fin n) k,
        alternatingFormEquiv E k (linearPullback k L α)
            (b ∘ Set.powersetCard.ofFinEmbEquiv.symm I) ^ 2 ≤
          ((k.factorial : ℝ) * C ^ k) ^ 2 * (n.choose k : ℝ) * ‖α‖ ^ 2 := fun I ↦ by
      rw [linearPullback_apply_basis b L α]
      have habs : |∑ J : Set.powersetCard (Fin n) k,
            alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J) *
              (Matrix.of fun a b' : Fin k ↦
                ⟪b (Set.powersetCard.ofFinEmbEquiv.symm J a),
                  L (b (Set.powersetCard.ofFinEmbEquiv.symm I b'))⟫_ℝ).det| ≤
            ((k.factorial : ℝ) * C ^ k) * ∑ J : Set.powersetCard (Fin n) k,
              |alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J)| := by
        calc _ ≤ ∑ J : Set.powersetCard (Fin n) k,
                |alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J)| *
                  ((k.factorial : ℝ) * C ^ k) :=
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun J _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (abs_det_le_factorial_mul_pow _ fun _ _ ↦ hentry _ _) (abs_nonneg _)
          _ = _ := by rw [← Finset.sum_mul, mul_comm]
      have hcs : (∑ J : Set.powersetCard (Fin n) k,
            |alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J)|) ^ 2 ≤
            (n.choose k : ℝ) * ‖α‖ ^ 2 := by
        simpa only [Finset.card_univ, hcard, sq_abs, ← hnorm_sq α] using
          sq_sum_le_card_mul_sum_sq
            (s := (Finset.univ : Finset (Set.powersetCard (Fin n) k)))
            (f := fun J ↦ |alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J)|)
      calc _ = |∑ J : Set.powersetCard (Fin n) k,
              alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J) *
                (Matrix.of fun a b' : Fin k ↦
                  ⟪b (Set.powersetCard.ofFinEmbEquiv.symm J a),
                    L (b (Set.powersetCard.ofFinEmbEquiv.symm I b'))⟫_ℝ).det| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (((k.factorial : ℝ) * C ^ k) * ∑ J : Set.powersetCard (Fin n) k,
              |alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J)|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ((k.factorial : ℝ) * C ^ k) ^ 2 *
              (∑ J : Set.powersetCard (Fin n) k,
                |alternatingFormEquiv E k α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J)|) ^ 2 :=
            mul_pow _ _ 2
        _ ≤ ((k.factorial : ℝ) * C ^ k) ^ 2 * ((n.choose k : ℝ) * ‖α‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = _ := by ring
    have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) =
        (n.factorial : ℝ) / ((n - k).factorial : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hsq_total : ‖linearPullback k L α‖ ^ 2 ≤
        ((n.factorial : ℝ) * C ^ k / ((n - k).factorial : ℝ) * ‖α‖) ^ 2 := by
      rw [hnorm_sq (linearPullback k L α)]
      calc _ ≤ ∑ _I : Set.powersetCard (Fin n) k,
              ((k.factorial : ℝ) * C ^ k) ^ 2 * (n.choose k : ℝ) * ‖α‖ ^ 2 :=
            Finset.sum_le_sum fun I _ ↦ hsq_coord I
        _ = ((n.choose k : ℝ) * (k.factorial : ℝ) * C ^ k * ‖α‖) ^ 2 := by simp [hcard]; ring
        _ = _ := by rw [hfac, div_mul_eq_mul_div]
    exact (abs_le_of_sq_le_sq' hsq_total (by positivity)).2

/-- Pointwise pullback norm bound from an operator-norm bound on `fderiv ℝ φ x`. -/
theorem norm_pullbackForm_le_of_norm_fderiv_le (k : ℕ) (φ : E → E) (ω : E → ⋀[ℝ]^k E) (x : E)
    {C : ℝ} (hφ : ‖fderiv ℝ φ x‖ ≤ C) :
    ‖pullbackForm k φ ω x‖ ≤
      ((Module.finrank ℝ E).factorial : ℝ) * C ^ k / ((Module.finrank ℝ E - k).factorial : ℝ) *
        ‖ω (φ x)‖ :=
  norm_linearPullback_le k (fderiv ℝ φ x) hφ (ω (φ x))

/-- Rademacher differentiability a.e. on an open set `U` for a `C`-Lipschitz map. -/
theorem ae_differentiableAt_of_lipschitzOnWith [MeasurableSpace E] [BorelSpace E]
    {U : Opens E} {C : ℝ≥0} {φ : E → E} (hφ : LipschitzOnWith C φ U) :
    ∀ᵐ x ∂volume.restrict (U : Set E), DifferentiableAt ℝ φ x := by
  have hloc : LocallyLipschitzOn (U : Set E) φ := fun x hx ↦
    ⟨C, (U : Set E), nhdsWithin_le_nhds (U.isOpen.mem_nhds hx), hφ⟩
  exact (ae_restrict_iff' U.isOpen.measurableSet).mpr (hloc.ae_differentiableAt_of_mem U.isOpen)

/-- **Lemma 3.1 (`GKP2025.tex`, L710–754)**: for a `C`-Lipschitz map `φ` on an open set `U` and any
differential `k`-form `ω`, `‖(φ^* ω)(x)‖ ≤ (n! * C^k / (n - k)!) * ‖ω(φ(x))‖` holds a.e. on `U`. -/
theorem norm_pullbackForm_ae_le [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) {U : Opens E} {C : ℝ≥0} {φ : E → E} (hφ : LipschitzOnWith C φ U)
    (ω : E → ⋀[ℝ]^k E) :
    ∀ᵐ x ∂volume.restrict (U : Set E),
      ‖pullbackForm k φ ω x‖ ≤
        ((Module.finrank ℝ E).factorial : ℝ) * (C : ℝ) ^ k /
          ((Module.finrank ℝ E - k).factorial : ℝ) * ‖ω (φ x)‖ := by
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
    ae_differentiableAt_of_lipschitzOnWith hφ] with x hx _
  exact norm_pullbackForm_le_of_norm_fderiv_le k φ ω x
    (norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hφ)

end PointwisePullback

/-! ### 2. Measure Pushforward Bound for Lipschitz Maps -/

section MeasurePushforward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Volume distortion under a `C`-Lipschitz map on `V`: `volume (α '' s) ≤ C ^ n * volume s`. -/
theorem volume_image_le_pow_mul_of_lipschitzOnWith {V s : Set E} {C : ℝ≥0} {α : E → E}
    (hα : LipschitzOnWith C α V) (hs : s ⊆ V) :
    volume (α '' s) ≤ (C : ℝ≥0∞) ^ Module.finrank ℝ E * volume s := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact (hα.mono hs).euclideanHausdorffMeasure_image_le (Module.finrank ℝ E)

/-- Pushforward domination for mutually inverse maps `β : U → V`, `α : V → U` where `β` is
continuous on `U` and `α` is `C₁`-Lipschitz on `V`:
`(volume.restrict U).map β ≤ C₁ ^ n • volume.restrict V`. -/
theorem map_restrict_le_pow_smul_of_biLipschitz {U V : Opens E} {β α : E → E} {C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U)
    (hαβ : LeftInvOn α β U) (hβα : RightInvOn α β V)
    (hβ_cont : ContinuousOn β U) (hα : LipschitzOnWith C₁ α V) :
    (volume.restrict (U : Set E)).map β ≤
      ((C₁ : ℝ≥0∞) ^ Module.finrank ℝ E) • volume.restrict (V : Set E) := by
  refine Measure.le_intro fun s hs _ ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hβ_cont.aemeasurable U.isOpen.measurableSet) hs,
    Measure.restrict_apply' U.isOpen.measurableSet]
  have hset : β ⁻¹' s ∩ (U : Set E) = α '' (s ∩ (V : Set E)) := by
    ext x
    exact ⟨fun ⟨hxs, hxU⟩ ↦ ⟨β x, ⟨hxs, hβ_maps hxU⟩, hαβ hxU⟩,
      fun ⟨y, ⟨hys, hyV⟩, hy⟩ ↦ hy ▸ ⟨by simpa [hβα hyV] using hys, hα_maps hyV⟩⟩
  rw [hset, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  exact volume_image_le_pow_mul_of_lipschitzOnWith hα inter_subset_right

private lemma ae_comp_of_biLipschitz {U V : Opens E} {β α : E → E} {C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ_cont : ContinuousOn β U) (hα : LipschitzOnWith C₁ α V)
    {P : E → Prop} (hP : ∀ᵐ y ∂volume.restrict (V : Set E), P y) :
    ∀ᵐ x ∂volume.restrict (U : Set E), P (β x) :=
  ae_of_ae_map (hβ_cont.aemeasurable U.isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_pow_smul_of_biLipschitz hβ_maps hα_maps hαβ hβα hβ_cont hα) hP)

end MeasurePushforward

/-! ### 3. Lemma 3.2, Corollary 3.1, and Functoriality on `FormLp` -/

section LpPullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma aestronglyMeasurable_pullbackForm {U V : Opens E} {β α : E → E} {C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ_cont : ContinuousOn β U) (hα : LipschitzOnWith C₁ α V)
    {k : ℕ} {ω : E → ⋀[ℝ]^k E} (hω : AEStronglyMeasurable ω (volume.restrict (V : Set E))) :
    AEStronglyMeasurable (pullbackForm k β ω) (volume.restrict (U : Set E)) := by
  have hmap := map_restrict_le_pow_smul_of_biLipschitz hβ_maps hα_maps hαβ hβα hβ_cont hα
  exact (continuous_linearPullback k).comp_aestronglyMeasurable
    ((measurable_fderiv ℝ (f := β)).aestronglyMeasurable.prodMk
      ((hω.mono_ac (Measure.absolutelyContinuous_of_le_smul hmap)).comp_aemeasurable
        (hβ_cont.aemeasurable U.isOpen.measurableSet)))

private lemma coe_pow_rpow_eq_ofReal (C₁ : ℝ≥0) (n : ℕ) (p : ℝ≥0∞) :
    ((C₁ : ℝ≥0∞) ^ n) ^ (1 / p).toReal =
      ENNReal.ofReal ((C₁ : ℝ) ^ ((n : ℝ) * (p⁻¹).toReal)) := by
  rw [one_div]
  rcases eq_or_ne C₁ 0 with rfl | hC
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ENNReal.coe_zero, zero_pow hn]
      rcases eq_or_ne (p⁻¹).toReal 0 with hp0 | hp0
      · simp [hp0]
      · have hp_pos : 0 < (p⁻¹).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hp0.symm
        have hnp_pos : 0 < (n : ℝ) * (p⁻¹).toReal :=
          mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hp_pos
        rw [ENNReal.zero_rpow_of_pos hp_pos, NNReal.coe_zero, Real.zero_rpow hnp_pos.ne',
          ENNReal.ofReal_zero]
  · have hC_pos : (0 : ℝ) < (C₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC)
    rw [← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg hC_pos.le _),
      ← ENNReal.coe_rpow_of_ne_zero (pow_ne_zero n hC)]
    congr 1; apply NNReal.eq; push_cast
    rw [← Real.rpow_natCast (C₁ : ℝ) n, ← Real.rpow_mul hC_pos.le]

/-- `eLpNorm` estimate for `pullbackForm` under inverse Lipschitz maps. -/
theorem eLpNorm_pullbackForm_le {U V : Opens E} {β α : E → E} {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) {ω : E → ⋀[ℝ]^k E}
    (hω : AEStronglyMeasurable ω (volume.restrict (V : Set E))) :
    eLpNorm (pullbackForm k β ω) p (volume.restrict (U : Set E)) ≤
      ENNReal.ofReal (((Module.finrank ℝ E).factorial : ℝ) * (C : ℝ) ^ k *
        (C₁ : ℝ) ^ ((Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) /
        ((Module.finrank ℝ E - k).factorial : ℝ)) *
        eLpNorm ω p (volume.restrict (V : Set E)) := by
  set n := Module.finrank ℝ E
  set K : ℝ := (n.factorial : ℝ) * (C : ℝ) ^ k / ((n - k).factorial : ℝ)
  have hK : 0 ≤ K := by positivity
  have hmeas := aestronglyMeasurable_pullbackForm hβ_maps hα_maps hαβ hβα hβ.continuousOn hα hω
  have hmap := map_restrict_le_pow_smul_of_biLipschitz hβ_maps hα_maps hαβ hβα hβ.continuousOn hα
  have hae : ∀ᵐ x ∂volume.restrict (U : Set E),
      ‖pullbackForm k β ω x‖ₑ ≤ ENNReal.ofReal K * ‖(ω ∘ β) x‖ₑ :=
    (norm_pullbackForm_ae_le k hβ ω).mono fun _ hx ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK]; exact ENNReal.ofReal_le_ofReal hx
  calc eLpNorm (pullbackForm k β ω) p (volume.restrict (U : Set E))
      ≤ ENNReal.ofReal K * eLpNorm (ω ∘ β) p (volume.restrict (U : Set E)) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hmeas hae p
    _ ≤ ENNReal.ofReal K *
          (((C₁ : ℝ≥0∞) ^ n) ^ (1 / p).toReal * eLpNorm ω p (volume.restrict (V : Set E))) := by
        gcongr
        exact eLpNorm_comp_le_of_map_le_smul (hβ.continuousOn.aemeasurable U.isOpen.measurableSet)
          hmap p
    _ = _ := by
        rw [← mul_assoc, coe_pow_rpow_eq_ofReal, ← ENNReal.ofReal_mul hK]
        congr 2; dsimp only [K]; ring

private lemma exists_pullbackLp {U V : Opens E} {β α : E → E} {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ T : FormLp E V k p →L[ℝ] FormLp E U k p,
      (∀ ω : FormLp E V k p,
        ((T ω : FormLp E U k p) : E → ⋀[ℝ]^k E) =ᵐ[volume.restrict (U : Set E)]
          pullbackForm k β ω) ∧
      (∀ ω : FormLp E V k p,
        ‖T ω‖ ≤ ((Module.finrank ℝ E).factorial : ℝ) * (C : ℝ) ^ k *
          (C₁ : ℝ) ^ ((Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) /
          ((Module.finrank ℝ E - k).factorial : ℝ) * ‖ω‖) := by
  set M : ℝ := ((Module.finrank ℝ E).factorial : ℝ) * (C : ℝ) ^ k *
    (C₁ : ℝ) ^ ((Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) /
    ((Module.finrank ℝ E - k).factorial : ℝ)
  have hM : 0 ≤ M := by positivity
  have hmem : ∀ ω : FormLp E V k p, MemLp (pullbackForm k β ω) p (volume.restrict (U : Set E)) :=
    fun ω ↦ (eLpNorm_pullbackForm_le hβ_maps hα_maps hαβ hβα hβ hα k p
      (Lp.aestronglyMeasurable ω)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top ω))
  let L : FormLp E V k p →ₗ[ℝ] FormLp E U k p :=
    { toFun := fun ω ↦ (hmem ω).toLp (pullbackForm k β ω)
      map_add' := fun ω₁ ω₂ ↦ Lp.ext <| by
        filter_upwards [(hmem (ω₁ + ω₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem ω₁).toLp _) ((hmem ω₂).toLp _),
          (hmem ω₁).coeFn_toLp, (hmem ω₂).coeFn_toLp,
          ae_comp_of_biLipschitz hβ_maps hα_maps hαβ hβα hβ.continuousOn hα
            (Lp.coeFn_add ω₁ ω₂)] with x hx12 hxadd hx1 hx2 hω
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2, pullbackForm_apply_eq_linearPullback, hω,
          Pi.add_apply, linearPullback_add]; rfl
      map_smul' := fun c ω ↦ Lp.ext <| by
        filter_upwards [(hmem (c • ω)).coeFn_toLp, Lp.coeFn_smul c ((hmem ω).toLp _),
          (hmem ω).coeFn_toLp,
          ae_comp_of_biLipschitz hβ_maps hα_maps hαβ hβα hβ.continuousOn hα
            (Lp.coeFn_smul c ω)] with x hxc hxsmul hx hω
        rw [hxc, RingHom.id_apply, hxsmul, Pi.smul_apply, hx,
          pullbackForm_apply_eq_linearPullback, hω, Pi.smul_apply, linearPullback_smul]; rfl }
  have hbound : ∀ ω : FormLp E V k p, ‖L ω‖ ≤ M * ‖ω‖ := fun ω ↦ by
    change ‖(hmem ω).toLp (pullbackForm k β ω)‖ ≤ M * ‖ω‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem ω).coeFn_toLp,
      ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ω))
      (eLpNorm_pullbackForm_le hβ_maps hα_maps hαβ hβα hβ hα k p (Lp.aestronglyMeasurable ω))
  exact ⟨L.mkContinuous M hbound, fun ω ↦ (hmem ω).coeFn_toLp, hbound⟩

/-- **Lemma 3.2 (operator construction)**: bounded linear pullback operator
`β^* : FormLp E V k p →L[ℝ] FormLp E U k p` induced by inverse Lipschitz maps `β : U → V`,
`α : V → U` (`1 ≤ p ≤ ∞`). -/
@[nolint defsWithUnderscore]
def pullbackLp {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : FormLp E V k p →L[ℝ] FormLp E U k p :=
  (exists_pullbackLp hβ_maps hα_maps hαβ hβα hβ hα k p).choose

/-- Almost-everywhere representative of `pullbackLp` on `U`. -/
theorem coeFn_pullbackLp {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : FormLp E V k p) :
    ((pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p ω : FormLp E U k p) :
        E → ⋀[ℝ]^k E) =ᵐ[volume.restrict (U : Set E)] pullbackForm k β ω :=
  (exists_pullbackLp hβ_maps hα_maps hαβ hβα hβ hα k p).choose_spec.1 ω

/-- Pointwise `L^p` norm estimate for `pullbackLp` (`GKP2025.tex`, L850–852). -/
theorem norm_pullbackLp_le {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : FormLp E V k p) :
    ‖pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p ω‖ ≤
      ((Module.finrank ℝ E).factorial : ℝ) * (C : ℝ) ^ k *
        (C₁ : ℝ) ^ ((Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) /
        ((Module.finrank ℝ E - k).factorial : ℝ) * ‖ω‖ :=
  (exists_pullbackLp hβ_maps hα_maps hαβ hβα hβ hα k p).choose_spec.2 ω

/-- **Lemma 3.2 (`GKP2025.tex`, L782–792)**: operator norm bound for `β^*`:
`‖β^*‖ ≤ n! * C^k * C₁^(n / p) / (n - k)!` for all `1 ≤ p ≤ ∞`. -/
theorem opNorm_pullbackLp_le {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p‖ ≤
      ((Module.finrank ℝ E).factorial : ℝ) * (C : ℝ) ^ k *
        (C₁ : ℝ) ^ ((Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) /
        ((Module.finrank ℝ E - k).factorial : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_pullbackLp_le β α hβ_maps hα_maps hαβ hβα hβ hα k p)

/-- **Lemma 3.2 (`GKP2025.tex`, L798)**: symmetric operator norm bound for `α^*`:
`‖α^*‖ ≤ n! * C₁^k * C^(n / p) / (n - k)!` for all `1 ≤ p ≤ ∞`. -/
theorem opNorm_pullbackLp_inv_le {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖pullbackLp α β hα_maps hβ_maps hβα hαβ hα hβ k p‖ ≤
      ((Module.finrank ℝ E).factorial : ℝ) * (C₁ : ℝ) ^ k *
        (C : ℝ) ^ ((Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) /
        ((Module.finrank ℝ E - k).factorial : ℝ) :=
  opNorm_pullbackLp_le α β hα_maps hβ_maps hβα hαβ hα hβ k p

private lemma nnreal_pow_mul_rpow_eq_rpow_add (C : ℝ≥0) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (C : ℝ) ^ k * (C : ℝ) ^ r = (C : ℝ) ^ ((k : ℝ) + r) := by
  rcases eq_or_ne C 0 with rfl | hC
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      rw [NNReal.coe_zero, zero_pow hk, zero_mul, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_natCast (C : ℝ) k,
      ← Real.rpow_add (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC))]

/-- **Corollary 3.1 (general `1 ≤ p ≤ ∞`)**: for a `C`-bi-Lipschitz homeomorphism `β : U ↔ V : α`,
`‖β^*‖ ≤ n! * C^(k + n * (p⁻¹).toReal) / (n - k)!`. -/
theorem opNorm_pullbackLp_biLipschitz_le_general {U V : Opens E} (β α : E → E) {C : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p‖ ≤
      ((Module.finrank ℝ E).factorial : ℝ) *
        (C : ℝ) ^ ((k : ℝ) + (Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) /
        ((Module.finrank ℝ E - k).factorial : ℝ) := by
  have h := opNorm_pullbackLp_le β α hβ_maps hα_maps hαβ hβα hβ hα k p
  have hexp := nnreal_pow_mul_rpow_eq_rpow_add C k
    (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg :
      0 ≤ (Module.finrank ℝ E : ℝ) * (p⁻¹).toReal)
  rwa [mul_assoc ((Module.finrank ℝ E).factorial : ℝ), hexp] at h

/-- **Corollary 3.1 (`GKP2025.tex`, L901–906)**: for a `C`-bi-Lipschitz homeomorphism `β : U ↔ V`
and `1 ≤ p < ∞`, `‖β^*‖ ≤ n! * C^((p * k + n) / p) / (n - k)!`. -/
theorem opNorm_pullbackLp_biLipschitz_le {U V : Opens E} (β α : E → E) {C : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ‖pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p‖ ≤
      ((Module.finrank ℝ E).factorial : ℝ) *
        (C : ℝ) ^ ((p.toReal * (k : ℝ) + (Module.finrank ℝ E : ℝ)) / p.toReal) /
        ((Module.finrank ℝ E - k).factorial : ℝ) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  have hexp : (k : ℝ) + (Module.finrank ℝ E : ℝ) * (p⁻¹).toReal =
      (p.toReal * (k : ℝ) + (Module.finrank ℝ E : ℝ)) / p.toReal := by
    rw [ENNReal.toReal_inv]; field_simp [hp_pos.ne']
  simpa only [hexp] using
    opNorm_pullbackLp_biLipschitz_le_general β α hβ_maps hα_maps hαβ hβα hβ hα k p

/-- **Functoriality (Eq. (4), `GKP2025.tex:775–780`)**: `β^* (α^* ω) = ω` on `FormLp E U k p`. -/
theorem pullbackLp_comp_inv {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : FormLp E U k p) :
    pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p
      (pullbackLp α β hα_maps hβ_maps hβα hαβ hα hβ k p ω) = ω := by
  apply Lp.ext
  filter_upwards [coeFn_pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p
      (pullbackLp α β hα_maps hβ_maps hβα hαβ hα hβ k p ω),
    ae_comp_of_biLipschitz hβ_maps hα_maps hαβ hβα hβ.continuousOn hα
      (coeFn_pullbackLp α β hα_maps hβ_maps hβα hαβ hα hβ k p ω),
    ae_restrict_mem U.isOpen.measurableSet, ae_differentiableAt_of_lipschitzOnWith hβ,
    ae_comp_of_biLipschitz hβ_maps hα_maps hαβ hβα hβ.continuousOn hα
      (ae_differentiableAt_of_lipschitzOnWith hα)] with x hx1 hx2 hxU hdβ hdα
  rw [hx1, pullbackForm_apply_eq_linearPullback, hx2, pullbackForm_apply_eq_linearPullback,
    linearPullback_comp, hαβ hxU]
  have hid : HasFDerivAt (α ∘ β) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (U.isOpen.mem_nhds hxU) fun y hy ↦ hαβ hy)
  rw [(hdα.hasFDerivAt.comp x hdβ.hasFDerivAt).unique hid, linearPullback_id]

/-- Symmetric functoriality: `α^* (β^* η) = η` on `FormLp E V k p`. -/
theorem pullbackLp_inv_comp {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (η : FormLp E V k p) :
    pullbackLp α β hα_maps hβ_maps hβα hαβ hα hβ k p
      (pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p η) = η :=
  pullbackLp_comp_inv α β hα_maps hβ_maps hβα hαβ hα hβ k p η

end LpPullback

/-! ### 4. Distributional Commutation `d(β^* θ) = β^*(dθ)` -/

section DistributionalCommutation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_lipschitzWith_extension {U : Set E} {C : ℝ≥0} {β : E → E}
    (hβ : LipschitzOnWith C β U) :
    ∃ (C' : ℝ≥0) (β' : E → E), LipschitzWith C' β' ∧ EqOn β' β U := by
  let b := stdOrthonormalBasis ℝ E; set n := Module.finrank ℝ E
  have hcoord : ∀ i : Fin n, ∃ g : E → ℝ, LipschitzWith C g ∧
      EqOn g (fun x ↦ ⟪b i, β x⟫_ℝ) U := fun i ↦ by
    obtain ⟨g, hg, hgeq⟩ := (LipschitzOnWith.of_dist_le_mul (K := C) (s := U)
      (f := fun x ↦ ⟪b i, β x⟫_ℝ) fun x hx y hy ↦ by
        rw [Real.dist_eq, ← inner_sub_right]
        exact (abs_real_inner_le_norm _ _).trans <| by
          rw [b.orthonormal.1 i, one_mul, ← dist_eq_norm]
          exact hβ.dist_le_mul x hx y hy).extend_real
    exact ⟨g, hg, hgeq.symm⟩
  choose g hg_lip hg_eq using hcoord
  let β' : E → E := fun x ↦ ∑ i : Fin n, g i x • b i
  refine ⟨(n : ℝ≥0) * C, β', LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · rw [dist_eq_norm, show β' x - β' y = ∑ i : Fin n, (g i x - g i y) • b i from by
      simp [β', ← Finset.sum_sub_distrib, sub_smul]]
    calc ‖∑ i : Fin n, (g i x - g i y) • b i‖
        ≤ ∑ i : Fin n, ‖(g i x - g i y) • b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (C : ℝ) * dist x y := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
          exact (hg_lip i).dist_le_mul x y
      _ = ↑((n : ℝ≥0) * C) * dist x y := by simp [mul_assoc]
  · simp only [β']
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [hg_eq i hx]).trans (b.sum_repr' (β x))

private lemma locallyIntegrableOn_pullbackForm {U V : Opens E} {β α : E → E} {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    {k : ℕ} {θ : E → ⋀[ℝ]^k E} (hθ : LocallyIntegrableOn θ V volume) :
    LocallyIntegrableOn (pullbackForm k β θ) U volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
  intro K hKU hK
  have hβK_cpt : IsCompact (β '' K) := hK.image_of_continuousOn (hβ.continuousOn.mono hKU)
  obtain ⟨r, hr_pos, hr_sub⟩ := hβK_cpt.exists_cthickening_subset_open V.isOpen
    ((image_mono hKU).trans hβ_maps.image_subset)
  let W : Opens E := ⟨thickening r (β '' K), isOpen_thickening⟩
  have hW_sub : (W : Set E) ⊆ (V : Set E) := (thickening_subset_cthickening r _).trans hr_sub
  have hθW_int : IntegrableOn θ (W : Set E) volume :=
    (hθ.integrableOn_compact_subset hr_sub hβK_cpt.cthickening).mono_set
      (thickening_subset_cthickening r _)
  let U₀ : Opens E := ⟨(U : Set E) ∩ β ⁻¹' (W : Set E),
    hβ.continuousOn.isOpen_inter_preimage U.isOpen W.isOpen⟩
  have hU₀_sub : (U₀ : Set E) ⊆ (U : Set E) := inter_subset_left
  have hKU₀ : K ⊆ (U₀ : Set E) := fun x hx ↦
    ⟨hKU hx, self_subset_thickening hr_pos (β '' K) ⟨x, hx, rfl⟩⟩
  have hβ₀ : MapsTo β U₀ W := fun _ hx ↦ hx.2
  have hα₀ : MapsTo α W U₀ := fun y hy ↦ ⟨hα_maps (hW_sub hy), by simpa [hβα (hW_sub hy)] using hy⟩
  have hmem : MemLp (pullbackForm k β θ) 1 (volume.restrict (U₀ : Set E)) :=
    (eLpNorm_pullbackForm_le hβ₀ hα₀ (hαβ.mono hU₀_sub) (hβα.mono hW_sub)
      (hβ.mono hU₀_sub) (hα.mono hW_sub) k 1 hθW_int.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_one_iff_integrable.mpr hθW_int))
  exact IntegrableOn.mono_set (memLp_one_iff_integrable.mp hmem) hKU₀

private lemma locallyIntegrableOn_pullbackForm_of_continuous {U₀ : Opens E} {β : E → E} {C : ℝ≥0}
    (hβ : LipschitzOnWith C β U₀) {k : ℕ} {α : E → ⋀[ℝ]^k E} (hα : Continuous α) :
    LocallyIntegrableOn (pullbackForm k β α) U₀ volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff U₀.isOpen.isLocallyClosed]
  intro K' hK'U₀ hK'
  obtain ⟨M', hM'⟩ := (hK'.image_of_continuousOn
    (hβ.continuousOn.mono hK'U₀)).exists_bound_of_continuousOn hα.continuousOn
  refine Integrable.mono' (integrableOn_const (hs := hK'.measure_lt_top.ne) (C :=
    ((Module.finrank ℝ E).factorial : ℝ) * (C : ℝ) ^ k /
      ((Module.finrank ℝ E - k).factorial : ℝ) * max M' 0))
    ((continuous_linearPullback k).comp_aestronglyMeasurable
      ((measurable_fderiv ℝ (f := β)).aestronglyMeasurable.prodMk
        ((hα.comp_continuousOn (hβ.continuousOn.mono hK'U₀)).aestronglyMeasurable
          hK'.measurableSet))) ?_
  filter_upwards [ae_restrict_mem hK'.measurableSet] with x hx
  exact (norm_pullbackForm_le_of_norm_fderiv_le k β α x
    (norm_fderiv_le_of_lipschitzOn ℝ (U₀.isOpen.mem_nhds (hK'U₀ hx)) hβ)).trans
    (mul_le_mul_of_nonneg_left ((hM' (β x) ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (by positivity))

private lemma formCurrent_restrict_eq {j l : ℕ} (hjl : Module.finrank ℝ E = j + l)
    (o' : Orientation ℝ E (Fin (j + l))) {Ω₀ Ω : Opens E} (hsub : (Ω₀ : Set E) ⊆ (Ω : Set E))
    {f : E → ⋀[ℝ]^j E} (hf : LocallyIntegrableOn f Ω volume)
    (ψ₀ : 𝓓(Ω₀, E [⋀^Fin l]→L[ℝ] ℝ)) (ψ : 𝓓(Ω, E [⋀^Fin l]→L[ℝ] ℝ))
    (hψ : (ψ₀ : E → E [⋀^Fin l]→L[ℝ] ℝ) = (ψ : E → E [⋀^Fin l]→L[ℝ] ℝ)) :
    o'.formCurrent Ω₀ (alternatingFormEquiv E j ∘ f) ψ₀ =
      o'.formCurrent Ω (alternatingFormEquiv E j ∘ f) ψ := by
  let b : OrthonormalBasis (Fin (j + l)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hjl)
  have hf_haar : LocallyIntegrableOn (alternatingFormEquiv E j ∘ f) Ω b.toBasis.addHaar := by
    rw [b.addHaar_eq_volume]
    exact (alternatingFormEquiv E j).toContinuousLinearMap.locallyIntegrableOn_comp hf
  rw [Orientation.formCurrent_apply_eq_signBasis_mul o' Ω₀ b.toBasis (hf_haar.mono_set hsub),
    Orientation.formCurrent_apply_eq_signBasis_mul o' Ω b.toBasis hf_haar, hψ]

private lemma tendsto_formCurrent_of_tendsto_eLpNorm_one {j l : ℕ}
    (hdim : Module.finrank ℝ E = j + l) (o' : Orientation ℝ E (Fin (j + l)))
    (Ω : Opens E) (ψ : 𝓓(Ω, E [⋀^Fin l]→L[ℝ] ℝ))
    {αs : ℝ → E → ⋀[ℝ]^j E} {α : E → ⋀[ℝ]^j E}
    (hαs_loc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), LocallyIntegrableOn (αs ε) Ω volume)
    (hα_loc : LocallyIntegrableOn α Ω volume)
    (hlim : Tendsto (fun ε ↦ eLpNorm (αs ε - α) 1 (volume.restrict (Ω : Set E))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ o'.formCurrent Ω (alternatingFormEquiv E j ∘ αs ε) ψ) (𝓝[>] 0)
      (𝓝 (o'.formCurrent Ω (alternatingFormEquiv E j ∘ α) ψ)) := by
  let b : OrthonormalBasis (Fin (j + l)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let W : ⋀[ℝ]^j E →L[ℝ] (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.wedgeApplyCLM (⇑b.toBasis)).flip.comp
      (alternatingFormEquiv E j).toContinuousLinearMap
  let K : Set E := tsupport (ψ : E → E [⋀^Fin l]→L[ℝ] ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport.isCompact
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn ψ.continuous.continuousOn
  set M : ℝ := max M₀ 0
  have hW_le : ∀ (f : E → ⋀[ℝ]^j E) (x : E), ‖W (f x) (ψ x)‖ ≤ ‖W‖ * M * ‖f x‖ := fun f x ↦ by
    by_cases hx : x ∈ K
    · calc ‖W (f x) (ψ x)‖ ≤ ‖W‖ * ‖f x‖ * ‖ψ x‖ := W.le_opNorm₂ (f x) (ψ x)
        _ ≤ ‖W‖ * ‖f x‖ * M := by gcongr; exact (hM₀ x hx).trans (le_max_left _ _)
        _ = ‖W‖ * M * ‖f x‖ := by ring
    · simp only [image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]; positivity
  have hhaar : ∀ {f : E → ⋀[ℝ]^j E}, LocallyIntegrableOn f Ω volume →
      LocallyIntegrableOn (alternatingFormEquiv E j ∘ f) Ω b.toBasis.addHaar := fun hf ↦ by
    rw [b.addHaar_eq_volume]
    exact (alternatingFormEquiv E j).toContinuousLinearMap.locallyIntegrableOn_comp hf
  have hint_f : ∀ {f : E → ⋀[ℝ]^j E}, LocallyIntegrableOn f Ω volume →
      Integrable (fun x ↦ W (f x) (ψ x)) volume := fun {f} hf ↦ by
    have hK_int : IntegrableOn f K volume := hf.integrableOn_compact_subset ψ.tsupport_subset hK
    have hmeas : AEStronglyMeasurable (fun x ↦ W (f x) (ψ x)) volume := by
      have heq : (fun x ↦ W (f x) (ψ x)) = K.indicator (fun x ↦ W (f x) (ψ x)) := funext fun x ↦ by
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, map_zero]
      rw [heq, aestronglyMeasurable_indicator_iff hK.measurableSet]
      exact W.continuous₂.comp_aestronglyMeasurable
        (hK_int.aestronglyMeasurable.prodMk ψ.continuous.aestronglyMeasurable)
    refine ((integrable_indicator_iff hK.measurableSet).mpr
      (hK_int.norm.const_mul (‖W‖ * M))).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hW_le f x
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]
  have hlim_rhs : Tendsto (fun ε ↦ |(o'.signBasis b.toBasis : ℝ)| *
      (‖W‖ * M * (eLpNorm (αs ε - α) 1 (volume.restrict (Ω : Set E))).toReal)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε ↦ (eLpNorm (αs ε - α) 1 (volume.restrict (Ω : Set E))).toReal)
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simpa using (h0.const_mul (‖W‖ * M)).const_mul |(o'.signBasis b.toBasis : ℝ)|
  rw [← tendsto_sub_nhds_zero_iff]; refine squeeze_zero_norm' ?_ hlim_rhs
  filter_upwards [hαs_loc, hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with ε hlocε hfinε
  rw [Real.norm_eq_abs,
    Orientation.formCurrent_apply_eq_signBasis_mul o' Ω b.toBasis (hhaar hlocε),
    Orientation.formCurrent_apply_eq_signBasis_mul o' Ω b.toBasis (hhaar hα_loc),
    b.addHaar_eq_volume, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp_rw [Function.comp_apply, show ∀ (f : E → ⋀[ℝ]^j E) (x : E),
    ContinuousAlternatingMap.wedge (alternatingFormEquiv E j (f x)) (ψ x) b.toBasis =
      W (f x) (ψ x) from fun _ _ ↦ by simp [W]]
  rw [← integral_sub (hint_f hlocε) (hint_f hα_loc),
    show (fun x ↦ W (αs ε x) (ψ x) - W (α x) (ψ x)) =
      (Ω : Set E).indicator (fun x ↦ W ((αs ε - α) x) (ψ x)) from funext fun x ↦ by
        by_cases hx : x ∈ (Ω : Set E)
        · rw [indicator_of_mem hx, Pi.sub_apply, map_sub, sub_apply]
        · rw [indicator_of_notMem hx,
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm),
            map_zero, map_zero, sub_self],
    integral_indicator Ω.isOpen.measurableSet, ← Real.norm_eq_abs]
  have hdiff_m := hlocε.aestronglyMeasurable.sub hα_loc.aestronglyMeasurable
  calc ‖∫ x in (Ω : Set E), W ((αs ε - α) x) (ψ x)‖
      ≤ ∫ x in (Ω : Set E), ‖W ((αs ε - α) x) (ψ x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set E), ‖W‖ * M * ‖(αs ε - α) x‖ :=
        integral_mono_ae (((hint_f hlocε).sub (hint_f hα_loc)).integrableOn.congr_fun
          (fun _ _ ↦ by simp [Pi.sub_apply]) Ω.isOpen.measurableSet).norm
          ((memLp_one_iff_integrable.mp hfinε).norm.const_mul (‖W‖ * M))
          (ae_of_all _ fun x ↦ hW_le _ x)
    _ = ‖W‖ * M * ∫ x in (Ω : Set E), ‖(αs ε - α) x‖ := integral_const_mul _ _
    _ = ‖W‖ * M * (eLpNorm (αs ε - α) 1 (volume.restrict (Ω : Set E))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hdiff_m, ← integral_norm_eq_lintegral_eNorm hdiff_m]

private lemma tendsto_integral_wedge_pullbackForm {j l : ℕ}
    (W : ⋀[ℝ]^j E →L[ℝ] (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ)
    {K Kimg : Set E} (hK : IsCompact K) (hKimg : IsCompact Kimg)
    {βs : ℕ → E → E} {β : E → E} {C' : ℝ≥0}
    (hβs_sm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (βs i))
    (hβs_fd : ∀ i x, ‖fderiv ℝ (βs i) x‖ ≤ (C' : ℝ))
    (hβs_img : ∀ i, ∀ x ∈ K, βs i x ∈ Kimg)
    (hβs_pt : ∀ x ∈ K, Tendsto (fun i ↦ βs i x) atTop (𝓝 (β x)))
    (hβs_ae : ∀ᵐ x : E ∂volume, x ∈ K →
      Tendsto (fun i ↦ fderiv ℝ (βs i) x) atTop (𝓝 (fderiv ℝ β x)))
    {α : E → ⋀[ℝ]^j E} (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ} (hψ_cont : Continuous ψ) (hψ_supp : tsupport ψ ⊆ K) :
    Tendsto (fun i ↦ ∫ x : E, W (pullbackForm j (βs i) α x) (ψ x)) atTop
      (𝓝 (∫ x : E, W (pullbackForm j β α x) (ψ x))) := by
  obtain ⟨Mα, hMα⟩ := hKimg.exists_bound_of_continuousOn hα.continuous.continuousOn
  obtain ⟨Mψ, hMψ⟩ := hK.exists_bound_of_continuousOn hψ_cont.continuousOn
  set B : ℝ := ‖W‖ * (((Module.finrank ℝ E).factorial : ℝ) * (C' : ℝ) ^ j /
    ((Module.finrank ℝ E - j).factorial : ℝ) * max Mα 0) * max Mψ 0
  refine tendsto_integral_of_dominated_convergence (K.indicator fun _ ↦ B) ?_ ?_ ?_ ?_
  · intro i
    have hsm : Continuous (pullbackForm j (βs i) α) := (continuous_linearPullback j).comp
      (((hβs_sm i).fderiv_right (m := 1) (by simp)).continuous.prodMk
        (hα.continuous.comp (hβs_sm i).continuous))
    exact (W.continuous₂.comp (hsm.prodMk hψ_cont)).aestronglyMeasurable
  · exact (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const (hs := hK.measure_lt_top.ne))
  · intro i
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      calc ‖W (pullbackForm j (βs i) α x) (ψ x)‖
          ≤ ‖W‖ * ‖pullbackForm j (βs i) α x‖ * ‖ψ x‖ := W.le_opNorm₂ _ _
        _ ≤ B := by
            dsimp only [B]; gcongr
            · exact (norm_pullbackForm_le_of_norm_fderiv_le j (βs i) α x (hβs_fd i x)).trans
                (mul_le_mul_of_nonneg_left
                  ((hMα _ (hβs_img i x hx)).trans (le_max_left _ _)) (by positivity))
            · exact (hMψ x hx).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_supp hm), map_zero, norm_zero]
  · filter_upwards [hβs_ae] with x hfx
    by_cases hx : x ∈ K
    · have h3 : Tendsto (fun i ↦ pullbackForm j (βs i) α x) atTop (𝓝 (pullbackForm j β α x)) :=
        (continuous_linearPullback j).continuousAt.tendsto.comp
          ((hfx hx).prodMk_nhds (hα.continuous.continuousAt.tendsto.comp (hβs_pt x hx)))
      exact W.continuous₂.continuousAt.tendsto.comp (h3.prodMk_nhds tendsto_const_nhds)
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_supp hm)]

private lemma formCurrent_pullbackForm_smooth {n k m : ℕ} (hdim : Module.finrank ℝ E = n)
    (hm : k + 1 + m = n) (o : Orientation ℝ E (Fin n)) {U₀ W : Opens E} {β : E → E} {C : ℝ≥0}
    (hβ : LipschitzOnWith C β U₀) (hβ_maps : MapsTo β U₀ W)
    {θ : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E}
    (hθ_sm : ContDiff ℝ (⊤ : ℕ∞) θ) (hη_sm : ContDiff ℝ (⊤ : ℕ∞) η)
    (hd : ∀ y ∈ (W : Set E), (alternatingFormEquiv E (k + 1)).symm
      (extDeriv (alternatingFormEquiv E k ∘ θ) y) = η y)
    (ζ : 𝓓(U₀, E [⋀^Fin m]→L[ℝ] ℝ)) :
    let o₁ : Orientation ℝ E (Fin (k + (m + 1))) :=
      Orientation.reindex ℝ E (finCongr (by omega)) o
    let o₂ : Orientation ℝ E (Fin (k + 1 + m)) :=
      Orientation.reindex ℝ E (finCongr (by omega)) o₁
    o₁.formCurrent U₀ (alternatingFormEquiv E k ∘ pullbackForm k β θ)
        (TestFunction.extDerivCLM ζ) =
      (-1 : ℝ) ^ (k + 1) *
        o₂.formCurrent U₀ (alternatingFormEquiv E (k + 1) ∘ pullbackForm (k + 1) β η) ζ := by
  intro o₁ o₂
  let K : Set E := tsupport (ζ : E → E [⋀^Fin m]→L[ℝ] ℝ) ∪
    tsupport ((TestFunction.extDerivCLM ζ : 𝓓(U₀, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) :
      E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ)
  have hK_cpt : IsCompact K :=
    ζ.hasCompactSupport.isCompact.union (TestFunction.extDerivCLM ζ).hasCompactSupport.isCompact
  have hKU₀ : K ⊆ (U₀ : Set E) :=
    union_subset ζ.tsupport_subset (TestFunction.extDerivCLM ζ).tsupport_subset
  have hβK_cpt : IsCompact (β '' K) := hK_cpt.image_of_continuousOn (hβ.continuousOn.mono hKU₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := hβK_cpt.exists_cthickening_subset_open W.isOpen
    ((image_mono hKU₀).trans hβ_maps.image_subset)
  obtain ⟨C', β', hβ'_lip, hβ'_eq⟩ := exists_lipschitzWith_extension hβ
  have hunif : TendstoUniformlyOn (fun δ : ℝ ↦ mollifyVec δ β') β' (𝓝[>] 0) K :=
    tendstoUniformlyOn_mollifyVec_of_continuous hK_cpt hβ'_lip.continuous
  have hseq : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Filter.Eventually.of_forall fun j ↦ inv_pos.mpr (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hseq.eventually
    (Metric.tendstoUniformlyOn_iff.mp hunif r hr_pos))
  let δ : ℕ → ℝ := fun j ↦ (((j + N : ℕ) : ℝ) + 1)⁻¹
  let βs : ℕ → E → E := fun j ↦ mollifyVec (δ j) β'
  have hδ_lim : Tendsto δ atTop (𝓝[>] 0) := hseq.comp (tendsto_add_atTop_nat N)
  have hβs_sm : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (βs j) := fun j ↦
    contDiff_mollifyVec (δ j) hβ'_lip.continuous.locallyIntegrable
  have hβs_img : ∀ j, ∀ x ∈ K, βs j x ∈ cthickening r (β '' K) := fun j x hx ↦
    mem_cthickening_of_dist_le (βs j x) (β x) r (β '' K) ⟨x, hx, rfl⟩ <| by
      rw [← hβ'_eq (hKU₀ hx), dist_comm]
      exact (hN (j + N) (Nat.le_add_left N j) x hx).le
  let b₁ : OrthonormalBasis (Fin (k + (m + 1))) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr (by rw [hdim]; omega))
  let b₂ : OrthonormalBasis (Fin (k + 1 + m)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr (by rw [hdim]; omega))
  let W₁ : ⋀[ℝ]^k E →L[ℝ] (E [⋀^Fin (m + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.wedgeApplyCLM (⇑b₁.toBasis)).flip.comp
      (alternatingFormEquiv E k).toContinuousLinearMap
  let W₂ : ⋀[ℝ]^(k + 1) E →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.wedgeApplyCLM (⇑b₂.toBasis)).flip.comp
      (alternatingFormEquiv E (k + 1)).toContinuousLinearMap
  have hpb_eq_j : ∀ j : ℕ,
      (o₁.signBasis b₁.toBasis : ℝ) *
          ∫ x : E, W₁ (pullbackForm k (βs j) θ x) (TestFunction.extDerivCLM ζ x) =
        (-1 : ℝ) ^ (k + 1) * ((o₂.signBasis b₂.toBasis : ℝ) *
          ∫ x : E, W₂ (pullbackForm (k + 1) (βs j) η x) (ζ x)) := fun j ↦ by
    let U₁ : Opens E := ⟨(U₀ : Set E) ∩ (βs j) ⁻¹' (W : Set E),
      U₀.isOpen.inter (W.isOpen.preimage (hβs_sm j).continuous)⟩
    have hKU₁ : K ⊆ (U₁ : Set E) := fun x hx ↦ ⟨hKU₀ hx, hr_sub (hβs_img j x hx)⟩
    let ζ₁ : 𝓓(U₁, E [⋀^Fin m]→L[ℝ] ℝ) :=
      ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, subset_union_left.trans hKU₁⟩
    have hdζ₁ : ((TestFunction.extDerivCLM ζ₁ : 𝓓(U₁, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) :
        E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
        ((TestFunction.extDerivCLM ζ : 𝓓(U₀, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) :
          E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ) := by ext x v; simp [TestFunction.extDerivCLM_apply, ζ₁]
    have hpb_c1 : ContDiff ℝ 1 (pullbackForm k (βs j) θ) :=
      ((contDiff_linearPullback k).of_le (by simp)).comp
        (((hβs_sm j).fderiv_right (m := 1) (by simp)).prodMk
          ((hθ_sm.comp (hβs_sm j)).of_le (by simp)))
    have hpb_η_cont : Continuous (pullbackForm (k + 1) (βs j) η) :=
      (continuous_linearPullback (k + 1)).comp
        (((hβs_sm j).fderiv_right (m := 1) (by simp)).continuous.prodMk
          (hη_sm.continuous.comp (hβs_sm j).continuous))
    have hdist_j : HasDistributionalExtDerivOn o U₁ (pullbackForm k (βs j) θ)
        (pullbackForm (k + 1) (βs j) η) := by
      refine (hasDistributionalExtDerivOn_of_contDiffOn hdim o U₁ hpb_c1.contDiffOn).congr_ae
        (ae_eq_refl _) ?_
      filter_upwards [ae_restrict_mem U₁.isOpen.measurableSet] with x hx
      have hcomp_eq : alternatingFormEquiv E k ∘ pullbackForm k (βs j) θ =
          fun y ↦ ((alternatingFormEquiv E k ∘ θ) (βs j y)).compContinuousLinearMap
            (fderiv ℝ (βs j) y) := funext fun y ↦ alternatingFormEquiv_linearPullback k _ _
      have hθ'_diff : DifferentiableAt ℝ (alternatingFormEquiv E k ∘ θ) (βs j x) :=
        ((alternatingFormEquiv E k).toContinuousLinearMap.contDiff.comp hθ_sm).differentiable
          (by simp) (βs j x)
      have hpull := extDeriv_pullback (ω := alternatingFormEquiv E k ∘ θ) (f := βs j)
        hθ'_diff (hβs_sm j).contDiffAt (by simp)
      rw [hcomp_eq, hpull]
      have hd_at : extDeriv (alternatingFormEquiv E k ∘ θ) (βs j x) =
          alternatingFormEquiv E (k + 1) (η (βs j x)) := by
        simpa using congrArg (alternatingFormEquiv E (k + 1)) (hd (βs j x) hx.2)
      rw [hd_at]; rfl
    have hev := congrArg (fun L ↦ L ζ₁) (hdist_j.2.2.1 m hm)
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at hev
    have hloc1 : LocallyIntegrableOn (alternatingFormEquiv E k ∘ pullbackForm k (βs j) θ) U₁
        b₁.toBasis.addHaar := by
      rw [b₁.addHaar_eq_volume]
      exact (alternatingFormEquiv E k).toContinuousLinearMap.locallyIntegrableOn_comp
        (hpb_c1.continuous.locallyIntegrable.locallyIntegrableOn _)
    have hloc2 : LocallyIntegrableOn
        (alternatingFormEquiv E (k + 1) ∘ pullbackForm (k + 1) (βs j) η)
        U₁ b₂.toBasis.addHaar := by
      rw [b₂.addHaar_eq_volume]
      exact (alternatingFormEquiv E (k + 1)).toContinuousLinearMap.locallyIntegrableOn_comp
        (hpb_η_cont.locallyIntegrable.locallyIntegrableOn _)
    rw [Orientation.formCurrent_apply_eq_signBasis_mul o₁ U₁ b₁.toBasis hloc1,
      Orientation.formCurrent_apply_eq_signBasis_mul o₂ U₁ b₂.toBasis hloc2,
      b₁.addHaar_eq_volume, b₂.addHaar_eq_volume, hdζ₁] at hev
    simpa [W₁, W₂, ζ₁] using hev
  have hae_fd : ∀ᵐ x : E ∂volume, x ∈ K →
      Tendsto (fun j ↦ fderiv ℝ (βs j) x) atTop (𝓝 (fderiv ℝ β x)) := by
    filter_upwards [ae_tendsto_fderiv_mollifyVec_of_lipschitzWith hβ'_lip] with x hfx hx
    have hfeq : fderiv ℝ β' x = fderiv ℝ β x := Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (U₀.isOpen.mem_nhds (hKU₀ hx)) fun y hy ↦ hβ'_eq hy)
    exact hfeq ▸ hfx.comp hδ_lim
  have hβs_pt : ∀ x ∈ K, Tendsto (fun j ↦ βs j x) atTop (𝓝 (β x)) := fun x hx ↦
    hβ'_eq (hKU₀ hx) ▸ (hunif.tendsto_at hx).comp hδ_lim
  have hlim_lhs := tendsto_integral_wedge_pullbackForm W₁ hK_cpt hβK_cpt.cthickening hβs_sm
    (fun j x ↦ norm_fderiv_mollifyVec_le_of_lipschitzWith hβ'_lip (δ j) x)
    hβs_img hβs_pt hae_fd hθ_sm (TestFunction.extDerivCLM ζ).continuous subset_union_right
  have hlim_rhs := tendsto_integral_wedge_pullbackForm W₂ hK_cpt hβK_cpt.cthickening hβs_sm
    (fun j x ↦ norm_fderiv_mollifyVec_le_of_lipschitzWith hβ'_lip (δ j) x)
    hβs_img hβs_pt hae_fd hη_sm ζ.continuous subset_union_left
  have heq_lim := tendsto_nhds_unique (hlim_lhs.const_mul _)
    (((hlim_rhs.const_mul _).const_mul _).congr fun j ↦ (hpb_eq_j j).symm)
  have hloc_θ : LocallyIntegrableOn (alternatingFormEquiv E k ∘ pullbackForm k β θ) U₀
      b₁.toBasis.addHaar := by
    rw [b₁.addHaar_eq_volume]
    exact (alternatingFormEquiv E k).toContinuousLinearMap.locallyIntegrableOn_comp
      (locallyIntegrableOn_pullbackForm_of_continuous hβ hθ_sm.continuous)
  have hloc_η : LocallyIntegrableOn (alternatingFormEquiv E (k + 1) ∘ pullbackForm (k + 1) β η) U₀
      b₂.toBasis.addHaar := by
    rw [b₂.addHaar_eq_volume]
    exact (alternatingFormEquiv E (k + 1)).toContinuousLinearMap.locallyIntegrableOn_comp
      (locallyIntegrableOn_pullbackForm_of_continuous hβ hη_sm.continuous)
  rw [Orientation.formCurrent_apply_eq_signBasis_mul o₁ U₀ b₁.toBasis hloc_θ,
    Orientation.formCurrent_apply_eq_signBasis_mul o₂ U₀ b₂.toBasis hloc_η,
    b₁.addHaar_eq_volume, b₂.addHaar_eq_volume]
  simpa [W₁, W₂] using heq_lim

private lemma hasDistributionalExtDerivOn_mono {n k : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {V₀ V : Opens E} (hsub : (V₀ : Set E) ⊆ (V : Set E))
    {θ : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E} (h : HasDistributionalExtDerivOn o V θ η) :
    HasDistributionalExtDerivOn o V₀ θ η := by
  refine ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, fun m hm ↦ ?_,
    fun hn ↦ ae_restrict_of_ae_restrict_of_subset hsub (h.2.2.2 hn)⟩
  dsimp only
  let o₁ : Orientation ℝ E (Fin (k + (m + 1))) := Orientation.reindex ℝ E (finCongr (by omega)) o
  let o₂ : Orientation ℝ E (Fin (k + 1 + m)) := Orientation.reindex ℝ E (finCongr (by omega)) o₁
  ext ζ₀; simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul]
  let ζ : 𝓓(V, E [⋀^Fin m]→L[ℝ] ℝ) :=
    ⟨ζ₀, ζ₀.contDiff, ζ₀.hasCompactSupport, ζ₀.tsupport_subset.trans hsub⟩
  have hdζ : ((TestFunction.extDerivCLM ζ₀ : 𝓓(V₀, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) :
      E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
      ((TestFunction.extDerivCLM ζ : 𝓓(V, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) :
        E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ) := by ext x v; simp [TestFunction.extDerivCLM_apply, ζ]
  have heq := congrArg (fun L ↦ L ζ) (h.2.2.1 m hm)
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at heq
  rw [formCurrent_restrict_eq (by rw [hdim]; omega) o₁ hsub h.1
      (TestFunction.extDerivCLM ζ₀) (TestFunction.extDerivCLM ζ) hdζ,
    formCurrent_restrict_eq (by rw [hdim]; omega) o₂ hsub h.2.1 ζ₀ ζ rfl]
  exact heq

private lemma tendsto_eLpNorm_one_pullbackForm_mollify {U₀ W V₀ : Opens E} {β α : E → E}
    {C C₁ : ℝ≥0} (hβ₀ : MapsTo β U₀ W) (hα₀ : MapsTo α W U₀) (hαβ : LeftInvOn α β U₀)
    (hβα : RightInvOn α β W) (hβ : LipschitzOnWith C β U₀) (hα : LipschitzOnWith C₁ α W)
    (hW_V₀ : (W : Set E) ⊆ (V₀ : Set E)) {j : ℕ} {f : E → ⋀[ℝ]^j E}
    (hfV₀ : IntegrableOn f (V₀ : Set E) volume) :
    Tendsto (fun ε ↦ eLpNorm (pullbackForm j β (mollifyForm ε ((V₀ : Set E).indicator f)) -
        pullbackForm j β f) 1 (volume.restrict (U₀ : Set E))) (𝓝[>] 0) (𝓝 0) := by
  let fExt := (V₀ : Set E).indicator f
  have hfExt_mem : MemLp fExt 1 volume :=
    memLp_one_iff_integrable.mpr ((integrable_indicator_iff V₀.isOpen.measurableSet).mpr hfV₀)
  have hfExt_loc : LocallyIntegrable fExt volume :=
    (memLp_one_iff_integrable.mp hfExt_mem).locallyIntegrable
  have hW_lim : Tendsto (fun ε ↦ eLpNorm (mollifyForm ε fExt - f) 1 (volume.restrict (W : Set E)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_mollifyForm_sub le_rfl (by simp) hfExt_mem) (fun _ ↦ bot_le) fun ε ↦ by
        have hcongr : (mollifyForm ε fExt - f) =ᵐ[volume.restrict (W : Set E)]
            (mollifyForm ε fExt - fExt) :=
          (ae_restrict_mem W.isOpen.measurableSet).mono fun x hx ↦ by
            simp [fExt, indicator_of_mem (hW_V₀ hx)]
        rw [eLpNorm_congr_ae hcongr]
        exact eLpNorm_mono_measure _ Measure.restrict_le_self
  set M₁ : ℝ := ((Module.finrank ℝ E).factorial : ℝ) * (C : ℝ) ^ j *
    (C₁ : ℝ) ^ ((Module.finrank ℝ E : ℝ) * ((1 : ℝ≥0∞)⁻¹).toReal) /
    ((Module.finrank ℝ E - j).factorial : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hW_lim (Or.inr ENNReal.ofReal_ne_top) :
      Tendsto (fun ε ↦ ENNReal.ofReal M₁ *
        eLpNorm (mollifyForm ε fExt - f) 1 (volume.restrict (W : Set E))) (𝓝[>] 0) (𝓝 0))
    (fun _ ↦ bot_le) fun ε ↦ ?_
  rw [show pullbackForm j β (mollifyForm ε fExt) - pullbackForm j β f =
      pullbackForm j β (mollifyForm ε fExt - f) from
    funext fun x ↦ (pullbackForm_sub j β (mollifyForm ε fExt) f x).symm]
  exact eLpNorm_pullbackForm_le hβ₀ hα₀ hαβ hβα hβ hα j 1
    ((contDiff_mollifyForm ε hfExt_loc).continuous.aestronglyMeasurable.sub
      (hfV₀.mono_set hW_V₀).aestronglyMeasurable)

/-- **Distributional commutation `d(β^* θ) = β^*(dθ)` (pointwise representative form)**:
for inverse Lipschitz maps `β : U → V`, `α : V → U` and any locally integrable forms `θ, η` with
`HasDistributionalExtDerivOn o V θ η`, we have
`HasDistributionalExtDerivOn o U (pullbackForm k β θ) (pullbackForm (k + 1) β η)`. -/
theorem hasDistributionalExtDerivOn_pullbackForm {n k : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {U V : Opens E} {β α : E → E} {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    {θ : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E} (h : HasDistributionalExtDerivOn o V θ η) :
    HasDistributionalExtDerivOn o U (pullbackForm k β θ) (pullbackForm (k + 1) β η) := by
  have hθ_loc := locallyIntegrableOn_pullbackForm hβ_maps hα_maps hαβ hβα hβ hα h.1
  have hη_loc := locallyIntegrableOn_pullbackForm hβ_maps hα_maps hαβ hβα hβ hα h.2.1
  refine ⟨hθ_loc, hη_loc, fun m hm ↦ ?_, fun hn ↦ ae_of_all _ fun _ ↦
    exteriorPower_eq_zero_of_finrank_lt (by rw [hdim]; exact hn) _⟩
  dsimp only
  let o₁ : Orientation ℝ E (Fin (k + (m + 1))) := Orientation.reindex ℝ E (finCongr (by omega)) o
  let o₂ : Orientation ℝ E (Fin (k + 1 + m)) := Orientation.reindex ℝ E (finCongr (by omega)) o₁
  ext ζ; simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul]
  let K : Set E := tsupport (ζ : E → E [⋀^Fin m]→L[ℝ] ℝ) ∪
    tsupport ((TestFunction.extDerivCLM ζ : 𝓓(U, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) :
      E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ)
  have hK_cpt : IsCompact K :=
    ζ.hasCompactSupport.isCompact.union (TestFunction.extDerivCLM ζ).hasCompactSupport.isCompact
  have hKU : K ⊆ (U : Set E) :=
    union_subset ζ.tsupport_subset (TestFunction.extDerivCLM ζ).tsupport_subset
  have hβK_cpt : IsCompact (β '' K) := hK_cpt.image_of_continuousOn (hβ.continuousOn.mono hKU)
  obtain ⟨r, hr_pos, hr_sub⟩ := hβK_cpt.exists_cthickening_subset_open V.isOpen
    ((image_mono hKU).trans hβ_maps.image_subset)
  let W : Opens E := ⟨thickening (r / 2) (β '' K), isOpen_thickening⟩
  let V₀ : Opens E := ⟨thickening (3 * r / 4) (β '' K), isOpen_thickening⟩
  have hW_V₀ : (W : Set E) ⊆ (V₀ : Set E) := thickening_mono (by linarith) _
  have hV₀_cth : (V₀ : Set E) ⊆ cthickening r (β '' K) :=
    (thickening_subset_cthickening (3 * r / 4) _).trans (cthickening_mono (by linarith) _)
  have hV₀_V : (V₀ : Set E) ⊆ (V : Set E) := hV₀_cth.trans hr_sub
  have hW_V : (W : Set E) ⊆ (V : Set E) := hW_V₀.trans hV₀_V
  let U₀ : Opens E := ⟨(U : Set E) ∩ β ⁻¹' (W : Set E),
    hβ.continuousOn.isOpen_inter_preimage U.isOpen W.isOpen⟩
  have hU₀_U : (U₀ : Set E) ⊆ (U : Set E) := inter_subset_left
  have hKU₀ : K ⊆ (U₀ : Set E) := fun x hx ↦
    ⟨hKU hx, self_subset_thickening (half_pos hr_pos) (β '' K) ⟨x, hx, rfl⟩⟩
  have hβ₀ : MapsTo β U₀ W := fun _ hx ↦ hx.2
  have hα₀ : MapsTo α W U₀ := fun y hy ↦ ⟨hα_maps (hW_V hy), by simpa [hβα (hW_V hy)] using hy⟩
  let ζ₀ : 𝓓(U₀, E [⋀^Fin m]→L[ℝ] ℝ) :=
    ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, subset_union_left.trans hKU₀⟩
  have hdζ₀ : ((TestFunction.extDerivCLM ζ₀ : 𝓓(U₀, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) :
      E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
      ((TestFunction.extDerivCLM ζ : 𝓓(U, E [⋀^Fin (m + 1)]→L[ℝ] ℝ)) :
        E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ) := by ext x v; simp [TestFunction.extDerivCLM_apply, ζ₀]
  have hθV₀_int : IntegrableOn θ (V₀ : Set E) volume :=
    (h.1.integrableOn_compact_subset hr_sub hβK_cpt.cthickening).mono_set hV₀_cth
  have hηV₀_int : IntegrableOn η (V₀ : Set E) volume :=
    (h.2.1.integrableOn_compact_subset hr_sub hβK_cpt.cthickening).mono_set hV₀_cth
  let θExt := (V₀ : Set E).indicator θ; let ηExt := (V₀ : Set E).indicator η
  have hθExt_loc : LocallyIntegrable θExt volume :=
    ((integrable_indicator_iff V₀.isOpen.measurableSet).mpr hθV₀_int).locallyIntegrable
  have hηExt_loc : LocallyIntegrable ηExt volume :=
    ((integrable_indicator_iff V₀.isOpen.measurableSet).mpr hηV₀_int).locallyIntegrable
  have hdist_V₀ : HasDistributionalExtDerivOn o V₀ θExt ηExt :=
    (hasDistributionalExtDerivOn_mono hdim hV₀_V h).congr_ae
      ((ae_restrict_mem V₀.isOpen.measurableSet).mono fun _ hx ↦ (indicator_of_mem hx _).symm)
      ((ae_restrict_mem V₀.isOpen.measurableSet).mono fun _ hx ↦ (indicator_of_mem hx _).symm)
  have hsm_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      o₁.formCurrent U₀ (alternatingFormEquiv E k ∘ pullbackForm k β (mollifyForm ε θExt))
          (TestFunction.extDerivCLM ζ₀) =
        (-1 : ℝ) ^ (k + 1) * o₂.formCurrent U₀
          (alternatingFormEquiv E (k + 1) ∘ pullbackForm (k + 1) β (mollifyForm ε ηExt)) ζ₀ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r / 4)] with ε ⟨hε_pos, hε_lt⟩
    have hWV₀ : ∀ y ∈ (W : Set E), closedBall y ε ⊆ (V₀ : Set E) := fun y hy z hz ↦ by
      change y ∈ thickening (r / 2) (β '' K) at hy
      change z ∈ thickening (3 * r / 4) (β '' K)
      rw [mem_thickening_iff_exists_edist_lt] at hy ⊢
      obtain ⟨w, hw, hyw⟩ := hy
      refine ⟨w, hw, (edist_triangle z y w).trans_lt ?_⟩
      have hzy : edist z y ≤ ENNReal.ofReal ε := by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)
      have hsum : ENNReal.ofReal ε + ENNReal.ofReal (r / 2) < ENNReal.ofReal (3 * r / 4) := by
        rw [← ENNReal.ofReal_add hε_pos.le (half_pos hr_pos).le]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      exact (ENNReal.add_lt_add_of_le_of_lt (hzy.trans_lt ENNReal.ofReal_lt_top).ne hzy hyw).trans
        hsum
    exact formCurrent_pullbackForm_smooth hdim hm o (hβ.mono hU₀_U) hβ₀
      (contDiff_mollifyForm ε hθExt_loc) (contDiff_mollifyForm ε hηExt_loc)
      (fun y hy ↦ extDeriv_mollifyForm_eq_mollifyForm_distExtDeriv hdim hdist_V₀ hθExt_loc
        hηExt_loc hε_pos hWV₀ hy) ζ₀
  have hlim_lhs := tendsto_formCurrent_of_tendsto_eLpNorm_one (by rw [hdim]; omega) o₁ U₀
    (TestFunction.extDerivCLM ζ₀)
    (Filter.Eventually.of_forall fun ε ↦
      locallyIntegrableOn_pullbackForm_of_continuous (hβ.mono hU₀_U)
        (contDiff_mollifyForm ε hθExt_loc).continuous)
    (hθ_loc.mono_set hU₀_U)
    (tendsto_eLpNorm_one_pullbackForm_mollify hβ₀ hα₀ (hαβ.mono hU₀_U) (hβα.mono hW_V)
      (hβ.mono hU₀_U) (hα.mono hW_V) hW_V₀ hθV₀_int)
  have hlim_rhs := (tendsto_formCurrent_of_tendsto_eLpNorm_one (by rw [hdim]; omega) o₂ U₀ ζ₀
    (Filter.Eventually.of_forall fun ε ↦
      locallyIntegrableOn_pullbackForm_of_continuous (hβ.mono hU₀_U)
        (contDiff_mollifyForm ε hηExt_loc).continuous)
    (hη_loc.mono_set hU₀_U)
    (tendsto_eLpNorm_one_pullbackForm_mollify hβ₀ hα₀ (hαβ.mono hU₀_U) (hβα.mono hW_V)
      (hβ.mono hU₀_U) (hα.mono hW_V) hW_V₀ hηV₀_int)).const_mul ((-1 : ℝ) ^ (k + 1))
  have heq_U₀ := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (hsm_eq.mono fun _ h ↦ h.symm))
  rw [← formCurrent_restrict_eq (by rw [hdim]; omega) o₁ hU₀_U hθ_loc
      (TestFunction.extDerivCLM ζ₀) (TestFunction.extDerivCLM ζ) hdζ₀,
    ← formCurrent_restrict_eq (by rw [hdim]; omega) o₂ hU₀_U hη_loc ζ₀ ζ rfl]
  exact heq_U₀

/-- **Distributional commutation on `FormLp`**: `d(β^* θ) = β^*(dθ)` in the sense of distributions
for all `1 ≤ p ≤ ∞`. -/
theorem hasDistributionalExtDerivOn_pullbackLp {n k : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {θ : FormLp E V k p} {η : FormLp E V (k + 1) p}
    (h : HasDistributionalExtDerivOn o V θ η) :
    HasDistributionalExtDerivOn o U
      (pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p θ)
      (pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα (k + 1) p η) :=
  (hasDistributionalExtDerivOn_pullbackForm hdim hβ_maps hα_maps hαβ hβα hβ hα h).congr_ae
    (coeFn_pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p θ).symm
    (coeFn_pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα (k + 1) p η).symm

/-- Pullback along a bi-Lipschitz homeomorphism preserves exact `L^p` forms (`B^{k+1}_p`). -/
theorem pullbackLp_mem_exactFormLp {n k : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : FormLp E V (k + 1) p}
    (hω : ω ∈ ExactFormLp E o V (k + 1) p) :
    pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα (k + 1) p ω ∈ ExactFormLp E o U (k + 1) p := by
  obtain ⟨θ, hθ⟩ := hω
  exact ⟨pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p θ,
    hasDistributionalExtDerivOn_pullbackLp hdim β α hβ_maps hα_maps hαβ hβα hβ hα hθ⟩

/-- Pullback along a bi-Lipschitz homeomorphism preserves closed `L^p` forms (`Z^k_p`). -/
theorem pullbackLp_mem_closedFormLp {n k : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : FormLp E V k p}
    (hω : ω ∈ ClosedFormLp E o V k p) :
    pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα k p ω ∈ ClosedFormLp E o U k p := by
  have h1 := hasDistributionalExtDerivOn_pullbackLp hdim β α hβ_maps hα_maps hαβ hβα hβ hα
    (hω.congr_ae (ae_eq_refl _) (formLp_coeFn_zero V (k + 1) p).symm)
  rw [map_zero] at h1
  exact h1.congr_ae (ae_eq_refl _) (formLp_coeFn_zero U (k + 1) p)

/-- Bounded linear restriction of `pullbackLp` to exact `(m + 1)`-forms. -/
@[expose, nolint defsWithUnderscore]
def pullbackExactLp {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ExactFormLp E o V (m + 1) p →L[ℝ] ExactFormLp E o U (m + 1) p :=
  ((pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα (m + 1) p).comp
    (ExactFormLp E o V (m + 1) p).subtypeL).codRestrict (ExactFormLp E o U (m + 1) p)
    fun ω ↦ pullbackLp_mem_exactFormLp hdim β α hβ_maps hα_maps hαβ hβα hβ hα ω.2

@[simp] theorem pullbackExactLp_val {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ω : ExactFormLp E o V (m + 1) p) :
    (pullbackExactLp hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p ω).1 =
      pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα (m + 1) p ω.1 := rfl

end DistributionalCommutation

/-! ### 5. Theorem 3.1 (`GKP2025.tex:908`): Right-Inverse Transfer -/

section RightInverseTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Transferred right-inverse operator `γ = β^* ∘ P ∘ α^* : B^{m+1}_p(U) →ₗ[ℝ] Ω^m_p(U)`
(`GKP2025.tex`, L957–960). -/
@[expose, nolint defsWithUnderscore]
def transferRightInverse {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (P : ExactFormLp E o V (m + 1) p →ₗ[ℝ] FormLp E V m p) :
    ExactFormLp E o U (m + 1) p →ₗ[ℝ] FormLp E U m p :=
  (pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα m p).toLinearMap.comp
    (P.comp (pullbackExactLp hdim o α β hα_maps hβ_maps hβα hαβ hα hβ m p).toLinearMap)

theorem transferRightInverse_apply {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (P : ExactFormLp E o V (m + 1) p →ₗ[ℝ] FormLp E V m p) (ω : ExactFormLp E o U (m + 1) p) :
    transferRightInverse hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P ω =
      pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα m p
        (P (pullbackExactLp hdim o α β hα_maps hβ_maps hβα hαβ hα hβ m p ω)) := rfl

/-- Diagram chase `d(γ ω) = ω` for `γ = β^* ∘ P ∘ α^*` (`GKP2025.tex`, L961–965). -/
theorem hasDistributionalExtDerivOn_transferRightInverse {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (P : ExactFormLp E o V (m + 1) p →ₗ[ℝ] FormLp E V m p)
    (hP_inv : ∀ η : ExactFormLp E o V (m + 1) p, HasDistributionalExtDerivOn o V (P η) η.1)
    (ω : ExactFormLp E o U (m + 1) p) :
    HasDistributionalExtDerivOn o U
      (transferRightInverse hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P ω) ω.1 := by
  have h1 := hasDistributionalExtDerivOn_pullbackLp hdim β α hβ_maps hα_maps hαβ hβα hβ hα
    (hP_inv (pullbackExactLp hdim o α β hα_maps hβ_maps hβα hαβ hα hβ m p ω))
  rwa [pullbackExactLp_val,
    pullbackLp_comp_inv β α hβ_maps hα_maps hαβ hβα hβ hα (m + 1) p ω.1] at h1

private lemma biLipschitz_transfer_const_eq {n m : ℕ} (hm : m + 1 ≤ n) (C : ℝ≥0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    ((n.factorial : ℝ) * (C : ℝ) ^ ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) /
        ((n - m).factorial : ℝ)) *
      ((n.factorial : ℝ) * (C : ℝ) ^ ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) /
        ((n - (m + 1)).factorial : ℝ)) =
      ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) *
        (C : ℝ) ^ ((2 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - p.toReal) / p.toReal) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : n - m = n - (m + 1) + 1 := by omega
  have hfac_rel : ((n - m).factorial : ℝ) =
      ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * ((n - (m + 1)).factorial : ℝ) := by
    rw [hsub, Nat.factorial_succ]; push_cast [Nat.cast_sub hm]; ring
  have hC_mul :
      (C : ℝ) ^ ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) *
        (C : ℝ) ^ ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) =
      (C : ℝ) ^ ((2 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - p.toReal) / p.toReal) := by
    have hexp : (p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal +
        (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal =
        (2 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - p.toReal) / p.toReal := by
      push_cast; field_simp [hp_pos.ne']; ring
    rcases eq_or_ne C 0 with rfl | hC
    · have he1 : 0 < (p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal := by positivity
      have he2 : 0 < (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal := by positivity
      rw [NNReal.coe_zero, Real.zero_rpow he1.ne', Real.zero_rpow he2.ne', mul_zero,
        ← hexp, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC)), hexp]
  have hfac1_ne : ((n - (m + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnm_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc _ = ((n.factorial : ℝ) * (n.factorial : ℝ)) /
          (((n - m).factorial : ℝ) * ((n - (m + 1)).factorial : ℝ)) *
          ((C : ℝ) ^ ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) *
            (C : ℝ) ^ ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal)) := by ring
    _ = _ := by rw [hC_mul, ← hsub]; field_simp [hnm_ne, hfac1_ne]; rw [hfac_rel]; ring

/-- Norm bound for `transferRightInverse` under a `C`-bi-Lipschitz homeomorphism
(`GKP2025.tex`, L933–936 & L975–986). -/
theorem norm_transferRightInverse_le {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C α V)
    {m : ℕ} (hm : m + 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (P : ExactFormLp E o V (m + 1) p →ₗ[ℝ] FormLp E V m p)
    {M : ℝ} (hM : 0 ≤ M) (hP_bd : ∀ η : ExactFormLp E o V (m + 1) p, ‖P η‖ ≤ M * ‖η.1‖)
    (ω : ExactFormLp E o U (m + 1) p) :
    ‖transferRightInverse hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P ω‖ ≤
      M * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) *
        (C : ℝ) ^ ((2 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - p.toReal) / p.toReal) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 * ‖ω.1‖ := by
  let βs := pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα m p
  let αs := pullbackLp α β hα_maps hβ_maps hβα hαβ hα hβ (m + 1) p
  have hβ_le : ‖βs‖ ≤ (n.factorial : ℝ) *
      (C : ℝ) ^ ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) / ((n - m).factorial : ℝ) := by
    simpa [hdim] using
      opNorm_pullbackLp_biLipschitz_le β α hβ_maps hα_maps hαβ hβα hβ hα m p hp_top
  have hα_le : ‖αs‖ ≤ (n.factorial : ℝ) *
      (C : ℝ) ^ ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) /
        ((n - (m + 1)).factorial : ℝ) := by
    simpa [hdim] using
      opNorm_pullbackLp_biLipschitz_le α β hα_maps hβ_maps hβα hαβ hα hβ (m + 1) p hp_top
  calc ‖transferRightInverse hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P ω‖
      ≤ ‖βs‖ * ‖P (pullbackExactLp hdim o α β hα_maps hβ_maps hβα hαβ hα hβ m p ω)‖ :=
        βs.le_opNorm _
    _ ≤ ‖βs‖ * (M * (‖αs‖ * ‖ω.1‖)) :=
        mul_le_mul_of_nonneg_left ((hP_bd _).trans
          (mul_le_mul_of_nonneg_left (αs.le_opNorm ω.1) hM)) (norm_nonneg βs)
    _ = M * (‖βs‖ * ‖αs‖) * ‖ω.1‖ := by ring
    _ ≤ M * (((n.factorial : ℝ) * (C : ℝ) ^ ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) /
            ((n - m).factorial : ℝ)) *
          ((n.factorial : ℝ) *
            (C : ℝ) ^ ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) /
            ((n - (m + 1)).factorial : ℝ))) * ‖ω.1‖ := by gcongr
    _ = _ := by rw [biLipschitz_transfer_const_eq hm C Fact.out hp_top]; ring

/-- **Theorem 3.1 (`GKP2025.tex:908`, `GKP2025.tex`, L908–987)**:
a bounded right inverse `P : B^{m+1}_p(V) → Ω^m_p(V)` of `d` transfers along a `C`-bi-Lipschitz
homeomorphism `β : U ↔ V : α` (`m + 1 ≤ n`, `1 ≤ p < ∞`) to a right inverse
`γ : B^{m+1}_p(U) → Ω^m_p(U)` with norm bound
`M * (n - k + 1) * C ^ ((2 * (p * k + n) - p) / p) * (n! / (n - k + 1)!) ^ 2` (`k = m + 1`). -/
theorem exists_rightInverse_of_biLipschitz {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C α V)
    {m : ℕ} (hm : m + 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (P : ExactFormLp E o V (m + 1) p →ₗ[ℝ] FormLp E V m p) {M : ℝ} (hM : 0 ≤ M)
    (hP_inv : ∀ η : ExactFormLp E o V (m + 1) p, HasDistributionalExtDerivOn o V (P η) η.1)
    (hP_bd : ∀ η : ExactFormLp E o V (m + 1) p, ‖P η‖ ≤ M * ‖η.1‖) :
    ∃ γ : ExactFormLp E o U (m + 1) p →ₗ[ℝ] FormLp E U m p,
      (∀ ω : ExactFormLp E o U (m + 1) p, HasDistributionalExtDerivOn o U (γ ω) ω.1) ∧
      (∀ ω : ExactFormLp E o U (m + 1) p,
        ‖γ ω‖ ≤ M * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) *
          (C : ℝ) ^ ((2 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - p.toReal) / p.toReal) *
          ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 * ‖ω.1‖) :=
  ⟨transferRightInverse hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P,
    hasDistributionalExtDerivOn_transferRightInverse hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P
      hP_inv,
    norm_transferRightInverse_le hdim o β α hβ_maps hα_maps hαβ hβα hβ hα hm hp_top P hM hP_bd⟩

/-- Continuous linear map version of `transferRightInverse`: `γ = β^* ∘L P ∘L α^*`. -/
@[expose, nolint defsWithUnderscore]
def transferRightInverseCLM {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (P : ExactFormLp E o V (m + 1) p →L[ℝ] FormLp E V m p) :
    ExactFormLp E o U (m + 1) p →L[ℝ] FormLp E U m p :=
  (pullbackLp β α hβ_maps hα_maps hαβ hβα hβ hα m p).comp
    (P.comp (pullbackExactLp hdim o α β hα_maps hβ_maps hβα hαβ hα hβ m p))

/-- Operator norm bound for `transferRightInverseCLM` (`GKP2025.tex`, L933–936). -/
theorem opNorm_transferRightInverseCLM_le {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C α V)
    {m : ℕ} (hm : m + 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (P : ExactFormLp E o V (m + 1) p →L[ℝ] FormLp E V m p) {M : ℝ} (hP : ‖P‖ ≤ M) :
    ‖transferRightInverseCLM hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P‖ ≤
      M * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) *
        (C : ℝ) ^ ((2 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - p.toReal) / p.toReal) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg P).trans hP
  have hsub_nonneg : (0 : ℝ) ≤ (n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm
    linarith
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ω ↦
    norm_transferRightInverse_le hdim o β α hβ_maps hα_maps hαβ hβα hβ hα hm hp_top P.toLinearMap hM
      (fun η ↦ (P.le_opNorm η).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg η))) ω

/-- **Theorem 3.1 (`GKP2025.tex:908`, bounded-operator form)**: given
`P : ExactFormLp E o V (m + 1) p →L[ℝ] FormLp E V m p` with `d ∘ P = id` and `‖P‖ ≤ M`, produces
`γ : ExactFormLp E o U (m + 1) p →L[ℝ] FormLp E U m p` with `d ∘ γ = id` and
`‖γ‖ ≤ M * (n - k + 1) * C ^ ((2 * (p * k + n) - p) / p) * (n! / (n - k + 1)!) ^ 2`. -/
theorem exists_rightInverseCLM_of_biLipschitz {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C α V)
    {m : ℕ} (hm : m + 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (P : ExactFormLp E o V (m + 1) p →L[ℝ] FormLp E V m p) {M : ℝ} (hP : ‖P‖ ≤ M)
    (hP_inv : ∀ η : ExactFormLp E o V (m + 1) p, HasDistributionalExtDerivOn o V (P η) η.1) :
    ∃ γ : ExactFormLp E o U (m + 1) p →L[ℝ] FormLp E U m p,
      (∀ ω : ExactFormLp E o U (m + 1) p, HasDistributionalExtDerivOn o U (γ ω) ω.1) ∧
      ‖γ‖ ≤ M * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) *
        (C : ℝ) ^ ((2 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - p.toReal) / p.toReal) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 :=
  ⟨transferRightInverseCLM hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P,
    hasDistributionalExtDerivOn_transferRightInverse hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p
      P.toLinearMap hP_inv,
    opNorm_transferRightInverseCLM_le hdim o β α hβ_maps hα_maps hαβ hβα hβ hα hm hp_top P hP⟩

/-- Degree-`k` (`1 ≤ k`) wrapper for `transferRightInverse`:
`ExactFormLp E o U k p →ₗ[ℝ] FormLp E U (k - 1) p`. -/
@[expose, nolint defsWithUnderscore]
def transferRightInverseOfOneLe {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C C₁ : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C₁ α V)
    {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (P : ExactFormLp E o V k p →ₗ[ℝ] FormLp E V (k - 1) p) :
    ExactFormLp E o U k p →ₗ[ℝ] FormLp E U (k - 1) p :=
  match k, hk, P with
  | m + 1, _, P => transferRightInverse hdim o β α hβ_maps hα_maps hαβ hβα hβ hα m p P

/-- Verbatim degree-`k` (`1 ≤ k ≤ n`) norm estimate for `transferRightInverseOfOneLe`
(`GKP2025.tex`, L933–936). -/
theorem norm_transferRightInverseOfOneLe_le {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C α V)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (P : ExactFormLp E o V k p →ₗ[ℝ] FormLp E V (k - 1) p) {M : ℝ} (hM : 0 ≤ M)
    (hP_bd : ∀ η : ExactFormLp E o V k p, ‖P η‖ ≤ M * ‖η.1‖) (ω : ExactFormLp E o U k p) :
    ‖transferRightInverseOfOneLe hdim o β α hβ_maps hα_maps hαβ hβα hβ hα hk p P ω‖ ≤
      M * ((n : ℝ) - (k : ℝ) + 1) *
        (C : ℝ) ^ ((2 * (p.toReal * (k : ℝ) + (n : ℝ)) - p.toReal) / p.toReal) *
        ((n.factorial : ℝ) / ((n - k + 1).factorial : ℝ)) ^ 2 * ‖ω.1‖ := by
  match k, hk, hkn, P, hP_bd, ω with
  | m + 1, _, hkn, P, hP_bd, ω =>
    exact norm_transferRightInverse_le hdim o β α hβ_maps hα_maps hαβ hβα hβ hα hkn hp_top P hM
      hP_bd ω

/-- **Theorem 3.1 (`GKP2025.tex:908`, `1 ≤ k ≤ n` wrapper)**: for any `1 ≤ k ≤ n`,
a bounded right inverse `P : B^k_p(V) → Ω^{k-1}_p(V)` transfers along a `C`-bi-Lipschitz
homeomorphism `β : U ↔ V : α` to a right inverse `γ : B^k_p(U) → Ω^{k-1}_p(U)` with the exact
constant `M * (n - k + 1) * C ^ ((2 * (p * k + n) - p) / p) * (n! / (n - k + 1)!) ^ 2`. -/
theorem exists_rightInverse_of_biLipschitz_of_one_le {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) {U V : Opens E} (β α : E → E) {C : ℝ≥0}
    (hβ_maps : MapsTo β U V) (hα_maps : MapsTo α V U) (hαβ : LeftInvOn α β U)
    (hβα : RightInvOn α β V) (hβ : LipschitzOnWith C β U) (hα : LipschitzOnWith C α V)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (P : ExactFormLp E o V k p →ₗ[ℝ] FormLp E V (k - 1) p) {M : ℝ} (hM : 0 ≤ M)
    (hP_inv : ∀ η : ExactFormLp E o V k p,
      match k, hk, P, η with
      | _ + 1, _, P, η => HasDistributionalExtDerivOn o V (P η) η.1)
    (hP_bd : ∀ η : ExactFormLp E o V k p, ‖P η‖ ≤ M * ‖η.1‖) :
    ∃ γ : ExactFormLp E o U k p →ₗ[ℝ] FormLp E U (k - 1) p,
      (∀ ω : ExactFormLp E o U k p,
        match k, hk, γ, ω with
        | _ + 1, _, γ, ω => HasDistributionalExtDerivOn o U (γ ω) ω.1) ∧
      (∀ ω : ExactFormLp E o U k p,
        ‖γ ω‖ ≤ M * ((n : ℝ) - (k : ℝ) + 1) *
          (C : ℝ) ^ ((2 * (p.toReal * (k : ℝ) + (n : ℝ)) - p.toReal) / p.toReal) *
          ((n.factorial : ℝ) / ((n - k + 1).factorial : ℝ)) ^ 2 * ‖ω.1‖) := by
  match k, hk, hkn, P, hP_inv, hP_bd with
  | m + 1, _, hkn, P, hP_inv, hP_bd =>
    exact exists_rightInverse_of_biLipschitz hdim o β α hβ_maps hα_maps hαβ hβα hβ hα hkn hp_top P
      hM hP_inv hP_bd

end RightInverseTransfer

end Papers.arxiv_2507_05851
