module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngjun Song, Youngsik Hwang, Jonghun Lee,
   Heechang Lee, Dong-Young Lim, "DGSAM: Domain Generalization via Individual Sharpness-Aware
   Minimization", arXiv:2503.23430 (v2), https://arxiv.org/abs/2503.23430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23430.Defs
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fake Flat Minima: Global vs. Average Individual Sharpness

Formalization of Proposition `\ref{thm:cancel_out}` and both proof mechanisms in Appendix B.1 of
Song, Hwang, Lee, Lee, and Lim, *DGSAM: Domain Generalization via
Individual Sharpness-Aware Minimization*, `arXiv:2503.23430v2`.

## Main declarations

* `globalSharpness_eq_avgIndivSharpness_fin_one`: for `S = 1` domain, global sharpness equals
  average individual sharpness everywhere.
* `proposition_cancel_out`, `fakeFlatMinima_not_implies`, `proposition_cancel_out_multiDomain`,
  `fakeFlatMinima_not_implies_multiDomain`: counterexample on any nontrivial real inner product
  space `E`, any `S ≥ 2` domains, and any `ρ > 0` with strict global minima `θ₁, θ₂` of
  `totalLoss L`.
* `quadLoss`, `quadLoss_indivSharpness_eq`, `quadLoss_globalSharpness_le_avgIndivSharpness`,
  `strict_top_eigenvalue_subadditivity_fin_two`, `hessian_cancellation_witness`: quadratic
  sharpness `(1 / 2) * ρ ^ 2 * λ_max(H)`, Weyl subadditivity, and positive-definite witness.
* `hasFDerivAt_totalLoss_zero_of_opposite`, `indivSharpness_firstOrder_approx`,
  `exists_gradient_cancellation_counterexample`: canceling opposite nonzero gradients,
  first-order sharpness expansion `‖∇ L_i(θ)‖ ρ + o(ρ)`, and `(G, c)` construction.

## Source correspondence

Formalizes Proposition `\ref{thm:cancel_out}` in Section 3.1
and both proof mechanisms (Hessian eigenvalue subadditivity and opposite-gradient cancellation)
in Appendix B.1 of `arXiv:2503.23430v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix
open Set Metric

namespace Papers.arxiv_2503_23430

/-! ### 1. Proposition `\ref{thm:cancel_out}`: Counterexample on General Inner Product Spaces -/

section SingleDomainBoundary

/-- For a single domain (`S = 1`), global sharpness coincides with average individual sharpness,
showing that `2 ≤ S` is sharp for strict divergence between the two notions. -/
theorem globalSharpness_eq_avgIndivSharpness_fin_one {E : Type*} [SeminormedAddCommGroup E]
    (L : Fin 1 → E → ℝ) (ρ : ℝ) (θ : E) :
    globalSharpness L ρ θ = avgIndivSharpness L ρ θ := by
  have htot : totalLoss L = L 0 := by ext x; simp [totalLoss_apply]
  simp [globalSharpness_apply, avgIndivSharpness_apply, htot]

end SingleDomainBoundary

section CancelOutConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_unit_vector [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private def cancelPoly (ρ t : ℝ) : ℝ :=
  (t + 2 * ρ) ^ 2 * (t - 2 * ρ) ^ 2 * (1 + (ρ ^ 4)⁻¹ * (t + 2 * ρ) ^ 2)

private def cancelOdd (ρ t : ℝ) : ℝ := (3 * ρ + 60 / ρ) * (t + 2 * ρ) * (t - 2 * ρ) ^ 2

private def cancelBase (u : E) (ρ : ℝ) (θ : E) : ℝ :=
  cancelPoly ρ ⟪θ, u⟫_ℝ + ‖θ - ⟪θ, u⟫_ℝ • u‖ ^ 2

private def pertLoss (u : E) (ρ : ℝ) (φ : ℝ → ℝ) (i : Fin 2) (θ : E) : ℝ :=
  cancelBase u ρ θ + (if i = 0 then (1 : ℝ) else -1) * φ ⟪θ, u⟫_ℝ

private def pertLossMulti {S : ℕ} (u : E) (ρ : ℝ) (φ : ℝ → ℝ) (i : Fin S) (θ : E) : ℝ :=
  if i.1 = 0 then cancelBase u ρ θ + (S : ℝ) / 2 * φ ⟪θ, u⟫_ℝ
  else if i.1 = 1 then cancelBase u ρ θ - (S : ℝ) / 2 * φ ⟪θ, u⟫_ℝ
  else cancelBase u ρ θ

private lemma cancelBase_nonneg (u : E) (ρ : ℝ) (θ : E) : 0 ≤ cancelBase u ρ θ := by
  unfold cancelBase cancelPoly; positivity

private lemma totalLoss_pertLoss (u : E) (ρ : ℝ) (φ : ℝ → ℝ) :
    totalLoss (pertLoss u ρ φ) = cancelBase u ρ := by
  ext θ; rw [totalLoss_apply, Fin.sum_univ_two]; simp only [pertLoss]; norm_num; ring

private lemma pertLossMulti_decomp {S : ℕ} (hS : 2 ≤ S) (u : E) (ρ : ℝ) (φ : ℝ → ℝ)
    (i : Fin S) (θ : E) :
    pertLossMulti u ρ φ i θ = cancelBase u ρ θ +
      (if i = ⟨0, by omega⟩ then (S : ℝ) / 2 * φ ⟪θ, u⟫_ℝ else 0) +
      (if i = ⟨1, by omega⟩ then -((S : ℝ) / 2 * φ ⟪θ, u⟫_ℝ) else 0) := by
  unfold pertLossMulti
  by_cases h0 : i.1 = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0; simp [hi0]
  · by_cases h1 : i.1 = 1
    · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1; simp [hi1, sub_eq_add_neg]
    · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      simp [h0, h1, hi0, hi1]

private lemma totalLoss_pertLossMulti {S : ℕ} (hS : 2 ≤ S) (u : E) (ρ : ℝ) (φ : ℝ → ℝ) :
    totalLoss (pertLossMulti (S := S) u ρ φ) = cancelBase u ρ := by
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext θ; rw [totalLoss_apply]
  simp_rw [pertLossMulti_decomp hS u ρ φ _ θ, Finset.sum_add_distrib]
  simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hS0]

private lemma differentiable_cancelBase (u : E) (ρ : ℝ) : Differentiable ℝ (cancelBase u ρ) := by
  have hi := differentiable_id.inner ℝ (differentiable_const u)
  exact ((((differentiable_id.add_const _).pow 2).mul ((differentiable_id.sub_const _).pow 2)).mul
    ((differentiable_const _).add
      (((differentiable_id.add_const _).pow 2).const_mul _))).comp hi |>.add
    ((differentiable_id.sub (hi.smul_const u)).norm_sq ℝ)

private lemma inner_smul_unit {u : E} (hu : ‖u‖ = 1) (c : ℝ) : ⟪c • u, u⟫_ℝ = c := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]

private lemma cancelBase_anchor_zero {u : E} (hu : ‖u‖ = 1) (ρ : ℝ) :
    cancelBase u ρ ((-2 * ρ) • u) = 0 ∧ cancelBase u ρ ((2 * ρ) • u) = 0 := by
  constructor <;> simp [cancelBase, cancelPoly, inner_smul_unit hu]

private lemma orth_decomp_bounds {u ε : E} (hu : ‖u‖ = 1) {ρ : ℝ} (hε : ‖ε‖ ≤ ρ) :
    |⟪ε, u⟫_ℝ| ≤ ρ ∧ ‖ε - ⟪ε, u⟫_ℝ • u‖ ^ 2 ≤ ρ ^ 2 := by
  have hperp : ‖ε - ⟪ε, u⟫_ℝ • u‖ ^ 2 + ⟪ε, u⟫_ℝ ^ 2 = ‖ε‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    ring
  exact ⟨(abs_real_inner_le_norm ε u).trans (by rw [hu, mul_one]; exact hε),
    by linarith [sq_nonneg ⟪ε, u⟫_ℝ, show ‖ε‖ ^ 2 ≤ ρ ^ 2 by nlinarith [norm_nonneg ε]]⟩

private lemma cancelBase_add_smul {u : E} (hu : ‖u‖ = 1) (ρ s : ℝ) (ε : E) :
    cancelBase u ρ (s • u + ε) = cancelPoly ρ (s + ⟪ε, u⟫_ℝ) + ‖ε - ⟪ε, u⟫_ℝ • u‖ ^ 2 := by
  unfold cancelBase
  rw [inner_add_left, inner_smul_unit hu, add_smul, sub_add_eq_sub_sub, add_sub_cancel_left]

private lemma cancelBase_strict_min {u : E} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ}
    (hs : s = -2 * ρ ∨ s = 2 * ρ) (θ : E) (hθ : θ ∈ Metric.ball (s • u) (4 * ρ))
    (hne : θ ≠ s • u) : cancelBase u ρ (s • u) < cancelBase u ρ θ := by
  have ht := abs_lt.mp <| (abs_real_inner_le_norm (θ - s • u) u).trans_lt <| by
    simpa [Metric.mem_ball, dist_eq_norm, hu] using hθ
  have hz : cancelBase u ρ (s • u) = 0 := by
    rcases hs with rfl | rfl
    exacts [(cancelBase_anchor_zero hu ρ).1, (cancelBase_anchor_zero hu ρ).2]
  rw [hz, show θ = s • u + (θ - s • u) by abel, cancelBase_add_smul hu]
  set t := ⟪θ - s • u, u⟫_ℝ
  by_cases h0 : t = 0
  · linarith [show 0 < ‖θ - s • u - t • u‖ ^ 2 by
      simpa [h0] using sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
      show 0 ≤ cancelPoly ρ (s + t) from by unfold cancelPoly; positivity]
  · have hne1 : s + t + 2 * ρ ≠ 0 := by
      rcases hs with rfl | rfl <;> intro h <;> exact h0 (by linarith)
    have hne2 : s + t - 2 * ρ ≠ 0 := by
      rcases hs with rfl | rfl <;> intro h <;> exact h0 (by linarith)
    have hpos : 0 < cancelPoly ρ (s + t) := by unfold cancelPoly; positivity
    linarith [sq_nonneg ‖θ - s • u - t • u‖]

private lemma cancelBase_ball_bound {u : E} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (ε : E)
    (hε : ‖ε‖ ≤ ρ) : cancelBase u ρ ((-2 * ρ) • u + ε) ≤ 25 * ρ ^ 4 + 26 * ρ ^ 2 ∧
    cancelBase u ρ ((2 * ρ) • u + ε) ≤ 25 * ρ ^ 4 + 626 * ρ ^ 2 := by
  obtain ⟨ht, hperp⟩ := orth_decomp_bounds hu hε
  set t := ⟪ε, u⟫_ℝ; have htb := abs_le.mp ht; have ht2 : t ^ 2 ≤ ρ ^ 2 := by nlinarith
  have hm : (t - 4 * ρ) ^ 2 ≤ 25 * ρ ^ 2 := by nlinarith
  have hp : (4 * ρ + t) ^ 2 ≤ 25 * ρ ^ 2 := by nlinarith
  have hpoly : ∀ (x y C D : ℝ), x ^ 2 ≤ C * ρ ^ 2 → y ^ 2 ≤ D * ρ ^ 2 → 0 ≤ C → 0 ≤ D →
      x ^ 2 * y ^ 2 * (1 + (ρ ^ 4)⁻¹ * x ^ 2) ≤ C * D * ρ ^ 4 + C ^ 2 * D * ρ ^ 2 :=
    fun x y C D hx hy hC hD ↦ (mul_le_mul (mul_le_mul hx hy (sq_nonneg _) (by positivity))
      (add_le_add_right (mul_le_mul_of_nonneg_left hx (by positivity)) 1) (by positivity)
      (by positivity)).trans_eq (by field_simp)
  rw [cancelBase_add_smul hu, cancelBase_add_smul hu]; constructor
  · rw [show cancelPoly ρ (-2 * ρ + t) = t ^ 2 * (t - 4 * ρ) ^ 2 * (1 + (ρ ^ 4)⁻¹ * t ^ 2)
      by unfold cancelPoly; ring]
    linarith [hpoly t (t - 4 * ρ) 1 25 (by linarith) hm zero_le_one (by norm_num)]
  · rw [show cancelPoly ρ (2 * ρ + t) = (4 * ρ + t) ^ 2 * t ^ 2 *
      (1 + (ρ ^ 4)⁻¹ * (4 * ρ + t) ^ 2) by unfold cancelPoly; ring]
    linarith [hpoly (4 * ρ + t) t 25 1 hp (by linarith) (by norm_num) zero_le_one]

private lemma cancelBase_indivSharpness_bounds {u : E} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    indivSharpness (cancelBase u ρ) ρ ((-2 * ρ) • u) ≤ 25 * ρ ^ 4 + 26 * ρ ^ 2 ∧
      25 * ρ ^ 4 + 625 * ρ ^ 2 ≤ indivSharpness (cancelBase u ρ) ρ ((2 * ρ) • u) := by
  refine ⟨indivSharpness_le_of_forall hρ.le _ fun ε hε ↦ by
    rw [(cancelBase_anchor_zero hu ρ).1, sub_zero]; exact (cancelBase_ball_bound hu hρ ε hε).1, ?_⟩
  have hbdd := bddAbove_sharpnessSet_of_forall (f := cancelBase u ρ) (ρ := ρ)
      (B := 25 * ρ ^ 4 + 626 * ρ ^ 2) ((2 * ρ) • u) fun ε hε ↦ by
    rw [(cancelBase_anchor_zero hu ρ).2, sub_zero]; exact (cancelBase_ball_bound hu hρ ε hε).2
  have heval : cancelBase u ρ ((2 * ρ) • u + ρ • u) - cancelBase u ρ ((2 * ρ) • u) =
      25 * ρ ^ 4 + 625 * ρ ^ 2 := by
    rw [← add_smul, (cancelBase_anchor_zero hu ρ).2, sub_zero]
    unfold cancelBase cancelPoly; rw [inner_smul_unit hu, sub_self, norm_zero]; field_simp; ring
  simpa only [heval] using sub_le_indivSharpness hbdd
    (by rw [norm_smul, Real.norm_of_nonneg hρ.le, hu, mul_one] : ‖ρ • u‖ ≤ ρ)

private lemma pertLoss_eq_pertLossMulti (u : E) (ρ : ℝ) (φ : ℝ → ℝ) :
    pertLoss u ρ φ = pertLossMulti (S := 2) u ρ φ := by
  ext i θ; fin_cases i
  · simp [pertLoss, pertLossMulti]
  · simp [pertLoss, pertLossMulti]; ring

private lemma globalSharpness_pertLoss_bounds {u : E} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (φ : ℝ → ℝ) :
    globalSharpness (pertLoss u ρ φ) ρ ((-2 * ρ) • u) ≤ 25 * ρ ^ 4 + 26 * ρ ^ 2 ∧
      25 * ρ ^ 4 + 625 * ρ ^ 2 ≤ globalSharpness (pertLoss u ρ φ) ρ ((2 * ρ) • u) := by
  rw [globalSharpness_apply, globalSharpness_apply, totalLoss_pertLoss]
  exact cancelBase_indivSharpness_bounds hu hρ

private lemma avgIndivSharpness_pertLossMulti_bounds {S : ℕ} (hS : 2 ≤ S) {u : E} (hu : ‖u‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ℝ → ℝ} {B₁ B₂ : ℝ}
    (hφ₁ : ∀ t : ℝ, |t| ≤ ρ → |φ (-2 * ρ + t) - φ (-2 * ρ)| ≤ B₁)
    (hφ₂ : ∀ t : ℝ, |t| ≤ ρ → |φ (2 * ρ + t) - φ (2 * ρ)| ≤ B₂) :
    (φ (-2 * ρ + ρ) - φ (-2 * ρ + -ρ)) / 2 ≤
      avgIndivSharpness (pertLossMulti (S := S) u ρ φ) ρ ((-2 * ρ) • u) ∧
    avgIndivSharpness (pertLossMulti (S := S) u ρ φ) ρ ((2 * ρ) • u) ≤
      25 * ρ ^ 4 + 626 * ρ ^ 2 + B₂ := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  let i₀ : Fin S := ⟨0, by omega⟩; let i₁ : Fin S := ⟨1, by omega⟩
  have hne10 : i₁ ≠ i₀ := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  have hi01 : i₁ ∈ (Finset.univ : Finset (Fin S)).erase i₀ :=
    Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ _⟩
  refine ⟨?_, ?_⟩
  · have hbdd (i : Fin S) : BddAbove {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧
        r = pertLossMulti u ρ φ i ((-2 * ρ) • u + ε) - pertLossMulti u ρ φ i ((-2 * ρ) • u)} :=
      bddAbove_sharpnessSet_of_forall (B := (25 * ρ ^ 4 + 26 * ρ ^ 2) + (S : ℝ) / 2 * B₁) _
        fun ε hε ↦ by
          have hb := (cancelBase_ball_bound hu hρ ε hε).1
          have hz := (cancelBase_anchor_zero hu ρ).1
          have hmul : |(S : ℝ) / 2 * (φ (-2 * ρ + ⟪ε, u⟫_ℝ) - φ (-2 * ρ))| ≤
              (S : ℝ) / 2 * B₁ := by
            rw [abs_mul, abs_of_pos (half_pos hSpos)]
            exact mul_le_mul_of_nonneg_left (hφ₁ _ (orth_decomp_bounds hu hε).1) (half_pos hSpos).le
          have hm := abs_le.mp hmul
          unfold pertLossMulti; rw [inner_add_left, inner_smul_unit hu, hz]; split_ifs <;> linarith
    have hs0 := sub_le_indivSharpness (hbdd i₀)
      (by rw [norm_smul, Real.norm_of_nonneg hρ.le, hu, mul_one] : ‖ρ • u‖ ≤ ρ)
    have hs1 := sub_le_indivSharpness (hbdd i₁)
      (by rw [norm_smul, norm_neg, Real.norm_of_nonneg hρ.le, hu, mul_one] : ‖(-ρ) • u‖ ≤ ρ)
    have h0eq : pertLossMulti u ρ φ i₀ ((-2 * ρ) • u + ρ • u) -
        pertLossMulti u ρ φ i₀ ((-2 * ρ) • u) =
        cancelBase u ρ ((-2 * ρ) • u + ρ • u) + (S : ℝ) / 2 * (φ (-2 * ρ + ρ) - φ (-2 * ρ)) := by
      unfold pertLossMulti
      rw [show i₀.1 = 0 from rfl, (cancelBase_anchor_zero hu ρ).1, inner_add_left,
        inner_smul_unit hu, inner_smul_unit hu]
      split_ifs <;> first | contradiction | ring
    have h1eq : pertLossMulti u ρ φ i₁ ((-2 * ρ) • u + (-ρ) • u) -
        pertLossMulti u ρ φ i₁ ((-2 * ρ) • u) =
        cancelBase u ρ ((-2 * ρ) • u + (-ρ) • u) -
          (S : ℝ) / 2 * (φ (-2 * ρ + -ρ) - φ (-2 * ρ)) := by
      unfold pertLossMulti
      rw [show i₁.1 = 1 from rfl, (cancelBase_anchor_zero hu ρ).1, inner_add_left,
        inner_smul_unit hu, inner_smul_unit hu]
      split_ifs <;> first | contradiction | ring
    rw [h0eq] at hs0; rw [h1eq] at hs1
    have hsum : indivSharpness (pertLossMulti u ρ φ i₀) ρ ((-2 * ρ) • u) +
        indivSharpness (pertLossMulti u ρ φ i₁) ρ ((-2 * ρ) • u) ≤
        ∑ i : Fin S, indivSharpness (pertLossMulti u ρ φ i) ρ ((-2 * ρ) • u) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hi01]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ ((Finset.univ.erase i₀).erase i₁)) ↦
        indivSharpness_nonneg (pertLossMulti u ρ φ i) hρ.le ((-2 * ρ) • u)]
    rw [avgIndivSharpness_apply]
    have hlow : (S : ℝ) / 2 * (φ (-2 * ρ + ρ) - φ (-2 * ρ + -ρ)) ≤
        ∑ i : Fin S, indivSharpness (pertLossMulti u ρ φ i) ρ ((-2 * ρ) • u) := by
      linarith [cancelBase_nonneg u ρ ((-2 * ρ) • u + ρ • u),
        cancelBase_nonneg u ρ ((-2 * ρ) • u + (-ρ) • u)]
    exact (le_of_eq (by field_simp [hSpos.ne'])).trans
      (mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hSpos.le))
  · have hi (i : Fin S) : indivSharpness (pertLossMulti u ρ φ i) ρ ((2 * ρ) • u) ≤
        (25 * ρ ^ 4 + 626 * ρ ^ 2) + (if i = i₀ then (S : ℝ) / 2 * B₂ else 0) +
          (if i = i₁ then (S : ℝ) / 2 * B₂ else 0) :=
      indivSharpness_le_of_forall hρ.le _ fun ε hε ↦ by
        have hb := (cancelBase_ball_bound hu hρ ε hε).2
        have hz := (cancelBase_anchor_zero hu ρ).2
        have hmul : |(S : ℝ) / 2 * (φ (2 * ρ + ⟪ε, u⟫_ℝ) - φ (2 * ρ))| ≤ (S : ℝ) / 2 * B₂ := by
          rw [abs_mul, abs_of_pos (half_pos hSpos)]
          exact mul_le_mul_of_nonneg_left (hφ₂ _ (orth_decomp_bounds hu hε).1) (half_pos hSpos).le
        have hm := abs_le.mp hmul
        unfold pertLossMulti; rw [inner_add_left, inner_smul_unit hu, hz]
        have hi0_iff : i.1 = 0 ↔ i = i₀ := ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
        have hi1_iff : i.1 = 1 ↔ i = i₁ := ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
        simp only [hi0_iff, hi1_iff]; split_ifs <;> linarith
    rw [avgIndivSharpness_apply]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i)
      (inv_nonneg.mpr hSpos.le)).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hSpos.ne']; ring

private lemma cancelOdd_ball_bounds {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : |t| ≤ ρ) :
    |cancelOdd ρ (-2 * ρ + t) - cancelOdd ρ (-2 * ρ)| ≤ 25 * (3 * ρ + 60 / ρ) * ρ ^ 3 ∧
    |cancelOdd ρ (2 * ρ + t) - cancelOdd ρ (2 * ρ)| ≤ 5 * (3 * ρ + 60 / ρ) * ρ ^ 3 := by
  have htb := abs_le.mp ht; have hc : 0 < 3 * ρ + 60 / ρ := by positivity
  have hmul : ∀ (x y A B : ℝ), |x| ≤ A * ρ → y ^ 2 ≤ B * ρ ^ 2 → 0 ≤ A → 0 ≤ B →
      |(3 * ρ + 60 / ρ) * x * y ^ 2| ≤ A * B * (3 * ρ + 60 / ρ) * ρ ^ 3 :=
    fun x y A B hx hy hA hB ↦ by
      rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (sq_nonneg y)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hx hc.le) hy (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · rw [show cancelOdd ρ (-2 * ρ + t) - cancelOdd ρ (-2 * ρ) =
      (3 * ρ + 60 / ρ) * t * (t - 4 * ρ) ^ 2 by unfold cancelOdd; ring]
    simpa only [one_mul] using hmul t (t - 4 * ρ) 1 25 (by linarith) (by nlinarith)
      zero_le_one (by norm_num)
  · rw [show cancelOdd ρ (2 * ρ + t) - cancelOdd ρ (2 * ρ) =
      (3 * ρ + 60 / ρ) * (4 * ρ + t) * t ^ 2 by unfold cancelOdd; ring]
    simpa only [mul_one] using hmul (4 * ρ + t) t 5 1 (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by nlinarith) (by norm_num) zero_le_one

/-- On any nontrivial real inner product space `E`, for any `S ≥ 2` domains and any perturbation
radius `ρ > 0`, there exist differentiable domain losses `L : Fin S → E → ℝ` and strict global
minima `θ₁, θ₂ : E` of `totalLoss L` such that `globalSharpness L ρ θ₁ < globalSharpness L ρ θ₂`
while `avgIndivSharpness L ρ θ₂ < avgIndivSharpness L ρ θ₁`. -/
theorem proposition_cancel_out_multiDomain [Nontrivial E] {S : ℕ} (hS : 2 ≤ S) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ (L : Fin S → E → ℝ) (θ₁ θ₂ : E), (∀ i : Fin S, Differentiable ℝ (L i)) ∧
      IsMinOn (totalLoss L) Set.univ θ₁ ∧ IsMinOn (totalLoss L) Set.univ θ₂ ∧
      IsLocalMin (totalLoss L) θ₁ ∧ IsLocalMin (totalLoss L) θ₂ ∧
      (∀ θ ∈ Metric.ball θ₁ (4 * ρ), θ ≠ θ₁ → totalLoss L θ₁ < totalLoss L θ) ∧
      (∀ θ ∈ Metric.ball θ₂ (4 * ρ), θ ≠ θ₂ → totalLoss L θ₂ < totalLoss L θ) ∧
      globalSharpness L ρ θ₁ < globalSharpness L ρ θ₂ ∧
      avgIndivSharpness L ρ θ₂ < avgIndivSharpness L ρ θ₁ := by
  obtain ⟨u, hu⟩ := exists_unit_vector (E := E)
  let L := pertLossMulti (S := S) u ρ (cancelOdd ρ)
  have htot : totalLoss L = cancelBase u ρ := totalLoss_pertLossMulti hS u ρ _
  have hodd : Differentiable ℝ (fun θ : E ↦ cancelOdd ρ ⟪θ, u⟫_ℝ) :=
    (((differentiable_id.add_const (2 * ρ)).const_mul (3 * ρ + 60 / ρ)).mul
      ((differentiable_id.sub_const (2 * ρ)).pow 2)).comp
        (differentiable_id.inner ℝ (differentiable_const u))
  have hdiff (i : Fin S) : Differentiable ℝ (L i) := by
    change Differentiable ℝ (fun θ : E ↦ pertLossMulti u ρ (cancelOdd ρ) i θ)
    by_cases h0 : i.1 = 0
    · simpa [pertLossMulti, h0] using (differentiable_cancelBase u ρ).fun_add (hodd.const_mul _)
    · by_cases h1 : i.1 = 1
      · simpa [pertLossMulti, h0, h1] using
          (differentiable_cancelBase u ρ).fun_sub (hodd.const_mul _)
      · simpa [pertLossMulti, h0, h1] using differentiable_cancelBase u ρ
  obtain ⟨hg1, hg2⟩ := cancelBase_indivSharpness_bounds hu hρ
  obtain ⟨ha1, ha2⟩ := avgIndivSharpness_pertLossMulti_bounds hS hu hρ
    (fun t ht ↦ (cancelOdd_ball_bounds hρ ht).1) (fun t ht ↦ (cancelOdd_ball_bounds hρ ht).2)
  have hgap : (cancelOdd ρ (-2 * ρ + ρ) - cancelOdd ρ (-2 * ρ + -ρ)) / 2 -
      (25 * ρ ^ 4 + 626 * ρ ^ 2 + 5 * (3 * ρ + 60 / ρ) * ρ ^ 3) =
      11 * ρ ^ 4 + 94 * ρ ^ 2 := by unfold cancelOdd; field_simp; ring
  have hmin : ∀ {s : ℝ}, cancelBase u ρ (s • u) = 0 → IsMinOn (totalLoss L) Set.univ (s • u) :=
    fun hz θ _ ↦ by rw [htot, hz]; exact cancelBase_nonneg u ρ θ
  have hm₁ := hmin (cancelBase_anchor_zero hu ρ).1; have hm₂ := hmin (cancelBase_anchor_zero hu ρ).2
  refine ⟨L, (-2 * ρ) • u, (2 * ρ) • u, hdiff, hm₁, hm₂, hm₁.isLocalMin Filter.univ_mem,
    hm₂.isLocalMin Filter.univ_mem, by rw [htot]; exact cancelBase_strict_min hu hρ (Or.inl rfl),
    by rw [htot]; exact cancelBase_strict_min hu hρ (Or.inr rfl), ?_,
    by linarith [show 0 < 11 * ρ ^ 4 + 94 * ρ ^ 2 by positivity]⟩
  rw [globalSharpness_apply, globalSharpness_apply, htot]; nlinarith [sq_pos_of_pos hρ]

/-- Smaller global sharpness at a local minimum of a multi-domain (`S ≥ 2`) total loss does not
imply smaller average individual sharpness. -/
theorem fakeFlatMinima_not_implies_multiDomain [Nontrivial E] {S : ℕ} (hS : 2 ≤ S) {ρ : ℝ}
    (hρ : 0 < ρ) : ¬ (∀ (L : Fin S → E → ℝ) (θ₁ θ₂ : E),
      IsLocalMin (totalLoss L) θ₁ → IsLocalMin (totalLoss L) θ₂ →
      globalSharpness L ρ θ₁ < globalSharpness L ρ θ₂ →
      avgIndivSharpness L ρ θ₁ < avgIndivSharpness L ρ θ₂) := by
  intro h; obtain ⟨L, θ₁, θ₂, _, _, _, h1, h2, _, _, hg, ha⟩ :=
    proposition_cancel_out_multiDomain (E := E) hS hρ
  exact not_lt_of_gt ha (h L θ₁ θ₂ h1 h2 hg)

/-- On any nontrivial real inner product space `E` and for any perturbation radius `ρ > 0`, there
exist differentiable domain losses `L : Fin 2 → E → ℝ` and strict global minima `θ₁, θ₂ : E` of
`totalLoss L` such that `globalSharpness L ρ θ₁ < globalSharpness L ρ θ₂` while
`avgIndivSharpness L ρ θ₂ < avgIndivSharpness L ρ θ₁`. -/
theorem proposition_cancel_out [Nontrivial E] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (L : Fin 2 → E → ℝ) (θ₁ θ₂ : E), (∀ i : Fin 2, Differentiable ℝ (L i)) ∧
      IsMinOn (totalLoss L) Set.univ θ₁ ∧ IsMinOn (totalLoss L) Set.univ θ₂ ∧
      IsLocalMin (totalLoss L) θ₁ ∧ IsLocalMin (totalLoss L) θ₂ ∧
      (∀ θ ∈ Metric.ball θ₁ (4 * ρ), θ ≠ θ₁ → totalLoss L θ₁ < totalLoss L θ) ∧
      (∀ θ ∈ Metric.ball θ₂ (4 * ρ), θ ≠ θ₂ → totalLoss L θ₂ < totalLoss L θ) ∧
      globalSharpness L ρ θ₁ < globalSharpness L ρ θ₂ ∧
      avgIndivSharpness L ρ θ₂ < avgIndivSharpness L ρ θ₁ :=
  proposition_cancel_out_multiDomain (by decide) hρ

/-- Smaller global sharpness at a local minimum of the two-domain total loss does not imply
smaller average individual sharpness. -/
theorem fakeFlatMinima_not_implies [Nontrivial E] {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ (∀ (L : Fin 2 → E → ℝ) (θ₁ θ₂ : E), IsLocalMin (totalLoss L) θ₁ →
      IsLocalMin (totalLoss L) θ₂ → globalSharpness L ρ θ₁ < globalSharpness L ρ θ₂ →
      avgIndivSharpness L ρ θ₁ < avgIndivSharpness L ρ θ₂) :=
  fakeFlatMinima_not_implies_multiDomain (by decide) hρ

end CancelOutConstruction

/-! ### 2. Appendix B.1 Mechanism 1: Quadratic Sharpness and Hessian Eigenvalue Cancellation -/

section HessianMechanism

/-- Quadratic loss `(1 / 2) * ⟪x, H.toEuclideanLin x⟫_ℝ` on `EuclideanSpace ℝ ι`. -/
def quadLoss {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ

/-- Defining equation for `quadLoss`. -/
theorem quadLoss_def {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) :
    quadLoss H = fun x ↦ (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ := by rfl

/-- Evaluation formula for `quadLoss`. -/
@[simp] theorem quadLoss_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : quadLoss H x = (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ := by rfl

/-- A quadratic loss vanishes at the origin. -/
theorem quadLoss_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) :
    quadLoss H 0 = 0 := by simp

/-- Every quadratic loss is stationary (`HasFDerivAt (quadLoss H) 0 0`) at the origin. -/
theorem hasFDerivAt_quadLoss_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) :
    HasFDerivAt (quadLoss H) (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) 0 := by
  let T := H.toEuclideanLin.toContinuousLinearMap
  have hinner := (hasFDerivAt_id (0 : EuclideanSpace ℝ ι)).inner ℝ T.hasFDerivAt
  rw [show fderivInnerCLM ℝ (id (0 : EuclideanSpace ℝ ι), T 0) ∘SL
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod T = 0 by
    ext v; simp [fderivInnerCLM_apply]] at hinner
  simpa [smul_zero] using (hinner.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [quadLoss_apply, T])

/-- When `H` is positive semidefinite, `0` is a global (and local) minimum of `quadLoss H`. -/
theorem quadLoss_isMin_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) :
    IsMinOn (quadLoss H) Set.univ 0 ∧ IsLocalMin (quadLoss H) 0 := by
  have hmin : IsMinOn (quadLoss H) Set.univ 0 := fun x _ ↦ by
    change quadLoss H 0 ≤ quadLoss H x; rw [quadLoss_zero, quadLoss_apply]
    exact mul_nonneg (by norm_num) (by
      simpa only [RCLike.re_to_real, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, star_trivial, dotProduct, mul_comm] using
        hH.re_dotProduct_nonneg x.ofLp)
  exact ⟨hmin, hmin.isLocalMin Filter.univ_mem⟩

/-- **Exact quadratic sharpness formula**: for any symmetric matrix `H` on `EuclideanSpace ℝ ι`
(`Fintype.card ι > 0`) with nonnegative largest ascending eigenvalue `λ_max(H) ≥ 0` and any
radius `ρ ≥ 0`, `indivSharpness (quadLoss H) ρ 0 = (1 / 2) * ρ ^ 2 * λ_max(H)`. -/
theorem quadLoss_indivSharpness_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 0 < Fintype.card ι) {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (hmax : 0 ≤ hH.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    indivSharpness (quadLoss H) ρ 0 = (1 / 2 : ℝ) * ρ ^ 2 *
        hH.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hn
  set lam : ℝ := hH.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩
  have hle : ∀ ε : EuclideanSpace ℝ ι, ‖ε‖ ≤ ρ →
      quadLoss H (0 + ε) - quadLoss H 0 ≤ (1 / 2 : ℝ) * ρ ^ 2 * lam := fun ε hε ↦ by
    rw [zero_add, quadLoss_zero, sub_zero, quadLoss_apply]
    by_cases h0 : ε = 0
    · subst h0; simp only [map_zero, inner_zero_right, mul_zero]; positivity
    · have hray := Matrix.rayleighQuotient_eq_re_inner_div_sq_norm H ε
      rw [RCLike.re_to_real, real_inner_comm] at hray
      have hquad : ⟪ε, H.toEuclideanLin ε⟫_ℝ = Matrix.rayleighQuotient H ε.ofLp * ‖ε‖ ^ 2 := by
        rw [hray, div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr h0)).ne']
      linarith [(mul_le_mul_of_nonneg_right (hH.rayleighQuotient_le_eigenvaluesInc_last
          (fun (h : ε.ofLp = 0) ↦ h0 (by ext i; exact congrFun h i))) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (show ‖ε‖ ^ 2 ≤ ρ ^ 2 by nlinarith [norm_nonneg ε]) hmax)]
  refine le_antisymm (indivSharpness_le_of_forall hρ 0 hle) ?_
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let v := hH.eigenvectorBasis (e ⟨0, hn⟩)
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one _
  have heig : hH.eigenvalues (e ⟨0, hn⟩) = lam := by
    dsimp only [Matrix.IsHermitian.eigenvalues]
    rw [e.symm_apply_apply, ← hH.eigenvaluesInc_rev_eq_eigenvalues₀,
      show (⟨0, hn⟩ : Fin (Fintype.card ι)).rev = ⟨Fintype.card ι - 1, _⟩ from Fin.ext (by simp)]
  have hv_eig : H.toEuclideanLin v = lam • v := PiLp.ext fun j ↦ by
    simpa only [v, Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, heig]
      using congrFun (hH.mulVec_eigenvectorBasis (e ⟨0, hn⟩)) j
  have heval : quadLoss H (0 + ρ • v) - quadLoss H 0 = (1 / 2 : ℝ) * ρ ^ 2 * lam := by
    rw [zero_add, quadLoss_zero, sub_zero, quadLoss_apply]
    simp only [map_smul, hv_eig, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]; ring
  simpa only [heval] using sub_le_indivSharpness (bddAbove_sharpnessSet_of_forall _ hle)
    (by rw [norm_smul, Real.norm_of_nonneg hρ, hv_norm, mul_one] : ‖ρ • v‖ ≤ ρ)

/-- Exact quadratic sharpness formula on `EuclideanSpace ℝ (Fin n)` (`n > 0`) for any
positive semidefinite matrix `H`. -/
theorem quadLoss_indivSharpness_eq_fin {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    indivSharpness (quadLoss H) ρ 0 = (1 / 2 : ℝ) * ρ ^ 2 * hH.isHermitian.eigenvaluesInc
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simpa using hn) zero_lt_one⟩ :=
  quadLoss_indivSharpness_eq (by simpa using hn) hH.isHermitian (hH.eigenvaluesInc_nonneg _) hρ

private lemma totalLoss_quadLoss {S : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Fin S → Matrix ι ι ℝ) :
    totalLoss (fun i ↦ quadLoss (H i)) = quadLoss ((S : ℝ)⁻¹ • ∑ i : Fin S, H i) := by
  ext x; simp only [totalLoss_apply, quadLoss_apply, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply, inner_smul_right, inner_sum, ← Finset.mul_sum]; ring

/-- Global sharpness of a family of PSD quadratic losses never exceeds average individual
sharpness, matching Weyl subadditivity `\lambda_{\max}(\sum_i H_i) \le \sum_i \lambda_{\max}(H_i)`.
-/
theorem quadLoss_globalSharpness_le_avgIndivSharpness {S : ℕ} (hS : 0 < S) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hn : 0 < Fintype.card ι) (H : Fin S → Matrix ι ι ℝ)
    (hH : ∀ i, (H i).PosSemidef) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    globalSharpness (fun i ↦ quadLoss (H i)) ρ 0 ≤
      avgIndivSharpness (fun i ↦ quadLoss (H i)) ρ 0 := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hsum_psd := Matrix.posSemidef_sum Finset.univ fun i _ ↦ hH i
  have hsum_herm := hsum_psd.isHermitian; have havg_herm := hsum_herm.smul_real (S : ℝ)⁻¹
  rw [globalSharpness_apply, totalLoss_quadLoss, quadLoss_indivSharpness_eq hn havg_herm
    (by rw [hsum_herm.eigenvaluesInc_smul_real_of_nonneg (inv_nonneg.mpr hSpos.le) havg_herm]
        exact mul_nonneg (inv_nonneg.mpr hSpos.le) (hsum_psd.eigenvaluesInc_nonneg _)) hρ,
    avgIndivSharpness_apply]
  simp_rw [quadLoss_indivSharpness_eq hn (hH _).isHermitian ((hH _).eigenvaluesInc_nonneg _) hρ]
  rw [hsum_herm.eigenvaluesInc_smul_real_of_nonneg (inv_nonneg.mpr hSpos.le) havg_herm,
    ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hsum_herm.eigenvaluesInc_last_fintype_sum_le H (fun i ↦ (hH i).isHermitian) hn)
    (inv_nonneg.mpr hSpos.le)) (by positivity)).trans_eq (by ring)

/-- **Strict Weyl subadditivity corollary** from
`Matrix.exists_strict_eigenvaluesInc_add_lt_fin_two`: there exist symmetric `2 × 2` matrices
whose sum has strictly smaller largest eigenvalue than the sum of their largest eigenvalues. -/
theorem strict_top_eigenvalue_subadditivity_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian),
      hAB.eigenvaluesInc 1 < hA.eigenvaluesInc 1 + hB.eigenvaluesInc 1 := by
  obtain ⟨A, B, hA, hB, hAB, _, hlt⟩ := Matrix.exists_strict_eigenvaluesInc_add_lt_fin_two
  exact ⟨A, B, hA, hB, hAB, hlt⟩

private lemma eigenvaluesInc_diag_two_max (a b : ℝ)
    (hD : (Matrix.diagonal (![a, b] : Fin 2 → ℝ)).IsHermitian) :
    hD.eigenvaluesInc 1 = max a b := by
  have hmono : ∀ {x y : ℝ}, x ≤ y →
      (Matrix.isHermitian_diagonal (![x, y] : Fin 2 → ℝ)).eigenvaluesInc 1 = y := fun hxy ↦ by
    rw [(Matrix.isHermitian_diagonal _).eigenvaluesInc_diagonal (𝕜 := ℝ)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 1]; rfl
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact hmono hab
  · rw [max_eq_left hba]; have hD' := Matrix.isHermitian_diagonal (![b, a] : Fin 2 → ℝ)
    rw [← congrFun (Matrix.IsHermitian.eigenvaluesInc_congr (by ext i j; fin_cases i <;>
        fin_cases j <;> simp) (hD'.reindex (Equiv.swap (0 : Fin 2) 1)) hD) 1,
      hD'.eigenvaluesInc_reindex (Equiv.swap (0 : Fin 2) 1) 1,
      show Fin.cast (Fintype.card_congr (Equiv.swap (0 : Fin 2) 1)).symm
        (1 : Fin (Fintype.card (Fin 2))) = 1 from by decide]
    exact hmono hba

/-- Explicit positive-definite Hessian pair `H₁ = diag(5, 1), H₂ = diag(1, 5)` vs.
`H₁' = diag(4, 4), H₂' = diag(4, 4)` at stationary global minima (`∇ L_i(0) = 0`, `H(0) ≻ 0`),
reversing the ordering of global and average individual sharpness for every `ρ > 0`. -/
theorem hessian_cancellation_witness :
    ∃ (H H' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (hH : ∀ i, (H i).PosDef) (hH' : ∀ i, (H' i).PosDef)
      (hAvg : ((2 : ℝ)⁻¹ • (H 0 + H 1)).PosDef)
      (hAvg' : ((2 : ℝ)⁻¹ • (H' 0 + H' 1)).PosDef),
      hAvg.isHermitian.eigenvaluesInc 1 < hAvg'.isHermitian.eigenvaluesInc 1 ∧
      ((hH' 0).isHermitian.eigenvaluesInc 1 + (hH' 1).isHermitian.eigenvaluesInc 1) / 2 <
        ((hH 0).isHermitian.eigenvaluesInc 1 + (hH 1).isHermitian.eigenvaluesInc 1) / 2 ∧
      (∀ i, HasFDerivAt (quadLoss (H i)) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 ∧
        HasFDerivAt (quadLoss (H' i)) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0) ∧
      (∀ {ρ : ℝ}, 0 < ρ →
        globalSharpness (fun i ↦ quadLoss (H i)) ρ 0 <
          globalSharpness (fun i ↦ quadLoss (H' i)) ρ 0 ∧
        avgIndivSharpness (fun i ↦ quadLoss (H' i)) ρ 0 <
          avgIndivSharpness (fun i ↦ quadLoss (H i)) ρ 0) := by
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Matrix.diagonal ![5, 1], Matrix.diagonal ![1, 5]]
  let H' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Matrix.diagonal ![4, 4], Matrix.diagonal ![4, 4]]
  have hpd : ∀ {a b : ℝ}, 0 < a → 0 < b → (Matrix.diagonal (![a, b] : Fin 2 → ℝ)).PosDef :=
    fun ha hb ↦ Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> assumption
  have hH : ∀ i : Fin 2, (H i).PosDef :=
    fun i ↦ by fin_cases i <;> exact hpd (by norm_num) (by norm_num)
  have hH' : ∀ i : Fin 2, (H' i).PosDef :=
    fun i ↦ by fin_cases i <;> exact hpd (by norm_num) (by norm_num)
  have hAvg_eq : (2 : ℝ)⁻¹ • (H 0 + H 1) = Matrix.diagonal ![3, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H] <;> norm_num
  have hAvg'_eq : (2 : ℝ)⁻¹ • (H' 0 + H' 1) = Matrix.diagonal ![4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H'] <;> norm_num
  have hAvg : ((2 : ℝ)⁻¹ • (H 0 + H 1)).PosDef := hAvg_eq ▸ hpd (by norm_num) (by norm_num)
  have hAvg' : ((2 : ℝ)⁻¹ • (H' 0 + H' 1)).PosDef := hAvg'_eq ▸ hpd (by norm_num) (by norm_num)
  have hdiag : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) {a b : ℝ},
      A = Matrix.diagonal ![a, b] → hA.isHermitian.eigenvaluesInc 1 = max a b := by
    intro A hA a b hEq
    rw [congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hEq hA.isHermitian
      (Matrix.isHermitian_diagonal _)) 1, eigenvaluesInc_diag_two_max]
  have hlamH : ∀ i : Fin 2, (hH i).isHermitian.eigenvaluesInc 1 = 5 := fun i ↦ by
    fin_cases i <;> [rw [hdiag (hH 0) rfl]; rw [hdiag (hH 1) rfl]] <;> norm_num
  have hlam' : ∀ i : Fin 2, (hH' i).isHermitian.eigenvaluesInc 1 = 4 :=
    fun i ↦ by rw [hdiag (hH' i) (by fin_cases i <;> rfl)]; norm_num
  have hlamA : hAvg.isHermitian.eigenvaluesInc 1 = 3 := by rw [hdiag hAvg hAvg_eq]; norm_num
  have hlamA' : hAvg'.isHermitian.eigenvaluesInc 1 = 4 := by rw [hdiag hAvg' hAvg'_eq]; norm_num
  refine ⟨H, H', hH, hH', hAvg, hAvg', by linarith,
    by rw [hlamH 0, hlamH 1, hlam' 0, hlam' 1]; norm_num,
    fun i ↦ ⟨hasFDerivAt_quadLoss_zero _, hasFDerivAt_quadLoss_zero _⟩, fun {ρ} hρ ↦ ?_⟩
  have hval : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) {lam : ℝ},
      hA.isHermitian.eigenvaluesInc 1 = lam →
      indivSharpness (quadLoss A) ρ 0 = (1 / 2 : ℝ) * ρ ^ 2 * lam := by
    intro A hA lam hl; rw [quadLoss_indivSharpness_eq_fin (by decide) hA.posSemidef hρ.le,
      show (⟨Fintype.card (Fin 2) - 1, _⟩ : Fin (Fintype.card (Fin 2))) = 1 from by decide, hl]
  rw [globalSharpness_apply, globalSharpness_apply, totalLoss_quadLoss, totalLoss_quadLoss,
    avgIndivSharpness_apply, avgIndivSharpness_apply]
  simp only [Fin.sum_univ_two, Nat.cast_ofNat, hval hAvg hlamA, hval hAvg' hlamA',
    hval (hH 0) (hlamH 0), hval (hH 1) (hlamH 1), hval (hH' 0) (hlam' 0), hval (hH' 1) (hlam' 1)]
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ; exact ⟨by linarith, by linarith⟩

end HessianMechanism

/-! ### 3. Appendix B.1 Mechanism 2: Canceling Opposite Gradients -/

section GradientMechanism

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gradient cancellation at a stationary point**: when two domain losses have opposite
Fréchet derivatives `innerSL ℝ g` and `innerSL ℝ (-g)` at `θ`, `totalLoss L` has derivative `0`
at `θ` even when `g ≠ 0`. -/
theorem hasFDerivAt_totalLoss_zero_of_opposite {L : Fin 2 → E → ℝ} {θ g : E}
    (h₀ : HasFDerivAt (L 0) (innerSL ℝ g) θ) (h₁ : HasFDerivAt (L 1) (innerSL ℝ (-g)) θ) :
    HasFDerivAt (totalLoss L) (0 : E →L[ℝ] ℝ) θ := by
  have hzero : (2 : ℝ)⁻¹ • (innerSL ℝ g + innerSL ℝ (-g)) = 0 := by ext v; simp
  simpa [hzero] using ((h₀.add h₁).const_smul (2 : ℝ)⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      rw [totalLoss_apply, Fin.sum_univ_two]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul])

/-- **First-order sharpness expansion**: if `f` has gradient `g` at `θ`
(`HasFDerivAt f (innerSL ℝ g) θ`), then `indivSharpness f ρ θ = ‖g‖ * ρ + o(ρ)` as `ρ → 0⁺`. -/
theorem indivSharpness_firstOrder_approx {f : E → ℝ} {θ g : E}
    (hf : HasFDerivAt f (innerSL ℝ g) θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ r → |indivSharpness f ρ θ - ‖g‖ * ρ| ≤ δ * ρ := by
  obtain ⟨r', hr', hbound⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hδ)
  refine ⟨r' / 2, half_pos hr', fun {ρ} hρ hρr ↦ ?_⟩
  have hloc : ∀ ε : E, ‖ε‖ ≤ ρ → |f (θ + ε) - f θ - ⟪g, ε⟫_ℝ| ≤ δ * ‖ε‖ := fun ε hε ↦ by
    simpa only [add_sub_cancel_left, Real.norm_eq_abs, innerSL_apply_apply] using hbound
      (show dist (θ + ε) θ < r' by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
  have hup : ∀ ε : E, ‖ε‖ ≤ ρ → f (θ + ε) - f θ ≤ (‖g‖ + δ) * ρ := fun ε hε ↦ by
    have := (abs_le.mp (hloc ε hε)).2; have := real_inner_le_norm g ε
    nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ ‖g‖ + δ)]
  refine abs_le.mpr ⟨?_, by linarith [show indivSharpness f ρ θ ≤ (‖g‖ + δ) * ρ from
    indivSharpness_le_of_forall hρ.le θ hup]⟩
  by_cases hg : g = 0
  · subst hg; simp only [norm_zero, zero_mul]
    linarith [indivSharpness_nonneg f hρ.le θ, mul_pos hδ hρ]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hε_eq : ‖(ρ / ‖g‖) • g‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hgn.le), div_mul_cancel₀ _ hgn.ne']
    have hin : ⟪g, (ρ / ‖g‖) • g⟫_ℝ = ‖g‖ * ρ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, sq,
        ← mul_assoc, mul_div_cancel_right₀ _ hgn.ne', mul_comm]
    have h1 := (abs_le.mp (hloc ((ρ / ‖g‖) • g) hε_eq.le)).1; rw [hε_eq] at h1
    linarith [sub_le_indivSharpness (bddAbove_sharpnessSet_of_forall θ hup) hε_eq.le]

private lemma hasFDerivAt_cancelBase_zero {u : E} (hu : ‖u‖ = 1) (ρ s : ℝ)
    (hs : s = -2 * ρ ∨ s = 2 * ρ) :
    HasFDerivAt (cancelBase u ρ) (0 : E →L[ℝ] ℝ) (s • u) := by
  have hmin : IsLocalMin (cancelBase u ρ) (s • u) := IsMinOn.isLocalMin (fun θ _ ↦ by
    rcases hs with rfl | rfl
    · rw [(cancelBase_anchor_zero hu ρ).1]; exact cancelBase_nonneg u ρ θ
    · rw [(cancelBase_anchor_zero hu ρ).2]; exact cancelBase_nonneg u ρ θ) Filter.univ_mem
  rw [← hmin.fderiv_eq_zero]; exact (differentiable_cancelBase u ρ (s • u)).hasFDerivAt

private lemma quad_pert_abs_le {c ρ a t : ℝ} (hρ : 0 < ρ) (hc1 : c ≤ 1) (ha : 0 ≤ a)
    (ht : |t| ≤ ρ) : |a * t - ((1 - c) / (8 * ρ)) * t ^ 2| ≤ a * ρ + ((1 - c) / 8) * ρ := by
  have htb := abs_le.mp ht; have hsq : t ^ 2 ≤ ρ ^ 2 := by nlinarith
  exact (abs_sub _ _).trans (add_le_add
    (by rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left ht ha)
    (by rw [abs_of_nonneg (by positivity : 0 ≤ ((1 - c) / (8 * ρ)) * t ^ 2)]
        exact (mul_le_mul_of_nonneg_left hsq (div_nonneg (sub_nonneg.mpr hc1)
          (by positivity))).trans_eq (by field_simp)))

/-- Opposite-gradient cancellation counterexample: for any nontrivial real inner product space `E`,
any `ρ > 0`, and any `0 < c < 1`, there exist `G > 0`, unit direction `u`, losses
`L : Fin 2 → E → ℝ`, and global minima `θ₁, θ₂` of `totalLoss L` such that
`∇ L_0(θ₁) = G u = -∇ L_1(θ₁)`, `∇ L_0(θ₂) = c G u = -∇ L_1(θ₂)`, `∇ (totalLoss L)(θₖ) = 0`,
`globalSharpness L ρ θ₁ < globalSharpness L ρ θ₂`, and
`avgIndivSharpness L ρ θ₂ < avgIndivSharpness L ρ θ₁` with `totalLoss L` independent of `(G, c)`. -/
theorem exists_gradient_cancellation_counterexample [Nontrivial E] {ρ c : ℝ} (hρ : 0 < ρ)
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ (G : ℝ) (u : E) (L : Fin 2 → E → ℝ) (θ₁ θ₂ : E),
      0 < G ∧ ‖u‖ = 1 ∧
      HasFDerivAt (L 0) (innerSL ℝ (G • u)) θ₁ ∧ HasFDerivAt (L 1) (innerSL ℝ (-(G • u))) θ₁ ∧
      HasFDerivAt (L 0) (innerSL ℝ ((c * G) • u)) θ₂ ∧
      HasFDerivAt (L 1) (innerSL ℝ (-((c * G) • u))) θ₂ ∧
      HasFDerivAt (totalLoss L) (0 : E →L[ℝ] ℝ) θ₁ ∧
      HasFDerivAt (totalLoss L) (0 : E →L[ℝ] ℝ) θ₂ ∧
      IsMinOn (totalLoss L) Set.univ θ₁ ∧ IsMinOn (totalLoss L) Set.univ θ₂ ∧
      globalSharpness L ρ θ₁ < globalSharpness L ρ θ₂ ∧
      avgIndivSharpness L ρ θ₂ < avgIndivSharpness L ρ θ₁ := by
  obtain ⟨u, hu⟩ := exists_unit_vector (E := E)
  let G : ℝ := (8 * (25 * ρ ^ 3 + 626 * ρ + 1)) / (1 - c)
  have hG : 0 < G := div_pos (by positivity) (sub_pos.mpr hc1)
  let h : ℝ → ℝ := fun t ↦ G * (((1 + c) / 2) * t - ((1 - c) / (8 * ρ)) * t ^ 2)
  let L := pertLoss u ρ h
  have hh_der : ∀ t : ℝ, HasDerivAt h (G * ((1 + c) / 2 - ((1 - c) / (4 * ρ)) * t)) t :=
    fun t ↦ (((((hasDerivAt_id t).const_mul ((1 + c) / 2)).fun_sub
      ((hasDerivAt_pow 2 t).const_mul ((1 - c) / (8 * ρ)))).const_mul G).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring))
  have hL_pair : ∀ s m : ℝ, (s = -2 * ρ ∨ s = 2 * ρ) →
      G * ((1 + c) / 2 - ((1 - c) / (4 * ρ)) * s) = m →
      HasFDerivAt (L 0) (innerSL ℝ (m • u)) (s • u) ∧
        HasFDerivAt (L 1) (innerSL ℝ (-(m • u))) (s • u) := fun s m hs hm ↦ by
    have hinner : HasFDerivAt (fun x : E ↦ ⟪x, u⟫_ℝ) (innerSL ℝ u) (s • u) := by
      simpa only [show (fun x : E ↦ ⟪x, u⟫_ℝ) = innerSL ℝ u from
        by ext x; exact (real_inner_comm x u).symm] using (innerSL ℝ u).hasFDerivAt
    have hcomp := (hh_der ⟪s • u, u⟫_ℝ).comp_hasFDerivAt (s • u) hinner
    rw [inner_smul_unit hu s] at hcomp
    have hh : HasFDerivAt (fun θ : E ↦ h ⟪θ, u⟫_ℝ) (innerSL ℝ (m • u)) (s • u) := by
      simpa only [Function.comp_def, show (G * ((1 + c) / 2 - ((1 - c) / (4 * ρ)) * s)) •
        innerSL ℝ u = innerSL ℝ (m • u) by rw [hm]; ext v; simp] using hcomp
    have hb := hasFDerivAt_cancelBase_zero hu ρ s hs
    have hsub : innerSL ℝ (-(m • u)) = (0 : E →L[ℝ] ℝ) - innerSL ℝ (m • u) := by ext v; simp
    refine ⟨?_, ?_⟩
    · rw [← zero_add (innerSL ℝ (m • u))]; exact (hb.fun_add hh).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ ↦ by simp [L, pertLoss])
    · rw [hsub]; exact (hb.fun_sub hh).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ ↦ by simp [L, pertLoss, sub_eq_add_neg])
  obtain ⟨hL0₁, hL1₁⟩ := hL_pair (-2 * ρ) G (Or.inl rfl) (by field_simp; ring)
  obtain ⟨hL0₂, hL1₂⟩ := hL_pair (2 * ρ) (c * G) (Or.inr rfl) (by field_simp; ring)
  have hphi : ∀ s a : ℝ, (∀ t, h (s + t) - h s = G * (a * t - ((1 - c) / (8 * ρ)) * t ^ 2)) →
      0 ≤ a → ∀ t, |t| ≤ ρ → |h (s + t) - h s| ≤ G * (a * ρ + ((1 - c) / 8) * ρ) := by
    intro s a hd ha t ht; rw [hd, abs_mul, abs_of_pos hG]
    exact mul_le_mul_of_nonneg_left (quad_pert_abs_le hρ hc1.le ha ht) hG.le
  obtain ⟨hab₁, hab₂⟩ := avgIndivSharpness_pertLossMulti_bounds (S := 2) (by decide) hu hρ
    (hphi (-2 * ρ) 1 (fun t ↦ by dsimp [h]; field_simp; ring) zero_le_one)
    (hphi (2 * ρ) c (fun t ↦ by dsimp [h]; field_simp; ring) hc0.le)
  rw [← pertLoss_eq_pertLossMulti] at hab₁ hab₂
  have ha₁ : G * ρ ≤ avgIndivSharpness L ρ ((-2 * ρ) • u) := by
    simpa only [show (h (-2 * ρ + ρ) - h (-2 * ρ + -ρ)) / 2 = G * ρ by
      dsimp [h]; field_simp; ring] using hab₁
  have ha₂ : avgIndivSharpness L ρ ((2 * ρ) • u) ≤
      25 * ρ ^ 4 + 626 * ρ ^ 2 + G * ρ * ((7 * c + 1) / 8) := hab₂.trans_eq (by ring)
  have h1mc : 1 - c ≠ 0 := (sub_pos.mpr hc1).ne'
  have hgap : G * ρ - (25 * ρ ^ 4 + 626 * ρ ^ 2 + G * ρ * ((7 * c + 1) / 8)) =
      150 * ρ ^ 4 + 3756 * ρ ^ 2 + 7 * ρ := by dsimp [G]; field_simp; ring
  obtain ⟨hg1, hg2⟩ := globalSharpness_pertLoss_bounds hu hρ h
  refine ⟨G, u, L, (-2 * ρ) • u, (2 * ρ) • u, hG, hu, hL0₁, hL1₁, hL0₂, hL1₂,
    hasFDerivAt_totalLoss_zero_of_opposite hL0₁ hL1₁,
    hasFDerivAt_totalLoss_zero_of_opposite hL0₂ hL1₂,
    fun θ _ ↦ ?_, fun θ _ ↦ ?_, by nlinarith [sq_pos_of_pos hρ],
    by linarith [show 0 < 150 * ρ ^ 4 + 3756 * ρ ^ 2 + 7 * ρ by positivity]⟩
  · rw [totalLoss_pertLoss, (cancelBase_anchor_zero hu ρ).1]; exact cancelBase_nonneg ..
  · rw [totalLoss_pertLoss, (cancelBase_anchor_zero hu ρ).2]; exact cancelBase_nonneg ..

end GradientMechanism

end Papers.arxiv_2503_23430
