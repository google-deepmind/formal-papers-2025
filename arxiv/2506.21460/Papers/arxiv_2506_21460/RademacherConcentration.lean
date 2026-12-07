module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21460.RademacherMeasure

/-!
# Two-Sided Concentration for Suprema of Rademacher Processes

This module establishes two-sided exponential moment bounds and Gaussian tail concentration
inequalities for suprema of Rademacher processes over $\ell_2$-bounded sets via Donsker--Varadhan
entropy duality, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_21460.rademacherSup`,
  `Papers.arxiv_2506_21460.bddAbove_rademacherLinear_image`,
  `Papers.arxiv_2506_21460.le_rademacherSup`,
  `Papers.arxiv_2506_21460.rademacherSup_le`,
  `Papers.arxiv_2506_21460.rademacherSup_mono`,
  `Papers.arxiv_2506_21460.rademacherSup_eq_zero_of_sum_sq_le_zero`:
  supremum of a Rademacher process over an arbitrary coefficient set `V : Set (Fin n → ℝ)` and its
  order and degeneracy properties.
- `Papers.arxiv_2506_21460.mgf_finset_sup'_rademacher_sub_mean_le`,
  `Papers.arxiv_2506_21460.mgf_finset_sup'_rademacher_le`,
  `Papers.arxiv_2506_21460.mgf_rademacherSup_sub_mean_all_le`,
  `Papers.arxiv_2506_21460.mgf_rademacherSup_sub_mean_le`,
  `Papers.arxiv_2506_21460.mgf_mean_sub_rademacherSup_le`:
  two-sided centered moment-generating function bounds for finite and arbitrary $\ell_2$-bounded
  Rademacher suprema.
- `Papers.arxiv_2506_21460.measureReal_rademacherSup_sub_mean_ge_le`,
  `Papers.arxiv_2506_21460.measureReal_rademacherSup_sub_mean_gt_le`,
  `Papers.arxiv_2506_21460.measureReal_rademacherSup_le_mean_add_ge`,
  `Papers.arxiv_2506_21460.measureReal_mean_sub_rademacherSup_ge_le`,
  `Papers.arxiv_2506_21460.measureReal_mean_sub_rademacherSup_gt_le`,
  `Papers.arxiv_2506_21460.measureReal_mean_le_rademacherSup_add_ge`:
  upper-tail and lower-tail Gaussian concentration bounds for `rademacherSup` around its mean.

## Source correspondence

- `arXiv:2506.21460v2`, Section 5.1 and Section 5.2: upper-tail and
  lower-tail Rademacher supremum concentration around expectation after conditioning on noise
  magnitudes.
- `arXiv:2506.21460v2`, Section 5.3: localized Rademacher supremum
  concentration for estimation error control.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_21460

/-! ### Local measure-theoretic helpers -/

private lemma measurableSet_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (s : Set Ω) : MeasurableSet s :=
  (Set.toFinite s).measurableSet

private lemma setOf_lt_subset_setOf_le {α : Type*} {f g : α → ℝ} :
    {x | f x < g x} ⊆ {x | f x ≤ g x} :=
  fun x (h : f x < g x) ↦ (le_of_lt h : f x ≤ g x)

private lemma rademacherMeasure_eq_pi (n : ℕ) :
    rademacherMeasure n = Measure.pi (fun _ : Fin n ↦ Measure.fairCoinBool) := by
  rw [rademacherMeasure_def, ProbabilityTheory.rademacherPiMeasure_def]

private lemma integral_fairCoinBool (f : Bool → ℝ) :
    ∫ b, f b ∂Measure.fairCoinBool = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.fairCoinBool_def, measureReal_def]
  ring

private lemma measurePreserving_prod_rademacherMeasure (n : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm)
      ((rademacherMeasure n).prod Measure.fairCoinBool)
      (rademacherMeasure (n + 1)) := by
  rw [rademacherMeasure_eq_pi n, rademacherMeasure_eq_pi (n + 1)]
  exact (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ Measure.fairCoinBool) 0).symm.comp Measure.measurePreserving_swap

private lemma rademacherLinear_eq_zero_of_sum_sq_le_zero {n : ℕ} {v : Fin n → ℝ}
    (h0 : ∑ i : Fin n, (v i) ^ 2 ≤ 0) (ε : RademacherVec n) :
    rademacherLinear v ε = 0 := by
  have hv0 : ∀ i : Fin n, v i = 0 := fun i ↦ by
    have hi : (v i) ^ 2 ≤ ∑ k : Fin n, (v k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hi.trans h0) (sq_nonneg _))
  simp [rademacherLinear_def, hv0]

/-! ### Two-sided exponential moment and Gaussian tail concentration for Rademacher suprema -/

/-- The Rademacher supremum `sup_{v ∈ V} ∑ i, rademacherSign (ε i) * v i` over a set
`V : Set (Fin n → ℝ)` of coefficient vectors. -/
noncomputable def rademacherSup {n : ℕ} (V : Set (Fin n → ℝ)) (ε : RademacherVec n) : ℝ :=
  sSup ((fun v : Fin n → ℝ ↦ ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i) '' V)

/-- Definitional unfolding of `rademacherSup`. -/
theorem rademacherSup_def {n : ℕ} (V : Set (Fin n → ℝ)) (ε : RademacherVec n) :
    rademacherSup V ε =
      sSup ((fun v : Fin n → ℝ ↦
        ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i) '' V) :=
  rfl

/-- If every vector `v ∈ V` satisfies `∑ i, (v i) ^ 2 ≤ L ^ 2`, then the image of `V` under any
Rademacher linear evaluation is bounded above. -/
theorem bddAbove_rademacherLinear_image {n : ℕ} {V : Set (Fin n → ℝ)} {L : ℝ}
    (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ε : RademacherVec n) :
    BddAbove ((fun v : Fin n → ℝ ↦
      ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i) '' V) := by
  refine ⟨(n : ℝ) * |L|, ?_⟩
  rintro y ⟨v, hv, rfl⟩
  have hcoord : ∀ i : Fin n, |v i| ≤ |L| := fun i ↦ by
    rw [← sq_le_sq]
    exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)).trans (hL v hv)
  calc
    ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i
        ≤ |∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i| := le_abs_self _
    _ ≤ ∑ i : Fin n, |ProbabilityTheory.rademacherSign (ε i) * v i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |v i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, ProbabilityTheory.abs_rademacherSign, one_mul]
    _ ≤ ∑ _i : Fin n, |L| := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (n : ℝ) * |L| := by simp

/-- Every member `v ∈ V` of an $\ell_2$-bounded set `V` is bounded above by
`rademacherSup V ε`. -/
theorem le_rademacherSup {n : ℕ} {V : Set (Fin n → ℝ)} {L : ℝ}
    (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) {v : Fin n → ℝ} (hv : v ∈ V)
    (ε : RademacherVec n) :
    (∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i) ≤ rademacherSup V ε :=
  le_csSup (bddAbove_rademacherLinear_image hL ε) ⟨v, hv, rfl⟩

/-- `rademacherSup V ε` is the least upper bound of the Rademacher linear evaluations over a
nonempty set `V`. -/
theorem rademacherSup_le {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Nonempty) {B : ℝ}
    (ε : RademacherVec n)
    (hB : ∀ v ∈ V, (∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i) ≤ B) :
    rademacherSup V ε ≤ B := by
  refine csSup_le (hV.image _) ?_
  rintro y ⟨v, hv, rfl⟩
  exact hB v hv

/-- Monotonicity of `rademacherSup` with respect to set inclusion `V₁ ⊆ V₂`. -/
theorem rademacherSup_mono {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)} (hV₁ : V₁.Nonempty) {L : ℝ}
    (hL₂ : ∀ v ∈ V₂, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (hsub : V₁ ⊆ V₂) (ε : RademacherVec n) :
    rademacherSup V₁ ε ≤ rademacherSup V₂ ε :=
  rademacherSup_le hV₁ ε fun _ hv ↦ le_rademacherSup hL₂ (hsub hv) ε

/-- When `∀ v ∈ V, ∑ i, (v i) ^ 2 ≤ 0` and `V` is nonempty, `rademacherSup V` vanishes
identically. -/
theorem rademacherSup_eq_zero_of_sum_sq_le_zero {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Nonempty)
    (h0 : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ 0) (ε : RademacherVec n) :
    rademacherSup V ε = 0 := by
  have hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ (0 : ℝ) ^ 2 := fun v hv ↦ by simpa using h0 v hv
  obtain ⟨v₀, hv₀⟩ := hV
  apply le_antisymm
  · exact rademacherSup_le ⟨v₀, hv₀⟩ ε fun v hv ↦
      (rademacherLinear_eq_zero_of_sum_sq_le_zero (h0 v hv) ε).le
  · have hlin0 := rademacherLinear_eq_zero_of_sum_sq_le_zero (h0 v₀ hv₀) ε
    rw [rademacherLinear_def] at hlin0
    exact hlin0.symm.trans_le (le_rademacherSup hL hv₀ ε)

private lemma one_step_rademacher_log_mgf {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (s a : ι → ℝ) (γ : ℝ) :
    Real.log (∫ b, Real.exp (γ * J.sup' hJ (fun j ↦ s j +
        ProbabilityTheory.rademacherSign b * a j)) ∂Measure.fairCoinBool) ≤
      γ * ∫ b, J.sup' hJ (fun j ↦ s j + γ * (a j) ^ 2 +
        ProbabilityTheory.rademacherSign b * a j) ∂Measure.fairCoinBool := by
  let Y : Bool → ℝ := fun b ↦
    J.sup' hJ (fun j ↦ s j + ProbabilityTheory.rademacherSign b * a j)
  let W : Bool → ℝ := fun b ↦
    J.sup' hJ (fun j ↦ s j + γ * (a j) ^ 2 + ProbabilityTheory.rademacherSign b * a j)
  change Real.log (∫ b, Real.exp (γ * Y b) ∂Measure.fairCoinBool) ≤
    γ * ∫ b, W b ∂Measure.fairCoinBool
  rw [Real.log_le_iff_le_exp (by
    rw [integral_fairCoinBool]
    positivity)]
  rw [integral_fairCoinBool, integral_fairCoinBool]
  rcases le_or_gt 0 γ with hγ | hγ
  · obtain ⟨jp, hjp, hY_true⟩ := Finset.exists_mem_eq_sup' hJ
      (fun j ↦ s j + ProbabilityTheory.rademacherSign true * a j)
    obtain ⟨jm, hjm, hY_false⟩ := Finset.exists_mem_eq_sup' hJ
      (fun j ↦ s j + ProbabilityTheory.rademacherSign false * a j)
    have hY_false_ge : s jp - a jp ≤ Y false := by
      have h := Finset.le_sup'
        (f := fun j ↦ s j + ProbabilityTheory.rademacherSign false * a j) hjp
      change s jp + ProbabilityTheory.rademacherSign false * a jp ≤ Y false at h
      simp only [ProbabilityTheory.rademacherSign_false, neg_one_mul] at h; linarith
    have hY_true_ge : s jm + a jm ≤ Y true := by
      have h := Finset.le_sup'
        (f := fun j ↦ s j + ProbabilityTheory.rademacherSign true * a j) hjm
      change s jm + ProbabilityTheory.rademacherSign true * a jm ≤ Y true at h
      simp only [ProbabilityTheory.rademacherSign_true, one_mul] at h; linarith
    have hW_true_ge : Y true + γ * (a jp) ^ 2 ≤ W true := by
      have h1 := Finset.le_sup'
        (f := fun j ↦ s j + γ * (a j) ^ 2 + ProbabilityTheory.rademacherSign true * a j) hjp
      change s jp + γ * (a jp) ^ 2 + ProbabilityTheory.rademacherSign true * a jp ≤ W true at h1
      change Y true = _ at hY_true; linarith
    have hW_false_ge : Y false + γ * (a jm) ^ 2 ≤ W false := by
      have h1 := Finset.le_sup'
        (f := fun j ↦ s j + γ * (a j) ^ 2 + ProbabilityTheory.rademacherSign false * a j) hjm
      change s jm + γ * (a jm) ^ 2 + ProbabilityTheory.rademacherSign false * a jm ≤ W false at h1
      change Y false = _ at hY_false; linarith
    set m : ℝ := (Y true + Y false) / 2
    set d : ℝ := (Y true - Y false) / 2
    have hd_upper : d ≤ a jp := by
      change Y true = _ at hY_true
      simp only [ProbabilityTheory.rademacherSign_true, one_mul] at hY_true
      dsimp [d]; linarith
    have hd_lower : a jm ≤ d := by
      change Y false = _ at hY_false
      simp only [ProbabilityTheory.rademacherSign_false, neg_one_mul] at hY_false
      dsimp [d]; linarith
    have hd_sq : d ^ 2 ≤ (a jp) ^ 2 + (a jm) ^ 2 := by
      rcases le_or_gt 0 d with hd0 | hd0 <;>
        nlinarith [sq_nonneg (a jp), sq_nonneg (a jm)]
    calc
      (Real.exp (γ * Y true) + Real.exp (γ * Y false)) / 2
          = Real.exp (γ * m) * ((Real.exp (γ * d) + Real.exp (-(γ * d))) / 2) := by
              have h1 : γ * Y true = γ * m + γ * d := by dsimp [m, d]; ring
              have h2 : γ * Y false = γ * m + -(γ * d) := by dsimp [m, d]; ring
              rw [h1, h2, Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp (γ * m) * Real.exp ((γ * d) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (half_exp_add_exp_neg_le (γ * d)) (Real.exp_nonneg _)
      _ = Real.exp (γ * m + (γ * d) ^ 2 / 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (γ * ((W true + W false) / 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonneg_left hd_sq (sq_nonneg γ)
            have hW_sum : γ * (Y true + Y false + γ * ((a jp) ^ 2 + (a jm) ^ 2)) ≤
                γ * (W true + W false) :=
              mul_le_mul_of_nonneg_left (by linarith) hγ
            dsimp [m]; linarith
  · set lam : ℝ := -γ
    have hlam : 0 < lam := neg_pos.mpr hγ
    obtain ⟨jp, hjp, hW_true⟩ := Finset.exists_mem_eq_sup' hJ
      (fun j ↦ s j + γ * (a j) ^ 2 + ProbabilityTheory.rademacherSign true * a j)
    obtain ⟨jm, hjm, hW_false⟩ := Finset.exists_mem_eq_sup' hJ
      (fun j ↦ s j + γ * (a j) ^ 2 + ProbabilityTheory.rademacherSign false * a j)
    set P0 : ℝ := max (s jp + a jp) (s jm + a jm)
    set Q0 : ℝ := max (s jp - a jp) (s jm - a jm)
    have hP0_le : P0 ≤ Y true := by
      refine max_le ?_ ?_
      · have h := Finset.le_sup'
          (f := fun j ↦ s j + ProbabilityTheory.rademacherSign true * a j) hjp
        change s jp + ProbabilityTheory.rademacherSign true * a jp ≤ Y true at h
        simpa only [ProbabilityTheory.rademacherSign_true, one_mul] using h
      · have h := Finset.le_sup'
          (f := fun j ↦ s j + ProbabilityTheory.rademacherSign true * a j) hjm
        change s jm + ProbabilityTheory.rademacherSign true * a jm ≤ Y true at h
        simpa only [ProbabilityTheory.rademacherSign_true, one_mul] using h
    have hQ0_le : Q0 ≤ Y false := by
      refine max_le ?_ ?_
      · have h := Finset.le_sup'
          (f := fun j ↦ s j + ProbabilityTheory.rademacherSign false * a j) hjp
        change s jp + ProbabilityTheory.rademacherSign false * a jp ≤ Y false at h
        simp only [ProbabilityTheory.rademacherSign_false, neg_one_mul] at h; linarith
      · have h := Finset.le_sup'
          (f := fun j ↦ s j + ProbabilityTheory.rademacherSign false * a j) hjm
        change s jm + ProbabilityTheory.rademacherSign false * a jm ≤ Y false at h
        simp only [ProbabilityTheory.rademacherSign_false, neg_one_mul] at h; linarith
    have hW_true_le : W true + lam * (a jp) ^ 2 ≤ P0 := by
      have h1 : s jp + a jp ≤ P0 := le_max_left _ _
      change W true = _ at hW_true
      simp only [ProbabilityTheory.rademacherSign_true, one_mul] at hW_true
      dsimp [lam]; linarith
    have hW_false_le : W false + lam * (a jm) ^ 2 ≤ Q0 := by
      have h1 : s jm - a jm ≤ Q0 := le_max_right _ _
      change W false = _ at hW_false
      simp only [ProbabilityTheory.rademacherSign_false, neg_one_mul] at hW_false
      dsimp [lam]; linarith
    set m0 : ℝ := (P0 + Q0) / 2
    set d0 : ℝ := (P0 - Q0) / 2
    have hd0_upper : d0 ≤ a jp ∨ d0 ≤ a jm := by
      rcases le_total (s jp + a jp) (s jm + a jm) with hle | hle
      · right; have hP : P0 = s jm + a jm := max_eq_right hle
        have hQ : s jm - a jm ≤ Q0 := le_max_right _ _; dsimp [d0]; linarith
      · left; have hP : P0 = s jp + a jp := max_eq_left hle
        have hQ : s jp - a jp ≤ Q0 := le_max_left _ _; dsimp [d0]; linarith
    have hd0_lower : a jp ≤ d0 ∨ a jm ≤ d0 := by
      rcases le_total (s jp - a jp) (s jm - a jm) with hle | hle
      · right; have hQ : Q0 = s jm - a jm := max_eq_right hle
        have hP : s jm + a jm ≤ P0 := le_max_right _ _; dsimp [d0]; linarith
      · left; have hQ : Q0 = s jp - a jp := max_eq_left hle
        have hP : s jp + a jp ≤ P0 := le_max_left _ _; dsimp [d0]; linarith
    have hd0_sq : d0 ^ 2 ≤ (a jp) ^ 2 + (a jm) ^ 2 := by
      rcases le_or_gt 0 d0 with hd0 | hd0
      · rcases hd0_upper with h | h <;> nlinarith [sq_nonneg (a jp), sq_nonneg (a jm)]
      · rcases hd0_lower with h | h <;> nlinarith [sq_nonneg (a jp), sq_nonneg (a jm)]
    calc
      (Real.exp (γ * Y true) + Real.exp (γ * Y false)) / 2
          ≤ (Real.exp (γ * P0) + Real.exp (γ * Q0)) / 2 := by
              have h1 : Real.exp (γ * Y true) ≤ Real.exp (γ * P0) :=
                Real.exp_le_exp.mpr (by nlinarith)
              have h2 : Real.exp (γ * Y false) ≤ Real.exp (γ * Q0) :=
                Real.exp_le_exp.mpr (by nlinarith)
              linarith
      _ = Real.exp (γ * m0) * ((Real.exp (γ * d0) + Real.exp (-(γ * d0))) / 2) := by
            have h1 : γ * P0 = γ * m0 + γ * d0 := by dsimp [m0, d0]; ring
            have h2 : γ * Q0 = γ * m0 + -(γ * d0) := by dsimp [m0, d0]; ring
            rw [h1, h2, Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp (γ * m0) * Real.exp ((γ * d0) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (half_exp_add_exp_neg_le (γ * d0)) (Real.exp_nonneg _)
      _ = Real.exp (γ * m0 + (γ * d0) ^ 2 / 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (γ * ((W true + W false) / 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonneg_left hd0_sq (sq_nonneg lam)
            have hsum_le : W true + W false + lam * ((a jp) ^ 2 + (a jm) ^ 2) ≤ P0 + Q0 := by
              linarith
            have hW_sum := mul_le_mul_of_nonneg_left hsum_le hlam.le
            dsimp [m0, lam] at hmul hW_sum ⊢; linarith

private lemma dual_entropy_induction_rademacher {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (γ : ℝ) :
    ∀ (n : ℕ) (v : ι → Fin n → ℝ) (g : RademacherVec n → ℝ)
      (_hg0 : ∀ x, 0 ≤ g x) (_hg1 : ∫ x, g x ∂(rademacherMeasure n) = 1) (s : ι → ℝ),
      γ * ∫ x, g x * J.sup' hJ (fun j ↦ s j + ∑ i : Fin n,
          ProbabilityTheory.rademacherSign (x i) * v j i) ∂(rademacherMeasure n) -
        (rademacherMeasure n).entropy g ≤
      γ * ∫ x, J.sup' hJ (fun j ↦ s j + γ * (∑ i : Fin n, (v j i) ^ 2) +
          ∑ i : Fin n, ProbabilityTheory.rademacherSign (x i) * v j i) ∂(rademacherMeasure n)
  | 0, v, g, hg0, hg1, s => by
      have hP_ent : 0 ≤ (rademacherMeasure 0).entropy g :=
        Measure.entropy_nonneg (ae_of_all _ hg0) Integrable.of_finite Integrable.of_finite
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, integral_mul_const,
        hg1, one_mul, integral_const, probReal_univ, one_smul]
      linarith
  | n + 1, v, g, hg0, hg1, s => by
      let P' : Measure (RademacherVec n) := rademacherMeasure n
      let μ₀ : Measure Bool := Measure.fairCoinBool
      let e : RademacherVec n × Bool ≃ᵐ RademacherVec (n + 1) :=
        MeasurableEquiv.prodComm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm
      have hmp : MeasurePreserving e (P'.prod μ₀) (rademacherMeasure (n + 1)) :=
        measurePreserving_prod_rademacherMeasure n
      have he_sum : ∀ (j : ι) (x' : RademacherVec n) (b : Bool),
          ∑ i : Fin (n + 1), ProbabilityTheory.rademacherSign (e (x', b) i) * v j i =
            ProbabilityTheory.rademacherSign b * v j 0 +
              ∑ k : Fin n, ProbabilityTheory.rademacherSign (x' k) * v j k.succ :=
        fun j x' b ↦ by
          rw [Fin.sum_univ_succ]
          simp [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
      let g' : RademacherVec n × Bool → ℝ := g ∘ e
      have hg'0 : ∀ p, 0 ≤ g' p := fun p ↦ hg0 (e p)
      have hent_eq : (rademacherMeasure (n + 1)).entropy g = (P'.prod μ₀).entropy g' :=
        (hmp.entropy_comp (measurable_of_finite _).aestronglyMeasurable
          (measurable_of_finite _).aestronglyMeasurable).symm
      let G : RademacherVec n → ℝ := fun x' ↦ ∫ b, g' (x', b) ∂μ₀
      have hchain := Measure.entropy_prod_eq_add (μ := P') (ν := μ₀) hg'0
        Integrable.of_finite Integrable.of_finite
      have hG0 : ∀ x', 0 ≤ G x' := fun x' ↦ integral_nonneg fun b ↦ hg'0 (x', b)
      have hG_int1 : ∫ x', G x' ∂P' = 1 := by
        rw [← integral_prod g' Integrable.of_finite]
        simpa [g', hg1] using hmp.integral_comp' g
      let Z_prod : RademacherVec n × Bool → ℝ := fun p ↦
        J.sup' hJ (fun j ↦ s j +
          (∑ k : Fin n, ProbabilityTheory.rademacherSign (p.1 k) * v j k.succ) +
          ProbabilityTheory.rademacherSign p.2 * v j 0)
      have hlhs_int_eq :
          ∫ x, g x * J.sup' hJ (fun j ↦ s j +
            ∑ i : Fin (n + 1), ProbabilityTheory.rademacherSign (x i) * v j i)
            ∂(rademacherMeasure (n + 1)) =
          ∫ x', ∫ b, g' (x', b) * Z_prod (x', b) ∂μ₀ ∂P' := by
        rw [← hmp.integral_comp' (fun x ↦ g x * J.sup' hJ (fun j ↦ s j +
            ∑ i : Fin (n + 1), ProbabilityTheory.rademacherSign (x i) * v j i)),
          ← integral_prod (fun p : RademacherVec n × Bool ↦ g' p * Z_prod p) Integrable.of_finite]
        refine integral_congr_ae (ae_of_all _ fun ⟨x', b⟩ ↦ ?_)
        dsimp only [g', Z_prod, Function.comp_apply]
        congr 1
        exact Finset.sup'_congr hJ rfl fun j _ ↦ by rw [he_sum j x' b]; ring
      let H : RademacherVec n × Bool → ℝ := fun p ↦
        J.sup' hJ (fun j ↦ s j +
          (∑ k : Fin n, ProbabilityTheory.rademacherSign (p.1 k) * v j k.succ) +
          γ * (v j 0) ^ 2 + ProbabilityTheory.rademacherSign p.2 * v j 0)
      have hfiber : ∀ x' : RademacherVec n,
          γ * (∫ b, g' (x', b) * Z_prod (x', b) ∂μ₀) - μ₀.entropy (fun b ↦ g' (x', b)) ≤
            γ * (G x' * ∫ b, H (x', b) ∂μ₀) := fun x' ↦ by
        have hdv := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy
          (μ := μ₀) (g := fun b ↦ g' (x', b)) (u := fun b ↦ γ * Z_prod (x', b))
          (ae_of_all _ fun b ↦ hg'0 (x', b))
          Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
        have hmul_u : ∫ b, g' (x', b) * (γ * Z_prod (x', b)) ∂μ₀ =
            γ * ∫ b, g' (x', b) * Z_prod (x', b) ∂μ₀ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun b ↦ by ring)
        have hstep0 := one_step_rademacher_log_mgf J hJ
          (fun j ↦ s j + ∑ k : Fin n, ProbabilityTheory.rademacherSign (x' k) * v j k.succ)
          (fun j ↦ v j 0) γ
        have h1G := mul_le_mul_of_nonneg_left hstep0 (hG0 x')
        rw [hmul_u] at hdv
        dsimp only [G, Z_prod, H] at hdv h1G ⊢
        linarith
      have hint_fiber :
          ∫ x', (γ * (∫ b, g' (x', b) * Z_prod (x', b) ∂μ₀) -
            μ₀.entropy (fun b ↦ g' (x', b))) ∂P' ≤
          ∫ x', γ * (G x' * ∫ b, H (x', b) ∂μ₀) ∂P' :=
        integral_mono Integrable.of_finite Integrable.of_finite hfiber
      rw [integral_sub Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul] at hint_fiber
      have hswap : ∫ x', G x' * ∫ b, H (x', b) ∂μ₀ ∂P' =
          ∫ b, ∫ x', G x' * H (x', b) ∂P' ∂μ₀ := by
        rw [show (fun x' ↦ G x' * ∫ b, H (x', b) ∂μ₀) =
          fun x' ↦ ∫ b, G x' * H (x', b) ∂μ₀ from
          funext fun x' ↦ (integral_const_mul _ _).symm]
        exact integral_integral_swap Integrable.of_finite
      let R_prod : RademacherVec n × Bool → ℝ := fun p ↦
        J.sup' hJ (fun j ↦ s j + γ * (∑ i : Fin (n + 1), (v j i) ^ 2) +
          ∑ i : Fin (n + 1), ProbabilityTheory.rademacherSign (e p i) * v j i)
      have hstep_b : ∀ b : Bool,
          γ * (∫ x', G x' * H (x', b) ∂P') - P'.entropy G ≤
            γ * ∫ x', R_prod (x', b) ∂P' := fun b ↦ by
        let sb : ι → ℝ := fun j ↦ s j + γ * (v j 0) ^ 2 +
          ProbabilityTheory.rademacherSign b * v j 0
        have hih := dual_entropy_induction_rademacher J hJ γ n
          (fun j k ↦ v j k.succ) G hG0 hG_int1 sb
        have hH_eq : ∀ x', H (x', b) = J.sup' hJ (fun j ↦ sb j +
            ∑ k : Fin n, ProbabilityTheory.rademacherSign (x' k) * v j k.succ) :=
          fun x' ↦ Finset.sup'_congr hJ rfl fun j _ ↦ by dsimp only [sb]; ring
        have hR_eq : ∀ x', J.sup' hJ (fun j ↦ sb j +
            γ * (∑ k : Fin n, (v j k.succ) ^ 2) +
            ∑ k : Fin n, ProbabilityTheory.rademacherSign (x' k) * v j k.succ) =
            R_prod (x', b) := fun x' ↦
          Finset.sup'_congr hJ rfl fun j _ ↦ by
            rw [Fin.sum_univ_succ (f := fun i ↦ (v j i) ^ 2), he_sum j x' b]
            dsimp only [sb]
            ring
        simp_rw [hH_eq, ← hR_eq]
        exact hih
      have hint_b' : ∫ b, (γ * (∫ x', G x' * H (x', b) ∂P') - P'.entropy G) ∂μ₀ ≤
          ∫ b, γ * (∫ x', R_prod (x', b) ∂P') ∂μ₀ :=
        integral_mono Integrable.of_finite Integrable.of_finite hstep_b
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hint_b'
      have hrhs_eq : ∫ b, ∫ x', R_prod (x', b) ∂P' ∂μ₀ =
          ∫ x, J.sup' hJ (fun j ↦ s j + γ * (∑ i : Fin (n + 1), (v j i) ^ 2) +
            ∑ i : Fin (n + 1), ProbabilityTheory.rademacherSign (x i) * v j i)
            ∂(rademacherMeasure (n + 1)) := by
        rw [← integral_integral_swap (f := fun x' b ↦ R_prod (x', b)) Integrable.of_finite,
          ← integral_prod R_prod Integrable.of_finite]
        exact hmp.integral_comp' (fun x ↦ J.sup' hJ (fun j ↦ s j +
          γ * (∑ i : Fin (n + 1), (v j i) ^ 2) +
          ∑ i : Fin (n + 1), ProbabilityTheory.rademacherSign (x i) * v j i))
      rw [hlhs_int_eq, hent_eq, hchain, ← hrhs_eq]
      rw [hswap] at hint_fiber
      linarith

private lemma log_mgf_finset_sup'_rademacher_le {n : ℕ} {ι : Type*} (J : Finset ι)
    (hJ : J.Nonempty) (v : ι → Fin n → ℝ) (γ : ℝ) :
    let Z : RademacherVec n → ℝ := fun ε ↦
      J.sup' hJ (fun j ↦ ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i)
    Real.log (∫ ε, Real.exp (γ * Z ε) ∂(rademacherMeasure n)) ≤
      γ * ∫ ε, J.sup' hJ (fun j ↦ γ * (∑ i : Fin n, (v j i) ^ 2) +
        ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i) ∂(rademacherMeasure n) := by
  intro Z
  let P := rademacherMeasure n
  let M : ℝ := ∫ ε, Real.exp (γ * Z ε) ∂P
  have hM_pos : 0 < M := integral_exp_pos Integrable.of_finite
  let g : RademacherVec n → ℝ := fun ε ↦ Real.exp (γ * Z ε) / M
  have hg0 : ∀ ε, 0 ≤ g ε := fun ε ↦ div_nonneg (Real.exp_nonneg _) hM_pos.le
  have hg1 : ∫ ε, g ε ∂P = 1 := by
    dsimp [g]
    rw [integral_div, div_self hM_pos.ne']
  have hent_eq : P.entropy g = γ * (∫ ε, g ε * Z ε ∂P) - Real.log M := by
    rw [Measure.entropy_def, hg1, Real.log_one, mul_zero, sub_zero]
    have hpt : (fun ε ↦ g ε * Real.log (g ε)) =
        fun ε ↦ γ * (g ε * Z ε) - Real.log M * g ε := by
      ext ε
      dsimp only [g]
      rw [Real.log_div (Real.exp_ne_zero _) hM_pos.ne', Real.log_exp]
      ring
    rw [hpt, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, hg1, mul_one]
  have hmain := dual_entropy_induction_rademacher J hJ γ n v g hg0 hg1 (fun _ ↦ 0)
  simp only [zero_add] at hmain
  change Real.log M ≤ _
  rw [hent_eq] at hmain
  linarith

/-- Two-sided centered MGF bound for a finite Rademacher supremum: for any `γ : ℝ` (positive or
negative) and `∀ j ∈ J, ∑ i, (v j i) ^ 2 ≤ L ^ 2`,
`∫ ε, exp (γ * (Z ε - ∫ ε', Z ε')) ≤ exp (γ ^ 2 * L ^ 2)`. -/
theorem mgf_finset_sup'_rademacher_sub_mean_le {n : ℕ} {ι : Type*} (J : Finset ι)
    (hJ : J.Nonempty) (v : ι → Fin n → ℝ) {L : ℝ}
    (hL : ∀ j ∈ J, ∑ i : Fin n, (v j i) ^ 2 ≤ L ^ 2) (γ : ℝ) :
    let Z : RademacherVec n → ℝ := fun ε ↦
      J.sup' hJ (fun j ↦ ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i)
    ∫ ε, Real.exp (γ * (Z ε - ∫ ε', Z ε' ∂(rademacherMeasure n))) ∂(rademacherMeasure n) ≤
      Real.exp (γ ^ 2 * L ^ 2) := by
  intro Z
  set μZ : ℝ := ∫ ε', Z ε' ∂(rademacherMeasure n)
  have hlog := log_mgf_finset_sup'_rademacher_le J hJ v γ
  have hrhs_le :
      γ * ∫ ε, J.sup' hJ (fun j ↦ γ * (∑ i : Fin n, (v j i) ^ 2) +
        ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i) ∂(rademacherMeasure n) ≤
      γ * μZ + γ ^ 2 * L ^ 2 := by
    rcases le_or_gt 0 γ with hγ | hγ
    · have hpt : ∀ ε : RademacherVec n,
          J.sup' hJ (fun j ↦ γ * (∑ i : Fin n, (v j i) ^ 2) +
            ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i) ≤
          γ * L ^ 2 + Z ε := fun ε ↦ by
        refine Finset.sup'_le hJ _ fun j hj ↦ ?_
        have h1 : γ * (∑ i : Fin n, (v j i) ^ 2) ≤ γ * L ^ 2 :=
          mul_le_mul_of_nonneg_left (hL j hj) hγ
        have h2 : ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i ≤ Z ε :=
          Finset.le_sup' (f := fun j ↦
            ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i) hj
        linarith
      have hint := integral_mono (μ := rademacherMeasure n) Integrable.of_finite
        Integrable.of_finite hpt
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
        probReal_univ, one_smul] at hint
      have hmul := mul_le_mul_of_nonneg_left hint hγ
      dsimp [μZ] at hmul ⊢
      linarith
    · have hpt : ∀ ε : RademacherVec n,
          γ * L ^ 2 + Z ε ≤
          J.sup' hJ (fun j ↦ γ * (∑ i : Fin n, (v j i) ^ 2) +
            ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i) := fun ε ↦ by
        obtain ⟨j₀, hj₀, hZ_eq⟩ := Finset.exists_mem_eq_sup' hJ
          (fun j ↦ ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i)
        have h1 : γ * L ^ 2 ≤ γ * (∑ i : Fin n, (v j₀ i) ^ 2) :=
          mul_le_mul_of_nonpos_left (hL j₀ hj₀) hγ.le
        have h2 := Finset.le_sup' (f := fun j ↦ γ * (∑ i : Fin n, (v j i) ^ 2) +
          ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i) hj₀
        change γ * (∑ i : Fin n, (v j₀ i) ^ 2) +
          (∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j₀ i) ≤ _ at h2
        change Z ε = _ at hZ_eq
        linarith
      have hint := integral_mono (μ := rademacherMeasure n) Integrable.of_finite
        Integrable.of_finite hpt
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
        probReal_univ, one_smul] at hint
      have hmul := mul_le_mul_of_nonpos_left hint hγ.le
      dsimp [μZ] at hmul ⊢
      linarith
  have hlog_le : Real.log (∫ ε, Real.exp (γ * Z ε) ∂(rademacherMeasure n)) - γ * μZ ≤
      γ ^ 2 * L ^ 2 := by
    dsimp only [Z] at hlog
    linarith
  have hexp_le : Real.exp (-(γ * μZ)) * ∫ ε, Real.exp (γ * Z ε) ∂(rademacherMeasure n) ≤
      Real.exp (γ ^ 2 * L ^ 2) := by
    have hpos : 0 < ∫ ε, Real.exp (γ * Z ε) ∂(rademacherMeasure n) :=
      integral_exp_pos Integrable.of_finite
    rw [show Real.exp (-(γ * μZ)) * ∫ ε, Real.exp (γ * Z ε) ∂(rademacherMeasure n) =
        Real.exp (Real.log (∫ ε, Real.exp (γ * Z ε) ∂(rademacherMeasure n)) - γ * μZ) by
      rw [Real.exp_sub, Real.exp_log hpos, Real.exp_neg, div_eq_inv_mul]]
    exact Real.exp_le_exp.mpr hlog_le
  have hshift : (fun ε ↦ Real.exp (γ * (Z ε - μZ))) =
      fun ε ↦ Real.exp (-(γ * μZ)) * Real.exp (γ * Z ε) := by
    ext ε
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hshift, integral_const_mul]
  exact hexp_le

/-- Upper MGF bound for a finite Rademacher supremum (`0 ≤ lam`). -/
theorem mgf_finset_sup'_rademacher_le {n : ℕ} {ι : Type*} (J : Finset ι)
    (hJ : J.Nonempty) (v : ι → Fin n → ℝ) {L : ℝ}
    (hL : ∀ j ∈ J, ∑ i : Fin n, (v j i) ^ 2 ≤ L ^ 2) {lam : ℝ} (_hlam : 0 ≤ lam) :
    let Z : RademacherVec n → ℝ := fun ε ↦
      J.sup' hJ (fun j ↦ ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v j i)
    ∫ ε, Real.exp (lam * (Z ε - ∫ ε', Z ε' ∂(rademacherMeasure n))) ∂(rademacherMeasure n) ≤
      Real.exp (lam ^ 2 * L ^ 2) :=
  mgf_finset_sup'_rademacher_sub_mean_le J hJ v hL lam

/-- Two-sided centered MGF bound for `rademacherSup V` over an arbitrary nonempty $\ell_2$-bounded
set `V : Set (Fin n → ℝ)`, valid for all `γ : ℝ` (positive or negative). -/
theorem mgf_rademacherSup_sub_mean_all_le {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Nonempty)
    {L : ℝ} (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (γ : ℝ) :
    ∫ ε, Real.exp (γ * (rademacherSup V ε -
        ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n))) ∂(rademacherMeasure n) ≤
      Real.exp (γ ^ 2 * L ^ 2) := by
  let P := rademacherMeasure n
  let Z : RademacherVec n → ℝ := rademacherSup V
  set μZ : ℝ := ∫ ε', Z ε' ∂P
  have hpos : 0 < ∫ ε, Real.exp (γ * (Z ε - μZ)) ∂P := integral_exp_pos Integrable.of_finite
  rw [← Real.log_le_iff_le_exp hpos]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set δ : ℝ := η / (|γ| + 1)
  have hdenom_pos : 0 < |γ| + 1 := by positivity
  have hδ_pos : 0 < δ := div_pos hη hdenom_pos
  have hexists : ∀ ε₀ : RademacherVec n, ∃ v ∈ V,
      Z ε₀ - δ < ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε₀ i) * v i := fun ε₀ ↦ by
    have hlt : Z ε₀ - δ < Z ε₀ := sub_lt_self _ hδ_pos
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hV.image _) hlt
    exact ⟨v, hv, hy⟩
  choose v_δ hv_mem hv_gt using hexists
  let J : Finset (RademacherVec n) := Finset.univ
  have hJ : J.Nonempty := Finset.univ_nonempty
  let Z_δ : RademacherVec n → ℝ := fun ε ↦
    J.sup' hJ (fun ε₀ ↦ ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v_δ ε₀ i)
  have hZ_δ_le : ∀ ε : RademacherVec n, Z_δ ε ≤ Z ε := fun ε ↦
    Finset.sup'_le hJ _ fun ε₀ _ ↦ le_rademacherSup hL (hv_mem ε₀) ε
  have hZ_le_δ : ∀ ε : RademacherVec n, Z ε - δ ≤ Z_δ ε := fun ε ↦
    (hv_gt ε).le.trans (Finset.le_sup' (f := fun ε₀ ↦
      ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v_δ ε₀ i) (Finset.mem_univ ε))
  set μZ_δ : ℝ := ∫ ε', Z_δ ε' ∂P
  have hμ_le : μZ_δ ≤ μZ := integral_mono Integrable.of_finite Integrable.of_finite hZ_δ_le
  have hμ_ge : μZ - δ ≤ μZ_δ := by
    have h1 := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hZ_le_δ
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul] at h1
    exact h1
  have hdiff_abs : ∀ ε : RademacherVec n,
      |(Z ε - μZ) - (Z_δ ε - μZ_δ)| ≤ δ := fun ε ↦ by
    rw [abs_le]
    have h1 := hZ_δ_le ε
    have h2 := hZ_le_δ ε
    constructor <;> linarith
  have hpt_exp : ∀ ε : RademacherVec n,
      Real.exp (γ * (Z ε - μZ)) ≤
        Real.exp (|γ| * δ) * Real.exp (γ * (Z_δ ε - μZ_δ)) := fun ε ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have habs : γ * ((Z ε - μZ) - (Z_δ ε - μZ_δ)) ≤ |γ| * δ := by
      calc
        γ * ((Z ε - μZ) - (Z_δ ε - μZ_δ))
            ≤ |γ * ((Z ε - μZ) - (Z_δ ε - μZ_δ))| := le_abs_self _
        _ = |γ| * |(Z ε - μZ) - (Z_δ ε - μZ_δ)| := abs_mul _ _
        _ ≤ |γ| * δ := mul_le_mul_of_nonneg_left (hdiff_abs ε) (abs_nonneg _)
    linarith
  have hint_le : ∫ ε, Real.exp (γ * (Z ε - μZ)) ∂P ≤
      Real.exp (|γ| * δ) * Real.exp (γ ^ 2 * L ^ 2) := by
    calc
      ∫ ε, Real.exp (γ * (Z ε - μZ)) ∂P
          ≤ ∫ ε, Real.exp (|γ| * δ) * Real.exp (γ * (Z_δ ε - μZ_δ)) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt_exp
      _ = Real.exp (|γ| * δ) * ∫ ε, Real.exp (γ * (Z_δ ε - μZ_δ)) ∂P :=
            integral_const_mul _ _
      _ ≤ Real.exp (|γ| * δ) * Real.exp (γ ^ 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mgf_finset_sup'_rademacher_sub_mean_le J hJ v_δ (fun ε₀ _ ↦ hL _ (hv_mem ε₀)) γ)
              (Real.exp_nonneg _)
  rw [← Real.exp_add] at hint_le
  have hlog_le : Real.log (∫ ε, Real.exp (γ * (Z ε - μZ)) ∂P) ≤ |γ| * δ + γ ^ 2 * L ^ 2 :=
    (Real.log_le_iff_le_exp hpos).mpr hint_le
  have hγδ_le : |γ| * δ ≤ η := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ hdenom_pos]
    nlinarith [abs_nonneg γ]
  linarith

/-- Upper centered MGF bound for `rademacherSup V`:
`∫ ε, exp (lam * (rademacherSup V ε - E[rademacherSup V])) ≤ exp (lam ^ 2 * L ^ 2)`. -/
theorem mgf_rademacherSup_sub_mean_le {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Nonempty)
    {L : ℝ} (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) {lam : ℝ} (_hlam : 0 ≤ lam) :
    ∫ ε, Real.exp (lam * (rademacherSup V ε -
        ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n))) ∂(rademacherMeasure n) ≤
      Real.exp (lam ^ 2 * L ^ 2) :=
  mgf_rademacherSup_sub_mean_all_le hV hL lam

/-- Lower centered MGF bound for `rademacherSup V`:
`∫ ε, exp (lam * (E[rademacherSup V] - rademacherSup V ε)) ≤ exp (lam ^ 2 * L ^ 2)`. -/
theorem mgf_mean_sub_rademacherSup_le {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Nonempty)
    {L : ℝ} (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) {lam : ℝ} (_hlam : 0 ≤ lam) :
    ∫ ε, Real.exp (lam * (∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) -
        rademacherSup V ε)) ∂(rademacherMeasure n) ≤
      Real.exp (lam ^ 2 * L ^ 2) := by
  have h := mgf_rademacherSup_sub_mean_all_le hV hL (-lam)
  have heq : (fun ε ↦ Real.exp (lam * (∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) -
      rademacherSup V ε))) =
    fun ε ↦ Real.exp ((-lam) * (rademacherSup V ε -
      ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n))) := by
    ext ε
    congr 1
    ring
  rw [heq]
  simpa using h

/-- Upper-tail Gaussian concentration (non-strict threshold) for `rademacherSup V` around its
expectation (`0 < L`, `0 ≤ t`). -/
theorem measureReal_rademacherSup_sub_mean_ge_le {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) {L t : ℝ} (hL_pos : 0 < L)
    (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {ε | ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) + 2 * L * t ≤
          rademacherSup V ε} ≤
      Real.exp (-(t ^ 2)) := by
  set μZ : ℝ := ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n)
  set Y : RademacherVec n → ℝ := fun ε ↦ rademacherSup V ε - μZ
  set lam : ℝ := t / L
  have hlam : 0 ≤ lam := div_nonneg ht hL_pos.le
  have hset : {ε : RademacherVec n | μZ + 2 * L * t ≤ rademacherSup V ε} =
      {ε : RademacherVec n | 2 * L * t ≤ Y ε} := by
    ext ε
    simp only [Set.mem_ofPred_eq, Y]
    constructor <;> intro h <;> linarith
  rw [hset]
  calc
    (rademacherMeasure n).real {ε | 2 * L * t ≤ Y ε}
        ≤ Real.exp (-lam * (2 * L * t)) * mgf Y (rademacherMeasure n) lam :=
          measure_ge_le_exp_mul_mgf (2 * L * t) hlam Integrable.of_finite
    _ ≤ Real.exp (-lam * (2 * L * t)) * Real.exp (lam ^ 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left (mgf_rademacherSup_sub_mean_le hV hL hlam)
            (Real.exp_nonneg _)
    _ = Real.exp (-(t ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [lam]
          field_simp [hL_pos.ne']
          ring

/-- Upper-tail Gaussian concentration (strict threshold) for `rademacherSup V` around its
expectation, valid for all `0 ≤ L` (including `L = 0`) and `0 ≤ t`. -/
theorem measureReal_rademacherSup_sub_mean_gt_le {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) {L t : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {ε | ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) + 2 * L * t <
          rademacherSup V ε} ≤
      Real.exp (-(t ^ 2)) := by
  rcases hL_nonneg.eq_or_lt with rfl | hL_pos
  · have hzero : ∀ ε, rademacherSup V ε = 0 :=
      rademacherSup_eq_zero_of_sum_sq_le_zero hV (by simpa using hL)
    have hempty : {ε : RademacherVec n |
        ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) + 2 * 0 * t <
          rademacherSup V ε} = ∅ := by
      ext ε
      simp [hzero]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · exact (measureReal_mono setOf_lt_subset_setOf_le).trans
      (measureReal_rademacherSup_sub_mean_ge_le hV hL_pos hL ht)

/-- High-probability upper concentration bound `1 - exp (-t ^ 2)` for
`rademacherSup V ε ≤ E[rademacherSup V] + 2 * L * t`, valid for all `0 ≤ L` and `0 ≤ t`. -/
theorem measureReal_rademacherSup_le_mean_add_ge {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) {L t : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (rademacherMeasure n).real
        {ε | rademacherSup V ε ≤
          ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) + 2 * L * t} := by
  refine (measureReal_compl_le_iff (μ := rademacherMeasure n) (measurableSet_of_finite _)).mp ?_
  have hcompl : {ε : RademacherVec n | rademacherSup V ε ≤
      ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) + 2 * L * t}ᶜ =
    {ε : RademacherVec n |
      ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) + 2 * L * t < rademacherSup V ε} := by
    ext ε
    simp
  rw [hcompl]
  exact measureReal_rademacherSup_sub_mean_gt_le hV hL_nonneg hL ht

/-- Lower-tail Gaussian concentration (non-strict threshold) for `rademacherSup V` around its
expectation (`0 < L`, `0 ≤ t`). -/
theorem measureReal_mean_sub_rademacherSup_ge_le {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) {L t : ℝ} (hL_pos : 0 < L)
    (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {ε | rademacherSup V ε ≤
          ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) - 2 * L * t} ≤
      Real.exp (-(t ^ 2)) := by
  set μZ : ℝ := ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n)
  set Y : RademacherVec n → ℝ := fun ε ↦ μZ - rademacherSup V ε
  set lam : ℝ := t / L
  have hlam : 0 ≤ lam := div_nonneg ht hL_pos.le
  have hset : {ε : RademacherVec n | rademacherSup V ε ≤ μZ - 2 * L * t} =
      {ε : RademacherVec n | 2 * L * t ≤ Y ε} := by
    ext ε
    simp only [Set.mem_ofPred_eq, Y]
    constructor <;> intro h <;> linarith
  rw [hset]
  calc
    (rademacherMeasure n).real {ε | 2 * L * t ≤ Y ε}
        ≤ Real.exp (-lam * (2 * L * t)) * mgf Y (rademacherMeasure n) lam :=
          measure_ge_le_exp_mul_mgf (2 * L * t) hlam Integrable.of_finite
    _ ≤ Real.exp (-lam * (2 * L * t)) * Real.exp (lam ^ 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left (mgf_mean_sub_rademacherSup_le hV hL hlam)
            (Real.exp_nonneg _)
    _ = Real.exp (-(t ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [lam]
          field_simp [hL_pos.ne']
          ring

/-- Lower-tail Gaussian concentration (strict threshold) for `rademacherSup V` around its
expectation, valid for all `0 ≤ L` (including `L = 0`) and `0 ≤ t`. -/
theorem measureReal_mean_sub_rademacherSup_gt_le {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) {L t : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {ε | rademacherSup V ε <
          ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) - 2 * L * t} ≤
      Real.exp (-(t ^ 2)) := by
  rcases hL_nonneg.eq_or_lt with rfl | hL_pos
  · have hzero : ∀ ε, rademacherSup V ε = 0 :=
      rademacherSup_eq_zero_of_sum_sq_le_zero hV (by simpa using hL)
    have hempty : {ε : RademacherVec n | rademacherSup V ε <
        ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) - 2 * 0 * t} = ∅ := by
      ext ε
      simp [hzero]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · exact (measureReal_mono setOf_lt_subset_setOf_le).trans
      (measureReal_mean_sub_rademacherSup_ge_le hV hL_pos hL ht)

/-- High-probability lower concentration bound `1 - exp (-t ^ 2)` for
`E[rademacherSup V] ≤ rademacherSup V ε + 2 * L * t`, valid for all `0 ≤ L` and `0 ≤ t`. -/
theorem measureReal_mean_le_rademacherSup_add_ge {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) {L t : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : ∀ v ∈ V, ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (rademacherMeasure n).real
        {ε | ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) ≤
          rademacherSup V ε + 2 * L * t} := by
  refine (measureReal_compl_le_iff (μ := rademacherMeasure n) (measurableSet_of_finite _)).mp ?_
  have hcompl : {ε : RademacherVec n |
      ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) ≤ rademacherSup V ε + 2 * L * t}ᶜ =
    {ε : RademacherVec n |
      rademacherSup V ε < ∫ ε', rademacherSup V ε' ∂(rademacherMeasure n) - 2 * L * t} := by
    ext ε
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    constructor <;> intro h <;> linarith
  rw [hcompl]
  exact measureReal_mean_sub_rademacherSup_gt_le hV hL_nonneg hL ht

end Papers.arxiv_2506_21460
