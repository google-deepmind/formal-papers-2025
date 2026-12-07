module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudi Brits, Muhammad Hassen, Cheick Toure,
   "The Multiplicative Kowalski-Slodkowski Theorem for Hermitian Algebras", arXiv:2509.03663,
   https://arxiv.org/abs/2509.03663v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03663.Defs

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.PNat.Basic

/-!
# Pták Functional Asymptotics for `arXiv:2509.03663v2`

This module formalizes the Pták-functional and radical-normality lemmas from the first half of
Section 3 of Rudi Brits, Muhammad Hassen, and Cheick Touré, *"The Multiplicative
Kowalski-Słodkowski Theorem for Hermitian Algebras"* (`arXiv:2509.03663v2`), on general unital
Hermitian complex Banach `⋆`-algebras without assuming continuity of the involution:

* `Papers.arxiv_2509_03663.add_inv_sq_mem_spectralPosCone`,
  `Papers.arxiv_2509_03663.sq_add_inv_sq_mem_spectralPosCone`, and
  `Papers.arxiv_2509_03663.oneAddIMulUnit`: canonical strictly positive shifts `a + (1 / n^2) • 1`
  for `n : ℕ+` and invertible resolvent units `1 + i t h` for `h ∈ spectralPosCone A`, `t ≥ 0`.
* `tendsto_ptakRadius_mul_zero_of_sq_spectralLt`: Lemma 3.1, monotonicity of Pták-functional
  decay under `a_n^2 < b_n^2`.
* `tendsto_ptakRadius_mul_zero_of_posSqrt_sq_add_inv_sq`: Lemma 3.2, passage from `s(√(a^2 + (1
  / n^2) • 1) v_n) → 0` to `s(a v_n) → 0`.
* `Papers.arxiv_2509_03663.isSelfAdjointModRadical_mul_exp`: Lemma 3.3,
  self-adjointness of `x exp(x)` modulo `Ring.jacobson A` for self-adjoint `x`.
* `Papers.arxiv_2509_03663.tendsto_ptakRadius_mul_exp_neg_zero_of_mem_spectralPosCone`,
  `Papers.arxiv_2509_03663.tendsto_ptakRadius_mul_inv_one_add_I_zero_of_mem_spectralPosCone`,
  `Papers.arxiv_2509_03663.tendsto_ptakRadius_posSqrt_mul_exp_neg_zero`, and
  `Papers.arxiv_2509_03663.tendsto_ptakRadius_posSqrt_mul_inv_one_add_I_zero`: general
  strictly-positive sequence asymptotics and Lemma 3.4(a),(b).

## Main declarations

* `Papers.arxiv_2509_03663.add_inv_sq_mem_spectralPosCone`
* `Papers.arxiv_2509_03663.sq_add_inv_sq_mem_spectralPosCone`
* `Papers.arxiv_2509_03663.oneAddIMulUnit`
* `Papers.arxiv_2509_03663.tendsto_ptakRadius_mul_zero_of_sq_spectralLt`
* `Papers.arxiv_2509_03663.tendsto_ptakRadius_mul_zero_of_posSqrt_sq_add_inv_sq`
* `Papers.arxiv_2509_03663.isSelfAdjointModRadical_mul_exp`
* `Papers.arxiv_2509_03663.tendsto_ptakRadius_mul_exp_neg_zero_of_mem_spectralPosCone`
* `Papers.arxiv_2509_03663.tendsto_ptakRadius_posSqrt_mul_exp_neg_zero`
* `Papers.arxiv_2509_03663.tendsto_ptakRadius_posSqrt_mul_inv_one_add_I_zero`

## Source correspondence

* `Hermitian_star_Kowalski-Slodkowski.tex`:
  - Lemma 3.1 (, lines 168–177):
    `tendsto_ptakRadius_mul_zero_of_sq_spectralLt`.
  - Lemma 3.2 (, lines 180–187):
    `tendsto_ptakRadius_mul_zero_of_posSqrt_sq_add_inv_sq`.
  - Lemma 3.3 (, lines 190–192):
    `isSelfAdjointModRadical_mul_exp`, `isSelfAdjointModRadical_exp`.
  - Lemma 3.4 (, lines 194–208):
    `tendsto_ptakRadius_mul_exp_neg_zero_of_mem_spectralPosCone`,
    `tendsto_ptakRadius_mul_inv_one_add_I_zero_of_mem_spectralPosCone`,
    `tendsto_ptakRadius_posSqrt_mul_exp_neg_zero`,
    `tendsto_ptakRadius_posSqrt_mul_inv_one_add_I_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_03663

open Filter Topology StarAlgebra
open scoped ENNReal NNReal

/-! ### Shifted strictly positive elements and resolvent units -/

section PositivityAndUnits

/-- For `a ∈ spectralNonnegCone A` and `n : ℕ+`, `a + (1 / n^2) • 1` belongs to
`spectralPosCone A`. -/
theorem add_inv_sq_mem_spectralPosCone {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {a : A} (ha : a ∈ spectralNonnegCone A) (n : ℕ+) :
    a + (1 / (n : ℝ) ^ 2) • (1 : A) ∈ spectralPosCone A := by
  have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  exact add_smul_one_mem_spectralPosCone ha (by positivity)

/-- For self-adjoint `a` in a unital Hermitian Banach `⋆`-algebra and `n : ℕ+`,
`a ^ 2 + (1 / n^2) • 1` belongs to `spectralPosCone A`. -/
theorem sq_add_inv_sq_mem_spectralPosCone {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] {a : A}
    (ha : IsSelfAdjoint a) (n : ℕ+) :
    a ^ 2 + (1 / (n : ℝ) ^ 2) • (1 : A) ∈ spectralPosCone A := by
  have hsq : a ^ 2 = star a * a := by rw [sq, ha.star_eq]
  have ha2 : a ^ 2 ∈ spectralNonnegCone A :=
    hsq ▸ IsHermitianStarAlgebra.star_mul_self_mem_spectralNonnegCone a
  exact add_inv_sq_mem_spectralPosCone ha2 n

private lemma isUnit_one_add_I_mul_smul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {h : A}
    (hh : h ∈ spectralPosCone A) (t : ℝ) (ht : 0 ≤ t) :
    IsUnit (1 + (Complex.I * (t : ℂ)) • h) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · set c : ℂ := -(Complex.I * (t : ℂ))
    have hc : c ≠ 0 := by
      simp [c, Complex.I_ne_zero, ht_pos.ne']
    have hnotMem : c⁻¹ ∉ spectrum ℂ h := by
      intro hmem
      have hpos := (hh.2 c⁻¹ hmem).2
      have hcinv : c⁻¹ = ((t⁻¹ : ℝ) : ℂ) * Complex.I := by
        apply inv_eq_of_mul_eq_one_right
        simp only [c]
        calc
          -(Complex.I * (t : ℂ)) * (((t⁻¹ : ℝ) : ℂ) * Complex.I)
              = -(Complex.I * Complex.I) * ((t : ℂ) * ((t⁻¹ : ℝ) : ℂ)) := by ring
          _ = 1 := by
              rw [Complex.I_mul_I, neg_neg, one_mul, ← Complex.ofReal_mul,
                mul_inv_cancel₀ ht_pos.ne', Complex.ofReal_one]
      rw [hcinv] at hpos
      simp at hpos
    have hu : IsUnit (algebraMap ℂ A c⁻¹ - h) := by
      rwa [spectrum.mem_iff, not_not] at hnotMem
    have hid : 1 + (Complex.I * (t : ℂ)) • h = c • (algebraMap ℂ A c⁻¹ - h) := by
      rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]
      simp [c, sub_eq_add_neg]
    rw [hid, Algebra.smul_def]
    exact ((IsUnit.mk0 c hc).map (algebraMap ℂ A)).mul hu

/-- The invertible element `1 + i t h ∈ Aˣ` associated to `h ∈ spectralPosCone A` and `t ≥ 0`. -/
noncomputable def oneAddIMulUnit {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {h : A}
    (hh : h ∈ spectralPosCone A) (t : ℝ) (ht : 0 ≤ t) : Aˣ :=
  (isUnit_one_add_I_mul_smul hh t ht).unit

@[simp, grind =] theorem coe_oneAddIMulUnit {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {h : A}
    (hh : h ∈ spectralPosCone A) (t : ℝ) (ht : 0 ≤ t) :
    (oneAddIMulUnit hh t ht : A) = 1 + (Complex.I * (t : ℂ)) • h :=
  IsUnit.unit_spec (isUnit_one_add_I_mul_smul hh t ht)

/-- For `h ∈ spectralPosCone A` and `t ≥ 0`, `(1 + i t h)⁻¹` is normal (`IsStarNormal`). -/
theorem isStarNormal_inv_oneAddIMulUnit {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {h : A} (hh : h ∈ spectralPosCone A) (t : ℝ) (ht : 0 ≤ t) :
    IsStarNormal (((oneAddIMulUnit hh t ht)⁻¹ : Aˣ) : A) := by
  set u : Aˣ := oneAddIMulUnit hh t ht
  have hstar_u : ((star u : Aˣ) : A) = 1 + (-Complex.I * (t : ℂ)) • h := by
    rw [Units.coe_star, coe_oneAddIMulUnit, star_add, star_one, star_smul, hh.1.star_eq]
    simp
  have hcomm_val : Commute ((star u : Aˣ) : A) (u : A) := by
    rw [hstar_u, coe_oneAddIMulUnit]
    have hc1 : Commute ((Complex.I * (t : ℂ)) • h) ((-Complex.I * (t : ℂ)) • h) :=
      (Commute.refl h).smul_left _ |>.smul_right _
    exact (Commute.one_left _).add_left ((Commute.one_right _).add_right hc1.symm)
  have hcomm_inv := hcomm_val.units_inv_left.units_inv_right
  rw [Units.coe_star_inv] at hcomm_inv
  exact ⟨hcomm_inv.eq⟩

/-- Every unit `oneAddIMulUnit hh t ht` belongs to the identity component `G_1(A)`. -/
theorem oneAddIMulUnit_mem_identityComponent {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {h : A} (hh : h ∈ spectralPosCone A) (t : ℝ)
    (ht : 0 ≤ t) : oneAddIMulUnit hh t ht ∈ identityComponent A := by
  let γ : ℝ → Aˣ := fun s ↦ oneAddIMulUnit hh (max s 0 * t) (mul_nonneg (le_max_right s 0) ht)
  have hcont_val : Continuous (Units.val ∘ γ) := by
    have hfn : (Units.val ∘ γ) = fun s : ℝ ↦ (1 : A) + (Complex.I * ((max s 0 * t : ℝ) : ℂ)) • h :=
      funext fun s ↦ coe_oneAddIMulUnit hh _ _
    rw [hfn]
    fun_prop
  have hcont : Continuous γ := Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr hcont_val
  have h0 : γ 0 = 1 := Units.ext (by simp [γ])
  have h1 : γ 1 = oneAddIMulUnit hh t ht := Units.ext (by simp [γ])
  rw [← h1]
  exact mem_identityComponent_of_continuousOn_Icc hcont.continuousOn h0

/-- The inverse `(1 + i t h)⁻¹` belongs to the identity component `G_1(A)`. -/
theorem inv_oneAddIMulUnit_mem_identityComponent {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {h : A} (hh : h ∈ spectralPosCone A) (t : ℝ)
    (ht : 0 ≤ t) : (oneAddIMulUnit hh t ht)⁻¹ ∈ identityComponent A := by
  have hu := oneAddIMulUnit_mem_identityComponent hh t ht
  rw [mem_identityComponent_iff, mem_connectedComponent_one_iff_mem_closure_range_unitExp] at hu ⊢
  exact Subgroup.inv_mem _ hu

end PositivityAndUnits

/-! ### Lemma 3.1 and Lemma 3.2: domination of Pták-functional limits -/

section DominationLemmas

private lemma ptakRadius_mul_le_of_sq_spectralLe {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hab : spectralLe (a ^ 2) (b ^ 2))
    (v : A) : ptakRadius (a * v) ≤ ptakRadius (b * v) := by
  have ha_id : star (a * v) * (a * v) = star v * (a ^ 2) * v := by
    rw [star_mul, ha.star_eq, sq]; noncomm_ring
  have hb_id : star (b * v) * (b * v) = star v * (b ^ 2) * v := by
    rw [star_mul, hb.star_eq, sq]; noncomm_ring
  have hle : spectralLe (star (a * v) * (a * v)) (star (b * v) * (b * v)) := by
    rw [ha_id, hb_id]
    exact star_mul_conjugate_spectralLe hab v
  have hrad := gelfandRadius_le_of_spectralLe
    (IsHermitianStarAlgebra.star_mul_self_mem_spectralNonnegCone (a * v)) hle
  have hsq_eq : ∀ x : A, ptakRadius x ^ 2 = gelfandRadius (star x * x) := fun x ↦ by
    have h1 := ennreal_ofReal_sq_ptakRadius x
    rw [spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (gelfandRadius_nonneg _)] at h1
    exact h1
  rw [← hsq_eq (a * v), ← hsq_eq (b * v)] at hrad
  nlinarith [ptakRadius_nonneg (a * v), ptakRadius_nonneg (b * v)]

/-- If `(a_n)` and `(b_n)` are self-adjoint sequences in a unital Hermitian Banach `⋆`-algebra
satisfying `a_n^2 < b_n^2` for every `n`, and `ptakRadius (b_n * v_n) → 0`, then
`ptakRadius (a_n * v_n) → 0`. -/
theorem tendsto_ptakRadius_mul_zero_of_sq_spectralLt {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {ι : Type*} {l : Filter ι} {a b v : ι → A} (ha : ∀ n, IsSelfAdjoint (a n))
    (hb : ∀ n, IsSelfAdjoint (b n)) (hab : ∀ n, spectralLt (a n ^ 2) (b n ^ 2))
    (hv : Tendsto (fun n ↦ ptakRadius (b n * v n)) l (𝓝 0)) :
    Tendsto (fun n ↦ ptakRadius (a n * v n)) l (𝓝 0) :=
  squeeze_zero (fun n ↦ ptakRadius_nonneg (a n * v n))
    (fun n ↦ ptakRadius_mul_le_of_sq_spectralLe (ha n) (hb n) (spectralLe_of_spectralLt (hab n))
      (v n)) hv

/-- For self-adjoint `a` in a unital Hermitian Banach `⋆`-algebra and a sequence `v : ℕ+ → A`, if
`ptakRadius (√(a^2 + (1 / n^2) • 1) * v_n) → 0` as `n → ∞`, then `ptakRadius (a * v_n) → 0`. -/
theorem tendsto_ptakRadius_mul_zero_of_posSqrt_sq_add_inv_sq {A : Type*} [NormedRing A]
    [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a : A} (ha : IsSelfAdjoint a) {v : ℕ+ → A}
    (hv : Tendsto (fun n : ℕ+ ↦
      ptakRadius (posSqrt (sq_add_inv_sq_mem_spectralPosCone ha n) * v n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ+ ↦ ptakRadius (a * v n)) atTop (𝓝 0) := by
  set w : ℕ+ → A := fun n ↦ posSqrt (sq_add_inv_sq_mem_spectralPosCone ha n)
  have hw_sa : ∀ n : ℕ+, IsSelfAdjoint (w n) := fun n ↦ isSelfAdjoint_posSqrt _
  have h2w_tendsto : Tendsto (fun n : ℕ+ ↦ ptakRadius (((2 : ℝ) • w n) * v n)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ+ ↦ ptakRadius (((2 : ℝ) • w n) * v n)) =
        fun n : ℕ+ ↦ 2 * ptakRadius (w n * v n) := by
      ext n
      rw [← Complex.coe_smul, smul_mul_assoc, ptakRadius_smul]
      norm_num
    rw [heq]
    simpa [w] using hv.const_mul 2
  have hlt : ∀ n : ℕ+, spectralLt ((w n - a) ^ 2) (((2 : ℝ) • w n) ^ 2) := by
    intro n
    rw [spectralLt_iff]
    have hw_sq : w n * w n = a ^ 2 + (1 / (n : ℝ) ^ 2) • (1 : A) := posSqrt_mul_self _
    have h2w_eq : (2 : ℝ) • w n = w n + w n := two_smul ℝ (w n)
    have hid : ((2 : ℝ) • w n) ^ 2 - (w n - a) ^ 2 =
        (w n + a) ^ 2 + (2 / (n : ℝ) ^ 2) • (1 : A) := by
      rw [h2w_eq]
      have hring : (w n + w n) ^ 2 - (w n - a) ^ 2 =
          (w n + a) ^ 2 + (2 : ℕ) • (w n * w n - a ^ 2) := by
        simp only [sq, two_nsmul]
        noncomm_ring
      rw [hring, hw_sq, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
      congr 2
      ring
    rw [hid]
    have hwa_sa : IsSelfAdjoint (w n + a) := (hw_sa n).add ha
    have hwa_nonneg : (w n + a) ^ 2 ∈ spectralNonnegCone A := by
      have hsq : (w n + a) ^ 2 = star (w n + a) * (w n + a) := by rw [sq, hwa_sa.star_eq]
      exact hsq ▸ IsHermitianStarAlgebra.star_mul_self_mem_spectralNonnegCone (w n + a)
    have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    exact add_smul_one_mem_spectralPosCone hwa_nonneg (by positivity)
  have h2w_sa : ∀ n : ℕ+, IsSelfAdjoint ((2 : ℝ) • w n) := fun n ↦ by
    rw [two_smul]
    exact (hw_sa n).add (hw_sa n)
  have hsub_tendsto : Tendsto (fun n : ℕ+ ↦ ptakRadius ((w n - a) * v n)) atTop (𝓝 0) :=
    tendsto_ptakRadius_mul_zero_of_sq_spectralLt (fun n ↦ (hw_sa n).sub ha) h2w_sa hlt h2w_tendsto
  have hsum : Tendsto (fun n : ℕ+ ↦ ptakRadius (w n * v n) + ptakRadius ((w n - a) * v n))
      atTop (𝓝 0) := by
    simpa [w] using hv.add hsub_tendsto
  refine squeeze_zero (fun n ↦ ptakRadius_nonneg (a * v n)) (fun n ↦ ?_) hsum
  have hav : a * v n = w n * v n + -((w n - a) * v n) := by noncomm_ring
  calc
    ptakRadius (a * v n) = ptakRadius (w n * v n + -((w n - a) * v n)) := by rw [← hav]
    _ ≤ ptakRadius (w n * v n) + ptakRadius (-((w n - a) * v n)) :=
        IsHermitianStarAlgebra.ptakRadius_add_le _ _
    _ = ptakRadius (w n * v n) + ptakRadius ((w n - a) * v n) := by rw [ptakRadius_neg]

end DominationLemmas

/-! ### Lemma 3.3: self-adjointness of `exp x` and `x * exp x` modulo `Ring.jacobson A` -/

section ExpModRadical

/-- If `x` is self-adjoint in a unital complex Banach `⋆`-algebra, then `NormedSpace.exp x` is
self-adjoint modulo `Ring.jacobson A`. -/
theorem isSelfAdjointModRadical_exp {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [StarModule ℂ A] {x : A} (hx : IsSelfAdjoint x) :
    IsSelfAdjointModRadical (NormedSpace.exp x) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  let +nondep : NormedAlgebra ℚ (JacobsonQuotient A) :=
    RestrictScalars.normedAlgebra ℚ ℂ (JacobsonQuotient A)
  rw [isSelfAdjointModRadical_iff_isSelfAdjoint_mkStarAlgHom]
  have hπx : IsSelfAdjoint (JacobsonQuotient.mkStarAlgHom x) :=
    isSelfAdjointModRadical_iff_isSelfAdjoint_mkStarAlgHom.mp
      (IsSelfAdjoint.isSelfAdjointModRadical hx)
  rw [NormedSpace.map_exp (JacobsonQuotient.mkStarAlgHom (A := A))
    JacobsonQuotient.continuous_mkStarAlgHom x]
  exact hπx.exp

/-- If `x` is self-adjoint in a unital complex Banach `⋆`-algebra, then `x * NormedSpace.exp x` is
self-adjoint modulo `Ring.jacobson A`. -/
theorem isSelfAdjointModRadical_mul_exp {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] {x : A} (hx : IsSelfAdjoint x) :
    IsSelfAdjointModRadical (x * NormedSpace.exp x) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  let +nondep : NormedAlgebra ℚ (JacobsonQuotient A) :=
    RestrictScalars.normedAlgebra ℚ ℂ (JacobsonQuotient A)
  rw [isSelfAdjointModRadical_iff_isSelfAdjoint_mkStarAlgHom, map_mul]
  set y : JacobsonQuotient A := JacobsonQuotient.mkStarAlgHom x
  have hy : IsSelfAdjoint y :=
    isSelfAdjointModRadical_iff_isSelfAdjoint_mkStarAlgHom.mp
      (IsSelfAdjoint.isSelfAdjointModRadical hx)
  rw [NormedSpace.map_exp (JacobsonQuotient.mkStarAlgHom (A := A))
    JacobsonQuotient.continuous_mkStarAlgHom x]
  exact (hy.commute_iff hy.exp).mp (Commute.refl y).exp_right

end ExpModRadical

/-! ### Lemma 3.4: bicommutant spectral estimates and Pták-functional limits -/

section BicommutantAsymptotics

private lemma singleton_commute {A : Type*} [Mul A] (h : A) :
    ∀ a ∈ ({h} : Set A), ∀ b ∈ ({h} : Set A), a * b = b * a :=
  fun _ ha _ hb ↦ ha ▸ hb ▸ rfl

private abbrev SingleBicommutant {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (h : A) : Type _ :=
  Subalgebra.CommBicommutant (singleton_commute h)

private noncomputable def singleBicommutantElem {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (h : A) : SingleBicommutant h :=
  ⟨h, Subalgebra.subset_bicommutant (singleton_commute h) rfl⟩

private noncomputable def singleBicommutantValAlgHom {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] (h : A) : SingleBicommutant h →ₐ[ℂ] A where
  toFun := Subalgebra.CommBicommutant.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma continuous_singleBicommutantValAlgHom {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] (h : A) : Continuous (singleBicommutantValAlgHom h) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hy ↦ hy⟩

private lemma gelfandRadius_le_of_forall_mem_spectrum_norm_le {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {x : A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ spectrum ℂ x, ‖z‖ ≤ C) : gelfandRadius x ≤ C := by
  have hrad : spectralRadius ℂ x ≤ ENNReal.ofReal C := by
    refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hz
    rcases hz with hz | rfl
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (h z hz)
    · simp
  rwa [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_le_ofReal_iff hC] at hrad

private lemma exists_pos_character_on_singleBicommutant {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {h : A} (hh : h ∈ spectralPosCone A)
    (b : SingleBicommutant h) {z : ℂ} (hz : z ∈ spectrum ℂ b.val) :
    ∃ (χ : WeakDual.characterSpace ℂ (SingleBicommutant h)) (s : ℝ),
      0 < s ∧ χ b = z ∧ χ (singleBicommutantElem h) = (s : ℂ) := by
  rw [← Subalgebra.CommBicommutant.spectrum_eq b] at hz
  obtain ⟨χ, hχb⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
  have hh_mem : χ (singleBicommutantElem h) ∈ spectrum ℂ h := by
    change χ (singleBicommutantElem h) ∈ spectrum ℂ (singleBicommutantElem h).val
    rw [← Subalgebra.CommBicommutant.spectrum_eq (singleBicommutantElem h)]
    exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨χ, rfl⟩
  obtain ⟨him, hre⟩ := hh.2 _ hh_mem
  exact ⟨χ, (χ (singleBicommutantElem h)).re, hre, hχb, Complex.ext rfl (by simpa using him)⟩

private lemma exists_bicommutant_inv_oneAddIMulUnit {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] {h : A} (hh : h ∈ spectralPosCone A) (t : ℝ) (ht : 0 ≤ t) :
    ∃ vB : SingleBicommutant h,
      vB.val = (((oneAddIMulUnit hh t ht)⁻¹ : Aˣ) : A) ∧
      ∀ (χ : WeakDual.characterSpace ℂ (SingleBicommutant h)) (s : ℝ),
        χ (singleBicommutantElem h) = (s : ℂ) →
          χ vB = (1 + ((t * s : ℝ) : ℂ) * Complex.I)⁻¹ := by
  let uB : SingleBicommutant h := 1 + (Complex.I * (t : ℂ)) • singleBicommutantElem h
  have huB_val : uB.val = (oneAddIMulUnit hh t ht : A) := by
    simp [uB, singleBicommutantElem]
  have huB : IsUnit uB :=
    (Subalgebra.CommBicommutant.isUnit_iff uB).mpr (huB_val ▸ (oneAddIMulUnit hh t ht).isUnit)
  let vB : SingleBicommutant h := ((huB.unit⁻¹ : (SingleBicommutant h)ˣ) : SingleBicommutant h)
  have hmul : uB * vB = 1 := by simp [vB]
  refine ⟨vB, ?_, fun χ s hχh ↦ ?_⟩
  · apply (oneAddIMulUnit hh t ht).eq_inv_of_mul_eq_one_right
    rw [← huB_val, ← Subalgebra.CommBicommutant.val_mul, mul_comm vB uB, hmul,
      Subalgebra.CommBicommutant.val_one]
  · have hχu : χ uB = 1 + ((t * s : ℝ) : ℂ) * Complex.I := by
      dsimp only [uB]
      simp only [map_add, map_one, map_smul, hχh, smul_eq_mul, Complex.ofReal_mul]
      ring
    apply eq_inv_of_mul_eq_one_right
    rw [← hχu, ← map_mul, hmul, map_one]

/-- Every resolvent `(1 + i t h)⁻¹` (`h ∈ spectralPosCone A`, `t ≥ 0`) has spectrum contained in
the circle `Metric.sphere (1 / 2 : ℂ) (1 / 2)`. -/
theorem spectrum_inv_oneAddIMulUnit_subset_sphere {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {h : A} (hh : h ∈ spectralPosCone A) (t : ℝ)
    (ht : 0 ≤ t) :
    spectrum ℂ (((oneAddIMulUnit hh t ht)⁻¹ : Aˣ) : A) ⊆ Metric.sphere (1 / 2 : ℂ) (1 / 2) := by
  intro z hz
  obtain ⟨vB, hvB_val, hvB_χ⟩ := exists_bicommutant_inv_oneAddIMulUnit hh t ht
  rw [← hvB_val] at hz
  obtain ⟨χ, s, _, rfl, hχh⟩ := exists_pos_character_on_singleBicommutant hh vB hz
  set w : ℂ := 1 + ((t * s : ℝ) : ℂ) * Complex.I
  have hw_ne : w ≠ 0 := by
    intro hw
    have h1 := congrArg Complex.re hw
    simp [w] at h1
  rw [Metric.mem_sphere, Complex.dist_eq, hvB_χ χ s hχh]
  have hdiff : w⁻¹ - (1 / 2 : ℂ) = star w / (2 * w) := by
    have hstar : star w = 1 - ((t * s : ℝ) : ℂ) * Complex.I := by
      simp [w, sub_eq_add_neg]
    rw [hstar]
    field_simp [hw_ne]
    ring
  rw [hdiff, norm_div, norm_mul, norm_star, Complex.norm_ofNat]
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  field_simp [hnw]

private lemma ptakRadius_mul_exp_neg_le {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {h : A} (hh : h ∈ spectralPosCone A) {t : ℝ} (ht : 0 < t) :
    ptakRadius (h * NormedSpace.exp (-(t : ℝ) • h)) ≤ t⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  let +nondep : NormedAlgebra ℚ (SingleBicommutant h) :=
    RestrictScalars.normedAlgebra ℚ ℂ (SingleBicommutant h)
  set b : A := h * NormedSpace.exp (-(t : ℝ) • h)
  have hb_sa : IsSelfAdjointModRadical b := by
    have hx_sa : IsSelfAdjoint (-(t : ℝ) • h) := by
      rw [IsSelfAdjoint, neg_smul, ← Complex.coe_smul, star_neg, star_smul, hh.1.star_eq]
      simp
    have hmul := isSelfAdjointModRadical_mul_exp hx_sa
    rw [isSelfAdjointModRadical_iff] at hmul ⊢
    have hscale : star b - b = ((-(t⁻¹) : ℝ) : ℂ) •
        (star ((-(t : ℝ) • h) * NormedSpace.exp (-(t : ℝ) • h)) -
          (-(t : ℝ) • h) * NormedSpace.exp (-(t : ℝ) • h)) := by
      have hb_eq : b = ((-(t⁻¹) : ℝ) : ℂ) • ((-(t : ℝ) • h) * NormedSpace.exp (-(t : ℝ) • h)) := by
        dsimp only [b]
        rw [Complex.coe_smul, smul_mul_assoc, smul_smul, neg_mul_neg, inv_mul_cancel₀ ht.ne',
          one_smul]
      conv_lhs => rw [hb_eq]
      rw [star_smul, show star ((-(t⁻¹) : ℝ) : ℂ) = ((-(t⁻¹) : ℝ) : ℂ) by simp, smul_sub]
    rw [hscale, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hmul
  rw [hb_sa.isNormalModRadical.ptakRadius_eq_gelfandRadius]
  refine gelfandRadius_le_of_forall_mem_spectrum_norm_le (inv_nonneg.mpr ht.le) (fun z hz ↦ ?_)
  let bB : SingleBicommutant h :=
    singleBicommutantElem h * NormedSpace.exp ((-(t : ℂ)) • singleBicommutantElem h)
  have hbB_val : bB.val = b := by
    dsimp only [bB, b]
    rw [Subalgebra.CommBicommutant.val_mul]
    congr 1
    have hexp := NormedSpace.map_exp (singleBicommutantValAlgHom h)
      (continuous_singleBicommutantValAlgHom h) ((-(t : ℂ)) • singleBicommutantElem h)
    have hsmul : (singleBicommutantValAlgHom h) ((-(t : ℂ)) • singleBicommutantElem h) =
        -(t : ℝ) • h := by
      change ((-(t : ℂ)) • h) = -(t : ℝ) • h
      rw [← Complex.ofReal_neg, Complex.coe_smul]
    exact hexp.trans (congrArg NormedSpace.exp hsmul)
  rw [← hbB_val] at hz
  obtain ⟨χ, s, hre, rfl, hχh⟩ := exists_pos_character_on_singleBicommutant hh bB hz
  have hχb : χ bB = ((s * Real.exp (-(t * s)) : ℝ) : ℂ) := by
    dsimp only [bB]
    rw [map_mul, hχh]
    have hexp_χ : χ (NormedSpace.exp ((-(t : ℂ)) • singleBicommutantElem h)) =
        Complex.exp (χ ((-(t : ℂ)) • singleBicommutantElem h)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.map_exp χ (map_continuous χ) _
    rw [hexp_χ, map_smul, hχh, smul_eq_mul,
      show -(t : ℂ) * (s : ℂ) = ((-(t * s) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [hχb, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hre (Real.exp_pos _)), Real.exp_neg]
  have h1 : t * s ≤ Real.exp (t * s) := by linarith [Real.add_one_le_exp (t * s)]
  calc
    s * (Real.exp (t * s))⁻¹ ≤ s * (t * s)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos ht hre) h1) hre.le
    _ = t⁻¹ := by field_simp [hre.ne']

private lemma ptakRadius_mul_inv_oneAddIMulUnit_le {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {h : A} (hh : h ∈ spectralPosCone A) {t : ℝ} (ht : 0 < t) :
    ptakRadius (h * (((oneAddIMulUnit hh t ht.le)⁻¹ : Aˣ) : A)) ≤ t⁻¹ := by
  set u : Aˣ := oneAddIMulUnit hh t ht.le
  set v : A := ((u⁻¹ : Aˣ) : A)
  set c : A := h * v
  have hv_norm : IsStarNormal v := isStarNormal_inv_oneAddIMulUnit hh t ht.le
  have hcomm_hu : Commute h (u : A) := by
    rw [coe_oneAddIMulUnit]
    exact (Commute.one_right h).add_right ((Commute.refl h).smul_right _)
  have hcomm_hv : Commute h v := hcomm_hu.units_inv_right
  have hcomm_hstaru : Commute h (star (u : A)) := by
    rw [coe_oneAddIMulUnit, star_add, star_one, star_smul, hh.1.star_eq]
    exact (Commute.one_right h).add_right ((Commute.refl h).smul_right _)
  have hcomm_hstarv : Commute h (star v) := by
    have hsu : star (u : A) = ((star u : Aˣ) : A) := (Units.coe_star u).symm
    rw [hsu] at hcomm_hstaru
    have hinv := hcomm_hstaru.units_inv_right
    rwa [Units.coe_star_inv] at hinv
  have hc_norm : IsStarNormal c := by
    refine ⟨?_⟩
    dsimp only [c]
    rw [star_mul, hh.1.star_eq]
    calc
      (star v * h) * (h * v) = h * star v * (v * h) := by rw [hcomm_hstarv.symm.eq, hcomm_hv.eq]
      _ = h * (star v * v) * h := by noncomm_ring
      _ = h * (v * star v) * h := by rw [hv_norm.star_comm_self]
      _ = (h * v) * (star v * h) := by noncomm_ring
  rw [(IsStarNormal.isNormalModRadical c).ptakRadius_eq_gelfandRadius]
  refine gelfandRadius_le_of_forall_mem_spectrum_norm_le (inv_nonneg.mpr ht.le) (fun z hz ↦ ?_)
  obtain ⟨vB, hvB_val, hvB_χ⟩ := exists_bicommutant_inv_oneAddIMulUnit hh t ht.le
  let cB : SingleBicommutant h := singleBicommutantElem h * vB
  have hcB_val : cB.val = c := by simp [cB, c, v, u, hvB_val, singleBicommutantElem]
  rw [← hcB_val] at hz
  obtain ⟨χ, s, hre, rfl, hχh⟩ := exists_pos_character_on_singleBicommutant hh cB hz
  set w : ℂ := 1 + ((t * s : ℝ) : ℂ) * Complex.I
  have hχc : χ cB = (s : ℂ) * w⁻¹ := by rw [map_mul, hχh, hvB_χ χ s hχh]
  rw [hχc, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]
  have him_le : t * s ≤ ‖w‖ := by
    have him_w : w.im = t * s := by simp [w]
    have hle := Complex.abs_im_le_norm w
    rwa [him_w, abs_of_pos (mul_pos ht hre)] at hle
  calc
    s * ‖w‖⁻¹ ≤ s * (t * s)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos ht hre) him_le) hre.le
    _ = t⁻¹ := by field_simp [hre.ne']

private lemma tendsto_pnat_inv_zero : Tendsto (fun n : ℕ+ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by positivity⟩, fun n hn ↦
      le_trans (le_max_left b 1) (Subtype.coe_le_coe.mpr hn)⟩
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hcast)

/-- For any strictly positive sequence `a : ℕ+ → A` with `a n ∈ spectralPosCone A` in a unital
Hermitian Banach `⋆`-algebra, `ptakRadius (a n * exp (-n • a n)) → 0` as `n → ∞`. -/
theorem tendsto_ptakRadius_mul_exp_neg_zero_of_mem_spectralPosCone {A : Type*} [NormedRing A]
    [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a : ℕ+ → A} (ha : ∀ n : ℕ+, a n ∈ spectralPosCone A) :
    Tendsto (fun n : ℕ+ ↦ ptakRadius (a n * NormedSpace.exp (-(n : ℝ) • a n))) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ ptakRadius_nonneg _)
    (fun n ↦ ptakRadius_mul_exp_neg_le (ha n) (Nat.cast_pos.mpr n.pos))
    tendsto_pnat_inv_zero

/-- For any strictly positive sequence `a : ℕ+ → A` with `a n ∈ spectralPosCone A` in a unital
Hermitian Banach `⋆`-algebra, `ptakRadius (a n * (1 + i n a n)⁻¹) → 0` as `n → ∞`. -/
theorem tendsto_ptakRadius_mul_inv_one_add_I_zero_of_mem_spectralPosCone {A : Type*} [NormedRing A]
    [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a : ℕ+ → A} (ha : ∀ n : ℕ+, a n ∈ spectralPosCone A) :
    Tendsto (fun n : ℕ+ ↦
      ptakRadius (a n * (((oneAddIMulUnit (ha n) (n : ℝ) (Nat.cast_nonneg _))⁻¹ : Aˣ) : A)))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ ptakRadius_nonneg _)
    (fun n ↦ ptakRadius_mul_inv_oneAddIMulUnit_le (ha n) (Nat.cast_pos.mpr n.pos))
    tendsto_pnat_inv_zero

/-- For `a ∈ spectralNonnegCone A` in a unital Hermitian Banach `⋆`-algebra,
`ptakRadius (√(a + (1 / n^2) • 1) * exp (-n • √(a + (1 / n^2) • 1))) → 0` as `n → ∞`. -/
theorem tendsto_ptakRadius_posSqrt_mul_exp_neg_zero {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] {a : A}
    (ha : a ∈ spectralNonnegCone A) :
    Tendsto (fun n : ℕ+ ↦
      ptakRadius (posSqrt (add_inv_sq_mem_spectralPosCone ha n) *
        NormedSpace.exp (-(n : ℝ) • posSqrt (add_inv_sq_mem_spectralPosCone ha n))))
      atTop (𝓝 0) :=
  tendsto_ptakRadius_mul_exp_neg_zero_of_mem_spectralPosCone
    (fun n ↦ mem_spectralPosCone_posSqrt (add_inv_sq_mem_spectralPosCone ha n))

/-- For `a ∈ spectralNonnegCone A` in a unital Hermitian Banach `⋆`-algebra,
`ptakRadius (√(a + (1 / n^2) • 1) * (1 + i n √(a + (1 / n^2) • 1))⁻¹) → 0` as `n → ∞`. -/
theorem tendsto_ptakRadius_posSqrt_mul_inv_one_add_I_zero {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] {a : A}
    (ha : a ∈ spectralNonnegCone A) :
    Tendsto (fun n : ℕ+ ↦
      ptakRadius (posSqrt (add_inv_sq_mem_spectralPosCone ha n) *
        (((oneAddIMulUnit (mem_spectralPosCone_posSqrt (add_inv_sq_mem_spectralPosCone ha n))
          (n : ℝ) (Nat.cast_nonneg _))⁻¹ : Aˣ) : A)))
      atTop (𝓝 0) :=
  tendsto_ptakRadius_mul_inv_one_add_I_zero_of_mem_spectralPosCone
    (fun n ↦ mem_spectralPosCone_posSqrt (add_inv_sq_mem_spectralPosCone ha n))

end BicommutantAsymptotics

end Papers.arxiv_2509_03663
