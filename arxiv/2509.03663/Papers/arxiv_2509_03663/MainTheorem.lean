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

public import Papers.arxiv_2509_03663.Section3Lemmas

/-!
# The Multiplicative Kowalski-Słodkowski Theorem for Hermitian Algebras (`arXiv:2509.03663v2`)

This module completes the formalization of Section 1 and Section 3 of Rudi Brits, Muhammad Hassen,
and Cheick Touré, *"The Multiplicative Kowalski-Słodkowski Theorem for Hermitian Algebras"*
(`arXiv:2509.03663v2`), on general unital Hermitian complex Banach `⋆`-algebras without assuming
continuity of the involution (`[ContinuousStar A]`):

* `Papers.arxiv_2509_03663.lie_trotter_formula`: Lie–Trotter product formula recalled in the
  Section 1 Remark.
* `Papers.arxiv_2509_03663.isCharacter_characterGenerating_and_eq_on_union`: Theorem 1.8.
* `Papers.arxiv_2509_03663.eq_characterGenerating_and_isCharacter`,
  `Papers.arxiv_2509_03663.isCharacter_or_isCharacter_neg`, and
  `continuous_and_isSpectrallyMultiplicative_iff`: Theorem 3.8, Corollary 3.9, and the abstract
  equivalence.
* `Papers.arxiv_2509_03663.isCharacter_of_isMultiplicativeFunc_of_mem_spectrum` and
  `Papers.arxiv_2509_03663.cstar_isCharacter_or_isCharacter_neg`: Theorem 1.7 and
  Theorem 1.6.

## Main declarations

* `Papers.arxiv_2509_03663.lie_trotter_formula`
* `Papers.arxiv_2509_03663.isCharacter_characterGenerating_and_eq_on_union`
* `Papers.arxiv_2509_03663.eq_characterGenerating_and_isCharacter`
* `Papers.arxiv_2509_03663.isCharacter_or_isCharacter_neg`
* `Papers.arxiv_2509_03663.continuous_and_isSpectrallyMultiplicative_iff`
* `Papers.arxiv_2509_03663.isCharacter_of_isMultiplicativeFunc_of_mem_spectrum`
* `Papers.arxiv_2509_03663.cstar_isCharacter_or_isCharacter_neg`

## Source correspondence

* `Hermitian_star_Kowalski-Slodkowski.tex`:
  - Theorem 1.6 (, lines 122–124): `cstar_isCharacter_or_isCharacter_neg`.
  - Theorem 1.7 (, lines 128–130):
    `isCharacter_of_isMultiplicativeFunc_of_mem_spectrum`.
  - Theorem 1.8 and Remark (lines 136–145):
    `isCharacter_characterGenerating_and_eq_on_union`, `lie_trotter_formula`.
  - Theorem 3.8 (, lines 267–274) and Corollary 3.9 (,
    lines 279–285): `eq_characterGenerating_and_isCharacter`, `isCharacter_or_isCharacter_neg`,
    `continuous_and_isSpectrallyMultiplicative_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_03663

open Filter Topology StarAlgebra

/-- **Lie–Trotter product formula** (Section 1 Remark): for `x, y` in any unital complex Banach
algebra `A`, `lim_{n → ∞} (exp (x / n) * exp (y / n)) ^ n = exp (x + y)`. -/
theorem lie_trotter_formula {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (x y : A) :
    Tendsto
      (fun n : ℕ ↦ (NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • x) *
        NormedSpace.exp (((n : ℝ)⁻¹ : ℂ) • y)) ^ n)
      atTop (𝓝 (NormedSpace.exp (x + y))) :=
  NormedSpace.tendsto_exp_div_mul_exp_div_pow x y

/-! ### Theorem 1.8, Theorem 3.8, Corollary 3.9, and Theorem 1.7 -/

section HermitianTheory

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarModule ℂ A] [IsHermitianStarAlgebra A]

/-- **Touré–Schulz–Brits Character-Generating Theorem for Hermitian Algebras**: if `A` is a unital
Hermitian Banach `⋆`-algebra (without assuming `[ContinuousStar A]`) and `φ : A → ℂ` is continuous
and spectrally multiplicative with `φ 1 = 1`, then `ψ_φ(x) := φ(Re(x)) + i φ(Im(x))`
(`StarAlgebra.characterGenerating φ`) is a character of `A` that agrees with `φ` on both
`identityComponent A` and `{h : A | IsSelfAdjoint h}`. -/
theorem isCharacter_characterGenerating_and_eq_on_union {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) :
    IsCharacter (characterGenerating φ) ∧
      (∀ u ∈ identityComponent A, characterGenerating φ (u : A) = φ (u : A)) ∧
      (∀ h : A, IsSelfAdjoint h → characterGenerating φ h = φ h) := by
  refine ⟨?_, fun u hu ↦ ?_, fun h hh ↦ ?_⟩
  · rw [← coe_characterGeneratingAlgHom φ hcont hφ hone]
    exact isCharacter_coe_algHom (characterGeneratingAlgHom φ hcont hφ hone)
  · rw [mem_identityComponent_iff] at hu
    exact characterGeneratingAlgHom_eq_of_mem_connectedComponent φ hcont hφ hone hu
  · exact characterGeneratingAlgHom_eq_of_isSelfAdjoint φ hcont hφ hone hh

/-- **Multiplicative Kowalski–Słodkowski Theorem for Unital Normalized Functional**: let `φ : A → ℂ`
be a continuous spectrally multiplicative function on a unital Hermitian Banach `⋆`-algebra `A` with
`φ 1 = 1`. Then `φ x = characterGenerating φ x` for every `x : A`, and hence `φ` is a character of
`A`. -/
theorem eq_characterGenerating_and_isCharacter {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) :
    (∀ x : A, φ x = characterGenerating φ x) ∧ IsCharacter φ := by
  have hshift_zero : ∀ {y : A}, characterGenerating φ y = 0 →
      ∀ α : ℂ, φ (α • (1 : A) + y) = α := by
    intro y hψy
    set K : Set ℂ := {α : ℂ | φ (α • (1 : A) + y) = 0}
    have h0_mem : (0 : ℂ) ∈ K := by
      simpa [K] using apply_eq_zero_of_characterGenerating_eq_zero hcont hφ hone hψy
    have hK_closed : IsClosed K := isClosed_singleton.preimage (hcont.comp (by fun_prop))
    have hK_bdd : Bornology.IsBounded K := by
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ptakRadius y)).subset (fun α hα ↦ ?_)
      have h0_spec : (0 : ℂ) ∈ spectrum ℂ (α • (1 : A) + y) := by
        have hmem := mem_spectrum_of_isSpectrallyMultiplicative hφ hone (α • (1 : A) + y)
        rwa [show φ (α • (1 : A) + y) = 0 from hα] at hmem
      have hneg_spec : -α ∈ spectrum ℂ y := by
        rw [spectrum.mem_iff] at h0_spec ⊢
        intro hu; apply h0_spec
        convert hu using 1
        rw [map_zero, map_neg, Algebra.algebraMap_eq_smul_one]; abel
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [norm_neg] using
        IsHermitianStarAlgebra.norm_le_ptakRadius_of_mem_spectrum y hneg_spec
    obtain ⟨m, hm_mem, hm_max⟩ := (Metric.isCompact_of_isClosed_isBounded hK_closed
      hK_bdd).exists_isMaxOn ⟨0, h0_mem⟩ continuous_norm.continuousOn
    let k : ℕ → ℂ := fun n ↦ if m = 0 then ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
      else ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * m
    have hk_gt : ∀ n : ℕ, ‖m‖ < ‖k n‖ := fun n ↦ by
      have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      by_cases hm0 : m = 0
      · simp only [k, hm0, ↓reduceIte, norm_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hinv_pos]
        exact hinv_pos
      · simp only [k, hm0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1))]
        have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
        nlinarith
    have hk_apply : ∀ n : ℕ, φ (k n • (1 : A) + y) = k n := fun n ↦
      (apply_smul_one_add_eq_zero_or_eq hcont hφ hone (k n) hψy).resolve_left
        (fun h0 ↦ (hk_gt n).not_ge (hm_max h0))
    have hk_tendsto : Tendsto k atTop (𝓝 m) := by
      have hinv_zero : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      by_cases hm0 : m = 0
      · simpa only [k, hm0, ↓reduceIte] using hinv_zero
      · have hfn : k = fun n : ℕ ↦ ((1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * m := by
          ext n; simp [k, hm0]
        rw [hfn]
        simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add hinv_zero).mul_const m
    have hcont_shift : Continuous (fun α : ℂ ↦ φ (α • (1 : A) + y)) := hcont.comp (by fun_prop)
    have hlim_zero : Tendsto (fun n : ℕ ↦ φ (k n • (1 : A) + y)) atTop (𝓝 0) := by
      have h1 := (hcont_shift.tendsto m).comp hk_tendsto
      rwa [show φ (m • (1 : A) + y) = 0 from hm_mem] at h1
    have hm_eq_zero : m = 0 :=
      tendsto_nhds_unique (by simpa only [hk_apply] using hk_tendsto) hlim_zero
    intro α
    by_cases hα : α = 0
    · subst hα; simpa [K] using h0_mem
    · refine (apply_smul_one_add_eq_zero_or_eq hcont hφ hone α hψy).resolve_left (fun hmem ↦ ?_)
      have hle : ‖α‖ ≤ ‖m‖ := hm_max hmem
      rw [hm_eq_zero, norm_zero] at hle
      exact hα (norm_le_zero_iff.mp hle)
  have heq_all : ∀ x : A, φ x = characterGenerating φ x := fun x ↦ by
    set ψ := characterGeneratingAlgHom φ hcont hφ hone
    set y : A := x - (ψ x) • (1 : A)
    have hψy : characterGenerating φ y = 0 := by
      rw [← characterGeneratingAlgHom_apply φ hcont hφ hone y]; dsimp only [y]
      rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
    have hres := hshift_zero hψy (ψ x)
    rwa [add_sub_cancel, characterGeneratingAlgHom_apply] at hres
  refine ⟨heq_all, ?_⟩
  rw [funext heq_all]
  exact (isCharacter_characterGenerating_and_eq_on_union hcont hφ hone).1

/-- **Multiplicative Kowalski–Słodkowski Theorem for Hermitian Algebras**: if `φ : A → ℂ` is a
continuous spectrally multiplicative function on a unital Hermitian Banach `⋆`-algebra `A`, then
either `φ` is a character of `A` or `-φ` is a character of `A`. -/
theorem isCharacter_or_isCharacter_neg {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) : IsCharacter φ ∨ IsCharacter (-φ) := by
  rcases map_one_eq_one_or_neg_map_one_eq_one_of_isSpectrallyMultiplicative hφ with h1 | hneg1
  · exact Or.inl (eq_characterGenerating_and_isCharacter hcont hφ h1).2
  · exact Or.inr
      (eq_characterGenerating_and_isCharacter hcont.neg (isSpectrallyMultiplicative_neg hφ)
        hneg1).2

/-- On any unital Hermitian Banach `⋆`-algebra `A`, a function `φ : A → ℂ` is continuous and
spectrally multiplicative if and only if either `φ` or `-φ` is a character of `A`. -/
theorem continuous_and_isSpectrallyMultiplicative_iff {φ : A → ℂ} :
    (Continuous φ ∧ IsSpectrallyMultiplicative φ) ↔ (IsCharacter φ ∨ IsCharacter (-φ)) :=
  ⟨fun ⟨hcont, hφ⟩ ↦ isCharacter_or_isCharacter_neg hcont hφ,
    continuous_and_isSpectrallyMultiplicative_of_isCharacter_or_neg⟩

/-- **Mabrouk–Alahmari–Brits Theorem**: if `A` is a unital Hermitian Banach `⋆`-algebra and
`φ : A → ℂ` is a continuous multiplicative function satisfying `∀ x, φ x ∈ spectrum ℂ x`, then `φ`
is a character of `A`. -/
theorem isCharacter_of_isMultiplicativeFunc_of_mem_spectrum {φ : A → ℂ} (hcont : Continuous φ)
    (hmult : IsMultiplicativeFunc φ) (hsp : ∀ x : A, φ x ∈ spectrum ℂ x) : IsCharacter φ :=
  (eq_characterGenerating_and_isCharacter hcont (hmult.isSpectrallyMultiplicative hsp)
    hmult.map_one).2

end HermitianTheory

/-! ### `C⋆`-algebra specialization -/

/-- **Touré–Brits–Sebastian Theorem**: if `A` is a unital `C⋆`-algebra and `φ : A → ℂ` is
continuous and spectrally multiplicative, then either `φ` or `-φ` is a character of `A`. -/
theorem cstar_isCharacter_or_isCharacter_neg {A : Type*} [CStarAlgebra A] {φ : A → ℂ}
    (hcont : Continuous φ) (hφ : IsSpectrallyMultiplicative φ) :
    IsCharacter φ ∨ IsCharacter (-φ) :=
  isCharacter_or_isCharacter_neg hcont hφ

end Papers.arxiv_2509_03663
