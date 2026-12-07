module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Abbondati, Eleonora Guerrini, Romain
   Lebreton, "Simultaneous Rational Function Codes: Improved Analysis Beyond Half the Minimum
   Distance with Multiplicities and Poles", arXiv:2508.05284 (v1),
   https://arxiv.org/abs/2508.05284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05284.Defs
public import Papers.arxiv_2508_05284.KeyEquationDecode
public import Papers.arxiv_2508_05284.ErrorModels
public import Papers.arxiv_2508_05284.DivisorBounds
public import Papers.arxiv_2508_05284.FailureAnalysis
public import Papers.arxiv_2508_05284.HybridDecoding
public import Papers.arxiv_2508_05284.PoleAmbient
public import Papers.arxiv_2508_05284.PoleMinDist
public import Papers.arxiv_2508_05284.PoleKeyDecode
public import Papers.arxiv_2508_05284.PoleErrorModels
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import PaperLib.InformationTheory.Coding.RationalFunction.SplitPolynomial
public import PaperLib.InformationTheory.Coding.RationalFunction.CoprimeTupleCount
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Algebra.Field.ZMod

/-!
# Hybrid Decoding Failure Analysis for SRF Codes with Poles

Formalizes Sections 4.5–4.7 of `arXiv:2508.05284v1` (`main.tex`,
lines 2265–2520) under standard Lean axioms:

1. **Pole hybrid decoding radius, unit CRT multiplier, and bad-multiplier set (`poleHybTmax`,
   `srfParamB_add_lt_zero_of_le_poleHybTmax`, `poleUnitCrtPoly`, `srfPoleBadSubmodule`,
   `srfPoleBadSet`)**: defines the maximal evaluation-error radius `t_{max,e}` (`def:Dmaxpoles`),
   verifies Constraint 4.21 (`cst: Param polesVers`), constructs the invertible CRT lift
   `CRT_M(g / (X - α_j)^{ν_{α_j}(g)})`, and defines the bad-multiplier subset `S_E^∞`.
2. **Pole base lemma and unicity remark
   (`srfPoleKeyEqSpace_subset_span_of_srfPoleBadSet_eq_zero`, `srfPoleBadSet_eq_zero_of_unicity`,
   `srfPoleBadSet_eq_zero_of_unicity_bound`)**: proves Lemma 4.22 (`lm:SE_bad primes`), showing
   that `S_E^∞ = {0}` implies `S_R^∞ ⊆ v_C F[X]`, and deduces unique decoding below half the
   minimum distance.
3. **Failure probability upper bounds (`srfPoleDecode_failProb_hybModel1_sharp_le`,
   `srfPoleDecode_failProb_hybModel1_le`, `srfPoleDecode_failProb_hybModel2_sharp_le`,
   `srfPoleDecode_failProb_hybModel2_le`)**: proves Theorems 4.18 (`thm:main1poles`) and 4.19
   (`thm:main2poles`) under Pole Hybrid Error Models 1 and 2, together with their sharper
   `1 / (q - 1)` forms.
4. **Joint non-vacuity witness (`pole_hybrid_decoding_joint_nonvacuous`)**: exhibits a concrete
   jointly satisfiable instance over `ZMod 5` with genuine poles at `0` and `1`, valuation errors at
   `0`, evaluation errors at `1` and `2`, total distance `6` strictly beyond half the minimum
   distance `5`, nonempty error models, and Theorem 4.18 failure bound `< 1`.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`, lines 2265–2520):
  - Equation `def:Dmaxpoles` (lines 2270–2274) and Constraint 4.21 (`cst: Param polesVers`,
    lines 2340–2343): `poleHybTmax`, `srfParamB_add_lt_zero_of_le_poleHybTmax`.
  - Section 4.6 (Lemma 4.22, lines 2328–2416): `poleUnitCrtPoly`, `srfPoleBadSet`,
    `srfPoleKeyEqSpace_subset_span_of_srfPoleBadSet_eq_zero`, `srfPoleBadSet_eq_zero_of_unicity`.
  - Theorems 4.18 (`thm:main1poles`) and 4.19 (`thm:main2poles`, lines 2275–2316, 2418–2520):
    `srfPoleDecode_failProb_hybModel1_le`, `srfPoleDecode_failProb_hybModel2_le` and `_sharp_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

variable {F ι : Type*} [Field F]

private abbrev qmk (a : F) (k : ℕ) : F[X] →+* F[X] ⧸ Ideal.span {(X - C a) ^ k} :=
  Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k})

private theorem one_lt_card_field_real [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.one_lt_cast.mpr (Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩)

private theorem card_field_sub_one_pos [Fintype F] : (0 : ℝ) < (Fintype.card F : ℝ) - 1 :=
  sub_pos.mpr one_lt_card_field_real

private theorem one_le_card_field_sub_one [Fintype F] :
    (1 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have h2r : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast h2
  linarith

private theorem one_sub_one_div_pow_pos {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 0 < k) :
    0 < 1 - 1 / q ^ k :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans (one_lt_pow₀ hq hk.ne'))).mpr (one_lt_pow₀ hq hk.ne'))

private theorem prod_rootRatio_nonneg [Fintype F] [DecidableEq F]
    {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 0 < k) (p : F[X]) :
    0 ≤ ∏ a ∈ p.roots.toFinset,
        (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + p.rootMultiplicity a)) /
          (1 - 1 / (Fintype.card F : ℝ) ^ k) :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg
    (one_sub_one_div_pow_pos one_lt_card_field_real (Nat.add_pos_left hℓ _)).le
    (one_sub_one_div_pow_pos one_lt_card_field_real hk).le

private theorem rootMultiplicity_eq_zero_of_not_X_sub_C_dvd (Λ : F[X]) (a : F)
    (hndvd : ¬ (X - C a ∣ Λ)) : Λ.rootMultiplicity a = 0 :=
  Polynomial.rootMultiplicity_eq_zero (mt Polynomial.dvd_iff_isRoot.mpr hndvd)

private theorem not_X_sub_C_dvd_of_isCoprime {Λ₁ Λ₂ : F[X]} (hcop : IsCoprime Λ₁ Λ₂)
    {a : F} (h₁ : X - C a ∣ Λ₁) : ¬ (X - C a ∣ Λ₂) := fun h₂ ↦
  (irreducible_X_sub_C a).not_isUnit (hcop.isUnit_of_dvd' h₁ h₂)

private theorem prod_X_sub_C_pow_dvd_of_forall_dvd [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (e : ι → ℕ) {p : F[X]}
    (hp : ∀ j : ι, (X - C (α j)) ^ e j ∣ p) :
    (∏ j : ι, (X - C (α j)) ^ e j) ∣ p :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow)
    fun j _ ↦ hp j

private theorem natDegree_mul_le_of_degree_lt {p q : F[X]} {m n : ℕ}
    (hpq : p * q ≠ 0) (hp : p.degree < (m : WithBot ℕ)) (hq : q.degree < (n : WithBot ℕ)) :
    ((p * q).natDegree : ℤ) ≤ (m : ℤ) + (n : ℤ) - 2 := by
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hpq
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hpq
  have hm : p.natDegree < m := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hn : q.natDegree < n := (natDegree_lt_iff_degree_lt hq0).mpr hq
  rw [natDegree_mul hp0 hq0]; omega

private theorem natDegree_sub_mul_le {g ψ f φ : F[X]} {d_f d_g t : ℕ}
    (hne : g * ψ - f * φ ≠ 0)
    (hg : g.degree < (d_g : WithBot ℕ)) (hψ : ψ.degree < ((d_f + t : ℕ) : WithBot ℕ))
    (hf : f.degree < (d_f : WithBot ℕ)) (hφ : φ.degree < ((d_g + t : ℕ) : WithBot ℕ)) :
    ((g * ψ - f * φ).natDegree : ℤ) ≤ (d_f : ℤ) + (d_g : ℤ) + (t : ℤ) - 2 := by
  by_cases hgv : g * ψ = 0
  · have hfv : f * φ ≠ 0 := fun h ↦ hne (by rw [hgv, h, sub_self])
    rw [hgv, zero_sub, natDegree_neg]
    have := natDegree_mul_le_of_degree_lt hfv hf hφ; omega
  · by_cases hfv : f * φ = 0
    · rw [hfv, sub_zero]
      have := natDegree_mul_le_of_degree_lt hgv hg hψ; omega
    · have h1 := natDegree_mul_le_of_degree_lt hgv hg hψ
      have h2 := natDegree_mul_le_of_degree_lt hfv hf hφ
      refine (Nat.cast_le.mpr (natDegree_sub_le _ _)).trans ?_
      rw [Nat.cast_max]; exact max_le (by omega) (by omega)

private theorem degree_mod_le_self (p m : F[X]) : (p % m).degree ≤ p.degree := by
  by_cases hm : m = 0
  · simp [hm]
  · by_cases hdeg : p.degree < m.degree
    · rw [mod_eq_self_iff hm |>.mpr hdeg]
    · exact (degree_mod_lt p hm).le.trans (not_lt.mp hdeg)

private theorem isCoprime_of_dvd_right {a b c : F[X]} (h : IsCoprime a b) (hd : c ∣ b) :
    IsCoprime a c := by
  obtain ⟨k, rfl⟩ := hd
  exact h.of_mul_right_left

private theorem not_X_sub_C_dvd_div_rootMultiplicity {g : F[X]} (hg : g ≠ 0) (a : F) :
    ¬ (X - C a ∣ g / (X - C a) ^ g.rootMultiplicity a) := fun hdvd ↦ by
  have hmul : (X - C a) ^ g.rootMultiplicity a * (g / (X - C a) ^ g.rootMultiplicity a) = g :=
    EuclideanDomain.mul_div_cancel' ((monic_X_sub_C a).pow _).ne_zero
      (pow_rootMultiplicity_dvd g a)
  have hle := (le_rootMultiplicity_iff hg).mpr
    (by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hdvd)
  omega

private theorem poleErrorLocator_dvd_of_mul_shiftedErrorCol_eq_zero [Fintype ι] {ℓ : ℕ}
    (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g) {p : F[X]}
    (hmul : ∀ (j : ι) (i : Fin ℓ),
      qmk (α j) (lam j) p * poleShiftedErrorCol α lam R f g j i = 0) :
    poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ∣ p := by
  by_cases hp : p = 0
  · subst hp; exact dvd_zero _
  rw [poleErrorLocator_def]
  refine prod_X_sub_C_pow_dvd_of_forall_dvd hα _ fun j ↦ ?_
  set CWord := multiPrecEvalWord α lam ℓ f g
  set μ := poleErrorVal hℓ α lam CWord ⟦R⟧ j
  by_cases hμ_ge : lam j ≤ μ
  · rw [Nat.sub_eq_zero_of_le hμ_ge, pow_zero]; exact one_dvd _
  · have hμ_lt : μ < lam j := Nat.lt_of_not_le hμ_ge
    have hμ_eq : μ = Polynomial.vecTruncVal hℓ (α j) (lam j)
        (poleShiftedErrorCol α lam R f g j) := by
      dsimp only [μ, CWord]
      rw [poleErrorVal_comm, multiPrecEvalWord_def,
        poleErrorVal_mk_of_isReducedPoleRaw hℓ α lam hR
          (isReducedPoleRaw_multiPrecEval α lam ℓ hred) j,
        vecTruncVal_poleShiftedErrorCol_eq hℓ α lam R hred j]
    obtain ⟨i₀, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
      fun i : Fin ℓ ↦ Polynomial.quotTruncVal (α j) (lam j) (poleShiftedErrorCol α lam R f g j i)
    have hq_val : Polynomial.quotTruncVal (α j) (lam j)
        (poleShiftedErrorCol α lam R f g j i₀) = μ := by
      rw [hμ_eq]; exact hi₀.2.symm
    let q₀ := Polynomial.quotRem ((X - C (α j)) ^ lam j)
      (poleShiftedErrorCol α lam R f g j i₀)
    have hq₀_mk : qmk (α j) (lam j) q₀ = poleShiftedErrorCol α lam R f g j i₀ :=
      Polynomial.mk_quotRem ((X - C (α j)) ^ lam j) _
    have htv_q₀ : Polynomial.truncVal (α j) (lam j) q₀ = μ := by
      rwa [← Polynomial.quotTruncVal_mk, hq₀_mk]
    have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.truncVal_zero] at htv_q₀; omega
    have hrm_q₀ : q₀.rootMultiplicity (α j) = μ := by
      rw [Polynomial.truncVal_of_ne_zero hq₀_ne] at htv_q₀; omega
    have hdvd_mul : (X - C (α j)) ^ lam j ∣ p * q₀ := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, hq₀_mk]
      exact hmul j i₀
    have hle_rm := (le_rootMultiplicity_iff (mul_ne_zero hp hq₀_ne)).mpr hdvd_mul
    rw [rootMultiplicity_mul (mul_ne_zero hp hq₀_ne), hrm_q₀] at hle_rm
    exact (le_rootMultiplicity_iff hp).mp (by omega)

private theorem poleTruthLocator_eq_srfTruthLocator [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (w₁ w₂ : PoleWord F α lam ℓ) :
    poleTruthLocator hℓ α lam w₁ w₂ =
      srfTruthLocator hℓ α lam (poleRelErrorCol α lam w₁ w₂) 0 := by
  rw [poleTruthLocator_def, srfTruthLocator_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [poleErrorVal_eq_srfErrorVal]

end PrivateHelpers

/-! ### 1. Pole Hybrid Decoding Radius, Unit CRT Multiplier, and Bad-Multiplier Set -/

section PoleHybridRadiusAndBadSet

variable {F ι : Type*} [Field F]

/-- Maximum evaluation-error radius
`t_{max,e} = (ℓ / (ℓ + 1)) * (L - d_f - d_g + 1 - 2 * t_v)` (`def:Dmaxpoles`,
`main.tex:2270-2274`). -/
def poleHybTmax (L d_f d_g t_v ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) / ((ℓ : ℝ) + 1) * ((L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 - 2 * (t_v : ℝ))

/-- Definitional expansion of `poleHybTmax`. -/
theorem poleHybTmax_def (L d_f d_g t_v ℓ : ℕ) : poleHybTmax L d_f d_g t_v ℓ =
    (ℓ : ℝ) / ((ℓ : ℝ) + 1) * ((L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 - 2 * (t_v : ℝ)) := by rfl

/-- `poleHybTmax` coincides definitionally with `srfHybTmax`. -/
theorem poleHybTmax_eq_srfHybTmax (L d_f d_g t_v ℓ : ℕ) :
    poleHybTmax L d_f d_g t_v ℓ = srfHybTmax L d_f d_g t_v ℓ := by
  rw [poleHybTmax_def, srfHybTmax_def]

/-- **Constraint 4.21** (`main.tex:2340-2343`): whenever `0 < ℓ`
and `(t_e : ℝ) ≤ poleHybTmax L d_f d_g t_v ℓ`, we have `srfParamB L d_f d_g (t_v + t_e) + t_v < 0`.
-/
theorem srfParamB_add_lt_zero_of_le_poleHybTmax {L d_f d_g t_v t_e ℓ : ℕ} (hℓ : 0 < ℓ)
    (hte : (t_e : ℝ) ≤ poleHybTmax L d_f d_g t_v ℓ) :
    srfParamB L d_f d_g (t_v + t_e) + (t_v : ℤ) < 0 :=
  srfParamB_add_lt_zero_of_le_srfHybTmax hℓ ((poleHybTmax_eq_srfHybTmax L d_f d_g t_v ℓ) ▸ hte)

/-- CRT lift `u_g = CRT_M(g / (X - α_j) ^ ν_{α_j}(g))` modulo `nodalModulus α lam`, which is a
unit in `F[X] ⧸ Ideal.span {nodalModulus α lam}` whenever `g ≠ 0`. -/
def poleUnitCrtPoly [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (g : F[X]) : F[X] :=
  Polynomial.quotRem (nodalModulus α lam)
    ((Polynomial.quotModPowEquivPi hα lam).symm fun j ↦
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
        (g / (X - C (α j)) ^ g.rootMultiplicity (α j)))

/-- Definitional expansion of `poleUnitCrtPoly`. -/
theorem poleUnitCrtPoly_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (g : F[X]) :
    poleUnitCrtPoly hα lam g =
      Polynomial.quotRem (nodalModulus α lam)
        ((Polynomial.quotModPowEquivPi hα lam).symm fun j ↦
          Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
            (g / (X - C (α j)) ^ g.rootMultiplicity (α j))) := by rfl

/-- Local reduction of `poleUnitCrtPoly hα lam g` modulo `(X - C (α j)) ^ lam j`. -/
@[simp]
theorem mk_poleUnitCrtPoly [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (g : F[X]) (j : ι) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (poleUnitCrtPoly hα lam g) =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
        (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) := by
  rw [poleUnitCrtPoly_def]
  simp only [nodalModulus_def, Polynomial.quotModPowEquivPi_def]
  exact Polynomial.mk_quotRem_quotProdEquivPi_symm
    (fun _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow)
    (fun k ↦ Ideal.Quotient.mk (Ideal.span {(X - C (α k)) ^ lam k})
      (g / (X - C (α k)) ^ g.rootMultiplicity (α k))) j

/-- Whenever `g ≠ 0`, `poleUnitCrtPoly hα lam g` is coprime to `nodalModulus α lam`. -/
theorem isCoprime_poleUnitCrtPoly_nodal [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {g : F[X]} (hg : g ≠ 0) :
    IsCoprime (poleUnitCrtPoly hα lam g) (nodalModulus α lam) := by
  rw [nodalModulus_def]
  refine IsCoprime.prod_right fun j _ ↦ ?_
  by_cases hlam : lam j = 0
  · rw [hlam, pow_zero]; exact isCoprime_one_right
  · refine IsCoprime.pow_right ((irreducible_X_sub_C (α j)).coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have hsub : (X - C (α j)) ^ lam j ∣
        poleUnitCrtPoly hα lam g - g / (X - C (α j)) ^ g.rootMultiplicity (α j) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
        mk_poleUnitCrtPoly, sub_self]
    have hlin_sub : X - C (α j) ∣
        poleUnitCrtPoly hα lam g - g / (X - C (α j)) ^ g.rootMultiplicity (α j) :=
      (dvd_pow_self _ hlam).trans hsub
    have hlin_gStar : X - C (α j) ∣ g / (X - C (α j)) ^ g.rootMultiplicity (α j) := by
      have h := dvd_sub hdvd hlin_sub
      rwa [sub_sub_cancel] at h
    exact not_X_sub_C_dvd_div_rootMultiplicity hg (α j) hlin_gStar

/-- Whenever `g ≠ 0` and `Λ_e ∣ nodalModulus α lam`, `poleUnitCrtPoly hα lam g` is coprime to
`Λ_e`. -/
theorem isCoprime_poleUnitCrtPoly_of_dvd_nodal [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {g Λ_e : F[X]} (hg : g ≠ 0)
    (hΛed : Λ_e ∣ nodalModulus α lam) :
    IsCoprime (poleUnitCrtPoly hα lam g) Λ_e :=
  isCoprime_of_dvd_right (isCoprime_poleUnitCrtPoly_nodal hα lam hg) hΛed

/-- Pole bad-multiplier `F`-submodule `S_E^∞ ⊆ F[X] ⧸ Ideal.span {Λ_e}` (`main.tex:2330-2337`):
`ω ∈ F[X] / Λ_e` such that `ω * (u_g mod Λ_e) * E'_e i ∈ F[X]_{Λ_e, B + ∂(Λ_v) + ∂(Λ_e)}`. -/
def srfPoleBadSubmodule {ℓ : ℕ} (Λ_v Λ_e u_g : F[X])
    (E'_e : Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) (B : ℤ) :
    Submodule F (F[X] ⧸ Ideal.span {Λ_e}) :=
  srfBadSubmodule Λ_e u_g E'_e (B + (Λ_v.natDegree : ℤ))

/-- Pole bad-multiplier subset `S_E^∞` as a `Set (F[X] ⧸ Ideal.span {Λ_e})`. -/
def srfPoleBadSet {ℓ : ℕ} (Λ_v Λ_e u_g : F[X])
    (E'_e : Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) (B : ℤ) : Set (F[X] ⧸ Ideal.span {Λ_e}) :=
  (srfPoleBadSubmodule Λ_v Λ_e u_g E'_e B : Set (F[X] ⧸ Ideal.span {Λ_e}))

/-- Coercion of `srfPoleBadSubmodule` to `Set` equals `srfPoleBadSet`. -/
theorem coe_srfPoleBadSubmodule {ℓ : ℕ} (Λ_v Λ_e u_g : F[X])
    (E'_e : Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) (B : ℤ) :
    (srfPoleBadSubmodule Λ_v Λ_e u_g E'_e B : Set (F[X] ⧸ Ideal.span {Λ_e})) =
      srfPoleBadSet Λ_v Λ_e u_g E'_e B := by rfl

/-- Identification `srfPoleBadSet Λ_v Λ_e u_g E'_e B = srfHybBadSet Λ_v Λ_e u_g E'_e B`. -/
@[simp]
theorem srfPoleBadSet_eq_srfHybBadSet {ℓ : ℕ} (Λ_v Λ_e u_g : F[X])
    (E'_e : Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) (B : ℤ) :
    srfPoleBadSet Λ_v Λ_e u_g E'_e B = srfHybBadSet Λ_v Λ_e u_g E'_e B := by
  rw [srfPoleBadSet, srfPoleBadSubmodule, coe_srfBadSubmodule, srfHybBadSet_eq_srfBadSet]

/-- Membership characterization for `srfPoleBadSet`. -/
@[grind =]
theorem mem_srfPoleBadSet_iff {ℓ : ℕ} (Λ_v Λ_e u_g : F[X])
    (E'_e : Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) (B : ℤ) (ω : F[X] ⧸ Ideal.span {Λ_e}) :
    ω ∈ srfPoleBadSet Λ_v Λ_e u_g E'_e B ↔ ∀ i : Fin ℓ,
      ω * (Ideal.Quotient.mk (Ideal.span {Λ_e}) u_g * E'_e i) ∈
        Polynomial.polyModDegLe Λ_e (B + (Λ_v.natDegree : ℤ) + (Λ_e.natDegree : ℤ)) := by
  rw [srfPoleBadSet_eq_srfHybBadSet, mem_srfHybBadSet_iff]
  refine forall_congr' fun i ↦ ?_
  rw [show ω * (Ideal.Quotient.mk (Ideal.span {Λ_e}) u_g * E'_e i) =
    Ideal.Quotient.mk (Ideal.span {Λ_e}) u_g * ω * E'_e i by ring]

end PoleHybridRadiusAndBadSet

/-! ### 2. Lemma 4.22 (`lm:SE_bad primes`) and Remark 4.23 -/

section PoleBaseLemmaAndUnicity

variable {F ι : Type*} [Field F]

/-- **Lemma 4.22** (`main.tex:2345-2405`): under Constraint 4.21
(`B + t_v < 0` and `Λ_v.natDegree ≤ t_v`), if the denominator valuations match `truncVal g`
outside `Λ_v` and `S_E^∞ = {0}`, then every solution `(φ, ψ) ∈ srfPoleKeyEqSpace` is a
polynomial multiple of `(Λ * g, Λ * f)`. -/
theorem srfPoleKeyEqSpace_subset_span_of_srfPoleBadSet_eq_zero [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (w : PoleWord F α lam ℓ)
    {d_f d_g t_v t_e : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hc3_pole : srfParamB (∑ j : ι, lam j) d_f d_g (t_v + t_e) + (t_v : ℤ) < 0)
    {Λ_v Λ_e : F[X]} (hcop_ve : IsCoprime Λ_v Λ_e) (hΛvm : Λ_v.Monic) (hΛem : Λ_e.Monic)
    (hΛ : Λ_v * Λ_e = poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) w)
    (hΛv_deg : Λ_v.natDegree ≤ t_v)
    (hval_eq : ∀ j : ι, ¬ (X - C (α j) ∣ Λ_v) →
      (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g)
    (hbad : srfPoleBadSet Λ_v Λ_e (poleUnitCrtPoly hα lam g)
      (poleHybModel1QuotMap hα lam f g Λ_v Λ_e w)
      (srfParamB (∑ j : ι, lam j) d_f d_g (t_v + t_e)) = {0}) :
    (srfPoleKeyEqSpace hα lam (PoleWord.rep w) d_f d_g (t_v + t_e) :
        Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X],
        v = (p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) w * g),
          fun i ↦ p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) w * f i))} := by
  classical
  set R := PoleWord.rep w
  have hR : IsReducedPoleRaw α lam R := isReducedPoleRaw_rep w
  set CWord := multiPrecEvalWord α lam ℓ f g
  set Λ := poleErrorLocator hℓ α lam CWord w
  set Y := poleTruthLocator hℓ α lam CWord w
  set M := nodalModulus α lam
  set u_g := poleUnitCrtPoly hα lam g
  set E := poleRelErrorCol α lam CWord w
  set B := srfParamB (∑ j : ι, lam j) d_f d_g (t_v + t_e)
  have hg_ne : g ≠ 0 := ((isReducedTuple_def f g).mp hred).1
  have hΛ_ne : Λ ≠ 0 := ne_zero_poleErrorLocator hℓ α lam CWord w
  have hY_ne : Y ≠ 0 := ne_zero_poleTruthLocator hℓ α lam CWord w
  have hΛY : Λ * Y = M := poleErrorLocator_mul_poleTruthLocator hℓ α lam CWord w
  have hdeg_sum : Λ.natDegree + Y.natDegree = ∑ j : ι, lam j := by
    rw [← natDegree_mul hΛ_ne hY_ne, hΛY, natDegree_nodalModulus]
  have hΛ_deg : Λ.natDegree = Λ_v.natDegree + Λ_e.natDegree := by
    rw [← hΛ, natDegree_mul hΛvm.ne_zero hΛem.ne_zero]
  have hΛ_sp : Λ = Polynomial.splitPoly α (fun j ↦ lam j - poleErrorVal hℓ α lam CWord w j) := by
    dsimp only [Λ]; rw [poleErrorLocator_def, Polynomial.splitPoly_def]
  have hΛ_rm (j : ι) : Λ.rootMultiplicity (α j) = lam j - poleErrorVal hℓ α lam CWord w j := by
    rw [hΛ_sp, Polynomial.rootMultiplicity_splitPoly hα]
  have hΛv_rm_of_dvd {j : ι} (hdvd : X - C (α j) ∣ Λ_v) :
      Λ_v.rootMultiplicity (α j) = lam j - poleErrorVal hℓ α lam CWord w j := by
    have hndvd_e : ¬ (X - C (α j) ∣ Λ_e) := not_X_sub_C_dvd_of_isCoprime hcop_ve hdvd
    have hrm_e : Λ_e.rootMultiplicity (α j) = 0 :=
      rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_e (α j) hndvd_e
    have hrm_mul : Λ.rootMultiplicity (α j) =
        Λ_v.rootMultiplicity (α j) + Λ_e.rootMultiplicity (α j) := by
      rw [← hΛ, rootMultiplicity_mul (mul_ne_zero hΛvm.ne_zero hΛem.ne_zero)]
    rw [hrm_e, add_zero, hΛ_rm j] at hrm_mul
    exact hrm_mul.symm
  have hY_eq : Y = srfTruthLocator hℓ α lam E 0 :=
    poleTruthLocator_eq_srfTruthLocator hℓ α lam CWord w
  have hM_div_eq : M / (Λ_v * Λ_e) = Y := by
    rw [hΛ, ← hΛY, mul_div_cancel_left₀ _ hΛ_ne]
  intro v hv
  have hv' := (mem_srfPoleKeyEqSpace_iff_local hα lam R d_f d_g (t_v + t_e) v.1 v.2).mp hv
  have hdvd_φ : poleDenomModulus α R ∣ v.1 :=
    poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR hv
  let ω_poly : F[X] := Polynomial.quotRem M
    ((Polynomial.quotModPowEquivPi hα lam).symm fun j ↦
      qmk (α j) (lam j) (v.1 / (X - C (α j)) ^ (R j).1.1))
  have hω_mk (j : ι) :
      qmk (α j) (lam j) ω_poly = qmk (α j) (lam j) (v.1 / (X - C (α j)) ^ (R j).1.1) := by
    dsimp only [ω_poly]; simp only [M, nodalModulus_def, Polynomial.quotModPowEquivPi_def]
    exact Polynomial.mk_quotRem_quotProdEquivPi_symm
      (fun _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow) _ j
  have hpsi_spec (i : Fin ℓ) :
      let ψ' := (g * v.2 i - f i * v.1) / Y
      Y * ψ' = g * v.2 i - f i * v.1 ∧
        Ideal.Quotient.mk (Ideal.span {Λ_e}) ω_poly *
            (Ideal.Quotient.mk (Ideal.span {Λ_e}) u_g *
              poleHybModel1QuotMap hα lam f g Λ_v Λ_e w i) =
          Ideal.Quotient.mk (Ideal.span {Λ_e}) ψ' ∧
        (ψ' ≠ 0 → (ψ'.natDegree : ℤ) ≤ B + (Λ.natDegree : ℤ)) := by
    set Ei := srfRowInterp hα lam E i
    have hEi_dvd : Y ∣ Ei := by
      dsimp only [Ei]; rw [hY_eq]; exact srfTruthLocator_dvd_srfRowInterp hℓ hα lam E i
    have hM_dvd : M ∣ Λ_v * (g * v.2 i - f i * v.1) - ω_poly * Λ_v * u_g * Ei := by
      rw [show M = ∏ j : ι, (X - C (α j)) ^ lam j from nodalModulus_def α lam]
      refine prod_X_sub_C_pow_dvd_of_forall_dvd hα lam fun j ↦ ?_
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      set vj := (R j).1.1
      set νg := Polynomial.truncVal (α j) (lam j) g
      have hvj_le : vj ≤ lam j := (R j).1.2
      have hνg_le_rm : νg ≤ g.rootMultiplicity (α j) := by
        dsimp only [νg]; rw [Polynomial.truncVal_of_ne_zero hg_ne]; exact min_le_left _ _
      have hvj_dvd_v1 : (X - C (α j)) ^ vj ∣ v.1 :=
        (by rw [poleDenomModulus_def]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j) :
          (X - C (α j)) ^ vj ∣ poleDenomModulus α R).trans hdvd_φ
      by_cases hle : νg ≤ vj
      · have hpow_Λvg : (X - C (α j)) ^ vj ∣ Λ_v * g := by
          rcases hle.eq_or_lt with heq | hlt
          · exact dvd_mul_of_dvd_right
              ((pow_dvd_pow _ (heq ▸ hνg_le_rm)).trans (pow_rootMultiplicity_dvd g (α j))) _
          · have hdvd_v : X - C (α j) ∣ Λ_v := by
              by_contra hnd; exact hlt.ne (hval_eq j hnd).symm
            have hval_err : poleErrorVal hℓ α lam CWord w j = νg := by
              rw [poleErrorVal_comm]
              exact poleErrorVal_eq_truncVal_of_truncVal_lt_val hℓ α lam w hred hlt
            have hrm_Λvg : (Λ_v * g).rootMultiplicity (α j) =
                Λ_v.rootMultiplicity (α j) + g.rootMultiplicity (α j) :=
              rootMultiplicity_mul (mul_ne_zero hΛvm.ne_zero hg_ne)
            have hle_rm : vj ≤ (Λ_v * g).rootMultiplicity (α j) := by
              rw [hrm_Λvg, hΛv_rm_of_dvd hdvd_v, hval_err]; omega
            exact (pow_dvd_pow _ hle_rm).trans (pow_rootMultiplicity_dvd (Λ_v * g) (α j))
        obtain ⟨k, hk⟩ := hpow_Λvg
        set qφ := v.1 / (X - C (α j)) ^ vj
        have hqφ_mul : (X - C (α j)) ^ vj * qφ = v.1 :=
          EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow vj).ne_zero hvj_dvd_v1
        have hloc := hv'.2.2 j i
        have hrel_eq : E j i = -poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j i := by
          dsimp only [E]
          rw [poleRelErrorCol_apply, rep_multiPrecEvalWord α lam ℓ hred, poleRawRelErrorCol_comm]
        have hshifted := poleShiftedErrorCol_eq_gStar_mul_relError α lam R f hg_ne j hle i
        have hEi_mk : qmk (α j) (lam j) Ei = E j i := mk_srfRowInterp hα lam E j i
        have hprod_ug_Ei : qmk (α j) (lam j) u_g * qmk (α j) (lam j) Ei =
            qmk (α j) (lam j) g * (R j).2 i -
              qmk (α j) (lam j) ((X - C (α j)) ^ vj) * qmk (α j) (lam j) (f i) := by
          rw [mk_poleUnitCrtPoly, hEi_mk, hrel_eq, mul_neg, ← hshifted, poleShiftedErrorCol_def,
            map_mul, neg_sub]
        have hzero_loc : qmk (α j) (lam j) ((X - C (α j)) ^ vj) *
            (qmk (α j) (lam j) (v.2 i) - qmk (α j) (lam j) qφ * (R j).2 i) = 0 := by
          rw [mul_sub, ← map_mul, ← mul_assoc, ← map_mul, hqφ_mul]
          exact hloc
        calc qmk (α j) (lam j) (Λ_v * (g * v.2 i - f i * v.1) - ω_poly * Λ_v * u_g * Ei)
            = qmk (α j) (lam j) Λ_v *
                (qmk (α j) (lam j) g * qmk (α j) (lam j) (v.2 i) -
                  qmk (α j) (lam j) (f i) * qmk (α j) (lam j) v.1) -
              qmk (α j) (lam j) ω_poly * qmk (α j) (lam j) Λ_v *
                (qmk (α j) (lam j) u_g * qmk (α j) (lam j) Ei) := by
              simp only [map_sub, map_mul]; ring
          _ = qmk (α j) (lam j) Λ_v *
                (qmk (α j) (lam j) g * qmk (α j) (lam j) (v.2 i) -
                  qmk (α j) (lam j) (f i) * qmk (α j) (lam j) ((X - C (α j)) ^ vj * qφ)) -
              qmk (α j) (lam j) qφ * qmk (α j) (lam j) Λ_v *
                (qmk (α j) (lam j) g * (R j).2 i -
                  qmk (α j) (lam j) ((X - C (α j)) ^ vj) * qmk (α j) (lam j) (f i)) := by
              rw [hω_mk j, hprod_ug_Ei, hqφ_mul]
          _ = qmk (α j) (lam j) (Λ_v * g) *
                (qmk (α j) (lam j) (v.2 i) - qmk (α j) (lam j) qφ * (R j).2 i) := by
              simp only [map_mul]; ring
          _ = qmk (α j) (lam j) k *
                (qmk (α j) (lam j) ((X - C (α j)) ^ vj) *
                  (qmk (α j) (lam j) (v.2 i) - qmk (α j) (lam j) qφ * (R j).2 i)) := by
              rw [hk, map_mul]; ring
          _ = 0 := by rw [hzero_loc, mul_zero]
      · have hlt : vj < νg := Nat.lt_of_not_le hle
        have hdvd_v : X - C (α j) ∣ Λ_v := by
          by_contra hnd; exact hlt.ne (hval_eq j hnd)
        have hval_err : poleErrorVal hℓ α lam CWord w j = vj := by
          rw [poleErrorVal_comm]
          exact poleErrorVal_eq_val_of_val_lt_truncVal hℓ α lam w hred hlt
        have hpow_Λv : (X - C (α j)) ^ (lam j - vj) ∣ Λ_v := by
          rw [← hval_err, ← hΛv_rm_of_dvd hdvd_v]
          exact pow_rootMultiplicity_dvd Λ_v (α j)
        have hvj_dvd_g : (X - C (α j)) ^ vj ∣ g :=
          (pow_dvd_pow _ (hlt.le.trans hνg_le_rm)).trans (pow_rootMultiplicity_dvd g (α j))
        have hvj_dvd_num : (X - C (α j)) ^ vj ∣ g * v.2 i - f i * v.1 :=
          dvd_sub (dvd_mul_of_dvd_left hvj_dvd_g _) (dvd_mul_of_dvd_right hvj_dvd_v1 _)
        have hvj_dvd_Ei : (X - C (α j)) ^ vj ∣ Ei := by
          have hvj_dvd_Y : (X - C (α j)) ^ vj ∣ Y := by
            dsimp only [Y]; rw [poleTruthLocator_def, ← hval_err]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          exact hvj_dvd_Y.trans hEi_dvd
        have hdvd_lam : (X - C (α j)) ^ lam j ∣
            Λ_v * (g * v.2 i - f i * v.1) - ω_poly * Λ_v * u_g * Ei := by
          rw [← Nat.sub_add_cancel hvj_le, pow_add]
          refine dvd_sub (mul_dvd_mul hpow_Λv hvj_dvd_num) ?_
          rw [show ω_poly * Λ_v * u_g * Ei = Λ_v * (ω_poly * u_g * Ei) by ring]
          exact mul_dvd_mul hpow_Λv (dvd_mul_of_dvd_right hvj_dvd_Ei _)
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd_lam)
    have hY_dvd_num : Y ∣ g * v.2 i - f i * v.1 := by
      have hΛvY_dvd : Λ_v * Y ∣ M := by
        rw [← hΛY, ← hΛ]; exact ⟨Λ_e, by ring⟩
      have hsub := hΛvY_dvd.trans hM_dvd
      have hterm : Λ_v * Y ∣ ω_poly * Λ_v * u_g * Ei := by
        obtain ⟨q, hq⟩ := hEi_dvd
        exact ⟨ω_poly * u_g * q, by rw [hq]; ring⟩
      have hmul_dvd := dvd_add hsub hterm
      rw [sub_add_cancel] at hmul_dvd
      exact (mul_dvd_mul_iff_left hΛvm.ne_zero).mp hmul_dvd
    set ψ' := (g * v.2 i - f i * v.1) / Y
    set qi := Ei / Y
    have hψ'_mul : Y * ψ' = g * v.2 i - f i * v.1 :=
      EuclideanDomain.mul_div_cancel' hY_ne hY_dvd_num
    have hqi_mul : Y * qi = Ei := EuclideanDomain.mul_div_cancel' hY_ne hEi_dvd
    have hΛe_dvd : Λ_e ∣ ψ' - ω_poly * u_g * qi := by
      have hmul_dvd : (Λ_v * Y) * Λ_e ∣ (Λ_v * Y) * (ψ' - ω_poly * u_g * qi) := by
        rw [show (Λ_v * Y) * Λ_e = M by rw [← hΛY, ← hΛ]; ring]
        rw [show (Λ_v * Y) * (ψ' - ω_poly * u_g * qi) =
          Λ_v * (Y * ψ') - ω_poly * Λ_v * u_g * (Y * qi) by ring, hψ'_mul, hqi_mul]
        exact hM_dvd
      exact (mul_dvd_mul_iff_left (mul_ne_zero hΛvm.ne_zero hY_ne)).mp hmul_dvd
    refine ⟨hψ'_mul, ?_, fun hψ0 ↦ ?_⟩
    · rw [poleHybModel1QuotMap_apply, hM_div_eq]
      change Ideal.Quotient.mk (Ideal.span {Λ_e}) ω_poly *
          (Ideal.Quotient.mk (Ideal.span {Λ_e}) u_g *
            Ideal.Quotient.mk (Ideal.span {Λ_e}) qi) =
        Ideal.Quotient.mk (Ideal.span {Λ_e}) ψ'
      rw [← map_mul, ← map_mul, ← mul_assoc, eq_comm, Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      exact hΛe_dvd
    · have hnum_ne : g * v.2 i - f i * v.1 ≠ 0 := by rw [← hψ'_mul]; exact mul_ne_zero hY_ne hψ0
      have hdeg_num := natDegree_sub_mul_le hnum_ne hg (hv'.2.1 i) (hf i) hv'.1
      rw [← hψ'_mul, natDegree_mul hY_ne hψ0] at hdeg_num
      dsimp only [B]; rw [srfParamB_def]; omega
  have hω_bad : Ideal.Quotient.mk (Ideal.span {Λ_e}) ω_poly ∈
      srfPoleBadSet Λ_v Λ_e u_g (poleHybModel1QuotMap hα lam f g Λ_v Λ_e w) B := by
    rw [mem_srfPoleBadSet_iff]; intro i
    obtain ⟨_, hmk_eq, hdeg_le⟩ := hpsi_spec i
    set ψ' := (g * v.2 i - f i * v.1) / Y
    rw [hmk_eq, Polynomial.mem_polyModDegLe_iff]
    by_cases hψ0 : ψ' = 0
    · rw [hψ0, map_zero, Polynomial.quotRem_zero, degree_zero]; split_ifs <;> simp
    · have hψ'_le := hdeg_le hψ0
      have hnot : ¬ (B + (Λ_v.natDegree : ℤ) + (Λ_e.natDegree : ℤ) < 0) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Polynomial.quotRem_mk]
      refine (degree_mod_le_self ψ' Λ_e).trans ?_
      rw [degree_eq_natDegree hψ0]
      exact_mod_cast (by omega : ψ'.natDegree ≤
        (B + (Λ_v.natDegree : ℤ) + (Λ_e.natDegree : ℤ)).toNat)
  rw [hbad, Set.mem_singleton_iff] at hω_bad
  have hmul_eq : ∀ i : Fin ℓ, v.1 * f i = g * v.2 i := fun i ↦ by
    obtain ⟨hψ'_mul, hmk_eq, hdeg_le⟩ := hpsi_spec i
    set ψ' := (g * v.2 i - f i * v.1) / Y
    have hΛe_dvd_ψ' : Λ_e ∣ ψ' := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hmk_eq, hω_bad, zero_mul]
    have hψ'0 : ψ' = 0 := by
      by_contra hψ0
      have hΛe_le := natDegree_le_of_dvd hΛe_dvd_ψ' hψ0
      have hψ'_le := hdeg_le hψ0
      omega
    have hzero : g * v.2 i - f i * v.1 = 0 := by rw [← hψ'_mul, hψ'0, mul_zero]
    rw [mul_comm v.1 (f i), ← sub_eq_zero.mp hzero]
  obtain ⟨p, hp1, hp2⟩ := exists_mul_eq_of_isReducedTuple hred hmul_eq
  have hmul_shifted : ∀ (j : ι) (i : Fin ℓ),
      qmk (α j) (lam j) p * poleShiftedErrorCol α lam R f g j i = 0 := fun j i ↦ by
    have hloc := hv'.2.2 j i
    have hrew : qmk (α j) (lam j) p * poleShiftedErrorCol α lam R f g j i =
        qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * v.2 i) -
          qmk (α j) (lam j) v.1 * (R j).2 i := by
      calc qmk (α j) (lam j) p * poleShiftedErrorCol α lam R f g j i
          = qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * (p * f i)) -
              qmk (α j) (lam j) (p * g) * (R j).2 i := by
            simp only [poleShiftedErrorCol_def, map_mul]; ring
        _ = qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * v.2 i) -
              qmk (α j) (lam j) v.1 * (R j).2 i := by
            rw [← hp2 i, ← hp1]
    rw [hrew, hloc]
  have hΛ_dvd_p : Λ ∣ p := by
    have h := poleErrorLocator_dvd_of_mul_shiftedErrorCol_eq_zero hℓ hα lam hR hred hmul_shifted
    rwa [mk_rep w] at h
  obtain ⟨a, ha⟩ := hΛ_dvd_p
  refine ⟨a, Prod.ext ?_ (funext fun i ↦ ?_)⟩
  · rw [hp1, ha]; ring
  · rw [hp2 i, ha]; ring

/-- **Remark 4.23** (`main.tex:2407-2416`): whenever
`srfParamB L d_f d_g t + ∂(Λ_v) + ∂(Λ_e) < 0`, `IsCoprime u_g Λ_e`, and
`E'_e ∈ Polynomial.coprimeTupleSet Λ_e 1 ℓ`, the pole bad-multiplier set is trivial (`{0}`). -/
theorem srfPoleBadSet_eq_zero_of_unicity [DecidableEq F] {ℓ : ℕ} {Λ_v Λ_e u_g : F[X]}
    (E'_e : Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) {L d_f d_g t : ℕ} (hcop_ug : IsCoprime u_g Λ_e)
    (hcop_E : E'_e ∈ Polynomial.coprimeTupleSet Λ_e 1 ℓ)
    (hlt : srfParamB L d_f d_g t + (Λ_v.natDegree : ℤ) + (Λ_e.natDegree : ℤ) < 0) :
    srfPoleBadSet Λ_v Λ_e u_g E'_e (srfParamB L d_f d_g t) = {0} := by
  rw [Polynomial.mem_coprimeTupleSet_iff, Polynomial.tupleModGcd_def] at hcop_E
  rw [srfPoleBadSet_eq_srfHybBadSet, srfHybBadSet_eq_srfBadSet]
  exact srfBadSet_eq_zero_of_coprime_of_lt_zero E'_e hcop_ug hcop_E (by omega)

/-- Corollary of **Remark 4.23** (`main.tex:2407-2416`): whenever `∂(Λ_v) + ∂(Λ_e) ≤ t` and
`2 * t < L - d_f - d_g + 1`, `IsCoprime u_g Λ_e`, and `E'_e ∈ Polynomial.coprimeTupleSet Λ_e 1 ℓ`,
the pole bad-multiplier set is `{0}`. -/
theorem srfPoleBadSet_eq_zero_of_unicity_bound [DecidableEq F] {ℓ : ℕ} {Λ_v Λ_e u_g : F[X]}
    (E'_e : Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) {L d_f d_g t : ℕ} (hcop_ug : IsCoprime u_g Λ_e)
    (hcop_E : E'_e ∈ Polynomial.coprimeTupleSet Λ_e 1 ℓ)
    (hdeg : Λ_v.natDegree + Λ_e.natDegree ≤ t)
    (hlt : (2 * t : ℤ) < (L : ℤ) - (d_f : ℤ) - (d_g : ℤ) + 1) :
    srfPoleBadSet Λ_v Λ_e u_g E'_e (srfParamB L d_f d_g t) = {0} :=
  srfPoleBadSet_eq_zero_of_unicity E'_e hcop_ug hcop_E (by rw [srfParamB_def]; omega)

end PoleBaseLemmaAndUnicity

/-! ### 3. Failure Probability Bounds (Theorems 4.18 and 4.19) -/

section PoleHybridFailureBounds

private theorem srfPoleDecode_failProb_hybModel1_exact_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t_v t_e : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hte : (t_e : ℝ) ≤ poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ)
    {Λ_v Λ_e : F[X]} (hcop_ve : IsCoprime Λ_v Λ_e) (hΛvm : Λ_v.Monic) (hΛem : Λ_e.Monic)
    (hΛd : Λ_v * Λ_e ∣ nodalModulus α lam)
    (hΛv_deg : Λ_v.natDegree ≤ t_v) (hΛe_deg : Λ_e.natDegree ≤ t_e)
    {w_v : PoleWord F α lam ℓ}
    (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j))
    (hμe : ∀ j : ι, X - C (α j) ∣ Λ_e →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_e.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_e.rootMultiplicity (α j)))
    (hfin₁ : (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).Finite) :
    let C := multiPrecEvalWord α lam ℓ f g
    let B := srfParamB (∑ j : ι, lam j) d_f d_g (t_v + t_e)
    (@MeasureTheory.Measure.uniformOfFinset (PoleWord F α lam ℓ) ⊤ hfin₁.toFinset).real
        {w | ∀ ψ' φ', srfPoleDecode hα lam (PoleWord.rep w) d_f d_g (t_v + t_e) = some (ψ', φ') →
          multiPrecEvalWord α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) /
        ((Fintype.card F : ℝ) - 1)) * (Fintype.card F : ℝ) ^ (Λ_e.natDegree : ℝ) *
        ∏ a ∈ Λ_e.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_e.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  intro Cw B
  classical
  have hg_ne : g ≠ 0 := ((isReducedTuple_def f g).mp hred).1
  have hc3_pole : B + (t_v : ℤ) < 0 := srfParamB_add_lt_zero_of_le_poleHybTmax hℓ hte
  have hΛed : Λ_e ∣ nodalModulus α lam := (dvd_mul_left Λ_e Λ_v).trans hΛd
  have hΛes : Λ_e.Splits := splits_of_dvd_nodal hΛed
  have hcop_ug : IsCoprime (poleUnitCrtPoly hα lam g) Λ_e :=
    isCoprime_poleUnitCrtPoly_of_dvd_nodal hα lam hg_ne hΛed
  have hfin_cop := coprimeTupleSet_finite (F := F) (η := (1 : F[X])) hΛem.ne_zero ℓ
  let FailSet : Set (PoleWord F α lam ℓ) :=
    {w | ∀ ψ' φ', srfPoleDecode hα lam (PoleWord.rep w) d_f d_g (t_v + t_e) = some (ψ', φ') →
      multiPrecEvalWord α lam ℓ ψ' φ' ≠ Cw}
  let Bad : Set (Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) :=
    {E'_e | srfPoleBadSet Λ_v Λ_e (poleUnitCrtPoly hα lam g) E'_e B ≠ {0}}
  let BadMapSet : Set (PoleWord F α lam ℓ) := poleHybModel1QuotMap hα lam f g Λ_v Λ_e ⁻¹' Bad
  have hsub : poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet ⊆
      poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ BadMapSet := by
    rintro w ⟨hw_mod, hw_fail⟩; refine ⟨hw_mod, fun hbad ↦ ?_⟩
    have hw_spec := (mem_poleHybModel1Set_iff_poleErrorLocator_eq hℓ hα lam f g hcop_ve hΛvm hΛem
      hΛd hwv w).mp hw_mod
    have hΛ : Λ_v * Λ_e = poleErrorLocator hℓ α lam Cw w := hw_spec.1.symm
    have hdist : poleDist hℓ α lam Cw ⟦PoleWord.rep w⟧ ≤ t_v + t_e := by
      rw [mk_rep w, poleDist_def, ← hΛ, natDegree_mul hΛvm.ne_zero hΛem.ne_zero]
      exact Nat.add_le_add hΛv_deg hΛe_deg
    have hval_eq : ∀ j : ι, ¬ (X - C (α j) ∣ Λ_v) →
        (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g := fun j hnv ↦ by
      have hj := (mem_poleHybModel1Set_iff ..).mp hw_mod j
      by_cases he : X - C (α j) ∣ Λ_e
      · exact (hj.2.2 he).1
      · have hnd : ¬ (X - C (α j) ∣ Λ_v * Λ_e) := fun h ↦
          ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim hnv he
        rw [hj.1 hnd, rep_multiPrecEvalWord α lam ℓ hred, multiPrecEval_fst]
    have hsub_span := srfPoleKeyEqSpace_subset_span_of_srfPoleBadSet_eq_zero hℓ hα lam w hf hg hred
      hc3_pole hcop_ve hΛvm hΛem hΛ hΛv_deg hval_eq hbad
    nth_rw 2 3 [← mk_rep w] at hsub_span
    obtain ⟨ψ', φ', hdec, _, _, _, _, heval⟩ :=
      srfPoleDecode_eq_some_of_subset_span hℓ hα lam (PoleWord.rep w) hf hg hred
        (isReducedPoleRaw_rep w) hdist hsub_span
    exact hw_fail ψ' φ' hdec heval
  have hbij := bijOn_poleHybModel1QuotMap hℓ hα lam hred hcop_ve hΛvm hΛem hΛd hwv hμe
  have hcard_bad : (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ BadMapSet).ncard =
      (Polynomial.coprimeTupleSet Λ_e 1 ℓ ∩ Bad).ncard :=
    Set.BijOn.ncard_eq ⟨fun x hx ↦ ⟨hbij.mapsTo hx.1, hx.2⟩, hbij.injOn.mono Set.inter_subset_left,
      fun y ⟨hy_t, hy_u⟩ ↦ let ⟨x, hx_s, hx_eq⟩ := hbij.surjOn hy_t
        ⟨x, ⟨hx_s, by simpa [BadMapSet, hx_eq] using hy_u⟩, hx_eq⟩⟩
  have hcard_le : (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet).ncard ≤
      (Polynomial.coprimeTupleSet Λ_e 1 ℓ ∩ Bad).ncard :=
    hcard_bad ▸ Set.ncard_le_ncard hsub (hfin₁.inter_of_left _)
  rw [uniformOfFinset_real_eq_ncard_div hfin₁]
  calc ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet).ncard : ℝ) /
        ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).ncard : ℝ)
      ≤ ((Polynomial.coprimeTupleSet Λ_e 1 ℓ ∩ Bad).ncard : ℝ) /
          ((Polynomial.coprimeTupleSet Λ_e 1 ℓ).ncard : ℝ) := by
        rw [ncard_poleHybModel1Set hℓ hα lam hred hcop_ve hΛvm hΛem hΛd hwv hμe]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
    _ = (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) ⊤
          hfin_cop.toFinset).real Bad := (uniformOfFinset_real_eq_ncard_div hfin_cop Bad).symm
    _ ≤ _ := by
        simpa only [Bad, srfPoleBadSet_eq_srfHybBadSet] using
          prob_srfHybBadSet_ne_zero_le hΛem hΛes hcop_ug B hℓ hΛv_deg hfin_cop

/-- Sharpened **Theorem 4.18** (`main.tex:2431, 2458-2473`) with explicit `1 / (q - 1)` factor
under Pole Hybrid Error Model 1. -/
theorem srfPoleDecode_failProb_hybModel1_sharp_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t_v t_e : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hte : (t_e : ℝ) ≤ poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ)
    {Λ_v Λ_e : F[X]} (hcop_ve : IsCoprime Λ_v Λ_e) (hΛvm : Λ_v.Monic) (hΛem : Λ_e.Monic)
    (hΛd : Λ_v * Λ_e ∣ nodalModulus α lam)
    (hΛv_deg : Λ_v.natDegree ≤ t_v) (hΛe_deg : Λ_e.natDegree ≤ t_e)
    {w_v : PoleWord F α lam ℓ}
    (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j))
    (hμe : ∀ j : ι, X - C (α j) ∣ Λ_e →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_e.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_e.rootMultiplicity (α j)))
    (hfin₁ : (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).Finite) :
    let C := multiPrecEvalWord α lam ℓ f g
    (@MeasureTheory.Measure.uniformOfFinset (PoleWord F α lam ℓ) ⊤ hfin₁.toFinset).real
        {w | ∀ ψ' φ', srfPoleDecode hα lam (PoleWord.rep w) d_f d_g (t_v + t_e) = some (ψ', φ') →
          multiPrecEvalWord α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^
          (-(((ℓ : ℝ) + 1) * (poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ - (t_e : ℝ)))) /
        ((Fintype.card F : ℝ) - 1)) *
        ∏ a ∈ Λ_e.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_e.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := one_lt_card_field_real; have hq_pos : 0 < q := zero_lt_one.trans hq
  have hdeg_rpow : q ^ (Λ_e.natDegree : ℝ) ≤ q ^ (t_e : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hΛe_deg)
  refine (srfPoleDecode_failProb_hybModel1_exact_le hℓ hα lam hf hg hred hte hcop_ve hΛvm hΛem
    hΛd hΛv_deg hΛe_deg hwv hμe hfin₁).trans ?_
  calc ((q ^ ((ℓ : ℝ) * ((srfParamB (∑ j : ι, lam j) d_f d_g (t_v + t_e) : ℝ) + 1 + (t_v : ℝ))) /
          (q - 1)) * q ^ (Λ_e.natDegree : ℝ)) *
          ∏ a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)
      ≤ ((q ^ ((ℓ : ℝ) * ((srfParamB (∑ j : ι, lam j) d_f d_g (t_v + t_e) : ℝ) + 1 + (t_v : ℝ))) /
          (q - 1)) * q ^ (t_e : ℝ)) *
          ∏ a ∈ Λ_e.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a)) / (1 - 1 / q ^ ℓ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_rpow
          (div_nonneg (Real.rpow_nonneg hq_pos.le _) card_field_sub_one_pos.le))
          (prod_rootRatio_nonneg hℓ hℓ Λ_e)
    _ = _ := by
        rw [div_mul_eq_mul_div, rpow_hybParamB_mul_rpow_eq hq_pos, poleHybTmax_eq_srfHybTmax]

/-- **Theorem 4.18** (`main.tex:2275-2294, 2418-2474`): decoding failure
probability upper bound for `srfPoleDecode` under Pole Hybrid Error Model 1. -/
theorem srfPoleDecode_failProb_hybModel1_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t_v t_e : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hte : (t_e : ℝ) ≤ poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ)
    {Λ_v Λ_e : F[X]} (hcop_ve : IsCoprime Λ_v Λ_e) (hΛvm : Λ_v.Monic) (hΛem : Λ_e.Monic)
    (hΛd : Λ_v * Λ_e ∣ nodalModulus α lam)
    (hΛv_deg : Λ_v.natDegree ≤ t_v) (hΛe_deg : Λ_e.natDegree ≤ t_e)
    {w_v : PoleWord F α lam ℓ}
    (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j))
    (hμe : ∀ j : ι, X - C (α j) ∣ Λ_e →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_e.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_e.rootMultiplicity (α j)))
    (hfin₁ : (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).Finite) :
    let C := multiPrecEvalWord α lam ℓ f g
    (@MeasureTheory.Measure.uniformOfFinset (PoleWord F α lam ℓ) ⊤ hfin₁.toFinset).real
        {w | ∀ ψ' φ', srfPoleDecode hα lam (PoleWord.rep w) d_f d_g (t_v + t_e) = some (ψ', φ') →
          multiPrecEvalWord α lam ℓ ψ' φ' ≠ C} ≤
      (Fintype.card F : ℝ) ^
          (-(((ℓ : ℝ) + 1) * (poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ - (t_e : ℝ)))) *
        ∏ a ∈ Λ_e.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_e.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := zero_lt_one.trans one_lt_card_field_real
  refine (srfPoleDecode_failProb_hybModel1_sharp_le hℓ hα lam hf hg hred hte hcop_ve hΛvm hΛem
    hΛd hΛv_deg hΛe_deg hwv hμe hfin₁).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_self (Real.rpow_nonneg hq_pos.le _) one_le_card_field_sub_one)
    (prod_rootRatio_nonneg hℓ hℓ Λ_e)

/-- Sharpened **Theorem 4.19** (`main.tex:2503-2520`) with explicit `1 / (q - 1)` factor
under Pole Hybrid Error Model 2. -/
theorem srfPoleDecode_failProb_hybModel2_sharp_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t_v t_e : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hte : (t_e : ℝ) ≤ poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ)
    {Λ_v Λ_me : F[X]} (hcop_ve : IsCoprime Λ_v Λ_me) (hΛvm : Λ_v.Monic) (hΛme_m : Λ_me.Monic)
    (hΛmd : Λ_v * Λ_me ∣ nodalModulus α lam)
    (hΛv_deg : Λ_v.natDegree ≤ t_v) (hΛme_deg : Λ_me.natDegree ≤ t_e)
    {w_v : PoleWord F α lam ℓ}
    (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j))
    (hμme : ∀ j : ι, X - C (α j) ∣ Λ_me →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_me.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_me.rootMultiplicity (α j)))
    (hfin₂ : (poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v).Finite) :
    let C := multiPrecEvalWord α lam ℓ f g
    (@MeasureTheory.Measure.uniformOfFinset (PoleWord F α lam ℓ) ⊤ hfin₂.toFinset).real
        {w | ∀ ψ' φ', srfPoleDecode hα lam (PoleWord.rep w) d_f d_g (t_v + t_e) = some (ψ', φ') →
          multiPrecEvalWord α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^
          (-(((ℓ : ℝ) + 1) * (poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ - (t_e : ℝ)))) /
        ((Fintype.card F : ℝ) - 1)) *
        ∏ a ∈ Λ_me.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_me.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + 1)) := by
  intro Cw
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := one_lt_card_field_real; have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqm1_pos : (0 : ℝ) < q - 1 := card_field_sub_one_pos
  have hΛme_splits : Λ_me.Splits := splits_of_dvd_nodal ((dvd_mul_left Λ_me Λ_v).trans hΛmd)
  let FailSet : Set (PoleWord F α lam ℓ) :=
    {w | ∀ ψ' φ', srfPoleDecode hα lam (PoleWord.rep w) d_f d_g (t_v + t_e) = some (ψ', φ') →
      multiPrecEvalWord α lam ℓ ψ' φ' ≠ Cw}
  let D := (Polynomial.finite_monicDvd hΛme_m.ne_zero).toFinset
  have hcard₂ : ((poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v).ncard : ℝ) =
      q ^ (ℓ * Λ_me.natDegree) := by
    rw [ncard_poleHybModel2Set hℓ hα lam hred hcop_ve hμme w_v hΛme_m
      ((dvd_mul_left Λ_me Λ_v).trans hΛmd)]
    push_cast; rfl
  have hdisj : (D : Set F[X]).PairwiseDisjoint
      (fun Λ_e ↦ poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet) :=
    fun Λ₁ h₁ Λ₂ h₂ hne ↦ by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, D] at h₁ h₂
      exact (disjoint_poleHybModel1Set hℓ hα lam f g hΛvm (isCoprime_of_dvd_right hcop_ve h₁.2)
        h₁.1 ((mul_dvd_mul_left Λ_v h₁.2).trans hΛmd) (isCoprime_of_dvd_right hcop_ve h₂.2) h₂.1
        ((mul_dvd_mul_left Λ_v h₂.2).trans hΛmd) hwv hne).mono
        Set.inter_subset_left Set.inter_subset_left
  have hcard_sum : (poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v ∩ FailSet).ncard =
      ∑ Λ_e ∈ D, (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet).ncard := by
    rw [poleHybModel2Set_eq_biUnion hℓ hα lam hred hcop_ve hΛvm hΛme_m hΛmd hwv,
      Set.iUnion₂_inter]
    exact ncard_biUnion_finset hdisj fun Λ_e _ ↦
      (poleHybModel1Set_finite hℓ α lam f g Λ_v Λ_e w_v).inter_of_left _
  let B := srfParamB (∑ j : ι, lam j) d_f d_g (t_v + t_e)
  have hterm_le : ∀ Λ_e ∈ D, ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet).ncard : ℝ) /
      q ^ (ℓ * Λ_me.natDegree) ≤
      (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_me.natDegree))) *
        (q ^ ((ℓ + 1) * Λ_e.natDegree) *
          ∏ a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a))) := fun Λ_e hΛe ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, D] at hΛe
    have hcop_e : IsCoprime Λ_v Λ_e := isCoprime_of_dvd_right hcop_ve hΛe.2
    have hΛd : Λ_v * Λ_e ∣ nodalModulus α lam := (mul_dvd_mul_left Λ_v hΛe.2).trans hΛmd
    have hμe : ∀ j : ι, X - C (α j) ∣ Λ_e →
        Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_e.rootMultiplicity (α j) ∧
        (0 < Polynomial.truncVal (α j) (lam j) g →
          Polynomial.truncVal (α j) (lam j) g < lam j - Λ_e.rootMultiplicity (α j)) := by
      intro j hj
      have h := hμme j (hj.trans hΛe.2)
      have hrm := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hΛme_m.ne_zero hΛe.2 (α j)
      exact ⟨by omega, fun hpos ↦ by have := h.2 hpos; omega⟩
    have hfin₁ := poleHybModel1Set_finite hℓ α lam f g Λ_v Λ_e w_v
    have hcard₁_pos : 0 < ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).ncard : ℝ) := by
      exact_mod_cast (poleHybModel1Set_nonempty hℓ hα lam hred hcop_e hΛvm hΛe.1 hΛd hwv
        hμe).ncard_pos hfin₁
    have hcard₁ : ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).ncard : ℝ) =
        q ^ (ℓ * Λ_e.natDegree) * ∏ _a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ ℓ) := by
      rw [ncard_poleHybModel1Set hℓ hα lam hred hcop_e hΛvm hΛe.1 hΛd hwv hμe]
      simpa only [EuclideanDomain.div_one] using real_ncard_coprimeTupleSet_divisor ℓ hΛe.1
        (hΛme_splits.of_dvd hΛme_m.ne_zero hΛe.2) monic_one (one_dvd Λ_e)
    have hexact := srfPoleDecode_failProb_hybModel1_exact_le hℓ hα lam hf hg hred hte hcop_e hΛvm
      hΛe.1 hΛd hΛv_deg ((natDegree_le_of_dvd hΛe.2 hΛme_m.ne_zero).trans hΛme_deg) hwv hμe hfin₁
    dsimp only at hexact; rw [uniformOfFinset_real_eq_ncard_div hfin₁ FailSet] at hexact
    have hμ_rel : ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet).ncard : ℝ) /
          q ^ (ℓ * Λ_me.natDegree) =
        ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).ncard : ℝ) / q ^ (ℓ * Λ_me.natDegree) *
          (((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet).ncard : ℝ) /
            ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).ncard : ℝ)) := by
      field_simp [hcard₁_pos.ne']
    have hprod_ne : (∏ _a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ ℓ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (one_sub_one_div_pow_pos hq hℓ).ne'
    have hprod_div : (∏ _a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ ℓ)) *
          (∏ a ∈ Λ_e.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)) =
        ∏ a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a)) := by
      rw [Finset.prod_div_distrib]; exact mul_div_cancel₀ _ hprod_ne
    calc ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet).ncard : ℝ) /
          q ^ (ℓ * Λ_me.natDegree)
        ≤ ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).ncard : ℝ) / q ^ (ℓ * Λ_me.natDegree) *
            (((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) / (q - 1)) * q ^ (Λ_e.natDegree : ℝ)) *
              ∏ a ∈ Λ_e.roots.toFinset,
                (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)) := by
          rw [hμ_rel]
          exact mul_le_mul_of_nonneg_left hexact (div_nonneg hcard₁_pos.le (by positivity))
      _ = (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_me.natDegree))) *
            ((q ^ (ℓ * Λ_e.natDegree) * q ^ (Λ_e.natDegree : ℝ)) *
              ((∏ _a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ ℓ)) *
                ∏ a ∈ Λ_e.roots.toFinset,
                  (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a)) / (1 - 1 / q ^ ℓ))) := by
          rw [hcard₁, ← div_div]; ring
      _ = _ := by
          rw [hprod_div, Real.rpow_natCast q Λ_e.natDegree, ← pow_add,
            show ℓ * Λ_e.natDegree + Λ_e.natDegree = (ℓ + 1) * Λ_e.natDegree by ring]
  have hconst_nonneg :
      0 ≤ q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_me.natDegree)) :=
    div_nonneg (Real.rpow_nonneg hq_pos.le _) (mul_nonneg hqm1_pos.le (by positivity))
  have hdeg_rpow : q ^ (Λ_me.natDegree : ℝ) ≤ q ^ (t_e : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hΛme_deg)
  have hpow_div : q ^ ((ℓ + 1) * Λ_me.natDegree) / q ^ (ℓ * Λ_me.natDegree) =
      q ^ (Λ_me.natDegree : ℝ) := by
    rw [Real.rpow_natCast, show (ℓ + 1) * Λ_me.natDegree = ℓ * Λ_me.natDegree + Λ_me.natDegree by
      ring, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hq_pos.ne')]
  rw [uniformOfFinset_real_eq_ncard_div hfin₂, hcard₂, hcard_sum, Nat.cast_sum, Finset.sum_div]
  calc ∑ Λ_e ∈ D, ((poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ∩ FailSet).ncard : ℝ) /
          q ^ (ℓ * Λ_me.natDegree)
      ≤ ∑ Λ_e ∈ D, (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) /
            ((q - 1) * q ^ (ℓ * Λ_me.natDegree))) *
          (q ^ ((ℓ + 1) * Λ_e.natDegree) *
            ∏ a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a))) :=
        Finset.sum_le_sum hterm_le
    _ = (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_me.natDegree))) *
          ∑ Λ_e ∈ D, q ^ ((ℓ + 1) * Λ_e.natDegree) *
            ∏ a ∈ Λ_e.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_e.rootMultiplicity a)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_me.natDegree))) *
          (q ^ ((ℓ + 1) * Λ_me.natDegree) * ∏ a ∈ Λ_me.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_me.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1))) :=
        mul_le_mul_of_nonneg_left
          (sum_monicDivisors_model2_weight_le hΛme_m hΛme_splits hℓ) hconst_nonneg
    _ = ((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) / (q - 1)) * q ^ (Λ_me.natDegree : ℝ)) *
          ∏ a ∈ Λ_me.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_me.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1)) := by
        rw [← hpow_div, ← div_div]; ring
    _ ≤ ((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_v : ℝ))) / (q - 1)) * q ^ (t_e : ℝ)) *
          ∏ a ∈ Λ_me.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_me.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_rpow
          (div_nonneg (Real.rpow_nonneg hq_pos.le _) hqm1_pos.le))
          (prod_rootRatio_nonneg hℓ (Nat.add_pos_left hℓ 1) Λ_me)
    _ = _ := by
        rw [div_mul_eq_mul_div, rpow_hybParamB_mul_rpow_eq hq_pos, poleHybTmax_eq_srfHybTmax]

/-- **Theorem 4.19** (`main.tex:2295-2316, 2479-2520`): decoding failure
probability upper bound for `srfPoleDecode` under Pole Hybrid Error Model 2. -/
theorem srfPoleDecode_failProb_hybModel2_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t_v t_e : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hte : (t_e : ℝ) ≤ poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ)
    {Λ_v Λ_me : F[X]} (hcop_ve : IsCoprime Λ_v Λ_me) (hΛvm : Λ_v.Monic) (hΛme_m : Λ_me.Monic)
    (hΛmd : Λ_v * Λ_me ∣ nodalModulus α lam)
    (hΛv_deg : Λ_v.natDegree ≤ t_v) (hΛme_deg : Λ_me.natDegree ≤ t_e)
    {w_v : PoleWord F α lam ℓ}
    (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j))
    (hμme : ∀ j : ι, X - C (α j) ∣ Λ_me →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_me.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_me.rootMultiplicity (α j)))
    (hfin₂ : (poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v).Finite) :
    let C := multiPrecEvalWord α lam ℓ f g
    (@MeasureTheory.Measure.uniformOfFinset (PoleWord F α lam ℓ) ⊤ hfin₂.toFinset).real
        {w | ∀ ψ' φ', srfPoleDecode hα lam (PoleWord.rep w) d_f d_g (t_v + t_e) = some (ψ', φ') →
          multiPrecEvalWord α lam ℓ ψ' φ' ≠ C} ≤
      (Fintype.card F : ℝ) ^
          (-(((ℓ : ℝ) + 1) * (poleHybTmax (∑ j : ι, lam j) d_f d_g t_v ℓ - (t_e : ℝ)))) *
        ∏ a ∈ Λ_me.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_me.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + 1)) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := zero_lt_one.trans one_lt_card_field_real
  refine (srfPoleDecode_failProb_hybModel2_sharp_le hℓ hα lam hf hg hred hte hcop_ve hΛvm hΛme_m
    hΛmd hΛv_deg hΛme_deg hwv hμme hfin₂).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_self (Real.rpow_nonneg hq_pos.le _) one_le_card_field_sub_one)
    (prod_rootRatio_nonneg hℓ (Nat.add_pos_left hℓ 1) Λ_me)

end PoleHybridFailureBounds

/-! ### 4. Joint Non-Vacuity Witness Over `ZMod 5` -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness for Theorems 4.18 and 4.19 over `ZMod 5` with
`ι = Fin 5`, `lam _ = 3` (`L = 15`), `ℓ = 2`, `d_f = 2`, `d_g = 3`, genuine poles of `g` at
`0` and `1`, valuation error at pole `0` (`t_v = 2`), evaluation errors at pole `1` and non-pole
`2` (`t_e = 4`), total distance `t_v + t_e = 6 > 5 = ⌊(L - d_f - d_g + 1) / 2⌋`, nonempty error
models, and Theorem 4.18 failure bound `< 1`. -/
theorem pole_hybrid_decoding_joint_nonvacuous :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let α : Fin 5 → ZMod 5 := fun j ↦ (j.1 : ZMod 5)
    let lam : Fin 5 → ℕ := fun _ ↦ 3
    let f : Fin 2 → (ZMod 5)[X] := fun _ ↦ 1
    let g : (ZMod 5)[X] := X * (X - C 1)
    let Λ_v : (ZMod 5)[X] := X ^ 2
    let Λ_e : (ZMod 5)[X] := (X - C 1) * (X - C 2) ^ 3
    let R_v : PoleRawWord (ZMod 5) α lam 2 := fun j ↦
      if j = 0 then (⟨2, by decide⟩, fun _ ↦ 1) else multiPrecEval α lam 2 f g j
    let w_v : PoleWord (ZMod 5) α lam 2 := ⟦R_v⟧
    have hℓ : 0 < (2 : ℕ) := by decide
    Function.Injective α ∧
      (∀ i : Fin 2, (f i).degree < ((2 : ℕ) : WithBot ℕ)) ∧
      g.degree < ((3 : ℕ) : WithBot ℕ) ∧
      IsReducedTuple f g ∧
      ((4 : ℝ) ≤ poleHybTmax (∑ j : Fin 5, lam j) 2 3 2 2) ∧
      ((∑ j : Fin 5, lam j - 2 - 3 + 1) / 2 < 2 + 4) ∧
      IsCoprime Λ_v Λ_e ∧ Λ_v.Monic ∧ Λ_e.Monic ∧
      Λ_v * Λ_e ∣ nodalModulus α lam ∧
      Λ_v.natDegree ≤ 2 ∧ Λ_e.natDegree ≤ 4 ∧
      (∀ j : Fin 5, X - C (α j) ∣ Λ_v →
        poleErrorVal hℓ α lam (multiPrecEvalWord α lam 2 f g) w_v j =
          lam j - Λ_v.rootMultiplicity (α j)) ∧
      (∀ j : Fin 5, X - C (α j) ∣ Λ_e →
        Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_e.rootMultiplicity (α j) ∧
        (0 < Polynomial.truncVal (α j) (lam j) g →
          Polynomial.truncVal (α j) (lam j) g < lam j - Λ_e.rootMultiplicity (α j))) ∧
      (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).Nonempty ∧
      (poleHybModel2Set hℓ α lam f g Λ_v Λ_e w_v).Nonempty ∧
      ((Fintype.card (ZMod 5) : ℝ) ^
          (-(((2 : ℝ) + 1) * (poleHybTmax (∑ j : Fin 5, lam j) 2 3 2 2 - (4 : ℝ)))) *
        ∏ a ∈ Λ_e.roots.toFinset,
          (1 - 1 / (Fintype.card (ZMod 5) : ℝ) ^ (2 + Λ_e.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card (ZMod 5) : ℝ) ^ 2)) < 1 := by
  intro _ α lam f g Λ_v Λ_e R_v w_v hℓ
  have hα : Function.Injective α := by
    intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hg_ne : g ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)
  have hf_deg : ∀ i : Fin 2, (f i).degree < ((2 : ℕ) : WithBot ℕ) := fun _ ↦ by
    dsimp only [f]; rw [degree_one]; exact WithBot.coe_lt_coe.mpr (by decide)
  have hg_deg : g.degree < ((3 : ℕ) : WithBot ℕ) := by
    dsimp only [g]; rw [degree_mul, degree_X, degree_X_sub_C]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hred : IsReducedTuple f g :=
    (isReducedTuple_def f g).mpr ⟨hg_ne, fun _ _ hp ↦ isUnit_of_dvd_one (hp 0)⟩
  have hL : ∑ j : Fin 5, lam j = 15 := by decide
  have htmax : poleHybTmax (∑ j : Fin 5, lam j) 2 3 2 2 = 14 / 3 := by
    rw [poleHybTmax_def, hL]; norm_num
  have hte : (4 : ℝ) ≤ poleHybTmax (∑ j : Fin 5, lam j) 2 3 2 2 := by rw [htmax]; norm_num
  have hbeyond : (∑ j : Fin 5, lam j - 2 - 3 + 1) / 2 < 2 + 4 := by rw [hL]; decide
  have hΛv_eq : Λ_v = (X - C (0 : ZMod 5)) ^ 2 := by simp [Λ_v]
  have hcop01 : IsCoprime (X - C (0 : ZMod 5)) (X - C 1) :=
    (irreducible_X_sub_C (0 : ZMod 5)).coprime_iff_not_dvd.mpr fun h ↦ by
      have hr := dvd_iff_isRoot.mp h
      simp only [IsRoot.def, eval_sub, eval_X, eval_C] at hr
      revert hr; decide
  have hcop02 : IsCoprime (X - C (0 : ZMod 5)) (X - C 2) :=
    (irreducible_X_sub_C (0 : ZMod 5)).coprime_iff_not_dvd.mpr fun h ↦ by
      have hr := dvd_iff_isRoot.mp h
      simp only [IsRoot.def, eval_sub, eval_X, eval_C] at hr
      revert hr; decide
  have hcop_ve : IsCoprime Λ_v Λ_e := by
    rw [hΛv_eq]; exact (hcop01.pow_left).mul_right ((hcop02.pow_left).pow_right)
  have hΛvm : Λ_v.Monic := by rw [hΛv_eq]; exact (monic_X_sub_C _).pow 2
  have hΛem : Λ_e.Monic := (monic_X_sub_C 1).mul ((monic_X_sub_C 2).pow 3)
  have hΛd : Λ_v * Λ_e ∣ nodalModulus α lam := by
    rw [nodalModulus_def, hΛv_eq]
    have h0 : (X - C (0 : ZMod 5)) ^ 2 ∣ ∏ j : Fin 5, (X - C (α j)) ^ lam j := by
      refine (pow_dvd_pow _ (by decide : 2 ≤ 3)).trans ?_
      simpa only [α, lam, Fin.val_zero, Nat.cast_zero] using
        Finset.dvd_prod_of_mem (fun j ↦ (X - C (α j)) ^ lam j) (Finset.mem_univ (0 : Fin 5))
    have h1 : X - C (1 : ZMod 5) ∣ ∏ j : Fin 5, (X - C (α j)) ^ lam j := by
      refine (dvd_pow_self (X - C (1 : ZMod 5)) (by decide : 3 ≠ 0)).trans ?_
      simpa only [α, lam, Fin.val_one, Nat.cast_one] using
        Finset.dvd_prod_of_mem (fun j ↦ (X - C (α j)) ^ lam j) (Finset.mem_univ (1 : Fin 5))
    have h2 : (X - C (2 : ZMod 5)) ^ 3 ∣ ∏ j : Fin 5, (X - C (α j)) ^ lam j := by
      simpa only [α, lam, Fin.val_two, Nat.cast_ofNat] using
        Finset.dvd_prod_of_mem (fun j ↦ (X - C (α j)) ^ lam j) (Finset.mem_univ (2 : Fin 5))
    have hcop_0_e : IsCoprime ((X - C (0 : ZMod 5)) ^ 2) Λ_e := hΛv_eq ▸ hcop_ve
    have hcop_1_2 : IsCoprime (X - C (1 : ZMod 5)) ((X - C 2) ^ 3) :=
      ((irreducible_X_sub_C (1 : ZMod 5)).coprime_iff_not_dvd.mpr fun h ↦ by
        have hr := dvd_iff_isRoot.mp h
        simp only [IsRoot.def, eval_sub, eval_X, eval_C] at hr
        revert hr; decide).pow_right
    exact hcop_0_e.mul_dvd h0 (hcop_1_2.mul_dvd h1 h2)
  have hΛv_deg : Λ_v.natDegree ≤ 2 := by
    rw [hΛv_eq, natDegree_pow, natDegree_X_sub_C]
  have hΛe_deg : Λ_e.natDegree ≤ 4 := by
    dsimp only [Λ_e]
    rw [natDegree_mul (X_sub_C_ne_zero 1) ((monic_X_sub_C 2).pow 3).ne_zero, natDegree_X_sub_C,
      natDegree_pow, natDegree_X_sub_C]
  have hRv_red : IsReducedPoleRaw α lam R_v := (isReducedPoleRaw_def α lam R_v).mpr fun j hv ↦ by
    by_cases hj : j = 0
    · subst hj; refine ⟨0, ?_⟩
      change ¬ (X - C (0 : ZMod 5) ∣
        Polynomial.quotRem ((X - C (0 : ZMod 5)) ^ 3) (Ideal.Quotient.mk _ 1))
      rw [Polynomial.quotRem_mk,
        (mod_eq_self_iff ((monic_X_sub_C (0 : ZMod 5)).pow 3).ne_zero).mpr
          (by rw [degree_one, degree_pow, degree_X_sub_C]; decide)]
      exact fun h ↦ (irreducible_X_sub_C (0 : ZMod 5)).not_isUnit (isUnit_of_dvd_one h)
    · simp only [R_v, hj, ↓reduceIte] at hv ⊢
      exact (isReducedPoleRaw_def α lam _).mp (isReducedPoleRaw_multiPrecEval α lam 2 hred) j hv
  have hrm_g0 : g.rootMultiplicity 0 = 1 := by
    have hnd : ¬ (X - C (0 : ZMod 5) ∣ X - C 1) := fun h ↦ by
      have hr := dvd_iff_isRoot.mp h
      simp only [IsRoot.def, eval_sub, eval_X, eval_C] at hr
      revert hr; decide
    dsimp only [g]; rw [rootMultiplicity_mul hg_ne, ← sub_zero X, ← map_zero C,
      rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr (by simpa using hnd)), add_zero]
  have hrm_g1 : g.rootMultiplicity 1 = 1 := by
    have hnd : ¬ (X - C (1 : ZMod 5) ∣ X) := fun h ↦ by
      have hr := dvd_iff_isRoot.mp h
      simp only [IsRoot.def, eval_X] at hr
      revert hr; decide
    dsimp only [g]
    rw [rootMultiplicity_mul hg_ne, rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hnd),
      zero_add, rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hrm_g2 : g.rootMultiplicity 2 = 0 := by
    have hnd : ¬ (X - C (2 : ZMod 5) ∣ g) := fun h ↦ by
      have hr := dvd_iff_isRoot.mp h
      simp only [g, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C] at hr
      revert hr; decide
    exact rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hnd)
  have htv_g0 : Polynomial.truncVal (α 0) (lam 0) g = 1 := by
    rw [Polynomial.truncVal_of_ne_zero hg_ne]
    simp only [α, lam, Fin.val_zero, Nat.cast_zero, hrm_g0]; decide
  have htv_g1 : Polynomial.truncVal (α 1) (lam 1) g = 1 := by
    rw [Polynomial.truncVal_of_ne_zero hg_ne]
    simp only [α, lam, Fin.val_one, Nat.cast_one, hrm_g1]; decide
  have htv_g2 : Polynomial.truncVal (α 2) (lam 2) g = 0 := by
    rw [Polynomial.truncVal_of_ne_zero hg_ne]
    simp only [α, lam, Fin.val_two, Nat.cast_ofNat, hrm_g2]; decide
  have hrm_v0 : Λ_v.rootMultiplicity (α 0) = 2 := by
    rw [hΛv_eq, show α 0 = 0 from rfl, rootMultiplicity_X_sub_C_pow]
  have hrm_e1 : Λ_e.rootMultiplicity (α 1) = 1 := by
    have hnr : ¬ ((X - C (2 : ZMod 5)) ^ 3).IsRoot 1 := by
      simp only [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]; decide
    dsimp only [Λ_e]
    rw [show α 1 = 1 from rfl, rootMultiplicity_mul hΛem.ne_zero, rootMultiplicity_X_sub_C,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, rootMultiplicity_eq_zero hnr, add_zero]
  have hrm_e2 : Λ_e.rootMultiplicity (α 2) = 3 := by
    dsimp only [Λ_e]
    rw [show α 2 = 2 from rfl, rootMultiplicity_mul hΛem.ne_zero, rootMultiplicity_X_sub_C,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (2 : ZMod 5) ≠ 1), zero_add,
      rootMultiplicity_X_sub_C_pow]
  have hwv : ∀ j : Fin 5, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam 2 f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j) := fun j hj ↦ by
    have hj0 : j = 0 := by
      have hr := dvd_iff_isRoot.mp hj
      simp only [Λ_v, IsRoot.def, eval_pow, eval_X, pow_eq_zero_iff (by decide : 2 ≠ 0)] at hr
      fin_cases j
      · rfl
      · exfalso; revert hr; simp only [α]; decide
      · exfalso; revert hr; simp only [α]; decide
      · exfalso; revert hr; simp only [α]; decide
      · exfalso; revert hr; simp only [α]; decide
    subst hj0
    have hrep0 : (PoleWord.rep w_v 0).1.1 = 2 := by
      have hpe := (poleEquiv_iff_coord_of_isReducedPoleRaw α lam (isReducedPoleRaw_rep w_v)
        hRv_red).mp ((mk_eq_mk_iff_of_isReducedPoleRaw α lam (isReducedPoleRaw_rep w_v) hRv_red).mp
        (mk_rep w_v)) 0
      simpa [R_v] using congrArg Subtype.val hpe.1
    rw [hrm_v0, show lam 0 - 2 = 1 from rfl]
    exact poleErrorVal_eq_of_valErrorSpec hℓ α lam hred w_v (by rw [htv_g0])
      ⟨fun hlt ↦ by rw [htv_g0] at hlt; omega, fun _ ↦ by rw [htv_g0, hrep0]; omega⟩
  have hμe : ∀ j : Fin 5, X - C (α j) ∣ Λ_e →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_e.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_e.rootMultiplicity (α j)) := fun j hj ↦ by
    have hr := dvd_iff_isRoot.mp hj
    simp only [Λ_e, IsRoot.def, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero,
      pow_eq_zero_iff (by decide : 3 ≠ 0), sub_eq_zero] at hr
    have hj12 : j = 1 ∨ j = 2 := by
      fin_cases j
      · exfalso; revert hr; simp only [α]; decide
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; revert hr; simp only [α]; decide
      · exfalso; revert hr; simp only [α]; decide
    rcases hj12 with rfl | rfl
    · rw [htv_g1, hrm_e1]; refine ⟨by decide, fun _ ↦ by decide⟩
    · rw [htv_g2, hrm_e2]; refine ⟨by decide, fun h0 ↦ by omega⟩
  have hne1 : (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).Nonempty :=
    poleHybModel1Set_nonempty hℓ hα lam hred hcop_ve hΛvm hΛem hΛd hwv hμe
  have hne2 : (poleHybModel2Set hℓ α lam f g Λ_v Λ_e w_v).Nonempty :=
    poleHybModel2Set_nonempty hℓ hα lam hred hcop_ve hΛem.ne_zero hμe w_v
  have hroots : Λ_e.roots.toFinset = {1, 2} := by
    ext x; simp only [Multiset.mem_toFinset, mem_roots hΛem.ne_zero, IsRoot.def, Finset.mem_insert,
      Finset.mem_singleton, Λ_e]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero,
      pow_eq_zero_iff (by decide : 3 ≠ 0), sub_eq_zero]
  have hbound : ((Fintype.card (ZMod 5) : ℝ) ^
        (-(((2 : ℝ) + 1) * (poleHybTmax (∑ j : Fin 5, lam j) 2 3 2 2 - (4 : ℝ)))) *
      ∏ a ∈ Λ_e.roots.toFinset,
        (1 - 1 / (Fintype.card (ZMod 5) : ℝ) ^ (2 + Λ_e.rootMultiplicity a)) /
          (1 - 1 / (Fintype.card (ZMod 5) : ℝ) ^ 2)) < 1 := by
    have hrm1 : Λ_e.rootMultiplicity 1 = 1 := by simpa [α] using hrm_e1
    have hrm2 : Λ_e.rootMultiplicity 2 = 3 := by simpa [α] using hrm_e2
    rw [hroots, Finset.prod_pair (by decide : (1 : ZMod 5) ≠ 2), hrm1, hrm2, htmax, ZMod.card]
    norm_num
  exact ⟨hα, hf_deg, hg_deg, hred, hte, hbeyond, hcop_ve, hΛvm, hΛem, hΛd, hΛv_deg, hΛe_deg,
    hwv, hμe, hne1, hne2, hbound⟩

end NonVacuityWitness

end Papers.arxiv_2508_05284
