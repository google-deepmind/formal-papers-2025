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
public import Papers.arxiv_2508_05284.PoleAmbient
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient

/-!
# Relative Error Matrix, Error Support Partition, and Minimum Distance for SRF Codes with Poles

This module formalizes the relative error matrix, error support partition, shifted error
rewriting, and minimum-distance lower bound for simultaneous rational function codes with poles
over a field `F` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_05284.poleRawRelErrorCol`, `Papers.arxiv_2508_05284.poleRelErrorCol`,
  `Papers.arxiv_2508_05284.poleRelErrorCol_eq_zero_iff`,
  `Papers.arxiv_2508_05284.vecTruncVal_poleRawRelErrorCol_congr`.
* `Papers.arxiv_2508_05284.poleErrorVal`, `Papers.arxiv_2508_05284.poleErrorLocator`,
  `Papers.arxiv_2508_05284.poleTruthLocator`, `Papers.arxiv_2508_05284.poleDist`,
  `Papers.arxiv_2508_05284.poleDist_mk_of_isReducedPoleRaw`,
  `Papers.arxiv_2508_05284.poleErrorLocator_mul_poleTruthLocator`,
  `Papers.arxiv_2508_05284.poleDist_add_natDegree_poleTruthLocator`.
* `Papers.arxiv_2508_05284.poleErrorSupport`, `Papers.arxiv_2508_05284.poleValErrorSupport`,
  `Papers.arxiv_2508_05284.poleEvalErrorSupport`,
  `Papers.arxiv_2508_05284.disjoint_poleValErrorSupport_poleEvalErrorSupport`,
  `Papers.arxiv_2508_05284.poleErrorSupport_eq_union`.
* `Papers.arxiv_2508_05284.poleShiftedErrorCol`,
  `Papers.arxiv_2508_05284.poleShiftedErrorCol_eq_gStar_mul_relError`,
  `Papers.arxiv_2508_05284.poleShiftedErrorCol_modEq_gStar_mul_relError`,
  `Papers.arxiv_2508_05284.poleShiftedErrorCol_eq_gStar_mul_relError_counterexample`,
  `Papers.arxiv_2508_05284.vecTruncVal_poleShiftedErrorCol_eq`.
* `Papers.arxiv_2508_05284.lt_poleDist_of_mem_srfPoleCode`,
  `Papers.arxiv_2508_05284.le_poleDist_add_of_mem_srfPoleCode`.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`, lines 1761–1893):
  - Definition 4.6 (lines 1761–1779) & lines 1788–1796:
    `poleRawRelErrorCol`, `poleRelErrorCol`, `poleErrorVal`, `poleErrorLocator`,
    `poleTruthLocator`, `poleDist`, `poleRelErrorCol_eq_zero_iff`.
  - Definition 4.8 (lines 1799–1819): `poleErrorSupport`,
    `poleValErrorSupport`, `poleEvalErrorSupport`.
  - Remark 4.9 (lines 1827–1861):
    `poleShiftedErrorCol`, `poleShiftedErrorCol_eq_gStar_mul_relError`,
    `poleShiftedErrorCol_modEq_gStar_mul_relError`,
    `poleShiftedErrorCol_eq_gStar_mul_relError_counterexample`,
    `vecTruncVal_poleShiftedErrorCol_eq`, and valuation error formulas.
  - Lemma 4.10 (lines 1865–1893): `lt_poleDist_of_mem_srfPoleCode`,
    `le_poleDist_add_of_mem_srfPoleCode`.

## Formalization notes

* Remark 4.9 (`main.tex` lines 1827–1843,
  `arXiv:2508.05284v1`): multiplying `e_j` by `g / (X - α_j)^{ν_{α_j}(g)}` yields
  `(X - α_j)^{v_j} f - g r_j` modulo `(X - α_j)^{λ_j}` when `truncVal (α j) (lam j) g ≤ v_j`
  (`poleShiftedErrorCol_eq_gStar_mul_relError`), whereas for `v_j < truncVal (α j) (lam j) g`
  equality modulo `(X - α_j)^{λ_j}` fails
  (`poleShiftedErrorCol_eq_gStar_mul_relError_counterexample`),
  holding instead modulo `(X - α_j)^{v_j + λ_j - truncVal (α j) (lam j) g}`
  (`poleShiftedErrorCol_modEq_gStar_mul_relError`), while the truncated valuations coincide
  whenever `(f, g)` is reduced (`vecTruncVal_poleShiftedErrorCol_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

section Helpers

private abbrev qmk {F : Type*} [Field F] (a : F) (k : ℕ) :
    F[X] →+* F[X] ⧸ Ideal.span {(X - C a) ^ k} :=
  Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k})

private lemma natDegree_prod_X_sub_C_pow {F ι : Type*} [Field F] [Fintype ι]
    (α : ι → F) (e : ι → ℕ) :
    (∏ j : ι, (X - C (α j)) ^ e j).natDegree = ∑ j : ι, e j := by
  rw [natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma prod_X_sub_C_pow_dvd_of_forall_dvd {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (e : ι → ℕ) {p : F[X]}
    (hp : ∀ j : ι, (X - C (α j)) ^ e j ∣ p) : (∏ j : ι, (X - C (α j)) ^ e j) ∣ p :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow)
    fun j _ ↦ hp j

private lemma qmk_pow_mul_sub_pow_mul {F : Type*} [Field F] (a : F) {k v₁ v₂ : ℕ}
    (hv : v₁ ≤ v₂) (r₁ r₂ : F[X] ⧸ Ideal.span {(X - C a) ^ k}) :
    qmk a k ((X - C a) ^ v₁) * r₂ - qmk a k ((X - C a) ^ v₂) * r₁ =
      qmk a k ((X - C a) ^ v₁ *
        (quotRem ((X - C a) ^ k) r₂ - (X - C a) ^ (v₂ - v₁) * quotRem ((X - C a) ^ k) r₁)) := by
  nth_rw 1 [← mk_quotRem ((X - C a) ^ k) r₁, ← mk_quotRem ((X - C a) ^ k) r₂]
  change qmk a k ((X - C a) ^ v₁) * qmk a k (quotRem ((X - C a) ^ k) r₂) -
      qmk a k ((X - C a) ^ v₂) * qmk a k (quotRem ((X - C a) ^ k) r₁) = _
  rw [← map_mul, ← map_mul, ← map_sub]
  congr 1; rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hv]

private lemma quotTruncVal_pow_mul_sub_pow_mul {F : Type*} [Field F] (a : F)
    {k v₁ v₂ : ℕ} (hv₁ : v₁ < v₂) (hv₂ : v₂ ≤ k) (r₁ r₂ : F[X] ⧸ Ideal.span {(X - C a) ^ k})
    (hr₂ : ¬ (X - C a ∣ quotRem ((X - C a) ^ k) r₂)) :
    quotTruncVal a k (qmk a k ((X - C a) ^ v₁) * r₂ - qmk a k ((X - C a) ^ v₂) * r₁) = v₁ := by
  rw [qmk_pow_mul_sub_pow_mul a hv₁.le, quotTruncVal_mk, truncVal_X_sub_C_pow_mul]
  have hne_sub : quotRem ((X - C a) ^ k) r₂ -
      (X - C a) ^ (v₂ - v₁) * quotRem ((X - C a) ^ k) r₁ ≠ 0 := by
    intro hzero; apply hr₂
    rw [sub_eq_zero.mp hzero]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hv₁)) _
  have hndvd : ¬ (X - C a ∣
      quotRem ((X - C a) ^ k) r₂ - (X - C a) ^ (v₂ - v₁) * quotRem ((X - C a) ^ k) r₁) := by
    intro hdvd; apply hr₂
    have hmul : X - C a ∣ (X - C a) ^ (v₂ - v₁) * quotRem ((X - C a) ^ k) r₁ :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hv₁)) _
    have hadd := dvd_add hdvd hmul
    rwa [sub_add_cancel] at hadd
  rw [truncVal_of_ne_zero hne_sub, rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hndvd),
    zero_min, add_zero, min_eq_left (by omega)]

private lemma not_X_sub_C_dvd_div_rootMultiplicity {F : Type*} [Field F]
    {g : F[X]} (hg : g ≠ 0) (a : F) : ¬ (X - C a ∣ g / (X - C a) ^ g.rootMultiplicity a) :=
  fun hdvd ↦ by
    have hmul : (X - C a) ^ g.rootMultiplicity a * (g / (X - C a) ^ g.rootMultiplicity a) = g :=
      EuclideanDomain.mul_div_cancel' ((monic_X_sub_C a).pow _).ne_zero
        (pow_rootMultiplicity_dvd g a)
    have hle := (le_rootMultiplicity_iff hg).mpr
      (by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hdvd)
    omega

private lemma isUnit_mk_of_not_X_sub_C_dvd {F : Type*} [Field F]
    (a : F) {p : F[X]} (hp : ¬ (X - C a ∣ p)) (k : ℕ) : IsUnit (qmk a k p) := by
  obtain ⟨u, v, huv⟩ := ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hp).pow_left.symm
  have hmk := congrArg (qmk a k) huv
  have hzero : qmk a k ((X - C a) ^ k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_add, map_mul, map_mul, hzero, mul_zero, add_zero, map_one] at hmk
  exact isUnit_iff_exists_inv.mpr ⟨qmk a k u, by rw [mul_comm]; exact hmk⟩

private lemma quotTruncVal_unit_mul {F : Type*} [Field F] (a : F) (k : ℕ)
    {u x : F[X] ⧸ Ideal.span {(X - C a) ^ k}} (hu : IsUnit u) :
    quotTruncVal a k (u * x) = quotTruncVal a k x := by
  apply le_antisymm
  · set m := quotTruncVal a k (u * x)
    have hmul := (le_quotTruncVal_iff a m k (u * x)).mp le_rfl
    refine (le_quotTruncVal_iff a m k x).mpr ⟨hmul.1, ?_⟩
    obtain ⟨y, hy⟩ := hmul.2
    obtain ⟨u_inv, hu_inv⟩ := hu.exists_left_inv
    refine ⟨u_inv * y, ?_⟩
    calc x = (u_inv * u) * x := by rw [hu_inv, one_mul]
      _ = u_inv * (u * x) := by ring
      _ = qmk a k ((X - C a) ^ m) * (u_inv * y) := by rw [hy]; ring
  · set m := quotTruncVal a k x
    have hx := (le_quotTruncVal_iff a m k x).mp le_rfl
    refine (le_quotTruncVal_iff a m k (u * x)).mpr ⟨hx.1, ?_⟩
    obtain ⟨y, hy⟩ := hx.2
    refine ⟨u * y, ?_⟩
    calc u * x = u * (qmk a k ((X - C a) ^ m) * y) := by rw [hy]
      _ = qmk a k ((X - C a) ^ m) * (u * y) := by ring

private lemma vecTruncVal_unit_smul {F : Type*} [Field F] {ℓ : ℕ} (hℓ : 0 < ℓ) (a : F) (k : ℕ)
    (u : F[X] ⧸ Ideal.span {(X - C a) ^ k}) (hu : IsUnit u)
    (v : Fin ℓ → F[X] ⧸ Ideal.span {(X - C a) ^ k}) :
    vecTruncVal hℓ a k (fun i ↦ u * v i) = vecTruncVal hℓ a k v := by
  apply le_antisymm
  · rw [le_vecTruncVal_iff]; intro i
    rw [← quotTruncVal_unit_mul a k hu]
    exact vecTruncVal_le_quotTruncVal hℓ a k _ i
  · rw [le_vecTruncVal_iff]; intro i
    rw [quotTruncVal_unit_mul a k hu]
    exact vecTruncVal_le_quotTruncVal hℓ a k _ i

private lemma degree_add_lt_of_lt {a b : WithBot ℕ} {m n : ℕ}
    (ha : a < (m : WithBot ℕ)) (hb : b < (n : WithBot ℕ)) :
    a + b < ((m + n - 1 : ℕ) : WithBot ℕ) := by
  cases a with
  | bot => simp
  | coe a₀ => cases b with
    | bot => simp
    | coe b₀ =>
      change (a₀ : WithBot ℕ) < (m : WithBot ℕ) at ha
      change (b₀ : WithBot ℕ) < (n : WithBot ℕ) at hb
      change ((a₀ + b₀ : ℕ) : WithBot ℕ) < ((m + n - 1 : ℕ) : WithBot ℕ)
      rw [Nat.cast_lt] at ha hb ⊢
      omega

end Helpers

/-! ### 1. Relative Error Matrix, Error Locator, Truth Locator, and Distance -/

section RelErrorAndDistance

variable {F ι : Type*} [Field F]

/-- Column `j` of the relative error matrix for two raw multi-precision words `R₁, R₂`:
`(X - α_j) ^ v_{1,j} * r_{2,j} - (X - α_j) ^ v_{2,j} * r_{1,j} mod (X - α_j) ^ λ_j`. -/
def poleRawRelErrorCol (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R₁ R₂ : PoleRawWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j} :=
  Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
      ((X - C (α j)) ^ (R₁ j).1.1) * (R₂ j).2 i -
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
      ((X - C (α j)) ^ (R₂ j).1.1) * (R₁ j).2 i

/-- Definitional expansion of `poleRawRelErrorCol`. -/
theorem poleRawRelErrorCol_def (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R₁ R₂ : PoleRawWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    poleRawRelErrorCol α lam R₁ R₂ j i =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
          ((X - C (α j)) ^ (R₁ j).1.1) * (R₂ j).2 i -
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
          ((X - C (α j)) ^ (R₂ j).1.1) * (R₁ j).2 i := by
  rfl

/-- The relative error column of a raw word with itself vanishes. -/
@[simp]
theorem poleRawRelErrorCol_self (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    poleRawRelErrorCol α lam R R j i = 0 := by
  simp [poleRawRelErrorCol_def]

/-- Antisymmetry of `poleRawRelErrorCol`. -/
theorem poleRawRelErrorCol_comm (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R₁ R₂ : PoleRawWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    poleRawRelErrorCol α lam R₁ R₂ j i = -poleRawRelErrorCol α lam R₂ R₁ j i := by
  simp [poleRawRelErrorCol_def, neg_sub]

/-- Relative error matrix `E_{w₁, w₂}` in `SrfWord F α lam ℓ` obtained by evaluating
`poleRawRelErrorCol` on canonical reduced representatives `PoleWord.rep w₁, PoleWord.rep w₂`. -/
def poleRelErrorCol (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (w₁ w₂ : PoleWord F α lam ℓ) : SrfWord F α lam ℓ :=
  fun j i ↦ poleRawRelErrorCol α lam (PoleWord.rep w₁) (PoleWord.rep w₂) j i

/-- Definitional expansion of `poleRelErrorCol`. -/
theorem poleRelErrorCol_def (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (w₁ w₂ : PoleWord F α lam ℓ) :
    poleRelErrorCol α lam w₁ w₂ =
      fun j i ↦ poleRawRelErrorCol α lam (PoleWord.rep w₁) (PoleWord.rep w₂) j i := by
  rfl

/-- Coordinatewise evaluation of `poleRelErrorCol`. -/
@[simp, grind =]
theorem poleRelErrorCol_apply (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (w₁ w₂ : PoleWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    poleRelErrorCol α lam w₁ w₂ j i =
      poleRawRelErrorCol α lam (PoleWord.rep w₁) (PoleWord.rep w₂) j i := by
  rfl

/-- The relative error matrix of a word with itself is zero. -/
@[simp]
theorem poleRelErrorCol_self (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (w : PoleWord F α lam ℓ) : poleRelErrorCol α lam w w = 0 := by
  ext j i; simp [poleRelErrorCol_apply]

/-- Antisymmetry of `poleRelErrorCol`. -/
theorem poleRelErrorCol_comm (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (w₁ w₂ : PoleWord F α lam ℓ) :
    poleRelErrorCol α lam w₁ w₂ = -poleRelErrorCol α lam w₂ w₁ := by
  ext j i; exact poleRawRelErrorCol_comm α lam (PoleWord.rep w₁) (PoleWord.rep w₂) j i

/-- Consistency of the relative error matrix with equivalence in `PoleWord`:
`poleRelErrorCol α lam w₁ w₂ = 0 ↔ w₁ = w₂`. -/
@[simp]
theorem poleRelErrorCol_eq_zero_iff (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (w₁ w₂ : PoleWord F α lam ℓ) :
    poleRelErrorCol α lam w₁ w₂ = 0 ↔ w₁ = w₂ := by
  have heq : poleRelErrorCol α lam w₁ w₂ = 0 ↔
      PoleEquiv α lam (PoleWord.rep w₁) (PoleWord.rep w₂) := by
    simp only [funext_iff, Pi.zero_apply, poleRelErrorCol_apply, poleRawRelErrorCol_def,
      sub_eq_zero, poleEquiv_def]
    exact forall_congr' fun j ↦ forall_congr' fun i ↦ eq_comm
  refine heq.trans ?_
  rw [← mk_eq_mk_iff_of_isReducedPoleRaw α lam (isReducedPoleRaw_rep w₁) (isReducedPoleRaw_rep w₂),
    mk_rep, mk_rep]

private lemma vecTruncVal_poleRawRelErrorCol_of_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) {R₁ R₂ : PoleRawWord F α lam ℓ} (h₂ : IsReducedPoleRaw α lam R₂) (j : ι)
    (hlt : (R₁ j).1.1 < (R₂ j).1.1) :
    vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₁ R₂ j) = (R₁ j).1.1 := by
  have hv₁ : (R₁ j).1.1 ≤ lam j := (R₁ j).1.2
  have hv₂ : (R₂ j).1.1 ≤ lam j := (R₂ j).1.2
  obtain ⟨i₀, hi₀⟩ := (isReducedPoleRaw_def α lam R₂).mp h₂ j (by omega)
  apply le_antisymm
  · have hle := vecTruncVal_le_quotTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₁ R₂ j) i₀
    have hq : quotTruncVal (α j) (lam j) (poleRawRelErrorCol α lam R₁ R₂ j i₀) = (R₁ j).1.1 := by
      simpa only [poleRawRelErrorCol_def] using
        quotTruncVal_pow_mul_sub_pow_mul (α j) hlt hv₂ ((R₁ j).2 i₀) ((R₂ j).2 i₀) hi₀
    exact hq ▸ hle
  · rw [le_vecTruncVal_iff]; intro i
    rw [poleRawRelErrorCol_def, qmk_pow_mul_sub_pow_mul (α j) hlt.le, quotTruncVal_mk,
      truncVal_X_sub_C_pow_mul]
    exact le_min (Nat.le_add_right _ _) (by omega)

private lemma vecTruncVal_poleRawRelErrorCol_congr_left {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) {R₁ R₁' R₂ : PoleRawWord F α lam ℓ}
    (h₁ : IsReducedPoleRaw α lam R₁) (h₁' : IsReducedPoleRaw α lam R₁')
    (heq₁ : (⟦R₁⟧ : PoleWord F α lam ℓ) = ⟦R₁'⟧) (j : ι) :
    vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₁ R₂ j) =
      vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₁' R₂ j) := by
  have hpe : PoleEquiv α lam R₁ R₁' := (mk_eq_mk_iff_of_isReducedPoleRaw α lam h₁ h₁').mp heq₁
  obtain ⟨hv_eq, hi⟩ := (poleEquiv_iff_coord_of_isReducedPoleRaw α lam h₁ h₁').mp hpe j
  have hv_val : (R₁ j).1.1 = (R₁' j).1.1 := congrArg Subtype.val hv_eq
  by_cases hle : (R₁ j).1.1 ≤ (R₂ j).1.1
  · have hcol : poleRawRelErrorCol α lam R₁ R₂ j = poleRawRelErrorCol α lam R₁' R₂ j := by
      funext i; rw [poleRawRelErrorCol_def, poleRawRelErrorCol_def, ← hv_val]
      have hdiff : qmk (α j) (lam j) ((X - C (α j)) ^ (R₂ j).1.1) *
          ((R₁ j).2 i - (R₁' j).2 i) = 0 := by
        have hpow : (X - C (α j)) ^ (R₂ j).1.1 =
            (X - C (α j)) ^ ((R₂ j).1.1 - (R₁ j).1.1) * (X - C (α j)) ^ (R₁ j).1.1 := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow, map_mul, mul_assoc, hi i, mul_zero]
      rw [mul_sub, sub_eq_zero] at hdiff
      rw [hdiff]
    rw [hcol]
  · have hlt : (R₂ j).1.1 < (R₁ j).1.1 := Nat.lt_of_not_le hle
    have hlt' : (R₂ j).1.1 < (R₁' j).1.1 := hv_val ▸ hlt
    have hl := vecTruncVal_poleRawRelErrorCol_of_lt hℓ α lam h₁ j hlt
    have hr := vecTruncVal_poleRawRelErrorCol_of_lt hℓ α lam h₁' j hlt'
    have hflip : ∀ R : PoleRawWord F α lam ℓ,
        vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R R₂ j) =
          vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₂ R j) := fun R ↦ by
      have hneg : poleRawRelErrorCol α lam R R₂ j = -poleRawRelErrorCol α lam R₂ R j := by
        funext i; exact poleRawRelErrorCol_comm α lam R R₂ j i
      rw [hneg, vecTruncVal_neg]
    rw [hflip R₁, hl, hflip R₁', hr]

/-- Independence of the valuation of `poleRawRelErrorCol` on reduced representatives:
for any reduced `R₁, R₁', R₂, R₂'` with `⟦R₁⟧ = ⟦R₁'⟧` and `⟦R₂⟧ = ⟦R₂'⟧`, the truncated valuations
of `poleRawRelErrorCol α lam R₁ R₂ j` and `poleRawRelErrorCol α lam R₁' R₂' j` coincide. -/
theorem vecTruncVal_poleRawRelErrorCol_congr {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) {R₁ R₁' R₂ R₂' : PoleRawWord F α lam ℓ}
    (h₁ : IsReducedPoleRaw α lam R₁) (h₁' : IsReducedPoleRaw α lam R₁')
    (h₂ : IsReducedPoleRaw α lam R₂) (h₂' : IsReducedPoleRaw α lam R₂')
    (heq₁ : (⟦R₁⟧ : PoleWord F α lam ℓ) = ⟦R₁'⟧)
    (heq₂ : (⟦R₂⟧ : PoleWord F α lam ℓ) = ⟦R₂'⟧) (j : ι) :
    vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₁ R₂ j) =
      vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₁' R₂' j) := by
  have hL := vecTruncVal_poleRawRelErrorCol_congr_left hℓ α lam h₁ h₁' heq₁ (R₂ := R₂) j
  have hflip : ∀ A B : PoleRawWord F α lam ℓ,
      vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam A B j) =
        vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam B A j) := fun A B ↦ by
    have hneg : poleRawRelErrorCol α lam A B j = -poleRawRelErrorCol α lam B A j := by
      funext i; exact poleRawRelErrorCol_comm α lam A B j i
    rw [hneg, vecTruncVal_neg]
  have hR := vecTruncVal_poleRawRelErrorCol_congr_left hℓ α lam h₂ h₂' heq₂ (R₂ := R₁') j
  rw [hL, hflip R₁' R₂, hR, hflip R₂' R₁']

/-- Minimal relative error valuation `μ_j = ν_{α_j}(e_j)` at evaluation index `j`. -/
def poleErrorVal {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) (j : ι) : ℕ :=
  vecTruncVal hℓ (α j) (lam j) (poleRelErrorCol α lam w₁ w₂ j)

/-- Definitional expansion of `poleErrorVal`. -/
theorem poleErrorVal_def {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) (j : ι) :
    poleErrorVal hℓ α lam w₁ w₂ j =
      vecTruncVal hℓ (α j) (lam j) (poleRelErrorCol α lam w₁ w₂ j) := by
  rfl

/-- Equivalence between `poleErrorVal` and `srfErrorVal` of `poleRelErrorCol` against `0`. -/
theorem poleErrorVal_eq_srfErrorVal {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) (j : ι) :
    poleErrorVal hℓ α lam w₁ w₂ j = srfErrorVal hℓ α lam (poleRelErrorCol α lam w₁ w₂) 0 j := by
  rw [poleErrorVal_def, srfErrorVal_def]
  congr 1; funext i; simp

/-- Computing `poleErrorVal` from any reduced representatives `R₁, R₂`. -/
theorem poleErrorVal_mk_of_isReducedPoleRaw {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    {R₁ R₂ : PoleRawWord F α lam ℓ}
    (h₁ : IsReducedPoleRaw α lam R₁) (h₂ : IsReducedPoleRaw α lam R₂) (j : ι) :
    poleErrorVal hℓ α lam ⟦R₁⟧ ⟦R₂⟧ j =
      vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₁ R₂ j) := by
  rw [poleErrorVal_def, poleRelErrorCol_def]
  exact vecTruncVal_poleRawRelErrorCol_congr hℓ α lam (isReducedPoleRaw_rep ⟦R₁⟧) h₁
    (isReducedPoleRaw_rep ⟦R₂⟧) h₂ (mk_rep ⟦R₁⟧) (mk_rep ⟦R₂⟧) j

/-- At identical words, `poleErrorVal hℓ α lam w w j = lam j`. -/
@[simp, grind =]
theorem poleErrorVal_self {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (w : PoleWord F α lam ℓ) (j : ι) : poleErrorVal hℓ α lam w w j = lam j := by
  simp [poleErrorVal_def]

/-- Symmetry of `poleErrorVal`. -/
theorem poleErrorVal_comm {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) (j : ι) :
    poleErrorVal hℓ α lam w₁ w₂ j = poleErrorVal hℓ α lam w₂ w₁ j := by
  rw [poleErrorVal_def, poleRelErrorCol_comm, Pi.neg_apply, vecTruncVal_neg, poleErrorVal_def]

/-- `poleErrorVal hℓ α lam w₁ w₂ j` never exceeds `lam j`. -/
theorem poleErrorVal_le {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) (j : ι) : poleErrorVal hℓ α lam w₁ w₂ j ≤ lam j :=
  vecTruncVal_le hℓ (α j) (lam j) _

/-- `poleErrorVal hℓ α lam w₁ w₂ j = lam j` if and only if `poleRelErrorCol α lam w₁ w₂ j = 0`. -/
theorem poleErrorVal_eq_lam_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) (j : ι) :
    poleErrorVal hℓ α lam w₁ w₂ j = lam j ↔ poleRelErrorCol α lam w₁ w₂ j = 0 :=
  vecTruncVal_eq_self_iff hℓ (α j) (lam j) _

/-- Lower bound characterization of `poleErrorVal` across row coordinates `i : Fin ℓ`. -/
theorem le_poleErrorVal_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) (j : ι) (k : ℕ) :
    k ≤ poleErrorVal hℓ α lam w₁ w₂ j ↔
      ∀ i : Fin ℓ, k ≤ quotTruncVal (α j) (lam j) (poleRelErrorCol α lam w₁ w₂ j i) :=
  le_vecTruncVal_iff hℓ (α j) k (lam j) _

section PoleLocatorMetric

variable [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)

/-- Relative error locator polynomial `Λ_{w₁, w₂} = ∏ j : ι, (X - C (α j)) ^ (lam j - μ_j)`. -/
def poleErrorLocator (w₁ w₂ : PoleWord F α lam ℓ) : F[X] :=
  ∏ j : ι, (X - C (α j)) ^ (lam j - poleErrorVal hℓ α lam w₁ w₂ j)

/-- Definitional expansion of `poleErrorLocator`. -/
theorem poleErrorLocator_def (w₁ w₂ : PoleWord F α lam ℓ) :
    poleErrorLocator hℓ α lam w₁ w₂ =
      ∏ j : ι, (X - C (α j)) ^ (lam j - poleErrorVal hℓ α lam w₁ w₂ j) := by rfl

/-- `poleErrorLocator` of a word with itself is `1`. -/
@[simp]
theorem poleErrorLocator_self (w : PoleWord F α lam ℓ) :
    poleErrorLocator hℓ α lam w w = 1 := by simp [poleErrorLocator_def]

/-- Symmetry of `poleErrorLocator`. -/
theorem poleErrorLocator_comm (w₁ w₂ : PoleWord F α lam ℓ) :
    poleErrorLocator hℓ α lam w₁ w₂ = poleErrorLocator hℓ α lam w₂ w₁ := by
  simp only [poleErrorLocator_def, poleErrorVal_comm hℓ α lam w₁ w₂]

/-- `poleErrorLocator hℓ α lam w₁ w₂` is monic. -/
theorem monic_poleErrorLocator (w₁ w₂ : PoleWord F α lam ℓ) :
    (poleErrorLocator hℓ α lam w₁ w₂).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _

/-- `poleErrorLocator hℓ α lam w₁ w₂` is nonzero. -/
theorem ne_zero_poleErrorLocator (w₁ w₂ : PoleWord F α lam ℓ) :
    poleErrorLocator hℓ α lam w₁ w₂ ≠ 0 := (monic_poleErrorLocator hℓ α lam w₁ w₂).ne_zero

/-- `poleErrorLocator hℓ α lam w₁ w₂` divides `nodalModulus α lam`. -/
theorem poleErrorLocator_dvd_nodal (w₁ w₂ : PoleWord F α lam ℓ) :
    poleErrorLocator hℓ α lam w₁ w₂ ∣ nodalModulus α lam :=
  Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow _ (Nat.sub_le (lam j) _)

/-- Complementary truth locator `Y_{w₁, w₂} = ∏ j : ι, (X - C (α j)) ^ μ_j`. -/
def poleTruthLocator (w₁ w₂ : PoleWord F α lam ℓ) : F[X] :=
  ∏ j : ι, (X - C (α j)) ^ poleErrorVal hℓ α lam w₁ w₂ j

/-- Definitional expansion of `poleTruthLocator`. -/
theorem poleTruthLocator_def (w₁ w₂ : PoleWord F α lam ℓ) :
    poleTruthLocator hℓ α lam w₁ w₂ =
      ∏ j : ι, (X - C (α j)) ^ poleErrorVal hℓ α lam w₁ w₂ j := by rfl

/-- Symmetry of `poleTruthLocator`. -/
theorem poleTruthLocator_comm (w₁ w₂ : PoleWord F α lam ℓ) :
    poleTruthLocator hℓ α lam w₁ w₂ = poleTruthLocator hℓ α lam w₂ w₁ := by
  simp only [poleTruthLocator_def, poleErrorVal_comm hℓ α lam w₁ w₂]

/-- `poleTruthLocator hℓ α lam w₁ w₂` is monic. -/
theorem monic_poleTruthLocator (w₁ w₂ : PoleWord F α lam ℓ) :
    (poleTruthLocator hℓ α lam w₁ w₂).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _

/-- `poleTruthLocator hℓ α lam w₁ w₂` is nonzero. -/
theorem ne_zero_poleTruthLocator (w₁ w₂ : PoleWord F α lam ℓ) :
    poleTruthLocator hℓ α lam w₁ w₂ ≠ 0 := (monic_poleTruthLocator hℓ α lam w₁ w₂).ne_zero

/-- The product of `poleErrorLocator` and `poleTruthLocator` equals `nodalModulus α lam`. -/
theorem poleErrorLocator_mul_poleTruthLocator (w₁ w₂ : PoleWord F α lam ℓ) :
    poleErrorLocator hℓ α lam w₁ w₂ * poleTruthLocator hℓ α lam w₁ w₂ = nodalModulus α lam := by
  rw [poleErrorLocator_def, poleTruthLocator_def, nodalModulus_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [← pow_add, Nat.sub_add_cancel (poleErrorVal_le hℓ α lam w₁ w₂ j)]

/-- Degree of `poleTruthLocator`. -/
theorem natDegree_poleTruthLocator (w₁ w₂ : PoleWord F α lam ℓ) :
    (poleTruthLocator hℓ α lam w₁ w₂).natDegree = ∑ j : ι, poleErrorVal hℓ α lam w₁ w₂ j :=
  natDegree_prod_X_sub_C_pow α _

/-- Relative distance `d(w₁, w₂) = ∂(Λ_{w₁, w₂})` in `PoleWord`. -/
def poleDist (w₁ w₂ : PoleWord F α lam ℓ) : ℕ :=
  (poleErrorLocator hℓ α lam w₁ w₂).natDegree

/-- Definitional expansion of `poleDist`. -/
theorem poleDist_def (w₁ w₂ : PoleWord F α lam ℓ) :
    poleDist hℓ α lam w₁ w₂ = (poleErrorLocator hℓ α lam w₁ w₂).natDegree := by rfl

/-- Sum formula `poleDist hℓ α lam w₁ w₂ = ∑ j : ι, (lam j - poleErrorVal hℓ α lam w₁ w₂ j)`. -/
theorem poleDist_eq_sum (w₁ w₂ : PoleWord F α lam ℓ) :
    poleDist hℓ α lam w₁ w₂ = ∑ j : ι, (lam j - poleErrorVal hℓ α lam w₁ w₂ j) :=
  natDegree_prod_X_sub_C_pow α _

/-- Distance formula on reduced representatives. -/
theorem poleDist_mk_of_isReducedPoleRaw {R₁ R₂ : PoleRawWord F α lam ℓ}
    (h₁ : IsReducedPoleRaw α lam R₁) (h₂ : IsReducedPoleRaw α lam R₂) :
    poleDist hℓ α lam ⟦R₁⟧ ⟦R₂⟧ =
      ∑ j : ι, (lam j - vecTruncVal hℓ (α j) (lam j) (poleRawRelErrorCol α lam R₁ R₂ j)) := by
  rw [poleDist_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [poleErrorVal_mk_of_isReducedPoleRaw hℓ α lam h₁ h₂ j]

/-- Distance from a word to itself is zero. -/
@[simp]
theorem poleDist_self (w : PoleWord F α lam ℓ) : poleDist hℓ α lam w w = 0 := by simp [poleDist_def]

/-- Symmetry of `poleDist`. -/
theorem poleDist_comm (w₁ w₂ : PoleWord F α lam ℓ) :
    poleDist hℓ α lam w₁ w₂ = poleDist hℓ α lam w₂ w₁ := by
  rw [poleDist_def, poleErrorLocator_comm, poleDist_def]

/-- `poleDist hℓ α lam w₁ w₂ = 0` holds if and only if `w₁ = w₂`. -/
@[simp]
theorem poleDist_eq_zero_iff (w₁ w₂ : PoleWord F α lam ℓ) :
    poleDist hℓ α lam w₁ w₂ = 0 ↔ w₁ = w₂ := by
  rw [poleDist_eq_sum, Finset.sum_eq_zero_iff, ← poleRelErrorCol_eq_zero_iff α lam w₁ w₂,
    funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hle := poleErrorVal_le hℓ α lam w₁ w₂ j
  simp only [Finset.mem_univ, forall_true_left, Pi.zero_apply]
  rw [← poleErrorVal_eq_lam_iff hℓ α lam w₁ w₂ j]; omega

/-- `poleDist` and `natDegree poleTruthLocator` sum to `∑ j : ι, lam j`. -/
theorem poleDist_add_natDegree_poleTruthLocator (w₁ w₂ : PoleWord F α lam ℓ) :
    poleDist hℓ α lam w₁ w₂ + (poleTruthLocator hℓ α lam w₁ w₂).natDegree = ∑ j : ι, lam j := by
  rw [poleDist_eq_sum, natDegree_poleTruthLocator, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (poleErrorVal_le hℓ α lam w₁ w₂ j)

end PoleLocatorMetric

end RelErrorAndDistance

/-! ### 2. Error Support Partition -/

section ErrorSupportPartition

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Error support `ξ = {j : ι | poleRelErrorCol α lam w₁ w₂ j ≠ 0}` of two words in `PoleWord`. -/
def poleErrorSupport (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ poleRelErrorCol α lam w₁ w₂ j ≠ 0

/-- Definitional expansion of `poleErrorSupport`. -/
theorem poleErrorSupport_def (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) :
    poleErrorSupport α lam ℓ w₁ w₂ = by
      classical exact Finset.univ.filter fun j ↦ poleRelErrorCol α lam w₁ w₂ j ≠ 0 := by
  rfl

/-- Membership characterization for `poleErrorSupport`. -/
@[simp, grind =]
theorem mem_poleErrorSupport_iff {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {w₁ w₂ : PoleWord F α lam ℓ} {j : ι} :
    j ∈ poleErrorSupport α lam ℓ w₁ w₂ ↔ poleRelErrorCol α lam w₁ w₂ j ≠ 0 := by
  classical simp [poleErrorSupport]

/-- Valuation error support `ξ_v = {j : ι | v_{1,j} ≠ v_{2,j}}` on canonical reduced
representatives. -/
def poleValErrorSupport (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ (PoleWord.rep w₁ j).1.1 ≠ (PoleWord.rep w₂ j).1.1

/-- Definitional expansion of `poleValErrorSupport`. -/
theorem poleValErrorSupport_def (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) :
    poleValErrorSupport α lam ℓ w₁ w₂ = by
      classical exact Finset.univ.filter fun j ↦
        (PoleWord.rep w₁ j).1.1 ≠ (PoleWord.rep w₂ j).1.1 := by
  rfl

/-- Membership characterization for `poleValErrorSupport`. -/
@[simp, grind =]
theorem mem_poleValErrorSupport_iff {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {w₁ w₂ : PoleWord F α lam ℓ} {j : ι} :
    j ∈ poleValErrorSupport α lam ℓ w₁ w₂ ↔
      (PoleWord.rep w₁ j).1.1 ≠ (PoleWord.rep w₂ j).1.1 := by
  classical simp [poleValErrorSupport]

/-- Evaluation error support `ξ_e = {j : ι | v_{1,j} = v_{2,j} ∧ r₁_j ≠ r₂_j mod
(X - α_j) ^ (λ_j - v_{1,j})}` on canonical reduced representatives. -/
def poleEvalErrorSupport (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦
    (PoleWord.rep w₁ j).1.1 = (PoleWord.rep w₂ j).1.1 ∧
      ∃ i : Fin ℓ,
        Ideal.Quotient.factor
          (Ideal.span_singleton_le_span_singleton.mpr
            (pow_dvd_pow (X - C (α j)) (Nat.sub_le (lam j) (PoleWord.rep w₁ j).1.1)))
          ((PoleWord.rep w₁ j).2 i) ≠
        Ideal.Quotient.factor
          (Ideal.span_singleton_le_span_singleton.mpr
            (pow_dvd_pow (X - C (α j)) (Nat.sub_le (lam j) (PoleWord.rep w₁ j).1.1)))
          ((PoleWord.rep w₂ j).2 i)

/-- Membership characterization for `poleEvalErrorSupport`. -/
@[simp, grind =]
theorem mem_poleEvalErrorSupport_iff {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {w₁ w₂ : PoleWord F α lam ℓ} {j : ι} :
    j ∈ poleEvalErrorSupport α lam ℓ w₁ w₂ ↔
      (PoleWord.rep w₁ j).1.1 = (PoleWord.rep w₂ j).1.1 ∧
        ∃ i : Fin ℓ,
          Ideal.Quotient.factor
            (Ideal.span_singleton_le_span_singleton.mpr
              (pow_dvd_pow (X - C (α j)) (Nat.sub_le (lam j) (PoleWord.rep w₁ j).1.1)))
            ((PoleWord.rep w₁ j).2 i) ≠
          Ideal.Quotient.factor
            (Ideal.span_singleton_le_span_singleton.mpr
              (pow_dvd_pow (X - C (α j)) (Nat.sub_le (lam j) (PoleWord.rep w₁ j).1.1)))
            ((PoleWord.rep w₂ j).2 i) := by
  classical simp [poleEvalErrorSupport]

omit [Fintype ι] in
private lemma factor_eq_iff_pow_mul_sub_eq_zero
    (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R₁ R₂ : PoleRawWord F α lam ℓ) {j : ι} (hv : (R₁ j).1.1 = (R₂ j).1.1) (i : Fin ℓ) :
    Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr
          (pow_dvd_pow (X - C (α j)) (Nat.sub_le (lam j) (R₁ j).1.1))) ((R₁ j).2 i) =
      Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr
          (pow_dvd_pow (X - C (α j)) (Nat.sub_le (lam j) (R₁ j).1.1))) ((R₂ j).2 i) ↔
      poleRawRelErrorCol α lam R₁ R₂ j i = 0 := by
  obtain ⟨p₁, hp₁⟩ := Ideal.Quotient.mk_surjective ((R₁ j).2 i)
  obtain ⟨p₂, hp₂⟩ := Ideal.Quotient.mk_surjective ((R₂ j).2 i)
  rw [poleRawRelErrorCol_def, ← hv, ← hp₁, ← hp₂, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, ← mul_sub, Ideal.Quotient.eq,
    ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  have hpow : (X - C (α j)) ^ lam j =
      (X - C (α j)) ^ (R₁ j).1.1 * (X - C (α j)) ^ (lam j - (R₁ j).1.1) := by
    rw [← pow_add, Nat.add_sub_cancel' (R₁ j).1.2]
  conv_rhs =>
    lhs
    rw [hpow]
  rw [mul_dvd_mul_iff_left ((monic_X_sub_C (α j)).pow _).ne_zero]
  exact ⟨fun h ↦ dvd_sub_comm.mp h, fun h ↦ dvd_sub_comm.mp h⟩

/-- Characterization of `poleEvalErrorSupport` in terms of `poleRelErrorCol`. -/
theorem mem_poleEvalErrorSupport_iff_relErrorCol {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {w₁ w₂ : PoleWord F α lam ℓ} {j : ι} :
    j ∈ poleEvalErrorSupport α lam ℓ w₁ w₂ ↔
      (PoleWord.rep w₁ j).1.1 = (PoleWord.rep w₂ j).1.1 ∧
        poleRelErrorCol α lam w₁ w₂ j ≠ 0 := by
  rw [mem_poleEvalErrorSupport_iff]
  refine and_congr_right fun hv ↦ ?_
  simp only [ne_eq, funext_iff, Pi.zero_apply, poleRelErrorCol_apply]
  push Not
  exact exists_congr fun i ↦
    not_congr (factor_eq_iff_pow_mul_sub_eq_zero α lam (PoleWord.rep w₁) (PoleWord.rep w₂) hv i)

/-- `poleValErrorSupport` and `poleEvalErrorSupport` are disjoint. -/
theorem disjoint_poleValErrorSupport_poleEvalErrorSupport (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) :
    Disjoint (poleValErrorSupport α lam ℓ w₁ w₂) (poleEvalErrorSupport α lam ℓ w₁ w₂) := by
  rw [Finset.disjoint_left]
  intro j hv he
  rw [mem_poleValErrorSupport_iff] at hv
  rw [mem_poleEvalErrorSupport_iff] at he
  exact hv he.1

/-- The error support partitions into valuation errors and evaluation errors:
`poleErrorSupport α lam ℓ w₁ w₂ =
  poleValErrorSupport α lam ℓ w₁ w₂ ∪ poleEvalErrorSupport α lam ℓ w₁ w₂`. -/
theorem poleErrorSupport_eq_union [DecidableEq ι] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (w₁ w₂ : PoleWord F α lam ℓ) :
    poleErrorSupport α lam ℓ w₁ w₂ =
      poleValErrorSupport α lam ℓ w₁ w₂ ∪ poleEvalErrorSupport α lam ℓ w₁ w₂ := by
  ext j
  simp only [mem_poleErrorSupport_iff, Finset.mem_union, mem_poleValErrorSupport_iff,
    mem_poleEvalErrorSupport_iff_relErrorCol]
  constructor
  · intro hne
    by_cases hv : (PoleWord.rep w₁ j).1.1 = (PoleWord.rep w₂ j).1.1
    · exact Or.inr ⟨hv, hne⟩
    · exact Or.inl hv
  · rintro (hv | ⟨_, hne⟩)
    · intro hzero
      rcases lt_trichotomy (PoleWord.rep w₁ j).1.1 (PoleWord.rep w₂ j).1.1 with hlt | heq | hgt
      · have hv₂ := (PoleWord.rep w₂ j).1.2
        obtain ⟨i₀, hi₀⟩ :=
          (isReducedPoleRaw_def α lam _).mp (isReducedPoleRaw_rep w₂) j (by omega)
        have hval := quotTruncVal_pow_mul_sub_pow_mul (α j) hlt hv₂
          ((PoleWord.rep w₁ j).2 i₀) ((PoleWord.rep w₂ j).2 i₀) hi₀
        have hz : poleRawRelErrorCol α lam (PoleWord.rep w₁) (PoleWord.rep w₂) j i₀ = 0 :=
          congrFun hzero i₀
        rw [poleRawRelErrorCol_def] at hz
        rw [hz, quotTruncVal_zero] at hval
        omega
      · exact hv heq
      · have hv₁ := (PoleWord.rep w₁ j).1.2
        obtain ⟨i₀, hi₀⟩ :=
          (isReducedPoleRaw_def α lam _).mp (isReducedPoleRaw_rep w₁) j (by omega)
        have hval := quotTruncVal_pow_mul_sub_pow_mul (α j) hgt hv₁
          ((PoleWord.rep w₂ j).2 i₀) ((PoleWord.rep w₁ j).2 i₀) hi₀
        have hz : poleRawRelErrorCol α lam (PoleWord.rep w₁) (PoleWord.rep w₂) j i₀ = 0 :=
          congrFun hzero i₀
        have hz' : qmk (α j) (lam j) ((X - C (α j)) ^ (PoleWord.rep w₂ j).1.1) *
              (PoleWord.rep w₁ j).2 i₀ -
            qmk (α j) (lam j) ((X - C (α j)) ^ (PoleWord.rep w₁ j).1.1) *
              (PoleWord.rep w₂ j).2 i₀ = 0 := by
          simpa [poleRawRelErrorCol_def, neg_sub] using congrArg Neg.neg hz
        rw [hz', quotTruncVal_zero] at hval
        omega
    · exact hne

end ErrorSupportPartition

/-! ### 3. Shifted Error Rewriting and Valuation Case Analysis -/

section ShiftedErrorRewriting

variable {F ι : Type*} [Field F]

/-- Shifted error column `ẽ_j = (X - α_j) ^ v_j * f - g * r_j mod (X - α_j) ^ λ_j` around a
rational tuple `(f, g)` for raw received word `R`. -/
def poleShiftedErrorCol (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (f : Fin ℓ → F[X]) (g : F[X]) (j : ι) (i : Fin ℓ) :
    F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j} :=
  Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) ((X - C (α j)) ^ (R j).1.1 * f i) -
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g * (R j).2 i

/-- Definitional expansion of `poleShiftedErrorCol`. -/
theorem poleShiftedErrorCol_def (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (f : Fin ℓ → F[X]) (g : F[X]) (j : ι) (i : Fin ℓ) :
    poleShiftedErrorCol α lam R f g j i =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) ((X - C (α j)) ^ (R j).1.1 * f i) -
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g * (R j).2 i := by
  rfl

/-- Shifted error rewriting identity: when `g ≠ 0` and `truncVal (α j) (lam j) g ≤ (R j).1.1`,
multiplying `poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j i` by the unit
`g / (X - C (α j)) ^ g.rootMultiplicity (α j)` yields `poleShiftedErrorCol α lam R f g j i`. -/
theorem poleShiftedErrorCol_eq_gStar_mul_relError (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (f : Fin ℓ → F[X]) {g : F[X]} (hg : g ≠ 0) (j : ι)
    (hv : truncVal (α j) (lam j) g ≤ (R j).1.1) (i : Fin ℓ) :
    poleShiftedErrorCol α lam R f g j i =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
          (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) *
        poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j i := by
  let v := truncVal (α j) (lam j) g
  let gStar := g / (X - C (α j)) ^ g.rootMultiplicity (α j)
  have hclear : qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) *
      (qmk (α j) (lam j) gStar * multiPrecLocalEval α lam f g j i -
        qmk (α j) (lam j) (f i)) = 0 := by
    have hpow : (X - C (α j)) ^ (R j).1.1 =
        (X - C (α j)) ^ ((R j).1.1 - v) * (X - C (α j)) ^ v := by
      rw [← pow_add, Nat.sub_add_cancel hv]
    rw [hpow, map_mul, mul_assoc,
      mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam f hg j i, mul_zero]
  have h1 : qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) *
      (qmk (α j) (lam j) gStar * multiPrecLocalEval α lam f g j i) =
      qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) * qmk (α j) (lam j) (f i) := by
    rwa [mul_sub, sub_eq_zero] at hclear
  have h2 : qmk (α j) (lam j) gStar * qmk (α j) (lam j) ((X - C (α j)) ^ v) =
      qmk (α j) (lam j) g := by rw [mul_comm]; exact mk_pow_truncVal_mul_div (α j) (lam j) g
  rw [poleShiftedErrorCol_def, poleRawRelErrorCol_def, multiPrecEval_fst, multiPrecEval_snd]
  change qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * f i) -
      qmk (α j) (lam j) g * (R j).2 i =
    qmk (α j) (lam j) gStar *
      (qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) * multiPrecLocalEval α lam f g j i -
        qmk (α j) (lam j) ((X - C (α j)) ^ v) * (R j).2 i)
  rw [mul_sub, ← mul_assoc _ _ ((R j).2 i), h2]; congr 1
  calc qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * f i)
      = qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) * qmk (α j) (lam j) (f i) := map_mul _ _ _
    _ = qmk (α j) (lam j) gStar *
          (qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) *
            multiPrecLocalEval α lam f g j i) := by rw [← h1]; ring

/-- Shifted error congruence when `(R j).1.1 < truncVal (α j) (lam j) g`: multiplying
`poleRawRelErrorCol` by `g / (X - C (α j)) ^ g.rootMultiplicity (α j)` agrees with
`poleShiftedErrorCol` modulo `(X - C (α j)) ^ ((R j).1.1 + lam j - truncVal (α j) (lam j) g)`. -/
theorem poleShiftedErrorCol_modEq_gStar_mul_relError (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (f : Fin ℓ → F[X]) {g : F[X]} (hg : g ≠ 0) (j : ι)
    (hv : (R j).1.1 < truncVal (α j) (lam j) g) (i : Fin ℓ) :
    (X - C (α j)) ^ ((R j).1.1 + lam j - truncVal (α j) (lam j) g) ∣
      quotRem ((X - C (α j)) ^ lam j) (poleShiftedErrorCol α lam R f g j i) -
        quotRem ((X - C (α j)) ^ lam j)
          (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
              (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) *
            poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j i) := by
  let tv := truncVal (α j) (lam j) g
  let gStar := g / (X - C (α j)) ^ g.rootMultiplicity (α j)
  let r₂ := quotRem ((X - C (α j)) ^ lam j) (multiPrecLocalEval α lam f g j i)
  let r₁ := quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)
  have htv_le : tv ≤ lam j := truncVal_le (α j) (lam j) g
  let k := (R j).1.1 + lam j - tv
  have hk_le : k ≤ lam j := by dsimp [k]; omega
  have hclear : (X - C (α j)) ^ lam j ∣
      (X - C (α j)) ^ tv * (gStar * r₂ - f i) := by
    have h0 := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam f hg j i
    rw [← mk_quotRem ((X - C (α j)) ^ lam j) (multiPrecLocalEval α lam f g j i)] at h0
    change qmk (α j) (lam j) ((X - C (α j)) ^ tv * (gStar * r₂ - f i)) = 0 at h0
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hdvd_sub : (X - C (α j)) ^ (lam j - tv) ∣ gStar * r₂ - f i := by
    have hsplit : (X - C (α j)) ^ lam j =
        (X - C (α j)) ^ tv * (X - C (α j)) ^ (lam j - tv) := by
      rw [← pow_add, Nat.add_sub_cancel' htv_le]
    obtain ⟨q, hq⟩ := hclear
    rw [hsplit, mul_assoc] at hq
    exact ⟨q, mul_left_cancel₀ ((monic_X_sub_C (α j)).pow tv).ne_zero hq⟩
  have hk_eq : k = (R j).1.1 + (lam j - tv) := by dsimp [k]; omega
  have hdvd_prod : (X - C (α j)) ^ k ∣
      (X - C (α j)) ^ (R j).1.1 * f i -
        gStar * ((X - C (α j)) ^ (R j).1.1 * r₂) := by
    rw [hk_eq, pow_add]
    have hmul := mul_dvd_mul_left ((X - C (α j)) ^ (R j).1.1) hdvd_sub
    have heq : (X - C (α j)) ^ (R j).1.1 * f i - gStar * ((X - C (α j)) ^ (R j).1.1 * r₂) =
        -((X - C (α j)) ^ (R j).1.1 * (gStar * r₂ - f i)) := by ring
    rw [heq]
    exact dvd_neg.mpr hmul
  have hdvd_g : (X - C (α j)) ^ lam j ∣ gStar * (X - C (α j)) ^ tv - g := by
    have h0 : qmk (α j) (lam j) (gStar * (X - C (α j)) ^ tv - g) = 0 := by
      rw [map_sub, map_mul, mul_comm (qmk (α j) (lam j) gStar), mk_pow_truncVal_mul_div, sub_self]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hcong1 : (X - C (α j)) ^ lam j ∣
      quotRem ((X - C (α j)) ^ lam j) (poleShiftedErrorCol α lam R f g j i) -
        ((X - C (α j)) ^ (R j).1.1 * f i - g * r₁) := by
    refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [map_sub, mk_quotRem, poleShiftedErrorCol_def]
    nth_rw 1 [← mk_quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)]
    change qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * f i) -
        qmk (α j) (lam j) g * qmk (α j) (lam j) r₁ -
      (qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * f i) -
        qmk (α j) (lam j) g * qmk (α j) (lam j) r₁) = 0
    ring
  have hcong2 : (X - C (α j)) ^ lam j ∣
      quotRem ((X - C (α j)) ^ lam j) (qmk (α j) (lam j) gStar *
          poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j i) -
        (gStar * ((X - C (α j)) ^ (R j).1.1 * r₂) - (gStar * (X - C (α j)) ^ tv) * r₁) := by
    refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [map_sub, mk_quotRem, poleRawRelErrorCol_def, multiPrecEval_fst, multiPrecEval_snd]
    nth_rw 1 [← mk_quotRem ((X - C (α j)) ^ lam j) (multiPrecLocalEval α lam f g j i)]
    nth_rw 1 [← mk_quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)]
    change qmk (α j) (lam j) gStar *
        (qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) * qmk (α j) (lam j) r₂ -
          qmk (α j) (lam j) ((X - C (α j)) ^ tv) * qmk (α j) (lam j) r₁) -
      (qmk (α j) (lam j) gStar *
          (qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) * qmk (α j) (lam j) r₂) -
        qmk (α j) (lam j) gStar * qmk (α j) (lam j) ((X - C (α j)) ^ tv) *
          qmk (α j) (lam j) r₁) = 0
    ring
  have hdvd_k_lam : (X - C (α j)) ^ k ∣ (X - C (α j)) ^ lam j := pow_dvd_pow _ hk_le
  have hdiff_id :
      quotRem ((X - C (α j)) ^ lam j) (poleShiftedErrorCol α lam R f g j i) -
        quotRem ((X - C (α j)) ^ lam j)
          (qmk (α j) (lam j) gStar * poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j i) =
      (quotRem ((X - C (α j)) ^ lam j) (poleShiftedErrorCol α lam R f g j i) -
        ((X - C (α j)) ^ (R j).1.1 * f i - g * r₁)) -
      (quotRem ((X - C (α j)) ^ lam j)
          (qmk (α j) (lam j) gStar * poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j i) -
        (gStar * ((X - C (α j)) ^ (R j).1.1 * r₂) - (gStar * (X - C (α j)) ^ tv) * r₁)) +
      ((X - C (α j)) ^ (R j).1.1 * f i - gStar * ((X - C (α j)) ^ (R j).1.1 * r₂)) +
      (gStar * (X - C (α j)) ^ tv - g) * r₁ := by ring
  rw [hdiff_id]
  exact dvd_add (dvd_add (dvd_sub (hdvd_k_lam.trans hcong1) (hdvd_k_lam.trans hcong2)) hdvd_prod)
    (dvd_mul_of_dvd_left (hdvd_k_lam.trans hdvd_g) r₁)

end ShiftedErrorRewriting

/-- **Counterexample to unguarded Remark 4.9** (`main.tex:1827–1843`): over any field `F`, with
`α = (0, 1)`, `lam = (3, 1)` (`L = 4`), `d_f = 2`, `d_g = 3` (`d_f + d_g ≤ L + 1`),
`f = ![X + 1]`, `g = X ^ 2`, and `R = (0, 0)`, all
standing assumptions hold and `(R 0).1.1 < truncVal (α 0) (lam 0) g`, yet
`poleShiftedErrorCol` differs from `gStar * poleRawRelErrorCol` modulo `(X - α₀) ^ (lam 0)`. -/
theorem poleShiftedErrorCol_eq_gStar_mul_relError_counterexample (F : Type*) [Field F] :
    let α : Fin 2 → F := fun j ↦ if j = 0 then 0 else 1
    let lam : Fin 2 → ℕ := fun j ↦ if j = 0 then 3 else 1
    let f : Fin 1 → F[X] := fun _ ↦ X + 1
    let g : F[X] := X ^ 2
    let R : PoleRawWord F α lam 1 := fun _ ↦ (⟨0, Nat.zero_le _⟩, 0)
    Function.Injective α ∧ (∀ i : Fin 1, (f i).degree < (2 : WithBot ℕ)) ∧
      g.degree < (3 : WithBot ℕ) ∧ 2 + 3 ≤ (∑ j : Fin 2, lam j) + 1 ∧
      IsReducedTuple f g ∧ IsReducedPoleRaw α lam R ∧
      (R 0).1.1 < truncVal (α 0) (lam 0) g ∧
      poleShiftedErrorCol α lam R f g 0 0 ≠
        Ideal.Quotient.mk (Ideal.span {(X - C (α 0)) ^ lam 0})
            (g / (X - C (α 0)) ^ g.rootMultiplicity (α 0)) *
          poleRawRelErrorCol α lam R (multiPrecEval α lam 1 f g) 0 0 := by
  intro α lam f g R
  have hα : Function.Injective α := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · simp [α] at hab
    · simp [α] at hab
    · rfl
  have hf_deg : ∀ i : Fin 1, (f i).degree < (2 : WithBot ℕ) := fun _ ↦ by
    dsimp [f]
    rw [← map_one C, degree_X_add_C]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hg_deg : g.degree < (3 : WithBot ℕ) := by
    dsimp [g]; rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide)
  have hL : 2 + 3 ≤ (∑ j : Fin 2, lam j) + 1 := by
    simp [lam, Fin.sum_univ_two]
  have hred : IsReducedTuple f g := by
    rw [isReducedTuple_def]
    refine ⟨pow_ne_zero 2 X_ne_zero, fun p hpg hpf ↦ ?_⟩
    have hpf0 : p ∣ X + 1 := hpf 0
    have hdvd_diff := dvd_sub (dvd_mul_of_dvd_left hpf0 (X - 1)) (hpg : p ∣ X ^ 2)
    have heq1 : (X + 1 : F[X]) * (X - 1) - X ^ 2 = -1 := by ring
    rw [heq1] at hdvd_diff
    exact isUnit_of_dvd_one (dvd_neg.mp hdvd_diff)
  have hR_red : IsReducedPoleRaw α lam R := (isReducedPoleRaw_def α lam R).mpr fun j hj ↦ by
    simp [R] at hj
  have hrm0 : g.rootMultiplicity (α 0) = 2 := by
    simp only [α, g, ↓reduceIte]; rw [← sub_zero X, ← map_zero C, rootMultiplicity_X_sub_C_pow]
  have htv0 : truncVal (α 0) (lam 0) g = 2 := by
    rw [truncVal_of_ne_zero (pow_ne_zero 2 X_ne_zero), hrm0]
    simp only [lam, ↓reduceIte]; decide
  have hlt : (R 0).1.1 < truncVal (α 0) (lam 0) g := by
    rw [htv0]; simp [R]
  have hgStar : g / (X - C (α 0)) ^ g.rootMultiplicity (α 0) = 1 := by
    rw [hrm0]
    simp only [α, g, ↓reduceIte, map_zero, sub_zero]
    exact EuclideanDomain.div_self (pow_ne_zero 2 (X_ne_zero (R := F)))
  have hloc : multiPrecLocalEval α lam f g 0 0 = qmk (α 0) (lam 0) 1 := by
    have hα0 : α 0 = 0 := rfl
    have hlam0 : lam 0 = 3 := rfl
    have hg1 : g / (X - C (α 0)) ^ 2 = 1 := by simpa only [hrm0] using hgStar
    rw [multiPrecLocalEval_def, hrm0]
    dsimp only
    rw [hg1, ite_eq_right (by rw [hlam0]; decide), map_one, Ring.inverse_one, mul_one,
      quotRem_mk]
    have hmod : f 0 % (X - C (α 0)) ^ (lam 0 - 2) = 1 := by
      rw [hα0, hlam0, show (3 - 2 : ℕ) = 1 by decide, pow_one, map_zero, sub_zero]
      dsimp [f]
      have hdiv := EuclideanDomain.div_add_mod (X + 1 : F[X]) X
      have hlt_deg : ((X + 1 : F[X]) % X).degree < (1 : WithBot ℕ) := by
        simpa [degree_X] using Polynomial.degree_mod_lt (X + 1 : F[X]) X_ne_zero
      by_contra hne
      have hsub_ne : (X + 1 : F[X]) % X - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hdvd : X ∣ (X + 1 : F[X]) % X - 1 :=
        ⟨1 - (X + 1 : F[X]) / X, by linear_combination hdiv⟩
      have hnat_ge : 1 ≤ ((X + 1 : F[X]) % X - 1).natDegree := by
        simpa [natDegree_X] using Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      have hdeg_lt : ((X + 1 : F[X]) % X - 1).degree < (1 : WithBot ℕ) :=
        (degree_sub_le _ _).trans_lt (max_lt hlt_deg (by simp))
      rw [degree_eq_natDegree hsub_ne, show (1 : WithBot ℕ) = ((1 : ℕ) : WithBot ℕ) from rfl,
        Nat.cast_lt] at hdeg_lt
      omega
    rw [hmod]
  have hrel : poleRawRelErrorCol α lam R (multiPrecEval α lam 1 f g) 0 0 = qmk (α 0) (lam 0) 1 := by
    rw [poleRawRelErrorCol_def, multiPrecEval_fst, multiPrecEval_snd, hloc]
    simp only [R, pow_zero, map_one, one_mul, Pi.zero_apply, mul_zero, sub_zero]
  have hsh : poleShiftedErrorCol α lam R f g 0 0 = qmk (α 0) (lam 0) (X + 1) := by
    rw [poleShiftedErrorCol_def]
    simp only [R, pow_zero, one_mul, Pi.zero_apply, mul_zero, sub_zero]
    rfl
  refine ⟨hα, hf_deg, hg_deg, hL, hred, hR_red, hlt, ?_⟩
  rw [hsh, hgStar, hrel]
  change qmk (α 0) (lam 0) (X + 1) ≠ qmk (α 0) (lam 0) 1 * qmk (α 0) (lam 0) 1
  rw [← map_mul, mul_one]
  intro heq
  have hmem : (X : F[X]) ∈ Ideal.span {(X - C (α 0)) ^ lam 0} := by
    have hdiff := sub_eq_zero.mpr heq
    rw [← map_sub, show (X + 1 : F[X]) - 1 = X by ring] at hdiff
    exact Ideal.Quotient.eq_zero_iff_mem.mp hdiff
  have hdvd := Ideal.mem_span_singleton.mp hmem
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd X_ne_zero
  rw [natDegree_pow, natDegree_X_sub_C, mul_one, show lam 0 = 3 from rfl, natDegree_X] at hdeg
  omega

section ShiftedErrorRewriting

variable {F ι : Type*} [Field F]

private lemma exists_not_dvd_of_isReducedTuple {ℓ : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hred : IsReducedTuple f g) {a : F} (hdvd : X - C a ∣ g) :
    ∃ i : Fin ℓ, ¬ (X - C a ∣ f i) := by
  by_contra hnone; push Not at hnone
  exact (irreducible_X_sub_C a).not_isUnit
    (((isReducedTuple_def f g).mp hred).2 (X - C a) hdvd hnone)

/-- Valuation invariance between `poleShiftedErrorCol` and `poleRawRelErrorCol` against
`multiPrecEval α lam ℓ f g` whenever `(f, g)` is reduced. -/
theorem vecTruncVal_poleShiftedErrorCol_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R : PoleRawWord F α lam ℓ) {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g)
    (j : ι) :
    vecTruncVal hℓ (α j) (lam j) (poleShiftedErrorCol α lam R f g j) =
      vecTruncVal hℓ (α j) (lam j)
        (poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j) := by
  have hg : g ≠ 0 := ((isReducedTuple_def f g).mp hred).1
  by_cases hv : truncVal (α j) (lam j) g ≤ (R j).1.1
  · have hcol : poleShiftedErrorCol α lam R f g j =
        fun i ↦ qmk (α j) (lam j) (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) *
          poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j i :=
      funext fun i ↦ poleShiftedErrorCol_eq_gStar_mul_relError α lam R f hg j hv i
    rw [hcol]
    exact vecTruncVal_unit_smul hℓ (α j) (lam j) _
      (isUnit_mk_of_not_X_sub_C_dvd (α j) (not_X_sub_C_dvd_div_rootMultiplicity hg (α j))
        (lam j)) _
  · have hlt : (R j).1.1 < truncVal (α j) (lam j) g := Nat.lt_of_not_le hv
    have htv_le : truncVal (α j) (lam j) g ≤ g.rootMultiplicity (α j) := by
      rw [truncVal_of_ne_zero hg]; exact min_le_left _ _
    have hv_le : (R j).1.1 ≤ lam j := (R j).1.2
    have hpow_g : (X - C (α j)) ^ ((R j).1.1 + 1) ∣ g :=
      (pow_dvd_pow (X - C (α j)) (by omega)).trans (pow_rootMultiplicity_dvd g (α j))
    obtain ⟨i₀, hi₀⟩ := exists_not_dvd_of_isReducedTuple hred
      ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hpow_g)
    let g_rem := g / (X - C (α j)) ^ (R j).1.1
    have hg_rem : (X - C (α j)) ^ (R j).1.1 * g_rem = g :=
      EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow _).ne_zero
        ((pow_dvd_pow (X - C (α j)) (Nat.le_succ _)).trans hpow_g)
    have hdvd_g_rem : X - C (α j) ∣ g_rem := by
      obtain ⟨q, hq⟩ := hpow_g
      refine ⟨q, mul_left_cancel₀ ((monic_X_sub_C (α j)).pow (R j).1.1).ne_zero ?_⟩
      rw [hg_rem, hq, pow_succ, mul_assoc]
    have hrew : ∀ i : Fin ℓ, poleShiftedErrorCol α lam R f g j i =
        qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 *
          (f i - g_rem * quotRem ((X - C (α j)) ^ lam j) ((R j).2 i))) := fun i ↦ by
      rw [poleShiftedErrorCol_def]
      nth_rw 1 [← mk_quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)]
      change qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * f i) -
          qmk (α j) (lam j) g *
            qmk (α j) (lam j) (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)) = _
      rw [← map_mul, ← map_sub, mul_sub, ← mul_assoc, hg_rem]
    have hleft : vecTruncVal hℓ (α j) (lam j) (poleShiftedErrorCol α lam R f g j) =
        (R j).1.1 := by
      apply le_antisymm
      · have hle := vecTruncVal_le_quotTruncVal hℓ (α j) (lam j)
          (poleShiftedErrorCol α lam R f g j) i₀
        have hndvd : ¬ (X - C (α j) ∣
            f i₀ - g_rem * quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀)) := by
          intro h; apply hi₀
          have hadd := dvd_add h
            (dvd_mul_of_dvd_left hdvd_g_rem (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀)))
          rwa [sub_add_cancel] at hadd
        have hne : f i₀ - g_rem * quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀) ≠ 0 :=
          fun hz ↦ hndvd (hz ▸ dvd_zero _)
        have hq : quotTruncVal (α j) (lam j) (poleShiftedErrorCol α lam R f g j i₀) =
            (R j).1.1 := by
          rw [hrew i₀, quotTruncVal_mk, truncVal_X_sub_C_pow_mul, truncVal_of_ne_zero hne,
            rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hndvd), zero_min, add_zero,
            min_eq_left hv_le]
        exact hq ▸ hle
      · rw [le_vecTruncVal_iff]; intro i
        rw [hrew i, quotTruncVal_mk, truncVal_X_sub_C_pow_mul]
        exact le_min (Nat.le_add_right _ _) hv_le
    have hright : vecTruncVal hℓ (α j) (lam j)
        (poleRawRelErrorCol α lam R (multiPrecEval α lam ℓ f g) j) = (R j).1.1 := by
      refine vecTruncVal_poleRawRelErrorCol_of_lt hℓ α lam
        (isReducedPoleRaw_multiPrecEval α lam ℓ hred) j ?_
      rw [multiPrecEval_fst]; exact hlt
    rw [hleft, hright]

/-- Outside the error support `poleErrorSupport`, `poleErrorVal` equals `lam j`. -/
theorem poleErrorVal_eq_lam_of_notMem_support [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) {w₁ w₂ : PoleWord F α lam ℓ} {j : ι}
    (hj : j ∉ poleErrorSupport α lam ℓ w₁ w₂) :
    poleErrorVal hℓ α lam w₁ w₂ j = lam j := by
  rw [mem_poleErrorSupport_iff, not_not] at hj
  exact (poleErrorVal_eq_lam_iff hℓ α lam w₁ w₂ j).mpr hj

/-- Lower bound on `poleErrorVal` when `j ∈ poleEvalErrorSupport`: both representatives have
equal valuation `v_j < lam j` and `v_j ≤ poleErrorVal hℓ α lam w₁ w₂ j`. -/
theorem val_lt_lam_and_le_poleErrorVal_of_mem_evalSupport [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) {w₁ w₂ : PoleWord F α lam ℓ} {j : ι}
    (hj : j ∈ poleEvalErrorSupport α lam ℓ w₁ w₂) :
    (PoleWord.rep w₁ j).1.1 = (PoleWord.rep w₂ j).1.1 ∧
      (PoleWord.rep w₁ j).1.1 < lam j ∧
      (PoleWord.rep w₁ j).1.1 ≤ poleErrorVal hℓ α lam w₁ w₂ j := by
  rw [mem_poleEvalErrorSupport_iff] at hj
  obtain ⟨hv_eq, i₀, hi₀⟩ := hj
  have hv_le : (PoleWord.rep w₁ j).1.1 ≤ lam j := (PoleWord.rep w₁ j).1.2
  have hv_lt : (PoleWord.rep w₁ j).1.1 < lam j := by
    by_contra hge
    have hsub0 : lam j - (PoleWord.rep w₁ j).1.1 = 0 := by omega
    apply hi₀
    have hsubsingleton : Subsingleton
        (F[X] ⧸ Ideal.span {(X - C (α j)) ^ (lam j - (PoleWord.rep w₁ j).1.1)}) := by
      rw [hsub0, pow_zero, Ideal.span_singleton_one]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Subsingleton.elim _ _
  refine ⟨hv_eq, hv_lt, ?_⟩
  rw [le_poleErrorVal_iff]; intro i
  rw [poleRelErrorCol_apply, poleRawRelErrorCol_def, ← hv_eq]
  obtain ⟨p₁, hp₁⟩ := Ideal.Quotient.mk_surjective ((PoleWord.rep w₁ j).2 i)
  obtain ⟨p₂, hp₂⟩ := Ideal.Quotient.mk_surjective ((PoleWord.rep w₂ j).2 i)
  rw [← hp₁, ← hp₂]
  change (PoleWord.rep w₁ j).1.1 ≤ quotTruncVal (α j) (lam j)
    (qmk (α j) (lam j) ((X - C (α j)) ^ (PoleWord.rep w₁ j).1.1) * qmk (α j) (lam j) p₂ -
      qmk (α j) (lam j) ((X - C (α j)) ^ (PoleWord.rep w₁ j).1.1) * qmk (α j) (lam j) p₁)
  rw [← map_mul, ← map_mul, ← map_sub, ← mul_sub, quotTruncVal_mk, truncVal_X_sub_C_pow_mul]
  exact le_min (Nat.le_add_right _ _) hv_le

/-- Characterization on `j ∈ poleEvalErrorSupport` around codeword `multiPrecEvalWord α lam ℓ f g`:
`v_j = truncVal (α j) (lam j) g`, `v_j < lam j`, and `v_j ≤ poleErrorVal`. -/
theorem mem_poleEvalErrorSupport_codeword [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) (w : PoleWord F α lam ℓ) {f : Fin ℓ → F[X]} {g : F[X]}
    (hred : IsReducedTuple f g) {j : ι}
    (hj : j ∈ poleEvalErrorSupport α lam ℓ w (multiPrecEvalWord α lam ℓ f g)) :
    (PoleWord.rep w j).1.1 = truncVal (α j) (lam j) g ∧
      (PoleWord.rep w j).1.1 < lam j ∧
      (PoleWord.rep w j).1.1 ≤ poleErrorVal hℓ α lam w (multiPrecEvalWord α lam ℓ f g) j := by
  have h := val_lt_lam_and_le_poleErrorVal_of_mem_evalSupport hℓ α lam hj
  rwa [rep_multiPrecEvalWord α lam ℓ hred, multiPrecEval_fst] at h

/-- Valuation error case `v_1 < v_2`: `poleErrorVal hℓ α lam w₁ w₂ j` equals
`(PoleWord.rep w₁ j).1.1`. -/
theorem poleErrorVal_eq_fst_of_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    {w₁ w₂ : PoleWord F α lam ℓ} {j : ι}
    (hlt : (PoleWord.rep w₁ j).1.1 < (PoleWord.rep w₂ j).1.1) :
    poleErrorVal hℓ α lam w₁ w₂ j = (PoleWord.rep w₁ j).1.1 := by
  rw [poleErrorVal_def, poleRelErrorCol_def]
  exact vecTruncVal_poleRawRelErrorCol_of_lt hℓ α lam (isReducedPoleRaw_rep w₂) j hlt

/-- Valuation error case `v_j < truncVal (α j) (lam j) g` around codeword `multiPrecEvalWord`:
`poleErrorVal` equals `(PoleWord.rep w j).1.1`. -/
theorem poleErrorVal_eq_val_of_val_lt_truncVal {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) (w : PoleWord F α lam ℓ) {f : Fin ℓ → F[X]} {g : F[X]}
    (hred : IsReducedTuple f g) {j : ι}
    (hlt : (PoleWord.rep w j).1.1 < truncVal (α j) (lam j) g) :
    poleErrorVal hℓ α lam w (multiPrecEvalWord α lam ℓ f g) j = (PoleWord.rep w j).1.1 := by
  refine poleErrorVal_eq_fst_of_lt hℓ α lam ?_
  rwa [rep_multiPrecEvalWord α lam ℓ hred, multiPrecEval_fst]

/-- Valuation error case `truncVal (α j) (lam j) g < v_j` around codeword `multiPrecEvalWord`:
`poleErrorVal` equals `truncVal (α j) (lam j) g`. -/
theorem poleErrorVal_eq_truncVal_of_truncVal_lt_val {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) (w : PoleWord F α lam ℓ) {f : Fin ℓ → F[X]} {g : F[X]}
    (hred : IsReducedTuple f g) {j : ι}
    (hlt : truncVal (α j) (lam j) g < (PoleWord.rep w j).1.1) :
    poleErrorVal hℓ α lam w (multiPrecEvalWord α lam ℓ f g) j = truncVal (α j) (lam j) g := by
  rw [poleErrorVal_comm]
  have hlt' : (PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j).1.1 < (PoleWord.rep w j).1.1 := by
    rwa [rep_multiPrecEvalWord α lam ℓ hred, multiPrecEval_fst]
  rw [poleErrorVal_eq_fst_of_lt hℓ α lam hlt', rep_multiPrecEvalWord α lam ℓ hred,
    multiPrecEval_fst]

end ShiftedErrorRewriting

/-! ### 4. Minimum Distance Lower Bound -/

section MinDistLowerBound

variable {F ι : Type*} [Field F]

/-- Divisibility of cross-differences `f₁ i * g₂ - f₂ i * g₁` by `poleTruthLocator`. -/
theorem poleTruthLocator_dvd_mul_sub_of_multiPrecEvalWord [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {f₁ f₂ : Fin ℓ → F[X]} {g₁ g₂ : F[X]}
    (hred₁ : IsReducedTuple f₁ g₁) (hred₂ : IsReducedTuple f₂ g₂) :
    ∀ i : Fin ℓ,
      poleTruthLocator hℓ α lam (multiPrecEvalWord α lam ℓ f₁ g₁)
        (multiPrecEvalWord α lam ℓ f₂ g₂) ∣ f₁ i * g₂ - f₂ i * g₁ := by
  intro i
  rw [poleTruthLocator_def]
  refine prod_X_sub_C_pow_dvd_of_forall_dvd hα _ fun j ↦ ?_
  have hg₁ : g₁ ≠ 0 := ((isReducedTuple_def f₁ g₁).mp hred₁).1
  have hg₂ : g₂ ≠ 0 := ((isReducedTuple_def f₂ g₂).mp hred₂).1
  set w₁ := multiPrecEvalWord α lam ℓ f₁ g₁
  set w₂ := multiPrecEvalWord α lam ℓ f₂ g₂
  set μ := poleErrorVal hℓ α lam w₁ w₂ j
  have hrep₁ : PoleWord.rep w₁ = multiPrecEval α lam ℓ f₁ g₁ :=
    rep_multiPrecEvalWord α lam ℓ hred₁
  have hrep₂ : PoleWord.rep w₂ = multiPrecEval α lam ℓ f₂ g₂ :=
    rep_multiPrecEvalWord α lam ℓ hred₂
  have htv₁ : truncVal (α j) (lam j) g₁ ≤ g₁.rootMultiplicity (α j) := by
    rw [truncVal_of_ne_zero hg₁]; exact min_le_left _ _
  have htv₂ : truncVal (α j) (lam j) g₂ ≤ g₂.rootMultiplicity (α j) := by
    rw [truncVal_of_ne_zero hg₂]; exact min_le_left _ _
  rcases lt_trichotomy (truncVal (α j) (lam j) g₁) (truncVal (α j) (lam j) g₂) with
      hlt | heq | hgt
  · have hμ : μ = truncVal (α j) (lam j) g₁ := by
      rw [show μ = poleErrorVal hℓ α lam w₁ w₂ j from rfl,
        poleErrorVal_eq_fst_of_lt hℓ α lam
          (by rw [hrep₁, hrep₂, multiPrecEval_fst, multiPrecEval_fst]; exact hlt),
        hrep₁, multiPrecEval_fst]
    rw [hμ]
    have hdvd₁ : (X - C (α j)) ^ truncVal (α j) (lam j) g₁ ∣ g₁ :=
      (pow_dvd_pow (X - C (α j)) htv₁).trans (pow_rootMultiplicity_dvd g₁ (α j))
    have hdvd₂ : (X - C (α j)) ^ truncVal (α j) (lam j) g₁ ∣ g₂ :=
      (pow_dvd_pow (X - C (α j)) (hlt.le.trans htv₂)).trans (pow_rootMultiplicity_dvd g₂ (α j))
    exact dvd_sub (dvd_mul_of_dvd_right hdvd₂ _) (dvd_mul_of_dvd_right hdvd₁ _)
  · have hμ_le : μ ≤ lam j := poleErrorVal_le hℓ α lam w₁ w₂ j
    obtain ⟨_, y, hy⟩ := (le_quotTruncVal_iff (α j) μ (lam j)
        (poleRelErrorCol α lam w₁ w₂ j i)).mp
      ((le_poleErrorVal_iff hℓ α lam w₁ w₂ j μ).mp le_rfl i)
    let g₁Star := g₁ / (X - C (α j)) ^ g₁.rootMultiplicity (α j)
    let g₂Star := g₂ / (X - C (α j)) ^ g₂.rootMultiplicity (α j)
    have hclear₁ := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam f₁ hg₁ j i
    have hclear₂ := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam f₂ hg₂ j i
    rw [mul_sub, sub_eq_zero] at hclear₁ hclear₂
    have hdiv₁ := mk_pow_truncVal_mul_div (α j) (lam j) g₁
    have hdiv₂ := mk_pow_truncVal_mul_div (α j) (lam j) g₂
    have hrel : poleRelErrorCol α lam w₁ w₂ j i =
        qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g₁) *
          multiPrecLocalEval α lam f₂ g₂ j i -
        qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g₂) *
          multiPrecLocalEval α lam f₁ g₁ j i := by
      rw [poleRelErrorCol_apply, hrep₁, hrep₂, poleRawRelErrorCol_def,
        multiPrecEval_fst, multiPrecEval_fst, multiPrecEval_snd, multiPrecEval_snd]
    have hmk_sub : qmk (α j) (lam j) (f₁ i * g₂ - f₂ i * g₁) =
        qmk (α j) (lam j) ((X - C (α j)) ^ μ) *
          (-qmk (α j) (lam j) g₁Star * qmk (α j) (lam j) g₂Star * y) := by
      calc qmk (α j) (lam j) (f₁ i * g₂ - f₂ i * g₁)
          = qmk (α j) (lam j) (f₁ i) * qmk (α j) (lam j) g₂ -
              qmk (α j) (lam j) (f₂ i) * qmk (α j) (lam j) g₁ := by simp only [map_sub, map_mul]
        _ = qmk (α j) (lam j) g₂Star *
              (qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g₂) *
                qmk (α j) (lam j) (f₁ i)) -
            qmk (α j) (lam j) g₁Star *
              (qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g₁) *
                qmk (α j) (lam j) (f₂ i)) := by
            rw [← hdiv₁, ← hdiv₂]; ring
        _ = qmk (α j) (lam j) g₂Star *
              (qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g₁) *
                (qmk (α j) (lam j) g₁Star * multiPrecLocalEval α lam f₁ g₁ j i)) -
            qmk (α j) (lam j) g₁Star *
              (qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g₂) *
                (qmk (α j) (lam j) g₂Star * multiPrecLocalEval α lam f₂ g₂ j i)) := by
            rw [← heq, hclear₁, heq, hclear₂]
        _ = -(qmk (α j) (lam j) g₁Star * qmk (α j) (lam j) g₂Star *
              poleRelErrorCol α lam w₁ w₂ j i) := by
            rw [hrel, heq]; ring
        _ = qmk (α j) (lam j) ((X - C (α j)) ^ μ) *
              (-qmk (α j) (lam j) g₁Star * qmk (α j) (lam j) g₂Star * y) := by
            rw [hy]; ring
    have hquot := (le_quotTruncVal_iff (α j) μ (lam j) _).mpr ⟨hμ_le, _, hmk_sub⟩
    rw [quotTruncVal_mk] at hquot
    exact (le_truncVal_iff_of_le (α j) hμ_le _).mp hquot
  · have hμ : μ = truncVal (α j) (lam j) g₂ := by
      have hcomm : μ = poleErrorVal hℓ α lam w₂ w₁ j := poleErrorVal_comm hℓ α lam w₁ w₂ j
      rw [hcomm, poleErrorVal_eq_fst_of_lt hℓ α lam
        (by rw [hrep₁, hrep₂, multiPrecEval_fst, multiPrecEval_fst]; exact hgt),
        hrep₂, multiPrecEval_fst]
    rw [hμ]
    have hdvd₁ : (X - C (α j)) ^ truncVal (α j) (lam j) g₂ ∣ g₁ :=
      (pow_dvd_pow (X - C (α j)) (hgt.le.trans htv₁)).trans (pow_rootMultiplicity_dvd g₁ (α j))
    have hdvd₂ : (X - C (α j)) ^ truncVal (α j) (lam j) g₂ ∣ g₂ :=
      (pow_dvd_pow (X - C (α j)) htv₂).trans (pow_rootMultiplicity_dvd g₂ (α j))
    exact dvd_sub (dvd_mul_of_dvd_right hdvd₂ _) (dvd_mul_of_dvd_right hdvd₁ _)

private lemma degree_mul_lt_of_lt_of_lt {p q : F[X]} {a b : ℕ}
    (hp : p.degree < (a : WithBot ℕ)) (hq : q.degree < (b : WithBot ℕ)) :
    (p * q).degree < ((a + b - 1 : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have ha : p.natDegree < a := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hb : q.natDegree < b := (natDegree_lt_iff_degree_lt hq0).mpr hq
  rw [degree_eq_natDegree (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0, Nat.cast_lt]
  omega

/-- Minimum distance lower bound for simultaneous rational function codes with poles: any two
distinct codewords `w₁, w₂ ∈ srfPoleCode α lam ℓ d_f d_g` satisfy
`(∑ j : ι, lam j : ℤ) - d_f - d_g + 1 < (poleDist hℓ α lam w₁ w₂ : ℤ)`. -/
theorem lt_poleDist_of_mem_srfPoleCode [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {d_f d_g : ℕ}
    {w₁ w₂ : PoleWord F α lam ℓ}
    (hw₁ : w₁ ∈ srfPoleCode α lam ℓ d_f d_g) (hw₂ : w₂ ∈ srfPoleCode α lam ℓ d_f d_g)
    (hne : w₁ ≠ w₂) :
    (∑ j : ι, lam j : ℤ) - d_f - d_g + 1 < (poleDist hℓ α lam w₁ w₂ : ℤ) := by
  rw [mem_srfPoleCode_iff] at hw₁ hw₂
  obtain ⟨f₁, g₁, hf₁, hg₁_deg, hred₁, rfl⟩ := hw₁
  obtain ⟨f₂, g₂, hf₂, hg₂_deg, hred₂, rfl⟩ := hw₂
  have hg₁_ne : g₁ ≠ 0 := ((isReducedTuple_def f₁ g₁).mp hred₁).1
  have hne_cross : ∃ i₀ : Fin ℓ, f₁ i₀ * g₂ - f₂ i₀ * g₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hmul : ∀ i : Fin ℓ, g₂ * f₁ i = g₁ * f₂ i := fun i ↦ by
      have hsub := sub_eq_zero.mp (hall i)
      rw [mul_comm g₂, mul_comm g₁, hsub]
    obtain ⟨p, hp_g, hp_f⟩ := exists_mul_eq_of_isReducedTuple hred₁ hmul
    obtain ⟨q, hq_g, _⟩ := exists_mul_eq_of_isReducedTuple hred₂ fun i ↦ (hmul i).symm
    have hunit : IsUnit p := by
      have h1 : g₁ * 1 = g₁ * (p * q) := by
        calc g₁ * 1 = g₁ := mul_one g₁
          _ = q * g₂ := hq_g
          _ = g₁ * (p * q) := by rw [hp_g]; ring
      exact IsUnit.of_mul_eq_one q (mul_left_cancel₀ hg₁_ne h1).symm
    apply hne
    have hfun : f₂ = fun i ↦ f₁ i * p := funext fun i ↦ by rw [hp_f i, mul_comm]
    rw [hfun, hp_g, mul_comm p g₁]
    exact (multiPrecEvalWord_mul_unit α lam ℓ f₁ hg₁_ne hunit).symm
  obtain ⟨i₀, hsub_ne⟩ := hne_cross
  have hdvd := poleTruthLocator_dvd_mul_sub_of_multiPrecEvalWord hℓ hα lam hred₁ hred₂ i₀
  have hdeg_lt : (f₁ i₀ * g₂ - f₂ i₀ * g₁).degree < ((d_f + d_g - 1 : ℕ) : WithBot ℕ) :=
    (degree_sub_le (f₁ i₀ * g₂) (f₂ i₀ * g₁)).trans_lt
      (max_lt (degree_mul_lt_of_lt_of_lt (hf₁ i₀) hg₂_deg)
        (degree_mul_lt_of_lt_of_lt (hf₂ i₀) hg₁_deg))
  rw [degree_eq_natDegree hsub_ne, Nat.cast_lt] at hdeg_lt
  have hdf_pos : 0 < d_f := by
    by_contra h; have hdf0 : d_f = 0 := by omega
    exact hsub_ne (by simp [show f₁ i₀ = 0 by simpa [hdf0] using hf₁ i₀,
      show f₂ i₀ = 0 by simpa [hdf0] using hf₂ i₀])
  have hdg_pos : 0 < d_g := by
    by_contra h; have hdg0 : d_g = 0 := by omega
    exact hg₁_ne (by simpa [hdg0] using hg₁_deg)
  set L := ∑ j : ι, lam j
  set D := poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f₁ g₁) (multiPrecEvalWord α lam ℓ f₂ g₂)
  set Ydeg := (poleTruthLocator hℓ α lam (multiPrecEvalWord α lam ℓ f₁ g₁)
    (multiPrecEvalWord α lam ℓ f₂ g₂)).natDegree
  have hY_lt : Ydeg < d_f + d_g - 1 :=
    (natDegree_le_of_dvd hdvd hsub_ne).trans_lt hdeg_lt
  have hsum : D + Ydeg = L :=
    poleDist_add_natDegree_poleTruthLocator hℓ α lam _ _
  have hL_cast : (∑ j : ι, (lam j : ℤ)) = (L : ℤ) := (Nat.cast_sum Finset.univ lam).symm
  omega

/-- Natural-number minimum distance bound
`∑ j : ι, lam j + 2 ≤ poleDist hℓ α lam w₁ w₂ + d_f + d_g` for distinct codewords
`w₁, w₂ ∈ srfPoleCode α lam ℓ d_f d_g`. -/
theorem le_poleDist_add_of_mem_srfPoleCode [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {d_f d_g : ℕ}
    {w₁ w₂ : PoleWord F α lam ℓ}
    (hw₁ : w₁ ∈ srfPoleCode α lam ℓ d_f d_g) (hw₂ : w₂ ∈ srfPoleCode α lam ℓ d_f d_g)
    (hne : w₁ ≠ w₂) :
    ∑ j : ι, lam j + 2 ≤ poleDist hℓ α lam w₁ w₂ + d_f + d_g := by
  have hint := lt_poleDist_of_mem_srfPoleCode hℓ hα lam hw₁ hw₂ hne
  have hL_cast : (∑ j : ι, (lam j : ℤ)) = ((∑ j : ι, lam j : ℕ) : ℤ) :=
    (Nat.cast_sum Finset.univ lam).symm
  omega

end MinDistLowerBound

end Papers.arxiv_2508_05284
