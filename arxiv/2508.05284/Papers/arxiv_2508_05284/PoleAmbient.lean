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
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Multi-Precision Encoding, Ambient Pole Quotient, and Reduced Representatives

This module formalizes the multi-precision encoding, injectivity, ambient space of received words
with poles, reduced representatives, and code embedding for simultaneous rational function codes
with poles over a field `F` under standard Lean axioms:

1. **Multi-precision encoding (`PoleRawWord`, `multiPrecLocalEval`, `multiPrecEval`,
   `crossMul_eq_of_multiPrecEval_eq`, `ratFunc_eq_of_multiPrecEval_eq`)**: encodes a rational
   function vector `(f₁ / g, ..., f_ℓ / g)` into local valuation-residue pairs
   `(min (g.rootMultiplicity (α j)) (lam j), f / (g / (X - α_j)^{v_j}) mod (X - α_j)^{λ_j - v_j})`
   and proves injectivity when `d_f + d_g ≤ (∑ j, lam j) + 1`.
2. **Ambient space and cross-multiplication relation (`PoleEquiv`, `poleEquiv_not_transitive`,
   `IsReducedPoleRaw`, `reducePoleRaw`, `poleRawSetoid`, `PoleWord`)**: formalizes the
   cross-multiplication relation, proves on a concrete instance that raw `PoleEquiv` fails
   transitivity at unreduced `(λ_j, 0)`, constructs the canonical reduction `reducePoleRaw`
   agreeing with `PoleEquiv` on all reduced representatives, and forms the quotient `PoleWord`.
3. **Reduced representatives, equivalence identities, and code embedding (`PoleWord.rep`,
   `exists_reduced_rep`, `poleEquiv_same_val_iff`, `poleEquiv_shift_val`, `multiPrecEvalWord`,
   `srfPoleCode`)**: proves existence of a canonical reduced representative in every equivalence
   class, establishes the same-valuation and valuation-shift identities, and embeds
   `SRF^∞_ℓ(M; d_f, d_g)` into `PoleWord`.

## Main declarations

* `Papers.arxiv_2508_05284.PoleRawWord`, `Papers.arxiv_2508_05284.multiPrecLocalEval`,
  `Papers.arxiv_2508_05284.multiPrecEval`, `Papers.arxiv_2508_05284.multiPrecEval_fst`,
  `Papers.arxiv_2508_05284.multiPrecEval_snd`.
* `Papers.arxiv_2508_05284.crossMul_eq_of_multiPrecEval_eq`,
  `Papers.arxiv_2508_05284.ratFunc_eq_of_multiPrecEval_eq`.
* `Papers.arxiv_2508_05284.PoleEquiv`, `Papers.arxiv_2508_05284.poleEquiv_refl`,
  `Papers.arxiv_2508_05284.poleEquiv_symm`,
  `Papers.arxiv_2508_05284.poleEquiv_not_transitive`.
* `Papers.arxiv_2508_05284.IsReducedPoleRaw`,
  `Papers.arxiv_2508_05284.isReducedPoleRaw_iff_isUnit_dvd`,
  `Papers.arxiv_2508_05284.reducePoleRaw`,
  `Papers.arxiv_2508_05284.isReducedPoleRaw_reducePoleRaw`,
  `Papers.arxiv_2508_05284.poleEquiv_reducePoleRaw`,
  `Papers.arxiv_2508_05284.poleEquiv_iff_coord_of_isReducedPoleRaw`,
  `Papers.arxiv_2508_05284.poleEquiv_iff_of_isReducedPoleRaw`,
  `Papers.arxiv_2508_05284.reducePoleRaw_idem`,
  `Papers.arxiv_2508_05284.poleRawSetoid`, `Papers.arxiv_2508_05284.PoleWord`.
* `Papers.arxiv_2508_05284.PoleWord.rep`, `Papers.arxiv_2508_05284.PoleWord.rep_mk`,
  `Papers.arxiv_2508_05284.isReducedPoleRaw_rep`, `Papers.arxiv_2508_05284.mk_rep`,
  `Papers.arxiv_2508_05284.exists_reduced_rep`,
  `Papers.arxiv_2508_05284.mk_eq_mk_iff_of_isReducedPoleRaw`,
  `Papers.arxiv_2508_05284.poleEquiv_same_val_iff`,
  `Papers.arxiv_2508_05284.poleEquiv_shift_val`,
  `Papers.arxiv_2508_05284.isReducedPoleRaw_multiPrecEval`,
  `Papers.arxiv_2508_05284.multiPrecEvalWord`, `Papers.arxiv_2508_05284.srfPoleCode`,
  `Papers.arxiv_2508_05284.mem_srfPoleCode_iff`.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`):
  - Definition 4.1 (lines 1648–1659): `PoleRawWord`,
    `multiPrecLocalEval`, `multiPrecEval`, `multiPrecEval_fst`, `multiPrecEval_snd`.
  - Proposition 4.2 (lines 1663–1682):
    `crossMul_eq_of_multiPrecEval_eq`, `ratFunc_eq_of_multiPrecEval_eq`.
  - Definition 4.3 (lines 1705–1724): `PoleEquiv`,
    `poleEquiv_refl`, `poleEquiv_symm`, `poleEquiv_not_transitive`, `IsReducedPoleRaw`,
    `isReducedPoleRaw_iff_isUnit_dvd`, `reducePoleRaw`, `poleRawSetoid`, `PoleWord`.
  - Proposition 4.4 (lines 1728–1739): `PoleWord.rep`, `isReducedPoleRaw_rep`, `mk_rep`,
    `exists_reduced_rep`.
  - Equivalence identities (lines 1741–1754): `poleEquiv_same_val_iff`, `poleEquiv_shift_val`.
  - Remark 4.5 (lines 1756–1758) & code definition (lines 1684–1697):
    `isReducedPoleRaw_multiPrecEval`, `multiPrecEvalWord`, `srfPoleCode`, `mem_srfPoleCode_iff`.

## Formalization notes

* Definition 4.3 (`main.tex` lines 1705–1724): the raw
  cross-multiplication relation `PoleEquiv` is not transitive on unreduced representatives (see
  `poleEquiv_not_transitive`); `PoleWord` quotients by canonical reduction `reducePoleRaw`, which
  agrees with `PoleEquiv` on all reduced representatives (`mk_eq_mk_iff_of_isReducedPoleRaw`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

section Helpers

private abbrev qmk {F : Type*} [Field F] (a : F) (k : ℕ) :
    F[X] →+* F[X] ⧸ Ideal.span {(X - C a) ^ k} :=
  Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k})

private lemma pow_rootMultiplicity_mul_div {F : Type*} [Field F] (g : F[X]) (a : F) :
    (X - C a) ^ g.rootMultiplicity a * (g / (X - C a) ^ g.rootMultiplicity a) = g :=
  EuclideanDomain.mul_div_cancel' ((monic_X_sub_C a).pow _).ne_zero (pow_rootMultiplicity_dvd g a)

private lemma not_X_sub_C_dvd_div_rootMultiplicity {F : Type*} [Field F]
    {g : F[X]} (hg : g ≠ 0) (a : F) : ¬ (X - C a ∣ g / (X - C a) ^ g.rootMultiplicity a) :=
  fun hdvd ↦ by
    have hle := (le_rootMultiplicity_iff hg).mpr
      (by rw [pow_succ, ← pow_rootMultiplicity_mul_div g a]; exact mul_dvd_mul_left _ hdvd)
    omega

private lemma isUnit_mk_of_not_X_sub_C_dvd {F : Type*} [Field F]
    (a : F) {p : F[X]} (hp : ¬ (X - C a ∣ p)) (k : ℕ) : IsUnit (qmk a k p) := by
  obtain ⟨u, v, huv⟩ := ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hp).pow_left.symm
  have hmk := congrArg (qmk a k) huv
  have hzero : qmk a k ((X - C a) ^ k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_add, map_mul, map_mul, hzero, mul_zero, add_zero, map_one] at hmk
  exact isUnit_iff_exists_inv.mpr ⟨qmk a k u, by rw [mul_comm]; exact hmk⟩

private lemma degree_pow_X_sub_C_le {F : Type*} [Field F] (a : F) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ((X - C a) ^ k₁).degree ≤ ((X - C a) ^ k₂).degree := by
  rw [degree_pow, degree_X_sub_C, degree_pow, degree_X_sub_C, nsmul_one, nsmul_one]
  exact Nat.cast_le.mpr hk

private lemma degree_one_lt_pow_X_sub_C {F : Type*} [Field F] (a : F) {k : ℕ} (hk : 0 < k) :
    (1 : F[X]).degree < ((X - C a) ^ k).degree := by
  rw [degree_one, degree_pow, degree_X_sub_C, nsmul_one]
  exact Nat.cast_lt.mpr hk

private lemma ite_qmk_quotRem_congr {F : Type*} [Field F] (a : F) (k : ℕ)
    {v₁ v₂ : ℕ} (hv : v₁ = v₂) {x₁ x₂ : F[X]}
    (hx : ¬ k ≤ v₂ → qmk a (k - v₂) x₁ = qmk a (k - v₂) x₂) :
    (if k ≤ v₁ then (1 : F[X] ⧸ Ideal.span {(X - C a) ^ k})
      else qmk a k (quotRem ((X - C a) ^ (k - v₁)) (qmk a (k - v₁) x₁))) =
    (if k ≤ v₂ then 1 else qmk a k (quotRem ((X - C a) ^ (k - v₂)) (qmk a (k - v₂) x₂))) := by
  subst hv; split_ifs with h
  · rfl
  · rw [hx h]

private lemma qmk_quotRem_inv_unit_congr {F : Type*} [Field F] (a : F) (k : ℕ)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) {fi gS gSu u : F[X]}
    (hdiv : gSu = gS * u) (hg_m : IsUnit (qmk a n₂ gS)) (hu : IsUnit u) :
    qmk a k (quotRem ((X - C a) ^ n₁) (qmk a n₁ (fi * u) * Ring.inverse (qmk a n₁ gSu))) =
      qmk a k (quotRem ((X - C a) ^ n₂) (qmk a n₂ fi * Ring.inverse (qmk a n₂ gS))) := by
  subst hn hdiv
  have hgu_m : IsUnit (qmk a n₁ (gS * u)) := by rw [map_mul]; exact hg_m.mul (hu.map _)
  congr 2; apply hgu_m.mul_left_cancel
  calc qmk a n₁ (gS * u) * (qmk a n₁ (fi * u) * Ring.inverse (qmk a n₁ (gS * u)))
      = qmk a n₁ (fi * u) * (qmk a n₁ (gS * u) * Ring.inverse (qmk a n₁ (gS * u))) := by ring
    _ = qmk a n₁ fi * qmk a n₁ u := by rw [Ring.mul_inverse_cancel _ hgu_m, mul_one, map_mul]
    _ = qmk a n₁ fi * (qmk a n₁ gS * Ring.inverse (qmk a n₁ gS)) * qmk a n₁ u := by
        rw [Ring.mul_inverse_cancel _ hg_m, mul_one]
    _ = qmk a n₁ (gS * u) * (qmk a n₁ fi * Ring.inverse (qmk a n₁ gS)) := by
        rw [map_mul]; ring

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
    have hsub := sub_eq_zero.mp hzero
    rw [hsub]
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

private lemma prod_X_sub_C_pow_dvd_of_forall_dvd {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (e : ι → ℕ) {p : F[X]}
    (hp : ∀ j : ι, (X - C (α j)) ^ e j ∣ p) : (∏ j : ι, (X - C (α j)) ^ e j) ∣ p :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow)
    fun j _ ↦ hp j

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

private lemma exists_not_dvd_of_isReducedTuple {F : Type*} [Field F] {ℓ : ℕ}
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g)
    {a : F} (hdvd : X - C a ∣ g) : ∃ i : Fin ℓ, ¬ (X - C a ∣ f i) := by
  by_contra hnone; push Not at hnone
  exact (irreducible_X_sub_C a).not_isUnit
    (((isReducedTuple_def f g).mp hred).2 (X - C a) hdvd hnone)

end Helpers

/-! ### 1. Multi-Precision Encoding and Injectivity -/

section MultiprecisionEncoding

/-- Raw multi-precision word over `F` at evaluation points `α : ι → F` with multiplicities
`lam : ι → ℕ` and interleaving parameter `ℓ : ℕ`. -/
abbrev PoleRawWord (F : Type*) {ι : Type*} [Field F] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) :
    Type _ :=
  (j : ι) → {v : ℕ // v ≤ lam j} × (Fin ℓ → F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j})

variable {F ι : Type*} [Field F]

/-- Local shifted evaluation coordinate `f_i / (g / (X - C (α j)) ^ v_j) mod (X - C (α j)) ^
(lam j - v_j)` embedded into `F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}` (with convention `1`
when `g.rootMultiplicity (α j) ≥ lam j`). -/
def multiPrecLocalEval (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (f : Fin ℓ → F[X]) (g : F[X]) (j : ι) (i : Fin ℓ) :
    F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j} :=
  let v := g.rootMultiplicity (α j); let gStar := g / (X - C (α j)) ^ v
  let m₁ := (X - C (α j)) ^ (lam j - v)
  if lam j ≤ v then 1
  else Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
    (quotRem m₁ (Ideal.Quotient.mk (Ideal.span {m₁}) (f i) *
      Ring.inverse (Ideal.Quotient.mk (Ideal.span {m₁}) gStar)))

/-- Definitional expansion of `multiPrecLocalEval`. -/
theorem multiPrecLocalEval_def (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (f : Fin ℓ → F[X]) (g : F[X]) (j : ι) (i : Fin ℓ) :
    multiPrecLocalEval α lam f g j i =
      let v := g.rootMultiplicity (α j); let gStar := g / (X - C (α j)) ^ v
      let m₁ := (X - C (α j)) ^ (lam j - v)
      if lam j ≤ v then 1
      else Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
        (quotRem m₁ (Ideal.Quotient.mk (Ideal.span {m₁}) (f i) *
          Ring.inverse (Ideal.Quotient.mk (Ideal.span {m₁}) gStar))) := by
  rfl

/-- Multi-precision evaluation map `Ev^∞(f / g)` sending `(f, g)` to
`(truncVal (α j) (lam j) g, multiPrecLocalEval α lam f g j)_j`. -/
def multiPrecEval (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) (g : F[X]) : PoleRawWord F α lam ℓ :=
  fun j ↦ (⟨truncVal (α j) (lam j) g, truncVal_le (α j) (lam j) g⟩,
    multiPrecLocalEval α lam f g j)

/-- Definitional expansion of `multiPrecEval`. -/
theorem multiPrecEval_def (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) (g : F[X]) :
    multiPrecEval α lam ℓ f g =
      fun j ↦ (⟨truncVal (α j) (lam j) g, truncVal_le (α j) (lam j) g⟩,
        multiPrecLocalEval α lam f g j) := by
  rfl

/-- Valuation coordinate of `multiPrecEval`. -/
@[simp, grind =]
theorem multiPrecEval_fst (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) (g : F[X]) (j : ι) :
    ((multiPrecEval α lam ℓ f g j).1 : ℕ) = truncVal (α j) (lam j) g := by
  rfl

/-- Residue coordinate of `multiPrecEval`. -/
@[simp, grind =]
theorem multiPrecEval_snd (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) (g : F[X]) (j : ι) (i : Fin ℓ) :
    (multiPrecEval α lam ℓ f g j).2 i = multiPrecLocalEval α lam f g j i := by
  rfl

private lemma qmk_gStar_mul_rem (a : F) (k : ℕ) {f_i g : F[X]} (hg : g ≠ 0)
    (_hlt : g.rootMultiplicity a < k) :
    let v := g.rootMultiplicity a; let gStar := g / (X - C a) ^ v
    qmk a (k - v) (gStar * quotRem ((X - C a) ^ (k - v))
      (qmk a (k - v) f_i * Ring.inverse (qmk a (k - v) gStar))) = qmk a (k - v) f_i := by
  dsimp only
  have hu := isUnit_mk_of_not_X_sub_C_dvd a (not_X_sub_C_dvd_div_rootMultiplicity hg a)
    (k - g.rootMultiplicity a)
  rw [RingHom.map_mul (qmk a (k - g.rootMultiplicity a)), mk_quotRem, mul_comm (qmk a _ f_i),
    ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

private lemma not_X_sub_C_dvd_quotRem_multiPrecLocalEval (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {f : Fin ℓ → F[X]} {g : F[X]} (hg : g ≠ 0) {j : ι}
    (hv : 0 < truncVal (α j) (lam j) g) {i : Fin ℓ} (hfi : ¬ (X - C (α j) ∣ f i)) :
    ¬ (X - C (α j) ∣ quotRem ((X - C (α j)) ^ lam j) (multiPrecLocalEval α lam f g j i)) := by
  rw [truncVal_of_ne_zero hg] at hv; rw [multiPrecLocalEval_def]; dsimp only; split_ifs with hle
  · change ¬ (X - C (α j) ∣ quotRem ((X - C (α j)) ^ lam j) (qmk (α j) (lam j) 1))
    rw [quotRem_mk, (mod_eq_self_iff ((monic_X_sub_C (α j)).pow (lam j)).ne_zero).mpr
      (degree_one_lt_pow_X_sub_C (α j) (lt_of_lt_of_le hv (min_le_right _ _)))]
    exact fun h1 ↦ (irreducible_X_sub_C (α j)).not_isUnit (isUnit_of_dvd_one h1)
  · have hlt : g.rootMultiplicity (α j) < lam j := Nat.lt_of_not_le hle
    let v := g.rootMultiplicity (α j); let gStar := g / (X - C (α j)) ^ v
    let r := quotRem ((X - C (α j)) ^ (lam j - v))
      (qmk (α j) (lam j - v) (f i) * Ring.inverse (qmk (α j) (lam j - v) gStar))
    rw [quotRem_mk, (mod_eq_self_iff ((monic_X_sub_C (α j)).pow (lam j)).ne_zero).mpr
      ((degree_quotRem_lt ((monic_X_sub_C (α j)).pow _).ne_zero _).trans_le
        (degree_pow_X_sub_C_le (α j) (Nat.sub_le (lam j) v)))]
    have hdvd : X - C (α j) ∣ gStar * r - f i :=
      (dvd_pow_self (X - C (α j)) (Nat.sub_ne_zero_of_lt hlt)).trans
        (Ideal.mem_span_singleton.mp
          (Ideal.Quotient.eq.mp (qmk_gStar_mul_rem (α j) (lam j) hg hlt)))
    intro hr
    have hsub := dvd_sub (dvd_mul_of_dvd_right hr gStar) hdvd
    change X - C (α j) ∣ gStar * r - (gStar * r - f i) at hsub
    rw [sub_sub_cancel] at hsub
    exact hfi hsub

/-- Factoring `g` modulo `(X - C a) ^ k` into `(X - C a) ^ truncVal a k g` and its shifted
denominator `g / (X - C a) ^ g.rootMultiplicity a`. -/
theorem mk_pow_truncVal_mul_div (a : F) (k : ℕ) (g : F[X]) :
    Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k}) ((X - C a) ^ truncVal a k g) *
        Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k}) (g / (X - C a) ^ g.rootMultiplicity a) =
      Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k}) g := by
  by_cases hg : g = 0
  · simp [hg]
  rw [truncVal_of_ne_zero hg]; by_cases hle : k ≤ g.rootMultiplicity a
  · rw [min_eq_right hle, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul,
      eq_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (pow_dvd_pow (X - C a) hle).trans (pow_rootMultiplicity_dvd g a)
  · rw [min_eq_left (Nat.lt_of_not_le hle).le, ← map_mul, pow_rootMultiplicity_mul_div]

/-- Clearing the shifted denominator of `multiPrecLocalEval α lam f g j i` modulo
`(X - C (α j)) ^ lam j`. -/
theorem mk_pow_truncVal_mul_sub_multiPrecLocalEval (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (f : Fin ℓ → F[X]) {g : F[X]} (hg : g ≠ 0) (j : ι) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
        ((X - C (α j)) ^ truncVal (α j) (lam j) g) *
      (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
          (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) *
        multiPrecLocalEval α lam f g j i -
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (f i)) = 0 := by
  rw [truncVal_of_ne_zero hg, multiPrecLocalEval_def]; dsimp only; split_ifs with hle
  · rw [min_eq_right hle, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
  · have hlt : g.rootMultiplicity (α j) < lam j := Nat.lt_of_not_le hle
    rw [min_eq_left hlt.le]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq.mp (qmk_gStar_mul_rem (α j) (lam j) hg hlt (f_i := f i)))
    rw [← map_mul, ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨q, by rw [hq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]⟩

/-- Scaling `(f, g)` by a polynomial unit `u : F[X]` preserves `multiPrecEval`. -/
theorem multiPrecEval_mul_unit (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) {g u : F[X]} (hg : g ≠ 0) (hu : IsUnit u) :
    multiPrecEval α lam ℓ (fun i ↦ f i * u) (g * u) = multiPrecEval α lam ℓ f g := by
  have hrm : ∀ j : ι, (g * u).rootMultiplicity (α j) = g.rootMultiplicity (α j) := fun j ↦ by
    have hndvd : ¬ (X - C (α j) ∣ u) := fun h ↦
      (irreducible_X_sub_C (α j)).not_isUnit (isUnit_of_dvd_unit h hu)
    rw [rootMultiplicity_mul (mul_ne_zero hg hu.ne_zero),
      rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hndvd), add_zero]
  funext j
  apply Prod.ext
  · apply Subtype.ext
    simp only [multiPrecEval_fst, truncVal_of_ne_zero (mul_ne_zero hg hu.ne_zero),
      truncVal_of_ne_zero hg, hrm j]
  · funext i
    simp only [multiPrecEval_snd, multiPrecLocalEval_def]
    rw [hrm j]
    split_ifs with hle
    · rfl
    · have hdiv : g * u / (X - C (α j)) ^ g.rootMultiplicity (α j) =
          (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) * u := by
        apply mul_left_cancel₀ ((monic_X_sub_C (α j)).pow _).ne_zero
        calc (X - C (α j)) ^ g.rootMultiplicity (α j) *
              (g * u / (X - C (α j)) ^ g.rootMultiplicity (α j))
            = g * u := by
              rw [← hrm j]
              exact pow_rootMultiplicity_mul_div (g * u) (α j)
          _ = (X - C (α j)) ^ g.rootMultiplicity (α j) *
              ((g / (X - C (α j)) ^ g.rootMultiplicity (α j)) * u) := by
              rw [← mul_assoc, pow_rootMultiplicity_mul_div g (α j)]
      exact qmk_quotRem_inv_unit_congr (α j) (lam j) (fi := f i) rfl hdiv
        (isUnit_mk_of_not_X_sub_C_dvd (α j)
          (not_X_sub_C_dvd_div_rootMultiplicity hg (α j)) (lam j - g.rootMultiplicity (α j))) hu

private lemma pow_sub_dvd_of_multiPrecLocalEval_eq (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {f f' : Fin ℓ → F[X]} {g g' : F[X]} (hg : g ≠ 0) (hg' : g' ≠ 0) (j : ι) (i : Fin ℓ)
    (hv : truncVal (α j) (lam j) g = truncVal (α j) (lam j) g')
    (heq : multiPrecLocalEval α lam f g j i = multiPrecLocalEval α lam f' g' j i) :
    (X - C (α j)) ^ lam j ∣ f i * g' - f' i * g := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
    map_mul, map_mul]
  change qmk (α j) (lam j) (f i) * qmk (α j) (lam j) g' =
    qmk (α j) (lam j) (f' i) * qmk (α j) (lam j) g
  have h1 := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam f hg j i
  have h2 := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam f' hg' j i
  rw [mul_sub, sub_eq_zero, ← mul_assoc, hv, heq] at h1
  rw [mul_sub, sub_eq_zero, ← mul_assoc] at h2
  have hg_mk := mk_pow_truncVal_mul_div (α j) (lam j) g
  have hg'_mk := mk_pow_truncVal_mul_div (α j) (lam j) g'
  rw [hv] at hg_mk
  change qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
      qmk (α j) (lam j) (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) =
      qmk (α j) (lam j) g at hg_mk
  change qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
      qmk (α j) (lam j) (g' / (X - C (α j)) ^ g'.rootMultiplicity (α j)) =
      qmk (α j) (lam j) g' at hg'_mk
  change qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
      qmk (α j) (lam j) (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) *
      multiPrecLocalEval α lam f' g' j i =
    qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
      qmk (α j) (lam j) (f i) at h1
  change qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
      qmk (α j) (lam j) (g' / (X - C (α j)) ^ g'.rootMultiplicity (α j)) *
      multiPrecLocalEval α lam f' g' j i =
    qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
      qmk (α j) (lam j) (f' i) at h2
  calc qmk (α j) (lam j) (f i) * qmk (α j) (lam j) g'
      = (qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
          qmk (α j) (lam j) (f i)) *
          qmk (α j) (lam j) (g' / (X - C (α j)) ^ g'.rootMultiplicity (α j)) := by
        rw [← hg'_mk]; ring
    _ = (qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
          qmk (α j) (lam j) (g' / (X - C (α j)) ^ g'.rootMultiplicity (α j)) *
          multiPrecLocalEval α lam f' g' j i) *
          qmk (α j) (lam j) (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) := by
        rw [← h1]; ring
    _ = (qmk (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g') *
          qmk (α j) (lam j) (f' i)) *
          qmk (α j) (lam j) (g / (X - C (α j)) ^ g.rootMultiplicity (α j)) := by
        rw [h2]
    _ = qmk (α j) (lam j) (f' i) * qmk (α j) (lam j) g := by rw [← hg_mk]; ring

/-- **Injectivity of multi-precision encoding** (cross-multiplication form): when
`d_f + d_g ≤ (∑ j, lam j) + 1`, equal multi-precision encodings imply `f i * g' = f' i * g`. -/
theorem crossMul_eq_of_multiPrecEval_eq [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {ℓ d_f d_g : ℕ}
    {f f' : Fin ℓ → F[X]} {g g' : F[X]} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (hf : ∀ i, (f i).degree < (d_f : WithBot ℕ)) (hf' : ∀ i, (f' i).degree < (d_f : WithBot ℕ))
    (hgd : g.degree < (d_g : WithBot ℕ)) (hgd' : g'.degree < (d_g : WithBot ℕ))
    (hL : d_f + d_g ≤ (∑ j : ι, lam j) + 1)
    (heq : multiPrecEval α lam ℓ f g = multiPrecEval α lam ℓ f' g') (i : Fin ℓ) :
    f i * g' = f' i * g := by
  have hdvd : nodalModulus α lam ∣ f i * g' - f' i * g :=
    prod_X_sub_C_pow_dvd_of_forall_dvd hα lam fun j ↦
      pow_sub_dvd_of_multiPrecLocalEval_eq α lam hg hg' j i
        (congrArg (fun R ↦ (R j).1.1) heq) (congrArg (fun R ↦ (R j).2 i) heq)
  have hM_deg : ((d_f + d_g - 1 : ℕ) : WithBot ℕ) ≤ (nodalModulus α lam).degree := by
    rw [degree_eq_natDegree (ne_zero_nodalModulus α lam), natDegree_nodalModulus]
    exact Nat.cast_le.mpr (Nat.sub_le_of_le_add hL)
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd (((degree_sub_le _ _).trans_lt (max_lt
    ((degree_mul_le _ _).trans_lt (degree_add_lt_of_lt (hf i) hgd'))
    ((degree_mul_le _ _).trans_lt (degree_add_lt_of_lt (hf' i) hgd)))).trans_le hM_deg))

/-- **Injectivity of multi-precision encoding** in `RatFunc F`: when
`d_f + d_g ≤ (∑ j, lam j) + 1`, equal multi-precision encodings imply `f / g = f' / g'`. -/
theorem ratFunc_eq_of_multiPrecEval_eq [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {ℓ d_f d_g : ℕ}
    {f f' : Fin ℓ → F[X]} {g g' : F[X]} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (hf : ∀ i, (f i).degree < (d_f : WithBot ℕ)) (hf' : ∀ i, (f' i).degree < (d_f : WithBot ℕ))
    (hgd : g.degree < (d_g : WithBot ℕ)) (hgd' : g'.degree < (d_g : WithBot ℕ))
    (hL : d_f + d_g ≤ (∑ j : ι, lam j) + 1)
    (heq : multiPrecEval α lam ℓ f g = multiPrecEval α lam ℓ f' g') (i : Fin ℓ) :
    (algebraMap F[X] (RatFunc F) (f i)) / (algebraMap F[X] (RatFunc F) g) =
      (algebraMap F[X] (RatFunc F) (f' i)) / (algebraMap F[X] (RatFunc F) g') := by
  have hcross := crossMul_eq_of_multiPrecEval_eq hα lam hg hg' hf hf' hgd hgd' hL heq i
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hg) (RatFunc.algebraMap_ne_zero hg'),
    ← map_mul, ← map_mul, hcross]

end MultiprecisionEncoding

/-! ### 2. Ambient Space, Cross-Multiplication Relation, and Canonical Reduction -/

section AmbientSpace

variable {F ι : Type*} [Field F]

/-- Cross-multiplication relation on raw multi-precision words:
`∀ j i, (X - α_j) ^ v'_j * r_{i,j} = (X - α_j) ^ v_j * r'_{i,j} mod (X - α_j) ^ λ_j`. -/
def PoleEquiv (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ} (R₁ R₂ : PoleRawWord F α lam ℓ) : Prop :=
  ∀ (j : ι) (i : Fin ℓ),
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
      ((X - C (α j)) ^ (R₂ j).1.1) * (R₁ j).2 i =
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
      ((X - C (α j)) ^ (R₁ j).1.1) * (R₂ j).2 i

/-- Definitional expansion of `PoleEquiv`. -/
theorem poleEquiv_def (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ} (R₁ R₂ : PoleRawWord F α lam ℓ) :
    PoleEquiv α lam R₁ R₂ ↔
      ∀ (j : ι) (i : Fin ℓ),
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
          ((X - C (α j)) ^ (R₂ j).1.1) * (R₁ j).2 i =
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
          ((X - C (α j)) ^ (R₁ j).1.1) * (R₂ j).2 i :=
  Iff.rfl

/-- Reflexivity of `PoleEquiv`. -/
theorem poleEquiv_refl (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) :
    PoleEquiv α lam R R :=
  fun _ _ ↦ rfl

/-- Symmetry of `PoleEquiv`. -/
theorem poleEquiv_symm (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {R₁ R₂ : PoleRawWord F α lam ℓ} (h : PoleEquiv α lam R₁ R₂) :
    PoleEquiv α lam R₂ R₁ :=
  fun j i ↦ (h j i).symm

end AmbientSpace

/-- **Counterexample to transitivity of `PoleEquiv`**: over any field `F` with `ι = Fin 1`,
`α 0 = 0`, `lam 0 = 2`, and `ℓ = 1`, the raw words `R₁ = (0, 1)`, `R₂ = (2, 0)`, and
`R₃ = (0, 0)` satisfy `PoleEquiv R₁ R₂` and `PoleEquiv R₂ R₃`, yet `¬ PoleEquiv R₁ R₃`. -/
theorem poleEquiv_not_transitive (F : Type*) [Field F] :
    ∃ (R₁ R₂ R₃ : PoleRawWord F (fun _ : Fin 1 ↦ (0 : F)) (fun _ ↦ 2) 1),
      PoleEquiv (fun _ : Fin 1 ↦ (0 : F)) (fun _ ↦ 2) R₁ R₂ ∧
      PoleEquiv (fun _ : Fin 1 ↦ (0 : F)) (fun _ ↦ 2) R₂ R₃ ∧
      ¬ PoleEquiv (fun _ : Fin 1 ↦ (0 : F)) (fun _ ↦ 2) R₁ R₃ := by
  let α : Fin 1 → F := fun _ ↦ 0
  let lam : Fin 1 → ℕ := fun _ ↦ 2
  let R₁ : PoleRawWord F α lam 1 := fun _ ↦ (⟨0, by decide⟩, fun _ ↦ 1)
  let R₂ : PoleRawWord F α lam 1 := fun _ ↦ (⟨2, by decide⟩, fun _ ↦ 0)
  let R₃ : PoleRawWord F α lam 1 := fun _ ↦ (⟨0, by decide⟩, fun _ ↦ 0)
  refine ⟨R₁, R₂, R₃, ?_, ?_, ?_⟩
  · intro j i
    have hzero : qmk (α j) (lam j) ((X - C (α j)) ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change qmk (α j) (lam j) ((X - C (α j)) ^ 2) * 1 = qmk (α j) (lam j) ((X - C (α j)) ^ 0) * 0
    rw [hzero, zero_mul, mul_zero]
  · intro j i
    change qmk (α j) (lam j) ((X - C (α j)) ^ 0) * 0 = qmk (α j) (lam j) ((X - C (α j)) ^ 2) * 0
    rw [mul_zero, mul_zero]
  · intro h
    have h0 := h 0 0
    change qmk (0 : F) 2 ((X - C (0 : F)) ^ 0) * 1 =
      qmk (0 : F) 2 ((X - C (0 : F)) ^ 0) * 0 at h0
    rw [pow_zero, map_one, one_mul, mul_zero] at h0
    have h1 : (1 : F[X]) ∈ Ideal.span {(X - C (0 : F)) ^ 2} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h0)
    have hdvd : (X - C (0 : F)) ^ 2 ∣ (1 : F[X]) := Ideal.mem_span_singleton.mp h1
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one, natDegree_one] at hdeg
    omega

section AmbientSpace

variable {F ι : Type*} [Field F]

/-- Reducedness predicate for a raw multi-precision word: whenever `v_j > 0`, some coordinate
residue is not divisible by `X - C (α j)`. -/
def IsReducedPoleRaw (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : Prop :=
  ∀ j : ι, 0 < (R j).1.1 →
    ∃ i : Fin ℓ, ¬ (X - C (α j) ∣ quotRem ((X - C (α j)) ^ lam j) ((R j).2 i))

/-- Definitional expansion of `IsReducedPoleRaw`. -/
theorem isReducedPoleRaw_def (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) :
    IsReducedPoleRaw α lam R ↔
      ∀ j : ι, 0 < (R j).1.1 →
        ∃ i : Fin ℓ, ¬ (X - C (α j) ∣ quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)) :=
  Iff.rfl

/-- Characterization of `IsReducedPoleRaw` via coprimality `gcd(r_j, (X - α_j)^{v_j}) = 1`. -/
theorem isReducedPoleRaw_iff_isUnit_dvd (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) :
    IsReducedPoleRaw α lam R ↔
      ∀ j : ι, ∀ d : F[X], d ∣ (X - C (α j)) ^ (R j).1.1 →
        (∀ i : Fin ℓ, d ∣ quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)) → IsUnit d := by
  constructor
  · intro hR j d hd hdi; by_contra hd_unit
    have hcop : IsCoprime ((X - C (α j)) ^ (R j).1.1) d :=
      ((irreducible_X_sub_C (α j)).coprime_iff_not_dvd.mpr fun hxd ↦ by
        obtain ⟨i₀, hi₀⟩ := hR j (Nat.pos_of_ne_zero fun hv0 ↦
          hd_unit (isUnit_of_dvd_one (by simpa [hv0] using hd)))
        exact hi₀ (hxd.trans (hdi i₀))).pow_left
    have hd1 : d ∣ 1 * (X - C (α j)) ^ (R j).1.1 := by simpa using hd
    exact hd_unit (isUnit_of_dvd_one (hcop.symm.dvd_of_dvd_mul_right hd1))
  · intro h j hv; by_contra hall; push Not at hall
    exact (irreducible_X_sub_C (α j)).not_isUnit
      (h j (X - C (α j)) (dvd_pow_self _ (Nat.ne_of_gt hv)) hall)

private def poleRedExp (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (j : ι) : ℕ :=
  if hℓ : 0 < ℓ then
    min (R j).1.1 (Finset.univ.inf' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ fun i ↦
      truncVal (α j) (R j).1.1 (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)))
  else (R j).1.1

private lemma poleRedExp_le_fst (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (j : ι) : poleRedExp α lam R j ≤ (R j).1.1 := by
  by_cases hℓ : 0 < ℓ <;> simp [poleRedExp, hℓ]

private lemma poleRedExp_le_coord (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    poleRedExp α lam R j ≤
      truncVal (α j) (R j).1.1 (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)) := by
  have hℓ : 0 < ℓ := i.pos; simp only [poleRedExp, hℓ, ↓reduceDIte]
  exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

private lemma exists_coord_eq_poleRedExp_of_lt (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (j : ι) (hlt : poleRedExp α lam R j < (R j).1.1) :
    ∃ i : Fin ℓ,
      truncVal (α j) (R j).1.1 (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)) =
        poleRedExp α lam R j := by
  have hℓ : 0 < ℓ := by by_contra h0; simp [poleRedExp, h0] at hlt
  simp only [poleRedExp, hℓ, ↓reduceDIte] at hlt ⊢
  obtain ⟨i₀, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    fun i ↦ truncVal (α j) (R j).1.1 (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i))
  exact ⟨i₀, by rw [← hi₀.2, min_eq_right (by omega)]⟩

/-- Canonical reduction map on raw multi-precision words dividing out the common power
`(X - α_j) ^ η_j = gcd(r_j, (X - α_j) ^ v_j)` and reducing each residue modulo
`(X - α_j) ^ (λ_j - v'_j)`. -/
def reducePoleRaw (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : PoleRawWord F α lam ℓ :=
  fun j ↦
    let v := (R j).1.1; let η := poleRedExp α lam R j; let v' := v - η
    let m := (X - C (α j)) ^ lam j; let m' := (X - C (α j)) ^ (lam j - v')
    (⟨v', Nat.le_trans (Nat.sub_le v η) (R j).1.2⟩,
      fun i ↦ if lam j ≤ v' then 1 else Ideal.Quotient.mk (Ideal.span {m})
        (quotRem m' (Ideal.Quotient.mk (Ideal.span {m'})
          (quotRem m ((R j).2 i) / (X - C (α j)) ^ η))))

/-- Every canonically reduced raw word satisfies `IsReducedPoleRaw`. -/
theorem isReducedPoleRaw_reducePoleRaw (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : IsReducedPoleRaw α lam (reducePoleRaw α lam R) := by
  intro j hv'
  have hη_le := poleRedExp_le_fst α lam R j
  have hv'_pos : 0 < (R j).1.1 - poleRedExp α lam R j := hv'
  obtain ⟨i₀, hi₀⟩ := exists_coord_eq_poleRedExp_of_lt α lam R j (by omega)
  refine ⟨i₀, ?_⟩; dsimp only [reducePoleRaw]; split_ifs with htop
  · change ¬ (X - C (α j) ∣ quotRem ((X - C (α j)) ^ lam j) (qmk (α j) (lam j) 1))
    rw [quotRem_mk, (mod_eq_self_iff ((monic_X_sub_C (α j)).pow (lam j)).ne_zero).mpr
      (degree_one_lt_pow_X_sub_C (α j)
        (lt_of_lt_of_le hv'_pos (Nat.le_trans (Nat.sub_le _ _) (R j).1.2)))]
    exact fun h1 ↦ (irreducible_X_sub_C (α j)).not_isUnit (isUnit_of_dvd_one h1)
  · have hv'_lt : (R j).1.1 - poleRedExp α lam R j < lam j := Nat.lt_of_not_le htop
    let m' := (X - C (α j)) ^ (lam j - ((R j).1.1 - poleRedExp α lam R j))
    let p := quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀)
    let q := p / (X - C (α j)) ^ poleRedExp α lam R j
    have hmul_q : (X - C (α j)) ^ poleRedExp α lam R j * q = p :=
      EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow (poleRedExp α lam R j)).ne_zero
        ((le_truncVal_iff_of_le (α j) hη_le p).mp hi₀.ge)
    have hndvd_q : ¬ (X - C (α j) ∣ q) := fun hdvd ↦ by
      have hle' := (le_truncVal_iff_of_le (α j) (by omega : poleRedExp α lam R j + 1 ≤
        (R j).1.1) p).mpr (by rw [pow_succ, ← hmul_q]; exact mul_dvd_mul_left _ hdvd)
      have hi₀' : truncVal (α j) (R j).1.1 p = poleRedExp α lam R j := hi₀
      omega
    rw [quotRem_mk, quotRem_mk, (mod_eq_self_iff ((monic_X_sub_C (α j)).pow (lam j)).ne_zero).mpr
      ((degree_mod_lt q ((monic_X_sub_C (α j)).pow _).ne_zero).trans_le
        (degree_pow_X_sub_C_le (α j) (Nat.sub_le (lam j) _)))]
    intro hdvd_rem
    have hdiv : q = m' * (q / m') + q % m' := (EuclideanDomain.div_add_mod q m').symm
    exact hndvd_q (hdiv ▸ dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega :
      lam j - ((R j).1.1 - poleRedExp α lam R j) ≠ 0)) _) hdvd_rem)

/-- Every raw multi-precision word is `PoleEquiv`-equivalent to its canonical reduction. -/
theorem poleEquiv_reducePoleRaw (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : PoleEquiv α lam R (reducePoleRaw α lam R) := by
  intro j i
  have hη_le := poleRedExp_le_fst α lam R j
  have hv_le : (R j).1.1 ≤ lam j := (R j).1.2
  have hv_add : ((R j).1.1 - poleRedExp α lam R j) + poleRedExp α lam R j = (R j).1.1 :=
    Nat.sub_add_cancel hη_le
  dsimp only [reducePoleRaw]; split_ifs with htop
  · have hv_eq : (R j).1.1 = lam j := by omega
    have hv'_eq : (R j).1.1 - poleRedExp α lam R j = lam j := by omega
    have hzero : qmk (α j) (lam j) ((X - C (α j)) ^ lam j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change qmk (α j) (lam j) ((X - C (α j)) ^ ((R j).1.1 - poleRedExp α lam R j)) * (R j).2 i =
      qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) * 1
    rw [hv'_eq, hv_eq, hzero, zero_mul, zero_mul]
  · have hv'_lt : (R j).1.1 - poleRedExp α lam R j < lam j := Nat.lt_of_not_le htop
    let m' := (X - C (α j)) ^ (lam j - ((R j).1.1 - poleRedExp α lam R j))
    let p := quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)
    let q := p / (X - C (α j)) ^ poleRedExp α lam R j
    have hmul_q : (X - C (α j)) ^ poleRedExp α lam R j * q = p :=
      EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow (poleRedExp α lam R j)).ne_zero
        ((le_truncVal_iff_of_le (α j) hη_le p).mp (poleRedExp_le_coord α lam R j i))
    have hrem_p : (R j).2 i = qmk (α j) (lam j) p :=
      (mk_quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)).symm
    have hrem_q : Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
        (quotRem m' (Ideal.Quotient.mk (Ideal.span {m'}) q)) = qmk (α j) (lam j) (q % m') := by
      rw [quotRem_mk]
    dsimp only [m'] at hrem_q
    change qmk (α j) (lam j) ((X - C (α j)) ^ ((R j).1.1 - poleRedExp α lam R j)) * (R j).2 i =
      qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) * _
    symm
    rw [hrem_q, hrem_p, ← RingHom.map_mul (qmk (α j) (lam j)),
      ← RingHom.map_mul (qmk (α j) (lam j)), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hdiv : q = m' * (q / m') + q % m' := (EuclideanDomain.div_add_mod q m').symm
    have hk : q % m' - q = m' * -(q / m') := by
      calc q % m' - q = q % m' - (m' * (q / m') + q % m') := by conv_lhs => rhs; rw [hdiv]
        _ = m' * -(q / m') := by rw [sub_add_cancel_right, mul_neg]
    have hpow : (X - C (α j)) ^ lam j =
        (X - C (α j)) ^ ((R j).1.1 - poleRedExp α lam R j) * m' := by
      rw [← pow_add, Nat.add_sub_cancel' hv'_lt.le]
    refine ⟨(X - C (α j)) ^ poleRedExp α lam R j * -(q / m'), ?_⟩
    calc (X - C (α j)) ^ (R j).1.1 * (q % m') -
          (X - C (α j)) ^ ((R j).1.1 - poleRedExp α lam R j) * p
        = (X - C (α j)) ^ (R j).1.1 * (q % m' - q) := by
          rw [← hmul_q, ← mul_assoc, ← pow_add, hv_add, mul_sub]
      _ = (X - C (α j)) ^ lam j * ((X - C (α j)) ^ poleRedExp α lam R j * -(q / m')) := by
          rw [hk]
          conv_lhs =>
            lhs
            rw [← hv_add, pow_add]
          conv_rhs =>
            lhs
            rw [hpow]
          ring

private lemma poleRedExp_eq_zero_of_isReduced (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R) (j : ι) :
    poleRedExp α lam R j = 0 := by
  by_cases hv : (R j).1.1 = 0
  · exact Nat.eq_zero_of_le_zero (hv ▸ poleRedExp_le_fst α lam R j)
  · obtain ⟨i₀, hi₀⟩ := hR j (Nat.pos_of_ne_zero hv)
    have hle := poleRedExp_le_coord α lam R j i₀
    have hne : quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀) ≠ 0 := fun h ↦ hi₀ (h ▸ dvd_zero _)
    rw [truncVal_of_ne_zero hne, rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hi₀),
      zero_min] at hle
    exact Nat.eq_zero_of_le_zero hle

private lemma reducePoleRaw_coord_eq (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (j : ι) {η : ℕ} (hη : poleRedExp α lam R j = η) :
    reducePoleRaw α lam R j =
      (⟨(R j).1.1 - η, Nat.le_trans (Nat.sub_le _ _) (R j).1.2⟩,
        fun i ↦ if lam j ≤ (R j).1.1 - η then 1
          else qmk (α j) (lam j) (quotRem ((X - C (α j)) ^ (lam j - ((R j).1.1 - η)))
            (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - ((R j).1.1 - η))})
              (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i) / (X - C (α j)) ^ η)))) := by
  subst hη; rfl

/-- Coordinatewise characterization of `PoleEquiv` on reduced representatives: valuations agree
and `(X - α_j) ^ v_j * (r₁ - r₂) = 0 mod (X - α_j) ^ λ_j`. -/
theorem poleEquiv_iff_coord_of_isReducedPoleRaw (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {R₁ R₂ : PoleRawWord F α lam ℓ}
    (h₁ : IsReducedPoleRaw α lam R₁) (h₂ : IsReducedPoleRaw α lam R₂) :
    PoleEquiv α lam R₁ R₂ ↔
      ∀ j : ι, (R₁ j).1 = (R₂ j).1 ∧
        ∀ i : Fin ℓ, Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
          ((X - C (α j)) ^ (R₁ j).1.1) * ((R₁ j).2 i - (R₂ j).2 i) = 0 := by
  constructor
  · intro heq j
    have hv₁_le := (R₁ j).1.2; have hv₂_le := (R₂ j).1.2
    have hv_eq : (R₁ j).1.1 = (R₂ j).1.1 := by
      rcases lt_trichotomy (R₁ j).1.1 (R₂ j).1.1 with hlt | hveq | hgt
      · obtain ⟨i₀, hi₀⟩ := h₂ j (by omega)
        have hval := quotTruncVal_pow_mul_sub_pow_mul (α j) hlt hv₂_le
          ((R₁ j).2 i₀) ((R₂ j).2 i₀) hi₀
        rw [sub_eq_zero.mpr (heq j i₀).symm, quotTruncVal_zero] at hval; omega
      · exact hveq
      · obtain ⟨i₀, hi₀⟩ := h₁ j (by omega)
        have hval := quotTruncVal_pow_mul_sub_pow_mul (α j) hgt hv₁_le
          ((R₂ j).2 i₀) ((R₁ j).2 i₀) hi₀
        rw [sub_eq_zero.mpr (heq j i₀), quotTruncVal_zero] at hval; omega
    refine ⟨Subtype.ext hv_eq, fun i ↦ ?_⟩
    have hi := heq j i; rw [← hv_eq] at hi; rw [mul_sub, sub_eq_zero]; exact hi
  · intro h j i
    obtain ⟨hv_eq, hi⟩ := h j; have hi' := hi i; rw [mul_sub, sub_eq_zero] at hi'
    rw [← congrArg Subtype.val hv_eq]; exact hi'

/-- Canonical uniqueness of reduced representatives: for reduced `R₁, R₂`, `PoleEquiv α lam R₁ R₂`
holds if and only if `reducePoleRaw α lam R₁ = reducePoleRaw α lam R₂`. -/
theorem poleEquiv_iff_of_isReducedPoleRaw (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {R₁ R₂ : PoleRawWord F α lam ℓ}
    (h₁ : IsReducedPoleRaw α lam R₁) (h₂ : IsReducedPoleRaw α lam R₂) :
    PoleEquiv α lam R₁ R₂ ↔ reducePoleRaw α lam R₁ = reducePoleRaw α lam R₂ := by
  constructor
  · intro heq; have hcoord := (poleEquiv_iff_coord_of_isReducedPoleRaw α lam h₁ h₂).mp heq
    funext j; have hη₁ := poleRedExp_eq_zero_of_isReduced α lam h₁ j
    have hη₂ := poleRedExp_eq_zero_of_isReduced α lam h₂ j
    obtain ⟨hv_eq, hi⟩ := hcoord j; have hv_val := congrArg Subtype.val hv_eq
    rw [reducePoleRaw_coord_eq α lam R₁ j hη₁, reducePoleRaw_coord_eq α lam R₂ j hη₂]
    apply Prod.ext
    · exact Subtype.ext (by simp [hv_val])
    · funext i
      simp only [Nat.sub_zero, pow_zero, EuclideanDomain.div_one]
      refine ite_qmk_quotRem_congr (α j) (lam j) hv_val fun htop ↦ ?_
      have hlt : (R₂ j).1.1 < lam j := Nat.lt_of_not_le htop
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hi' := hi i
      nth_rw 1 [← mk_quotRem ((X - C (α j)) ^ lam j) ((R₁ j).2 i),
        ← mk_quotRem ((X - C (α j)) ^ lam j) ((R₂ j).2 i)] at hi'
      rw [← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi'
      have hpow : (X - C (α j)) ^ lam j =
          (X - C (α j)) ^ (R₂ j).1.1 * (X - C (α j)) ^ (lam j - (R₂ j).1.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hv_val] at hi'
      conv at hi' =>
        lhs
        rw [hpow]
      exact (mul_dvd_mul_iff_left ((monic_X_sub_C (α j)).pow _).ne_zero).mp hi'
  · intro hred j i
    have hv₁ : (reducePoleRaw α lam R₁ j).1.1 = (R₁ j).1.1 := by
      rw [reducePoleRaw_coord_eq α lam R₁ j (poleRedExp_eq_zero_of_isReduced α lam h₁ j)]
      exact Nat.sub_zero _
    have hv₂ : (reducePoleRaw α lam R₂ j).1.1 = (R₂ j).1.1 := by
      rw [reducePoleRaw_coord_eq α lam R₂ j (poleRedExp_eq_zero_of_isReduced α lam h₂ j)]
      exact Nat.sub_zero _
    have hfv : (R₁ j).1.1 = (R₂ j).1.1 := by
      rw [← hv₁, ← hv₂, congrArg (fun R ↦ (R j).1.1) hred]
    have hsr : (reducePoleRaw α lam R₁ j).2 i = (reducePoleRaw α lam R₂ j).2 i :=
      congrArg (fun R ↦ (R j).2 i) hred
    have h1 := poleEquiv_reducePoleRaw α lam R₁ j i
    have h2 := poleEquiv_reducePoleRaw α lam R₂ j i
    rw [hv₁, hfv, hsr] at h1; rw [hv₂] at h2; rw [hfv]; exact h1.trans h2.symm

/-- Idempotence of `reducePoleRaw`. -/
@[simp]
theorem reducePoleRaw_idem (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) :
    reducePoleRaw α lam (reducePoleRaw α lam R) = reducePoleRaw α lam R := by
  let R₁ := reducePoleRaw α lam R
  have hR₁ : IsReducedPoleRaw α lam R₁ := isReducedPoleRaw_reducePoleRaw α lam R
  funext j
  have hη : poleRedExp α lam R₁ j = 0 := poleRedExp_eq_zero_of_isReduced α lam hR₁ j
  rw [reducePoleRaw_coord_eq α lam R₁ j hη]
  apply Prod.ext
  · exact Subtype.ext (Nat.sub_zero _)
  · funext i
    simp only [Nat.sub_zero, pow_zero, EuclideanDomain.div_one]
    by_cases htop : lam j ≤ (R₁ j).1.1
    · simp only [htop, ↓reduceIte]
      symm
      change (if lam j ≤ (R₁ j).1.1 then 1 else _) = 1
      simp only [htop, ↓reduceIte]
    · simp only [htop, ↓reduceIte]
      let m₁ := (X - C (α j)) ^ (lam j - ((R j).1.1 - poleRedExp α lam R j))
      let r := quotRem m₁ (Ideal.Quotient.mk (Ideal.span {m₁})
        (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i) / (X - C (α j)) ^ poleRedExp α lam R j))
      have hR₁_eq : (R₁ j).2 i = qmk (α j) (lam j) r := by
        change (if lam j ≤ (R₁ j).1.1 then 1 else qmk (α j) (lam j) r) = qmk (α j) (lam j) r
        simp only [htop, ↓reduceIte]
      have hv₁_eq : (R₁ j).1.1 = (R j).1.1 - poleRedExp α lam R j := rfl
      have hr_deg_m₁ : r.degree < m₁.degree :=
        degree_quotRem_lt ((monic_X_sub_C (α j)).pow _).ne_zero _
      have hr_deg_m : r.degree < ((X - C (α j)) ^ lam j).degree :=
        hr_deg_m₁.trans_le (degree_pow_X_sub_C_le (α j) (Nat.sub_le (lam j) _))
      have hqr : quotRem ((X - C (α j)) ^ lam j) (qmk (α j) (lam j) r) = r := by
        rw [quotRem_mk, (mod_eq_self_iff ((monic_X_sub_C (α j)).pow (lam j)).ne_zero).mpr hr_deg_m]
      rw [hR₁_eq, hqr]
      have hsub : m₁ = (X - C (α j)) ^ (lam j - (R₁ j).1.1) := by rw [hv₁_eq]
      change qmk (α j) (lam j) (quotRem ((X - C (α j)) ^ (lam j - (R₁ j).1.1))
        (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - (R₁ j).1.1)}) r)) =
        qmk (α j) (lam j) r
      rw [quotRem_mk, ← hsub,
        (mod_eq_self_iff ((monic_X_sub_C (α j)).pow _).ne_zero).mpr hr_deg_m₁]

/-- Setoid on `PoleRawWord F α lam ℓ` identifying raw words with the same canonical reduction. -/
def poleRawSetoid (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) : Setoid (PoleRawWord F α lam ℓ) where
  r R₁ R₂ := reducePoleRaw α lam R₁ = reducePoleRaw α lam R₂
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- Equivalence relation of `poleRawSetoid` in terms of `reducePoleRaw`. -/
@[simp]
theorem poleRawSetoid_r_iff (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R₁ R₂ : PoleRawWord F α lam ℓ) :
    (poleRawSetoid α lam ℓ).r R₁ R₂ ↔ reducePoleRaw α lam R₁ = reducePoleRaw α lam R₂ :=
  Iff.rfl

end AmbientSpace

/-- Ambient space of received multi-precision words with poles, quotiented by `poleRawSetoid`. -/
abbrev PoleWord (F : Type*) {ι : Type*} [Field F] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) : Type _ :=
  Quotient (poleRawSetoid α lam ℓ)

/-! ### 3. Reduced Representatives, Equivalence Identities, and Code Embedding -/

section RepresentativesAndCode

variable {F ι : Type*} [Field F]

/-- Equality of quotient classes in `PoleWord` holds if and only if their canonical reductions
coincide. -/
theorem poleWord_mk_eq_mk_iff (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R₁ R₂ : PoleRawWord F α lam ℓ) :
    (⟦R₁⟧ : PoleWord F α lam ℓ) = ⟦R₂⟧ ↔ reducePoleRaw α lam R₁ = reducePoleRaw α lam R₂ :=
  Quotient.eq

/-- Canonical reduced representative `PoleWord.rep w : PoleRawWord F α lam ℓ`. -/
def PoleWord.rep {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ} :
    PoleWord F α lam ℓ → PoleRawWord F α lam ℓ :=
  Quotient.lift (reducePoleRaw α lam) fun _ _ h ↦ h

/-- Evaluation of `PoleWord.rep` on a quotient class `⟦R⟧`. -/
@[simp, grind =]
theorem PoleWord.rep_mk (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) :
    PoleWord.rep (⟦R⟧ : PoleWord F α lam ℓ) = reducePoleRaw α lam R := by
  rfl

/-- Every canonical representative `PoleWord.rep w` is reduced. -/
theorem isReducedPoleRaw_rep {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ} (w : PoleWord F α lam ℓ) :
    IsReducedPoleRaw α lam (PoleWord.rep w) :=
  Quotient.inductionOn w fun R ↦ isReducedPoleRaw_reducePoleRaw α lam R

/-- Re-quotienting `PoleWord.rep w` recovers `w`. -/
@[simp]
theorem mk_rep {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ} (w : PoleWord F α lam ℓ) :
    (⟦PoleWord.rep w⟧ : PoleWord F α lam ℓ) = w :=
  Quotient.inductionOn w fun R ↦ Quotient.sound (reducePoleRaw_idem α lam R)

/-- Every equivalence class in `PoleWord` contains a reduced representative. -/
theorem exists_reduced_rep {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ} (w : PoleWord F α lam ℓ) :
    ∃ R : PoleRawWord F α lam ℓ, IsReducedPoleRaw α lam R ∧ (⟦R⟧ : PoleWord F α lam ℓ) = w :=
  ⟨PoleWord.rep w, isReducedPoleRaw_rep w, mk_rep w⟩

/-- Equality of quotient classes `⟦R₁⟧ = ⟦R₂⟧` for reduced representatives coincides with
`PoleEquiv`. -/
theorem mk_eq_mk_iff_of_isReducedPoleRaw (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {R₁ R₂ : PoleRawWord F α lam ℓ}
    (h₁ : IsReducedPoleRaw α lam R₁) (h₂ : IsReducedPoleRaw α lam R₂) :
    (⟦R₁⟧ : PoleWord F α lam ℓ) = ⟦R₂⟧ ↔ PoleEquiv α lam R₁ R₂ :=
  (poleWord_mk_eq_mk_iff α lam R₁ R₂).trans (poleEquiv_iff_of_isReducedPoleRaw α lam h₁ h₂).symm

/-- First equivalence identity: raw words with the same valuation vector satisfy `PoleEquiv` if
and only if their residue vectors agree modulo `(X - α_j) ^ (λ_j - v_j)`. -/
theorem poleEquiv_same_val_iff (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {R₁ R₂ : PoleRawWord F α lam ℓ} (hv : ∀ j : ι, (R₁ j).1 = (R₂ j).1) :
    PoleEquiv α lam R₁ R₂ ↔
      ∀ (j : ι) (i : Fin ℓ),
        Ideal.Quotient.factor
          (Ideal.span_singleton_le_span_singleton.mpr
            (pow_dvd_pow (X - C (α j)) (Nat.sub_le (lam j) (R₁ j).1.1))) ((R₁ j).2 i) =
        Ideal.Quotient.factor
          (Ideal.span_singleton_le_span_singleton.mpr
            (pow_dvd_pow (X - C (α j)) (Nat.sub_le (lam j) (R₁ j).1.1))) ((R₂ j).2 i) := by
  refine forall_congr' fun j ↦ forall_congr' fun i ↦ ?_
  obtain ⟨p₁, hp₁⟩ := Ideal.Quotient.mk_surjective ((R₁ j).2 i)
  obtain ⟨p₂, hp₂⟩ := Ideal.Quotient.mk_surjective ((R₂ j).2 i)
  rw [← hp₁, ← hp₂, ← congrArg Subtype.val (hv j), Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, ← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.Quotient.eq,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← mul_sub]
  have hpow : (X - C (α j)) ^ lam j =
      (X - C (α j)) ^ (R₁ j).1.1 * (X - C (α j)) ^ (lam j - (R₁ j).1.1) := by
    rw [← pow_add, Nat.add_sub_cancel' (R₁ j).1.2]
  conv_lhs =>
    lhs
    rw [hpow]
  rw [mul_dvd_mul_iff_left ((monic_X_sub_C (α j)).pow _).ne_zero]

/-- Second equivalence identity: shifting the valuation `v_j` by `δ_j` and multiplying the residue
vector by `(X - α_j) ^ δ_j` produces a `PoleEquiv`-equivalent raw word whenever
`v_j + δ_j ≤ λ_j`. -/
theorem poleEquiv_shift_val (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (δ : ι → ℕ) (hδ : ∀ j : ι, (R j).1.1 + δ j ≤ lam j) :
    PoleEquiv α lam R (fun j ↦ (⟨(R j).1.1 + δ j, hδ j⟩,
      fun i ↦ Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
        ((X - C (α j)) ^ δ j) * (R j).2 i)) := by
  intro j i
  dsimp only
  rw [pow_add, map_mul, mul_assoc]

/-- Shifting a reduced raw word by `δ_j ≤ v_j` (with `v_j + δ_j ≤ λ_j`) preserves its canonical
reduction and hence its class in `PoleWord`. -/
theorem mk_shift_val_eq_mk (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    (δ : ι → ℕ) (hδ_le : ∀ j : ι, δ j ≤ (R j).1.1)
    (hδ : ∀ j : ι, (R j).1.1 + δ j ≤ lam j) :
    (⟦fun j ↦ (⟨(R j).1.1 + δ j, hδ j⟩,
        fun i ↦ Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
          ((X - C (α j)) ^ δ j) * (R j).2 i)⟧ : PoleWord F α lam ℓ) = ⟦R⟧ := by
  let R' : PoleRawWord F α lam ℓ := fun j ↦ (⟨(R j).1.1 + δ j, hδ j⟩,
    fun i ↦ qmk (α j) (lam j) ((X - C (α j)) ^ δ j) * (R j).2 i)
  rw [poleWord_mk_eq_mk_iff]
  funext j
  have hη : poleRedExp α lam R j = 0 := poleRedExp_eq_zero_of_isReduced α lam hR j
  by_cases hδ0 : δ j = 0
  · have hRj : R' j = R j := by
      apply Prod.ext
      · exact Subtype.ext (by dsimp [R']; omega)
      · funext i; simp [R', hδ0]
    have hη' : poleRedExp α lam R' j = 0 := by
      by_cases hℓ : 0 < ℓ
      · simp only [poleRedExp, hℓ, ↓reduceDIte, hRj]; simpa [poleRedExp, hℓ] using hη
      · simp only [poleRedExp, hℓ, ↓reduceDIte, hRj]; simpa [poleRedExp, hℓ] using hη
    rw [reducePoleRaw_coord_eq α lam R' j hη', reducePoleRaw_coord_eq α lam R j hη]
    apply Prod.ext
    · exact Subtype.ext (by dsimp only [R']; rw [hδ0, add_zero])
    · funext i
      simp only [Nat.sub_zero, pow_zero, EuclideanDomain.div_one]
      refine ite_qmk_quotRem_congr (α j) (lam j)
        (by dsimp only [R']; rw [hδ0, add_zero]) fun _ ↦ ?_
      dsimp only [R']; rw [hδ0, pow_zero, map_one, one_mul]
  · have hδ_pos : 0 < δ j := Nat.pos_of_ne_zero hδ0
    have hv_pos : 0 < (R j).1.1 := lt_of_lt_of_le hδ_pos (hδ_le j)
    have hδ_lt : δ j < lam j := by have := hδ j; have := hδ_le j; omega
    obtain ⟨i₀, hi₀⟩ := hR j hv_pos
    have hℓ : 0 < ℓ := i₀.pos
    have hdvd_rem : ∀ i : Fin ℓ, (X - C (α j)) ^ δ j ∣
        quotRem ((X - C (α j)) ^ lam j) ((R' j).2 i) := fun i ↦ by
      have h1 : (R' j).2 i =
          qmk (α j) (lam j) ((X - C (α j)) ^ δ j *
            quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)) := by
        dsimp only [R']; rw [map_mul, mk_quotRem]
      have hsub : quotRem ((X - C (α j)) ^ lam j) ((R' j).2 i) -
          (X - C (α j)) ^ δ j * quotRem ((X - C (α j)) ^ lam j) ((R j).2 i) ∈
            Ideal.span {(X - C (α j)) ^ lam j} := by
        rw [← Ideal.Quotient.eq, mk_quotRem, h1]
      have h2 : (X - C (α j)) ^ δ j ∣
          quotRem ((X - C (α j)) ^ lam j) ((R' j).2 i) -
            (X - C (α j)) ^ δ j * quotRem ((X - C (α j)) ^ lam j) ((R j).2 i) :=
        (pow_dvd_pow (X - C (α j)) hδ_lt.le).trans (Ideal.mem_span_singleton.mp hsub)
      have h3 := dvd_add h2 (dvd_mul_right ((X - C (α j)) ^ δ j)
        (quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)))
      rwa [sub_add_cancel] at h3
    have hη' : poleRedExp α lam R' j = δ j := by
      apply le_antisymm
      · have hle := poleRedExp_le_coord α lam R' j i₀
        have h1 : (R' j).2 i₀ = qmk (α j) (lam j)
            ((X - C (α j)) ^ δ j * quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀)) := by
          dsimp only [R']; rw [map_mul, mk_quotRem]
        have htv : truncVal (α j) (lam j) (quotRem ((X - C (α j)) ^ lam j) ((R' j).2 i₀)) =
            δ j := by
          rw [← quotTruncVal_mk, mk_quotRem, h1, quotTruncVal_mk, truncVal_X_sub_C_pow_mul]
          have hne : quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀) ≠ 0 :=
            fun h ↦ hi₀ (h ▸ dvd_zero _)
          rw [truncVal_of_ne_zero hne, rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hi₀),
            zero_min, add_zero, min_eq_left hδ_lt.le]
        have htv' : truncVal (α j) ((R' j).1.1)
            (quotRem ((X - C (α j)) ^ lam j) ((R' j).2 i₀)) ≤ δ j := by
          by_contra hgt; push Not at hgt
          have hdvd1 := (le_truncVal_iff (α j) (δ j + 1) _ _).mp hgt
          have hdvd2 := (le_truncVal_iff_of_le (α j) (by omega : δ j + 1 ≤ lam j) _).mpr hdvd1.2
          omega
        exact hle.trans htv'
      · simp only [poleRedExp, hℓ, ↓reduceDIte, le_min_iff]
        exact ⟨Nat.le_add_left _ _, Finset.le_inf' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ _ fun i _ ↦
          (le_truncVal_iff_of_le (α j) (Nat.le_add_left _ _) _).mpr (hdvd_rem i)⟩
    rw [reducePoleRaw_coord_eq α lam R' j hη', reducePoleRaw_coord_eq α lam R j hη]
    apply Prod.ext
    · exact Subtype.ext (by dsimp only [R']; rw [Nat.add_sub_cancel, Nat.sub_zero])
    · funext i
      simp only [Nat.sub_zero, pow_zero, EuclideanDomain.div_one]
      have hv_eq' : (R' j).1.1 - δ j = (R j).1.1 := by dsimp only [R']; exact Nat.add_sub_cancel _ _
      refine ite_qmk_quotRem_congr (α j) (lam j) hv_eq' fun htop ↦ ?_
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hmul_q : (X - C (α j)) ^ δ j *
          (quotRem ((X - C (α j)) ^ lam j) ((R' j).2 i) / (X - C (α j)) ^ δ j) =
          quotRem ((X - C (α j)) ^ lam j) ((R' j).2 i) :=
        EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow _).ne_zero (hdvd_rem i)
      have hsub : (X - C (α j)) ^ lam j ∣
          quotRem ((X - C (α j)) ^ lam j) ((R' j).2 i) -
            (X - C (α j)) ^ δ j * quotRem ((X - C (α j)) ^ lam j) ((R j).2 i) := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, mk_quotRem]
        dsimp only [R']; rw [map_mul, mk_quotRem]
      rw [← hmul_q, ← mul_sub] at hsub
      have hpow : (X - C (α j)) ^ lam j =
          (X - C (α j)) ^ δ j * (X - C (α j)) ^ (lam j - δ j) := by
        rw [← pow_add, Nat.add_sub_cancel' hδ_lt.le]
      conv at hsub =>
        lhs
        rw [hpow]
      rw [mul_dvd_mul_iff_left ((monic_X_sub_C (α j)).pow _).ne_zero] at hsub
      exact (pow_dvd_pow (X - C (α j)) (Nat.sub_le_sub_left (hδ_le j) (lam j))).trans hsub

/-- Multi-precision evaluation of a reduced tuple `(f, g)` is always reduced. -/
theorem isReducedPoleRaw_multiPrecEval (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g) :
    IsReducedPoleRaw α lam (multiPrecEval α lam ℓ f g) := by
  intro j hv
  have hgnz : g ≠ 0 := ((isReducedTuple_def f g).mp hred).1
  have hv' : 0 < truncVal (α j) (lam j) g := hv
  have hv_pos : 0 < g.rootMultiplicity (α j) := by
    rw [truncVal_of_ne_zero hgnz] at hv'; exact lt_of_lt_of_le hv' (min_le_left _ _)
  obtain ⟨i₀, hi₀⟩ := exists_not_dvd_of_isReducedTuple hred
    ((dvd_pow_self _ (Nat.ne_of_gt hv_pos)).trans (pow_rootMultiplicity_dvd g (α j)))
  exact ⟨i₀, not_X_sub_C_dvd_quotRem_multiPrecLocalEval α lam hgnz hv' hi₀⟩

/-- Canonical reduction fixes `multiPrecEval α lam ℓ f g` whenever `(f, g)` is reduced. -/
theorem reducePoleRaw_multiPrecEval (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g) :
    reducePoleRaw α lam (multiPrecEval α lam ℓ f g) = multiPrecEval α lam ℓ f g := by
  have hgnz : g ≠ 0 := ((isReducedTuple_def f g).mp hred).1
  have hredR := isReducedPoleRaw_multiPrecEval α lam ℓ hred
  funext j
  have hη : poleRedExp α lam (multiPrecEval α lam ℓ f g) j = 0 :=
    poleRedExp_eq_zero_of_isReduced α lam hredR j
  rw [reducePoleRaw_coord_eq α lam (multiPrecEval α lam ℓ f g) j hη]
  apply Prod.ext
  · exact Subtype.ext (Nat.sub_zero _)
  · funext i
    simp only [Nat.sub_zero, pow_zero, EuclideanDomain.div_one, multiPrecEval_snd,
      multiPrecLocalEval_def]
    by_cases hle : lam j ≤ g.rootMultiplicity (α j)
    · have hv_ge : lam j ≤ (multiPrecEval α lam ℓ f g j).1.1 := by
        rw [multiPrecEval_fst, truncVal_of_ne_zero hgnz]
        exact le_min hle le_rfl
      simp only [hv_ge, hle, ↓reduceIte]
    · have hlt : g.rootMultiplicity (α j) < lam j := Nat.lt_of_not_le hle
      have hv_eq : ((multiPrecEval α lam ℓ f g j).1 : ℕ) = g.rootMultiplicity (α j) := by
        rw [multiPrecEval_fst, truncVal_of_ne_zero hgnz]
        exact min_eq_left hlt.le
      have hcong : ∀ {v₁ v₂ : ℕ}, v₁ = v₂ → ∀ (p : F[X]),
          (if lam j ≤ v₁ then (1 : F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j})
            else qmk (α j) (lam j) (quotRem ((X - C (α j)) ^ (lam j - v₁))
              (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - v₁)}) p))) =
          (if lam j ≤ v₂ then 1
            else qmk (α j) (lam j) (quotRem ((X - C (α j)) ^ (lam j - v₂))
              (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - v₂)}) p))) := by
        intro v₁ v₂ hv p; subst hv; rfl
      rw [hcong hv_eq]
      simp only [hle, ↓reduceIte]
      let m₁ := (X - C (α j)) ^ (lam j - g.rootMultiplicity (α j))
      let r := quotRem m₁ (Ideal.Quotient.mk (Ideal.span {m₁}) (f i) *
        Ring.inverse (Ideal.Quotient.mk (Ideal.span {m₁})
          (g / (X - C (α j)) ^ g.rootMultiplicity (α j))))
      have hr_deg_m₁ : r.degree < m₁.degree :=
        degree_quotRem_lt ((monic_X_sub_C (α j)).pow _).ne_zero _
      have hr_deg_m : r.degree < ((X - C (α j)) ^ lam j).degree :=
        hr_deg_m₁.trans_le (degree_pow_X_sub_C_le (α j) (Nat.sub_le (lam j) _))
      have hqr : quotRem ((X - C (α j)) ^ lam j)
          (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) r) = r := by
        rw [quotRem_mk,
          (mod_eq_self_iff ((monic_X_sub_C (α j)).pow (lam j)).ne_zero).mpr hr_deg_m]
      change qmk (α j) (lam j) (quotRem m₁ (Ideal.Quotient.mk (Ideal.span {m₁})
        (quotRem ((X - C (α j)) ^ lam j)
          (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) r)))) =
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) r
      rw [hqr, quotRem_mk,
        (mod_eq_self_iff ((monic_X_sub_C (α j)).pow _).ne_zero).mpr hr_deg_m₁]

/-- Embedding of the multi-precision evaluation `Ev^∞(f / g)` into the ambient quotient
`PoleWord F α lam ℓ`. -/
def multiPrecEvalWord (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) (g : F[X]) : PoleWord F α lam ℓ :=
  ⟦multiPrecEval α lam ℓ f g⟧

/-- Definitional expansion of `multiPrecEvalWord`. -/
theorem multiPrecEvalWord_def (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) (g : F[X]) :
    multiPrecEvalWord α lam ℓ f g = ⟦multiPrecEval α lam ℓ f g⟧ := by
  rfl

/-- Canonical representative of `multiPrecEvalWord α lam ℓ f g` for a reduced tuple `(f, g)`. -/
theorem rep_multiPrecEvalWord (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g) :
    PoleWord.rep (multiPrecEvalWord α lam ℓ f g) = multiPrecEval α lam ℓ f g := by
  rw [multiPrecEvalWord_def, PoleWord.rep_mk]
  exact reducePoleRaw_multiPrecEval α lam ℓ hred

/-- Scaling `(f, g)` by a polynomial unit `u : F[X]` preserves `multiPrecEvalWord`. -/
theorem multiPrecEvalWord_mul_unit (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) {g u : F[X]} (hg : g ≠ 0) (hu : IsUnit u) :
    multiPrecEvalWord α lam ℓ (fun i ↦ f i * u) (g * u) = multiPrecEvalWord α lam ℓ f g := by
  rw [multiPrecEvalWord_def, multiPrecEvalWord_def, multiPrecEval_mul_unit α lam ℓ f hg hu]

/-- Simultaneous rational function code with poles `SRF^∞_ℓ(M; d_f, d_g)` as a subset of
`PoleWord F α lam ℓ`. -/
def srfPoleCode (α : ι → F) (lam : ι → ℕ) (ℓ d_f d_g : ℕ) : Set (PoleWord F α lam ℓ) :=
  {w | ∃ (f : Fin ℓ → F[X]) (g : F[X]),
    (∀ i, (f i).degree < (d_f : WithBot ℕ)) ∧ g.degree < (d_g : WithBot ℕ) ∧
    IsReducedTuple f g ∧ multiPrecEvalWord α lam ℓ f g = w}

/-- Definitional expansion of `srfPoleCode`. -/
theorem srfPoleCode_def (α : ι → F) (lam : ι → ℕ) (ℓ d_f d_g : ℕ) :
    srfPoleCode α lam ℓ d_f d_g =
      {w : PoleWord F α lam ℓ | ∃ (f : Fin ℓ → F[X]) (g : F[X]),
        (∀ i, (f i).degree < (d_f : WithBot ℕ)) ∧ g.degree < (d_g : WithBot ℕ) ∧
        IsReducedTuple f g ∧ multiPrecEvalWord α lam ℓ f g = w} := by
  rfl

/-- Membership characterization for `srfPoleCode`. -/
@[simp, grind =]
theorem mem_srfPoleCode_iff (α : ι → F) (lam : ι → ℕ) (ℓ d_f d_g : ℕ)
    (w : PoleWord F α lam ℓ) :
    w ∈ srfPoleCode α lam ℓ d_f d_g ↔
      ∃ (f : Fin ℓ → F[X]) (g : F[X]),
        (∀ i, (f i).degree < (d_f : WithBot ℕ)) ∧ g.degree < (d_g : WithBot ℕ) ∧
        IsReducedTuple f g ∧ multiPrecEvalWord α lam ℓ f g = w := by
  rw [srfPoleCode_def]; exact Iff.rfl

end RepresentativesAndCode

end Papers.arxiv_2508_05284
