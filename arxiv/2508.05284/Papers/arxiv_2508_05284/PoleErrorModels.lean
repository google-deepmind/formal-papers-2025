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
public import Papers.arxiv_2508_05284.HybridDecoding
public import Papers.arxiv_2508_05284.PoleAmbient
public import Papers.arxiv_2508_05284.PoleMinDist
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import PaperLib.InformationTheory.Coding.RationalFunction.SplitPolynomial
public import PaperLib.InformationTheory.Coding.RationalFunction.CoprimeTupleCount
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Algebra.Field.ZMod

/-!
# Hybrid Error Models for Simultaneous Rational Function Codes with Poles

Formalizes Section 4.4 of `arXiv:2508.05284v1` (`main.tex`, lines 2152–2263) under standard Lean
axioms: finiteness of `PoleRawWord` and `PoleWord`, Pole Hybrid Error Model 1 (`HYB^∞_{Λ_v, Λ_e}`)
and Lemma 4.17, the boundary counterexample at
`μ_j = ν_{α_j}(g) > 0`, and Pole Hybrid Error Model 2 (`HYB^∞_{Λ_v, ≤ Λ_{m,e}}`) with its exact
cardinality and disjoint partition into Model 1 level sets.

## Formalization notes

* Section 4.4 / Lemma 4.17 (`main.tex` lines 2177, 2214–2238): at evaluation-error positions with
  `ν_{α_j}(g) > 0`, the boundary case
  `μ_j = ν_{α_j}(g)` omits one leading vector due to reducedness, breaking the bijection onto
  `coprimeTupleSet Λ_e 1 ℓ` (`poleHybModel1_boundary_counterexample`); requiring strict
  `ν_{α_j}(g) < μ_j` when `0 < ν_{α_j}(g)` restores the bijection and uniformity.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_05284

open Polynomial

/-! ### Private Algebraic and Representative Helpers -/

section PrivateHelpers
variable {F ι : Type*} [Field F]

private abbrev qmk (a : F) (k : ℕ) : F[X] →+* F[X] ⧸ Ideal.span {(X - C a) ^ k} :=
  Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k})

private abbrev qfac (a : F) (k v : ℕ) :
    F[X] ⧸ Ideal.span {(X - C a) ^ k} →+* F[X] ⧸ Ideal.span {(X - C a) ^ (k - v)} :=
  Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (X - C a) (Nat.sub_le k v)))

private def canonCoord (a : F) (k v : ℕ) (x : F[X] ⧸ Ideal.span {(X - C a) ^ k}) :
    F[X] ⧸ Ideal.span {(X - C a) ^ k} :=
  if k ≤ v then 1 else qmk a k (quotRem ((X - C a) ^ (k - v)) (qfac a k v x))

private theorem not_dvd_of_isCoprime {Λ₁ Λ₂ : F[X]} (hcop : IsCoprime Λ₁ Λ₂) {a : F}
    (h₁ : X - C a ∣ Λ₁) : ¬ (X - C a ∣ Λ₂) := fun h₂ ↦
  (irreducible_X_sub_C a).not_isUnit (hcop.isUnit_of_dvd' h₁ h₂)

private theorem isUnit_qmk_of_not_dvd (a : F) {p : F[X]} (hp : ¬ (X - C a ∣ p)) (k : ℕ) :
    IsUnit (qmk a k p) := by
  obtain ⟨u, v, huv⟩ := ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hp).pow_left.symm
  have hmk := congrArg (qmk a k) huv
  have hz : qmk a k ((X - C a) ^ k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_add, map_mul, map_mul, hz, mul_zero, add_zero, map_one] at hmk
  exact isUnit_iff_exists_inv.mpr ⟨qmk a k u, by rw [mul_comm]; exact hmk⟩

private theorem poleErrorLocator_eq_srfErrorLocator [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (w₁ w₂ : PoleWord F α lam ℓ) :
    poleErrorLocator hℓ α lam w₁ w₂ = srfErrorLocator hℓ α lam (poleRelErrorCol α lam w₁ w₂) 0 := by
  rw [poleErrorLocator_def, srfErrorLocator_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [poleErrorVal_eq_srfErrorVal]

private theorem reducePoleRaw_apply_of_isReduced [Finite ι] {α : ι → F}
    (hα : Function.Injective α) {lam : ι → ℕ} {ℓ : ℕ} {R : PoleRawWord F α lam ℓ}
    (hR : IsReducedPoleRaw α lam R) (j : ι) :
    (reducePoleRaw α lam R j).1 = (R j).1 ∧
      ∀ i : Fin ℓ, (reducePoleRaw α lam R j).2 i =
        canonCoord (α j) (lam j) (R j).1.1 ((R j).2 i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let g : F[X] := Polynomial.splitPoly α (fun k ↦ (R k).1.1)
  have hg_ne : g ≠ 0 := Polynomial.ne_zero_splitPoly α _
  have hg_rm (k : ι) := Polynomial.rootMultiplicity_splitPoly hα (fun k ↦ (R k).1.1) k
  have hg_tv (k : ι) : truncVal (α k) (lam k) g = (R k).1.1 := by
    rw [truncVal_of_ne_zero hg_ne, hg_rm k, min_eq_left (R k).1.2]
  let gStar (k : ι) : F[X] := g / (X - C (α k)) ^ (R k).1.1
  have hgStar_ndvd (k : ι) : ¬ (X - C (α k) ∣ gStar k) := fun hdvd ↦ by
    have hmul := EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α k)).pow (R k).1.1).ne_zero
      (hg_rm k ▸ pow_rootMultiplicity_dvd g (α k))
    have hle := (le_rootMultiplicity_iff hg_ne).mpr
      (by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hdvd)
    rw [hg_rm k] at hle; omega
  let S : SrfWord F α lam ℓ := fun k i ↦ qmk (α k) (lam k) (gStar k) * (R k).2 i
  let f : Fin ℓ → F[X] := fun i ↦ srfRowInterp hα lam S i
  have hf_mk (k : ι) (i : Fin ℓ) : qmk (α k) (lam k) (f i) = S k i := mk_srfRowInterp hα lam S k i
  have hred : IsReducedTuple f g := (isReducedTuple_def f g).mpr ⟨hg_ne, fun p hp_g hp_f ↦ by
    by_contra hnu
    obtain ⟨q, hq_irr, hq_dvd⟩ :=
      WfDvdMonoid.exists_irreducible_factor hnu fun h0 ↦ hg_ne (zero_dvd_iff.mp (h0 ▸ hp_g))
    obtain ⟨k, hq_pow⟩ : ∃ k : ι, q ∣ (X - C (α k)) ^ (R k).1.1 := by
      by_contra hnone; push Not at hnone
      refine Finset.prod_induction (s := Finset.univ) (fun k ↦ (X - C (α k)) ^ (R k).1.1)
        (fun P : F[X] ↦ ¬ (q ∣ P)) (fun _ _ ha hb h ↦ (hq_irr.prime.dvd_mul.mp h).elim ha hb)
        (fun h ↦ hq_irr.not_isUnit (isUnit_of_dvd_one h)) (fun k _ ↦ hnone k) ?_
      rw [← Polynomial.splitPoly_def]; exact hq_dvd.trans hp_g
    have hvpos : 0 < (R k).1.1 := Nat.pos_of_ne_zero fun hv0 ↦
      hq_irr.not_isUnit (isUnit_of_dvd_one (by simpa [hv0] using hq_pow))
    obtain ⟨i₀, hi₀⟩ := (isReducedPoleRaw_def α lam R).mp hR k hvpos
    have hsub : (X - C (α k)) ^ lam k ∣
        f i₀ - gStar k * quotRem ((X - C (α k)) ^ lam k) ((R k).2 i₀) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hf_mk k i₀, map_mul, mk_quotRem]
    have hlin := dvd_sub (((hq_irr.dvd_symm (irreducible_X_sub_C (α k))
        (hq_irr.prime.dvd_of_dvd_pow hq_pow)).trans hq_dvd).trans (hp_f i₀))
      ((dvd_pow_self _ (by have := (R k).1.2; omega : lam k ≠ 0)).trans hsub)
    rw [sub_sub_cancel] at hlin
    exact ((irreducible_X_sub_C (α k)).prime.dvd_mul.mp hlin).elim (hgStar_ndvd k) hi₀⟩
  have hlocal (k : ι) (i : Fin ℓ) :
      multiPrecLocalEval α lam f g k i = canonCoord (α k) (lam k) (R k).1.1 ((R k).2 i) := by
    rw [multiPrecLocalEval_def, canonCoord]
    generalize hv : g.rootMultiplicity (α k) = v; rw [hg_rm k] at hv; subst hv; dsimp only
    split_ifs with htop
    · rfl
    · have hφ := congrArg (qfac (α k) (lam k) (R k).1.1) (hf_mk k i)
      rw [Ideal.Quotient.factor_mk, map_mul, Ideal.Quotient.factor_mk] at hφ
      rw [hφ, mul_comm (qmk (α k) (lam k - (R k).1.1) (gStar k)), mul_assoc,
        Ring.mul_inverse_cancel _ (isUnit_qmk_of_not_dvd (α k) (hgStar_ndvd k) _), mul_one]
  have hpe : PoleEquiv α lam R (multiPrecEval α lam ℓ f g) :=
    (poleEquiv_same_val_iff α lam fun k ↦ Subtype.ext (by rw [multiPrecEval_fst, hg_tv k])).mpr
      fun k i ↦ by
        rw [multiPrecEval_snd, hlocal k i, canonCoord]; split_ifs with htop
        · exact @Subsingleton.elim _ (Ideal.Quotient.subsingleton_iff.mpr
            (by rw [show lam k - (R k).1.1 = 0 by omega, pow_zero, Ideal.span_singleton_one])) _ _
        · rw [Ideal.Quotient.factor_mk, mk_quotRem]
  rw [(poleEquiv_iff_of_isReducedPoleRaw α lam hR
      (isReducedPoleRaw_multiPrecEval α lam ℓ hred)).mp hpe,
    reducePoleRaw_multiPrecEval α lam ℓ hred]
  exact ⟨Subtype.ext (by rw [multiPrecEval_fst, hg_tv j]),
    fun i ↦ by rw [multiPrecEval_snd, hlocal j i]⟩

private theorem reducePoleRaw_rep {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ} (w : PoleWord F α lam ℓ) :
    reducePoleRaw α lam (PoleWord.rep w) = PoleWord.rep w := by
  rw [← PoleWord.rep_mk α lam (PoleWord.rep w), mk_rep]

private theorem rep_eq_of_poleRelErrorCol_eq_zero [Finite ι] {α : ι → F}
    (hα : Function.Injective α) {lam : ι → ℕ} {ℓ : ℕ} {w₁ w₂ : PoleWord F α lam ℓ} {j : ι}
    (h : poleRelErrorCol α lam w₁ w₂ j = 0) : PoleWord.rep w₁ j = PoleWord.rep w₂ j := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hnm : j ∉ poleErrorSupport α lam ℓ w₁ w₂ := by simp [h]
  rw [poleErrorSupport_eq_union, Finset.mem_union, not_or] at hnm
  have hv : (PoleWord.rep w₁ j).1.1 = (PoleWord.rep w₂ j).1.1 := by simpa using hnm.1
  have hfac := hnm.2; rw [mem_poleEvalErrorSupport_iff] at hfac; push Not at hfac
  have h1 := reducePoleRaw_rep w₁ ▸ reducePoleRaw_apply_of_isReduced hα (isReducedPoleRaw_rep w₁) j
  have h2 := reducePoleRaw_rep w₂ ▸ reducePoleRaw_apply_of_isReduced hα (isReducedPoleRaw_rep w₂) j
  exact Prod.ext (Subtype.ext hv) (funext fun i ↦ by
    rw [h1.2 i, h2.2 i, ← hv]; simp only [canonCoord, hfac hv i])

private theorem rep_mk_coord_eq [Finite ι] {α : ι → F} (hα : Function.Injective α)
    {lam : ι → ℕ} {ℓ : ℕ} {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    {w₀ : PoleWord F α lam ℓ} {j : ι} (hj : R j = PoleWord.rep w₀ j) :
    PoleWord.rep (⟦R⟧ : PoleWord F α lam ℓ) j = PoleWord.rep w₀ j := by
  have h1 := PoleWord.rep_mk α lam R ▸ reducePoleRaw_apply_of_isReduced hα hR j
  have h2 := reducePoleRaw_rep w₀ ▸ reducePoleRaw_apply_of_isReduced hα (isReducedPoleRaw_rep w₀) j
  exact Prod.ext (by rw [h1.1, hj]) (funext fun i ↦ by rw [h1.2 i, h2.2 i, hj])

private theorem poleRelErrorCol_eq_of_rep_eq {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    (w₀ w₁ w₂ : PoleWord F α lam ℓ) {j : ι} (h : PoleWord.rep w₁ j = PoleWord.rep w₂ j) :
    poleRelErrorCol α lam w₀ w₁ j = poleRelErrorCol α lam w₀ w₂ j :=
  funext fun _ ↦ by simp only [poleRelErrorCol_apply, poleRawRelErrorCol_def, h]

private theorem poleRelErrorCol_eq_zero_of_rep_eq {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    (w₁ w₂ : PoleWord F α lam ℓ) {j : ι} (h : PoleWord.rep w₁ j = PoleWord.rep w₂ j) :
    poleRelErrorCol α lam w₁ w₂ j = 0 :=
  funext fun _ ↦ by simp [poleRelErrorCol_apply, poleRawRelErrorCol_def, h]

private theorem poleWord_eq_of_poleRelErrorCol_eq {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g) {Λ_v Λ_2 : F[X]}
    {w_v w₁ w₂ : PoleWord F α lam ℓ}
    (h₁ : ∀ j : ι, (¬ (X - C (α j) ∣ Λ_v * Λ_2) →
        PoleWord.rep w₁ j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
      (X - C (α j) ∣ Λ_v → PoleWord.rep w₁ j = PoleWord.rep w_v j) ∧
      (X - C (α j) ∣ Λ_2 → (PoleWord.rep w₁ j).1.1 = Polynomial.truncVal (α j) (lam j) g))
    (h₂ : ∀ j : ι, (¬ (X - C (α j) ∣ Λ_v * Λ_2) →
        PoleWord.rep w₂ j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
      (X - C (α j) ∣ Λ_v → PoleWord.rep w₂ j = PoleWord.rep w_v j) ∧
      (X - C (α j) ∣ Λ_2 → (PoleWord.rep w₂ j).1.1 = Polynomial.truncVal (α j) (lam j) g))
    (heq : poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w₁ =
      poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w₂) : w₁ = w₂ := by
  rw [← mk_rep w₁, ← mk_rep w₂,
    mk_eq_mk_iff_of_isReducedPoleRaw α lam (isReducedPoleRaw_rep w₁) (isReducedPoleRaw_rep w₂),
    poleEquiv_def]
  intro j i; by_cases hv : X - C (α j) ∣ Λ_v
  · rw [(h₁ j).2.1 hv, (h₂ j).2.1 hv]
  · by_cases h2 : X - C (α j) ∣ Λ_2
    · have hcol := congrFun (congrFun heq j) i
      simp only [poleRelErrorCol_apply, poleRawRelErrorCol_def, rep_multiPrecEvalWord α lam ℓ hred,
        multiPrecEval_fst, (h₁ j).2.2 h2, (h₂ j).2.2 h2] at hcol
      rw [(h₁ j).2.2 h2, (h₂ j).2.2 h2]; exact sub_left_inj.mp hcol
    · rw [(h₁ j).1 fun h ↦ ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim hv h2,
        (h₂ j).1 fun h ↦ ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim hv h2]

private theorem exists_poleWord_of_srfHyb [Finite ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g)
    {Λ_v Λ_2 : F[X]} (hcop : IsCoprime Λ_v Λ_2) (hΛ2_ne : Λ_2 ≠ 0)
    (hμ : ∀ j : ι, X - C (α j) ∣ Λ_2 →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_2.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_2.rootMultiplicity (α j)))
    (w_v : PoleWord F α lam ℓ) {E : SrfWord F α lam ℓ}
    (hE : E ∈ srfHybModel2Set hℓ α lam Λ_v Λ_2
      (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w_v)) :
    ∃ w : PoleWord F α lam ℓ, poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w = E ∧
      ∀ j : ι, (¬ (X - C (α j) ∣ Λ_v * Λ_2) →
          PoleWord.rep w j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
        (X - C (α j) ∣ Λ_v → PoleWord.rep w j = PoleWord.rep w_v j) ∧
        (X - C (α j) ∣ Λ_2 → (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g) := by
  classical
  set Cw := multiPrecEvalWord α lam ℓ f g
  let coord (j : ι) : {v : ℕ // v ≤ lam j} × (Fin ℓ → F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}) :=
    (⟨Polynomial.truncVal (α j) (lam j) g, truncVal_le (α j) (lam j) g⟩,
      fun i ↦ multiPrecLocalEval α lam f g j i + qmk (α j) (lam j)
        (quotRem ((X - C (α j)) ^ lam j) (E j i) /
          (X - C (α j)) ^ Polynomial.truncVal (α j) (lam j) g))
  let R : PoleRawWord F α lam ℓ := fun j ↦
    if X - C (α j) ∣ Λ_v then PoleWord.rep w_v j
    else if X - C (α j) ∣ Λ_2 then coord j else PoleWord.rep Cw j
  have hdiv_E (j : ι) (h2 : X - C (α j) ∣ Λ_2) (i : Fin ℓ) :
      (X - C (α j)) ^ (lam j - Λ_2.rootMultiplicity (α j)) ∣
        quotRem ((X - C (α j)) ^ lam j) (E j i) := by
    have hnv := not_dvd_of_isCoprime hcop.symm h2
    have hrm : (Λ_v * Λ_2).rootMultiplicity (α j) = Λ_2.rootMultiplicity (α j) := by
      rw [rootMultiplicity_mul (mul_ne_zero (fun (h0 : Λ_v = 0) ↦ hnv (h0 ▸ dvd_zero _)) hΛ2_ne),
        Polynomial.rootMultiplicity_eq_zero (mt Polynomial.dvd_iff_isRoot.mpr hnv), zero_add]
    have hi := ((le_vecTruncVal_iff ..).mp <| hrm ▸
      ((mem_srfHybModel2Set_iff hℓ α lam Λ_v Λ_2 _ E).mp hE j).2.2 h2) i
    rwa [← mk_quotRem ((X - C (α j)) ^ lam j) (E j i), quotTruncVal_mk,
      le_truncVal_iff_of_le (α j) (Nat.sub_le _ _)] at hi
  have hR_red : IsReducedPoleRaw α lam R := (isReducedPoleRaw_def α lam R).mpr fun j hv ↦ by
    by_cases hv_dvd : X - C (α j) ∣ Λ_v
    · simp only [R, hv_dvd, ↓reduceIte] at hv ⊢
      exact (isReducedPoleRaw_def α lam _).mp (isReducedPoleRaw_rep w_v) j hv
    · by_cases h2 : X - C (α j) ∣ Λ_2
      · simp only [R, hv_dvd, h2, ↓reduceIte] at hv ⊢
        set v := Polynomial.truncVal (α j) (lam j) g; have hlt := (hμ j h2).2 hv
        obtain ⟨i₀, hi₀⟩ := (isReducedPoleRaw_def α lam _).mp
          (isReducedPoleRaw_multiPrecEval α lam ℓ hred) j (by simpa [multiPrecEval_fst] using hv)
        refine ⟨i₀, fun hdvd ↦ hi₀ ?_⟩
        rw [multiPrecEval_snd]; set p := quotRem ((X - C (α j)) ^ lam j) (E j i₀)
        have hlin_δ : X - C (α j) ∣ p / (X - C (α j)) ^ v :=
          (mul_dvd_mul_iff_left ((monic_X_sub_C (α j)).pow v).ne_zero).mp <| by
            rw [← pow_succ, EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow v).ne_zero
              ((pow_dvd_pow (X - C (α j)) hlt.le).trans (hdiv_E j h2 i₀))]
            exact (pow_dvd_pow _ hlt).trans (hdiv_E j h2 i₀)
        have hsub : (X - C (α j)) ^ lam j ∣ quotRem ((X - C (α j)) ^ lam j) ((coord j).2 i₀) -
            (quotRem ((X - C (α j)) ^ lam j) (multiPrecLocalEval α lam f g j i₀) +
              p / (X - C (α j)) ^ v) := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, mk_quotRem, map_add, mk_quotRem]
        have hlin_add := dvd_sub hdvd
          ((dvd_pow_self _ (by have := truncVal_le (α j) (lam j) g; omega : lam j ≠ 0)).trans hsub)
        rw [sub_sub_cancel] at hlin_add
        simpa only [add_sub_cancel_right] using dvd_sub hlin_add hlin_δ
      · simp only [R, hv_dvd, h2, ↓reduceIte] at hv ⊢
        exact (isReducedPoleRaw_def α lam _).mp (isReducedPoleRaw_rep Cw) j hv
  have hpe (j : ι) := (poleEquiv_iff_coord_of_isReducedPoleRaw α lam hR_red
    (isReducedPoleRaw_rep (⟦R⟧ : PoleWord F α lam ℓ))).mp
    (PoleWord.rep_mk α lam R ▸ poleEquiv_reducePoleRaw α lam R) j
  refine ⟨⟦R⟧, funext fun j ↦ ?_, fun j ↦ ⟨fun hnd ↦ rep_mk_coord_eq hα hR_red <| by
      simp [R, show ¬ (X - C (α j) ∣ Λ_v) from fun h ↦ hnd (h.trans (dvd_mul_right ..)),
        show ¬ (X - C (α j) ∣ Λ_2) from fun h ↦ hnd (h.trans (dvd_mul_left ..))],
    fun hv ↦ rep_mk_coord_eq hα hR_red (by simp [R, hv]), fun h2 ↦ by
      rw [← congrArg Subtype.val (hpe j).1]
      simp [R, not_dvd_of_isCoprime hcop.symm h2, h2, coord]⟩⟩
  by_cases hv : X - C (α j) ∣ Λ_v
  · rw [poleRelErrorCol_eq_of_rep_eq Cw ⟦R⟧ w_v (rep_mk_coord_eq hα hR_red (by simp [R, hv])),
      ((mem_srfHybModel2Set_iff hℓ α lam Λ_v Λ_2 _ E).mp hE j).2.1 hv]
  · by_cases h2 : X - C (α j) ∣ Λ_2
    · have hRj : R j = coord j := by simp [R, hv, h2]
      funext i; have hi := (hpe j).2 i; rw [mul_sub, sub_eq_zero, hRj] at hi
      rw [poleRelErrorCol_apply, poleRawRelErrorCol_def, rep_multiPrecEvalWord α lam ℓ hred,
        multiPrecEval_fst, multiPrecEval_snd, ← congrArg Subtype.val (hpe j).1, hRj, ← hi]
      dsimp only [coord]; rw [mul_add, add_sub_cancel_left, ← map_mul,
        EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow _).ne_zero
          ((pow_dvd_pow (X - C (α j)) (hμ j h2).1).trans (hdiv_E j h2 i)), mk_quotRem]
    · rw [poleRelErrorCol_eq_zero_of_rep_eq Cw ⟦R⟧
          (rep_mk_coord_eq hα hR_red (by simp [R, hv, h2])).symm,
        ((mem_srfHybModel2Set_iff hℓ α lam Λ_v Λ_2 _ E).mp hE j).1 fun h ↦
          ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim hv h2]

end PrivateHelpers

/-! ### 1. Finiteness of `PoleRawWord` and `PoleWord` -/

/-- Finiteness of `PoleRawWord F α lam ℓ` over a finite index type `ι` and finite field `F`. -/
theorem finite_poleRawWord {F ι : Type*} [Field F] [Finite ι] [Finite F]
    (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) : Finite (PoleRawWord F α lam ℓ) := by
  have _ : ∀ j : ι, Finite {v : ℕ // v ≤ lam j} := fun j ↦
    Finite.of_injective (fun v : {v : ℕ // v ≤ lam j} ↦ (⟨v.1, Nat.lt_succ_of_le v.2⟩ :
      Fin (lam j + 1))) fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)
  have _ : ∀ j : ι, Finite (F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}) := fun j ↦
    finite_polyQuot ((monic_X_sub_C (α j)).pow (lam j)).ne_zero
  exact Pi.finite

/-- Finiteness of `PoleWord F α lam ℓ` over a finite index type `ι` and finite field `F`. -/
theorem finite_poleWord {F ι : Type*} [Field F] [Finite ι] [Finite F]
    (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) : Finite (PoleWord F α lam ℓ) :=
  have := finite_poleRawWord α lam ℓ
  Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective

/-! ### 2. Pole Hybrid Error Model 1 (`HYB^∞_{Λ_v, Λ_e}`) -/

section PoleHybridModel1
variable {F ι : Type*} [Field F]

section Model1Defs
variable {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
  (f : Fin ℓ → F[X]) (g Λ_v Λ_e : F[X]) (w_v : PoleWord F α lam ℓ)

/-- Pole Hybrid Error Model 1 (`HYB^∞_{Λ_v, Λ_e}`): words agreeing with the codeword outside
`Λ_v * Λ_e`, with `w_v` on `Λ_v`, and having valuation `truncVal (α j) (lam j) g` and error
valuation `lam j - (Λ_v * Λ_e).rootMultiplicity (α j)` on `Λ_e`. -/
def poleHybModel1Set : Set (PoleWord F α lam ℓ) :=
  {w | ∀ j : ι, (¬ (X - C (α j) ∣ Λ_v * Λ_e) →
      PoleWord.rep w j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
    (X - C (α j) ∣ Λ_v → PoleWord.rep w j = PoleWord.rep w_v j) ∧
    (X - C (α j) ∣ Λ_e → (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g ∧
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w j =
        lam j - (Λ_v * Λ_e).rootMultiplicity (α j))}

/-- Definitional expansion of `poleHybModel1Set`. -/
theorem poleHybModel1Set_def : poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v =
    {w | ∀ j : ι, (¬ (X - C (α j) ∣ Λ_v * Λ_e) →
        PoleWord.rep w j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
      (X - C (α j) ∣ Λ_v → PoleWord.rep w j = PoleWord.rep w_v j) ∧
      (X - C (α j) ∣ Λ_e → (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g ∧
        poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w j =
          lam j - (Λ_v * Λ_e).rootMultiplicity (α j))} := by rfl

/-- Membership characterization for `poleHybModel1Set`. -/
@[simp, grind =]
theorem mem_poleHybModel1Set_iff (w : PoleWord F α lam ℓ) :
    w ∈ poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ↔ ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ_v * Λ_e) →
        PoleWord.rep w j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
      (X - C (α j) ∣ Λ_v → PoleWord.rep w j = PoleWord.rep w_v j) ∧
      (X - C (α j) ∣ Λ_e → (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g ∧
        poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w j =
          lam j - (Λ_v * Λ_e).rootMultiplicity (α j)) := by rfl

/-- Over a finite index type `ι` and finite field `F`, `poleHybModel1Set` is finite. -/
theorem poleHybModel1Set_finite [Finite ι] [Finite F] :
    (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).Finite :=
  have := finite_poleWord α lam ℓ; Set.toFinite _
end Model1Defs

/-- The explicit valuation-error specification at coordinate `j` forces
`poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j = μ`. -/
theorem poleErrorVal_eq_of_valErrorSpec {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g) (w_v : PoleWord F α lam ℓ)
    {j : ι} {μ : ℕ} (hμ_le : μ ≤ Polynomial.truncVal (α j) (lam j) g)
    (hspec : (μ < Polynomial.truncVal (α j) (lam j) g → (PoleWord.rep w_v j).1.1 = μ) ∧
      (μ = Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < (PoleWord.rep w_v j).1.1)) :
    poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j = μ := by
  rw [poleErrorVal_comm]; rcases hμ_le.lt_or_eq with hlt | heq
  · have hv := hspec.1 hlt
    rw [poleErrorVal_eq_val_of_val_lt_truncVal hℓ α lam w_v hred (hv.symm ▸ hlt), hv]
  · rw [poleErrorVal_eq_truncVal_of_truncVal_lt_val hℓ α lam w_v hred (hspec.2 heq), heq]

private theorem poleRelErrorCol_mem_srfHybModel1 {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (f : Fin ℓ → F[X]) (g Λ_v Λ_e : F[X])
    {w_v w : PoleWord F α lam ℓ} (hw : w ∈ poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v) :
    poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w ∈ srfHybModel1Set hℓ α lam Λ_v Λ_e
      (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w_v) :=
  (mem_srfHybModel1Set_iff ..).mpr fun j ↦ let hj := (mem_poleHybModel1Set_iff ..).mp hw j
    ⟨fun h ↦ poleRelErrorCol_eq_zero_of_rep_eq _ w (hj.1 h).symm,
      fun h ↦ poleRelErrorCol_eq_of_rep_eq _ w w_v (hj.2.1 h),
      fun h ↦ by simpa only [poleErrorVal_def] using (hj.2.2 h).2⟩

/-- Characterization of `poleHybModel1Set` via `poleErrorLocator = Λ_v * Λ_e`, fixed valuation-error
coordinates on `Λ_v`, and matching denominator valuations on `Λ_e`. -/
theorem mem_poleHybModel1Set_iff_poleErrorLocator_eq [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (f : Fin ℓ → F[X]) (g : F[X])
    {Λ_v Λ_e : F[X]} (hcop_ve : IsCoprime Λ_v Λ_e) (hΛvm : Λ_v.Monic) (hΛem : Λ_e.Monic)
    (hΛd : Λ_v * Λ_e ∣ nodalModulus α lam) {w_v : PoleWord F α lam ℓ}
    (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j)) (w : PoleWord F α lam ℓ) :
    w ∈ poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v ↔
      poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) w = Λ_v * Λ_e ∧
      (∀ j : ι, X - C (α j) ∣ Λ_v → PoleWord.rep w j = PoleWord.rep w_v j) ∧
      (∀ j : ι, X - C (α j) ∣ Λ_e →
        (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g) := by
  set Cw := multiPrecEvalWord α lam ℓ f g
  have hsrf := mem_srfHybModel1Set_iff_srfErrorLocator_eq hℓ hα lam hcop_ve hΛvm hΛem hΛd
    (fun j hv ↦ by simpa only [poleErrorVal_def] using hwv j hv) (poleRelErrorCol α lam Cw w)
  refine ⟨fun hw ↦ ⟨(poleErrorLocator_eq_srfErrorLocator hℓ α lam Cw w).trans
      (hsrf.mp (poleRelErrorCol_mem_srfHybModel1 hℓ α lam f g Λ_v Λ_e hw)).1,
    fun j hv ↦ ((mem_poleHybModel1Set_iff ..).mp hw j).2.1 hv,
    fun j he ↦ (((mem_poleHybModel1Set_iff ..).mp hw j).2.2 he).1⟩,
    fun ⟨hloc, hfixv, hvale⟩ ↦ (mem_poleHybModel1Set_iff ..).mpr fun j ↦ ?_⟩
  have hj := (mem_srfHybModel1Set_iff hℓ α lam Λ_v Λ_e _ _).mp
    (hsrf.mpr ⟨(poleErrorLocator_eq_srfErrorLocator hℓ α lam Cw w).symm.trans hloc,
      fun k hv ↦ poleRelErrorCol_eq_of_rep_eq Cw w w_v (hfixv k hv)⟩) j
  exact ⟨fun hnd ↦ (rep_eq_of_poleRelErrorCol_eq_zero hα (hj.1 hnd)).symm, fun hv ↦ hfixv j hv,
    fun he ↦ ⟨hvale j he, by simpa only [poleErrorVal_def] using hj.2.2 he⟩⟩

section Model1QuotDefs
variable [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
  {ℓ : ℕ} (f : Fin ℓ → F[X]) (g Λ_v Λ_e : F[X]) (w : PoleWord F α lam ℓ)

/-- Reduced quotient map `w ↦ (i ↦ (E_i / (M / (Λ_v * Λ_e))) mod Λ_e)` for Pole Hybrid Model 1. -/
def poleHybModel1QuotMap : Fin ℓ → F[X] ⧸ Ideal.span {Λ_e} :=
  fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ_e})
    (srfRowInterp hα lam (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w) i /
      (nodalModulus α lam / (Λ_v * Λ_e)))

/-- Definitional expansion of `poleHybModel1QuotMap`. -/
theorem poleHybModel1QuotMap_def : poleHybModel1QuotMap hα lam f g Λ_v Λ_e w =
    fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ_e})
      (srfRowInterp hα lam (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w) i /
        (nodalModulus α lam / (Λ_v * Λ_e))) := by rfl

/-- Coordinatewise evaluation of `poleHybModel1QuotMap`. -/
@[simp]
theorem poleHybModel1QuotMap_apply (i : Fin ℓ) : poleHybModel1QuotMap hα lam f g Λ_v Λ_e w i =
    Ideal.Quotient.mk (Ideal.span {Λ_e})
      (srfRowInterp hα lam (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w) i /
        (nodalModulus α lam / (Λ_v * Λ_e))) := by rfl
end Model1QuotDefs

/-- `poleRelErrorCol` restricts to a bijection between `poleHybModel1Set` and
`srfHybModel1Set` under the sharp evaluation-error condition `hμe`. -/
theorem bijOn_poleRelErrorCol_hybModel1 [Finite ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g)
    {Λ_v Λ_e : F[X]} (hcop_ve : IsCoprime Λ_v Λ_e) (hΛe_ne : Λ_e ≠ 0)
    (hμe : ∀ j : ι, X - C (α j) ∣ Λ_e →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_e.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_e.rootMultiplicity (α j)))
    (w_v : PoleWord F α lam ℓ) :
    Set.BijOn (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g))
      (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v)
      (srfHybModel1Set hℓ α lam Λ_v Λ_e
        (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w_v)) := by
  refine ⟨fun _ hw ↦ poleRelErrorCol_mem_srfHybModel1 hℓ α lam f g Λ_v Λ_e hw,
    fun _ hw₁ _ hw₂ heq ↦ poleWord_eq_of_poleRelErrorCol_eq hred
      (fun j ↦ let h := (mem_poleHybModel1Set_iff ..).mp hw₁ j; ⟨h.1, h.2.1, fun e ↦ (h.2.2 e).1⟩)
      (fun j ↦ let h := (mem_poleHybModel1Set_iff ..).mp hw₂ j; ⟨h.1, h.2.1, fun e ↦ (h.2.2 e).1⟩)
      heq, fun E hE ↦ ?_⟩
  obtain ⟨w, hEw, hw⟩ := exists_poleWord_of_srfHyb hℓ hα lam hred hcop_ve hΛe_ne hμe w_v <|
    (mem_srfHybModel2Set_iff ..).mpr fun j ↦
      let hj := (mem_srfHybModel1Set_iff hℓ α lam Λ_v Λ_e _ E).mp hE j
      ⟨hj.1, hj.2.1, fun he ↦ (hj.2.2 he).ge⟩
  exact ⟨w, (mem_poleHybModel1Set_iff ..).mpr fun j ↦ ⟨(hw j).1, (hw j).2.1, fun he ↦
    ⟨(hw j).2.2 he, by
      rw [poleErrorVal_def, hEw]; exact ((mem_srfHybModel1Set_iff ..).mp hE j).2.2 he⟩⟩, hEw⟩

section Model1Bijection
variable [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
  {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g)
  {Λ_v Λ_e : F[X]} (hcop_ve : IsCoprime Λ_v Λ_e) (hΛvm : Λ_v.Monic) (hΛem : Λ_e.Monic)
  (hΛd : Λ_v * Λ_e ∣ nodalModulus α lam) {w_v : PoleWord F α lam ℓ}
  (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
    poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
      lam j - Λ_v.rootMultiplicity (α j))
  (hμe : ∀ j : ι, X - C (α j) ∣ Λ_e →
    Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_e.rootMultiplicity (α j) ∧
    (0 < Polynomial.truncVal (α j) (lam j) g →
      Polynomial.truncVal (α j) (lam j) g < lam j - Λ_e.rootMultiplicity (α j)))
include hα hred hcop_ve hΛvm hΛem hΛd hwv hμe

/-- `poleHybModel1QuotMap` restricts to a bijection between `poleHybModel1Set` and
`Polynomial.coprimeTupleSet Λ_e 1 ℓ`. -/
theorem bijOn_poleHybModel1QuotMap [DecidableEq F] :
    Set.BijOn (poleHybModel1QuotMap hα lam f g Λ_v Λ_e)
      (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v) (Polynomial.coprimeTupleSet Λ_e 1 ℓ) := by
  have hcomp : poleHybModel1QuotMap hα lam f g Λ_v Λ_e = srfHybModel1QuotMap hα lam Λ_v Λ_e ∘
      poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) := by
    funext w i; rw [poleHybModel1QuotMap_apply, Function.comp_apply, srfHybModel1QuotMap_apply]
  rw [hcomp]
  exact (bijOn_srfHybModel1QuotMap hℓ hα lam hcop_ve hΛvm hΛem hΛd
      (fun j hv ↦ by simpa only [poleErrorVal_def] using hwv j hv)).comp
    (bijOn_poleRelErrorCol_hybModel1 hℓ hα lam hred hcop_ve hΛem.ne_zero hμe w_v)

/-- `poleHybModel1Set` is nonempty under the standing hypotheses of Model 1. -/
theorem poleHybModel1Set_nonempty : (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).Nonempty := by
  classical
  obtain ⟨_, hv⟩ := Polynomial.coprimeTupleSet_nonempty (F := F) (Λ := Λ_e) (η := 1) hℓ
    monic_one (one_dvd Λ_e)
  obtain ⟨w, hw, _⟩ :=
    (bijOn_poleHybModel1QuotMap hℓ hα lam hred hcop_ve hΛvm hΛem hΛd hwv hμe).surjOn hv
  exact ⟨w, hw⟩

/-- Exact cardinality of `poleHybModel1Set`. -/
theorem ncard_poleHybModel1Set [DecidableEq F] :
    (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).ncard =
      (Polynomial.coprimeTupleSet Λ_e 1 ℓ).ncard :=
  Set.ncard_congr' (bijOn_poleHybModel1QuotMap hℓ hα lam hred hcop_ve hΛvm hΛem hΛd hwv hμe).equiv

/-- The discrete uniform distribution on `poleHybModel1Set` pushes forward along
`poleHybModel1QuotMap` to the discrete uniform distribution on
`Polynomial.coprimeTupleSet Λ_e 1 ℓ`. -/
theorem map_poleHybModel1QuotMap_uniformOfFinset [DecidableEq F]
    (hfin₁ : (poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v).Finite)
    (hfin_cop : (Polynomial.coprimeTupleSet Λ_e 1 ℓ).Finite) :
    @MeasureTheory.Measure.map (PoleWord F α lam ℓ) (Fin ℓ → F[X] ⧸ Ideal.span {Λ_e}) ⊤ ⊤
        (poleHybModel1QuotMap hα lam f g Λ_v Λ_e)
        (@MeasureTheory.Measure.uniformOfFinset _ ⊤ hfin₁.toFinset) =
      @MeasureTheory.Measure.uniformOfFinset _ ⊤ hfin_cop.toFinset := by
  refine bijOn_map_uniformOfFinset ?_
  simpa only [Set.Finite.coe_toFinset] using
    bijOn_poleHybModel1QuotMap hℓ hα lam hred hcop_ve hΛvm hΛem hΛd hwv hμe
end Model1Bijection

/-- Boundary counterexample at `μ_j = ν_{α_j}(g) > 0`: over `ZMod 3` with `n = 1`, `ℓ = 1`,
`α 0 = 0`, `lam 0 = 2`, `f = 1`, `g = X`, `Λ_v = 1`, `Λ_e = X`, `poleHybModel1Set` has cardinality
`1` while `Polynomial.coprimeTupleSet Λ_e 1 1` has cardinality `2`. -/
theorem poleHybModel1_boundary_counterexample :
    let α : Fin 1 → ZMod 3 := fun _ ↦ 0; let lam : Fin 1 → ℕ := fun _ ↦ 2
    let f : Fin 1 → (ZMod 3)[X] := fun _ ↦ 1; let g : (ZMod 3)[X] := X
    let Λ_v : (ZMod 3)[X] := 1; let Λ_e : (ZMod 3)[X] := X
    let w_v : PoleWord (ZMod 3) α lam 1 := multiPrecEvalWord α lam 1 f g
    Function.Injective α ∧ IsReducedTuple f g ∧ Λ_v.Monic ∧ Λ_e.Monic ∧ IsCoprime Λ_v Λ_e ∧
      Λ_v * Λ_e ∣ nodalModulus α lam ∧ Polynomial.truncVal (α 0) (lam 0) g = 1 ∧
      lam 0 - Λ_e.rootMultiplicity (α 0) = 1 ∧
      (poleHybModel1Set Nat.one_pos α lam f g Λ_v Λ_e w_v).ncard = 1 ∧
      (Polynomial.coprimeTupleSet Λ_e 1 1).ncard = 2 ∧
      (poleHybModel1Set Nat.one_pos α lam f g Λ_v Λ_e w_v).ncard ≠
        (Polynomial.coprimeTupleSet Λ_e 1 1).ncard := by
  intro α lam f g Λ_v Λ_e Cw
  have hred : IsReducedTuple f g :=
    (isReducedTuple_def f g).mpr ⟨X_ne_zero, fun _ _ hp ↦ isUnit_of_dvd_one (hp 0)⟩
  have hX_rm : (X : (ZMod 3)[X]).rootMultiplicity 0 = 1 := by
    simpa using rootMultiplicity_X_sub_C (x := (0 : ZMod 3)) (y := 0)
  have hX_tv : Polynomial.truncVal (0 : ZMod 3) 2 (X : (ZMod 3)[X]) = 1 := by
    rw [truncVal_of_ne_zero X_ne_zero, hX_rm]; rfl
  have hcop_card : (Polynomial.coprimeTupleSet Λ_e 1 1).ncard = 2 := by
    have h := Polynomial.ncard_coprimeTupleSet_pow_linear (F := ZMod 3) (0 : ZMod 3) Nat.one_pos 1
    rw [show ((X - C (0 : ZMod 3)) ^ 1 : (ZMod 3)[X]) = Λ_e by simp [Λ_e]] at h
    simpa [ZMod.card] using h
  have hC_snd : multiPrecLocalEval α lam f g 0 0 = qmk (0 : ZMod 3) 2 1 := by
    rw [multiPrecLocalEval_def]; dsimp only [α, lam, f, g]
    generalize hv : (X : (ZMod 3)[X]).rootMultiplicity 0 = v; rw [hX_rm] at hv; subst hv
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, map_zero, sub_zero, pow_one,
      EuclideanDomain.div_self (X_ne_zero (R := ZMod 3)), map_one, Ring.inverse_one, mul_one]
    rw [show (1 : (ZMod 3)[X] ⧸ Ideal.span {((X : (ZMod 3)[X]) - C 0) ^ (2 - 1)}) =
        Ideal.Quotient.mk _ 1 from rfl, quotRem_mk]
    simp only [map_zero, sub_zero, show 2 - 1 = 1 from rfl, pow_one]
    rw [(mod_eq_self_iff (X_ne_zero (R := ZMod 3))).mpr (by rw [degree_one, degree_X]; decide),
      map_one]
  let R₀ : PoleRawWord (ZMod 3) α lam 1 :=
    fun _ ↦ (⟨1, by change 1 ≤ 2; omega⟩, fun _ ↦ qmk (0 : ZMod 3) 2 (C 2))
  have hR₀_red : IsReducedPoleRaw α lam R₀ := (isReducedPoleRaw_def α lam R₀).mpr fun _ _ ↦ ⟨0, by
    simp only [R₀, α, lam, map_zero, sub_zero, quotRem_mk]
    rw [(mod_eq_self_iff (pow_ne_zero 2 (X_ne_zero (R := ZMod 3)))).mpr
        (by rw [degree_C (by decide : (2 : ZMod 3) ≠ 0), degree_pow, degree_X]; decide),
      ← sub_zero (X : (ZMod 3)[X]), ← map_zero C, dvd_iff_isRoot, IsRoot.def, eval_C]; decide⟩
  let w₀ : PoleWord (ZMod 3) α lam 1 := ⟦R₀⟧
  have hset_eq : poleHybModel1Set Nat.one_pos α lam f g Λ_v Λ_e Cw = {w₀} := by
    ext w; simp only [mem_poleHybModel1Set_iff, Set.mem_singleton_iff]; refine ⟨fun hw ↦ ?_, ?_⟩
    · have h0 := (hw 0).2.2 (by simp [α, Λ_e])
      simp only [α, lam, g, Λ_v, Λ_e, one_mul, hX_tv, hX_rm] at h0
      rw [← mk_rep w, show w₀ = ⟦R₀⟧ from rfl,
        mk_eq_mk_iff_of_isReducedPoleRaw α lam (isReducedPoleRaw_rep w) hR₀_red, poleEquiv_def]
      intro j i; rw [Subsingleton.elim j 0, Subsingleton.elim i 0]
      set p := quotRem ((X - C (0 : ZMod 3)) ^ 2) ((PoleWord.rep w 0).2 0)
      have hrep : (PoleWord.rep w 0).2 0 = qmk (0 : ZMod 3) 2 p := (mk_quotRem ..).symm
      have hc0 : p.eval 0 ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := (isReducedPoleRaw_def α lam _).mp (isReducedPoleRaw_rep w) 0 (by omega)
        rw [Subsingleton.elim i₀ 0] at hi₀; exact mt dvd_iff_isRoot.mpr hi₀
      have hc1 : p.eval 0 ≠ 1 := fun h1 ↦ by
        have hcol : poleRelErrorCol α lam Cw w 0 0 =
            qmk (0 : ZMod 3) 2 ((X - C (0 : ZMod 3)) * (p - 1)) := by
          rw [poleRelErrorCol_apply, poleRawRelErrorCol_def, rep_multiPrecEvalWord α lam 1 hred,
            multiPrecEval_fst, multiPrecEval_snd, h0.1, hC_snd, hrep]
          simp only [α, lam, g, hX_tv, pow_one]; rw [← map_mul, ← map_mul, ← map_sub, ← mul_sub]
        have h2 : 2 ≤ poleErrorVal Nat.one_pos α lam Cw w 0 :=
          (le_poleErrorVal_iff ..).mpr fun k ↦ by
            rw [Subsingleton.elim k 0, hcol, quotTruncVal_mk,
              le_truncVal_iff_of_le (0 : ZMod 3) le_rfl, sq]
            exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (by simp [h1]))
        have h1' : poleErrorVal Nat.one_pos α lam Cw w 0 = 1 := h0.2; omega
      have hc2 : p.eval 0 = 2 := by
        generalize p.eval 0 = c at hc0 hc1 ⊢; fin_cases c <;> first | rfl | contradiction
      change qmk (0 : ZMod 3) 2 ((X - C 0) ^ 1) * (PoleWord.rep w 0).2 0 =
        qmk (0 : ZMod 3) 2 ((X - C 0) ^ (PoleWord.rep w 0).1.1) * qmk (0 : ZMod 3) 2 (C 2)
      rw [h0.1, pow_one, hrep, ← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton,
        ← mul_sub, sq]; exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (by simp [hc2]))
    · rintro rfl j; rw [Subsingleton.elim j 0]
      refine ⟨fun hnd ↦ absurd (by simp [α, Λ_v, Λ_e]) hnd,
        fun hv ↦ absurd (isUnit_of_dvd_one hv) (irreducible_X_sub_C (0 : ZMod 3)).not_isUnit,
        fun _ ↦ ⟨((congrArg Subtype.val ((poleEquiv_iff_coord_of_isReducedPoleRaw α lam hR₀_red
          (isReducedPoleRaw_rep w₀)).mp (PoleWord.rep_mk α lam R₀ ▸ poleEquiv_reducePoleRaw ..)
          0).1).symm).trans hX_tv.symm, ?_⟩⟩
      rw [multiPrecEvalWord_def α lam 1 f g, show w₀ = ⟦R₀⟧ from rfl,
        poleErrorVal_mk_of_isReducedPoleRaw Nat.one_pos α lam
          (isReducedPoleRaw_multiPrecEval α lam 1 hred) hR₀_red 0]
      simp only [α, lam, Λ_v, Λ_e, one_mul, hX_rm]
      have hcol : poleRawRelErrorCol α lam (multiPrecEval α lam 1 f g) R₀ 0 0 =
          qmk (0 : ZMod 3) 2 X := by
        rw [poleRawRelErrorCol_def, multiPrecEval_fst, multiPrecEval_snd, hC_snd]
        simp only [R₀, α, lam, g, hX_tv, map_zero, sub_zero, pow_one]
        rw [← map_mul, ← map_mul, ← map_sub, ← mul_sub,
          show (C (2 : ZMod 3) - 1 : (ZMod 3)[X]) = 1 by rw [← map_one C, ← map_sub]; congr 1,
          mul_one]
      have hle := vecTruncVal_le_quotTruncVal Nat.one_pos (0 : ZMod 3) 2
        (poleRawRelErrorCol α lam (multiPrecEval α lam 1 f g) R₀ 0) 0
      rw [hcol, quotTruncVal_mk, hX_tv] at hle
      exact le_antisymm hle ((le_vecTruncVal_iff ..).mpr fun i ↦ by
        rw [Subsingleton.elim i 0, hcol, quotTruncVal_mk,
          le_truncVal_iff_of_le (0 : ZMod 3) (by omega)]; simp)
  have h1 : (poleHybModel1Set Nat.one_pos α lam f g Λ_v Λ_e Cw).ncard = 1 :=
    hset_eq ▸ Set.ncard_singleton w₀
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, hred, monic_one, monic_X, isCoprime_one_left,
    by rw [one_mul, nodalModulus_def, Fin.prod_univ_one]; simp [α, lam, Λ_e, sq], hX_tv,
    by change 2 - (X : (ZMod 3)[X]).rootMultiplicity 0 = 1; rw [hX_rm],
    h1, hcop_card, by rw [h1, hcop_card]; omega⟩
end PoleHybridModel1

/-! ### 3. Pole Hybrid Error Model 2 (`HYB^∞_{Λ_v, ≤ Λ_{m,e}}`) -/

section PoleHybridModel2
variable {F ι : Type*} [Field F]

section Model2Defs
variable {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
  (f : Fin ℓ → F[X]) (g Λ_v Λ_me : F[X]) (w_v : PoleWord F α lam ℓ)

/-- Pole Hybrid Error Model 2 (`HYB^∞_{Λ_v, ≤ Λ_{m,e}}`): words agreeing with the codeword outside
`Λ_v * Λ_me`, with `w_v` on `Λ_v`, and having valuation `truncVal (α j) (lam j) g` and error
valuation at least `lam j - (Λ_v * Λ_me).rootMultiplicity (α j)` on `Λ_me`. -/
def poleHybModel2Set : Set (PoleWord F α lam ℓ) :=
  {w | ∀ j : ι, (¬ (X - C (α j) ∣ Λ_v * Λ_me) →
      PoleWord.rep w j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
    (X - C (α j) ∣ Λ_v → PoleWord.rep w j = PoleWord.rep w_v j) ∧
    (X - C (α j) ∣ Λ_me → (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g ∧
      lam j - (Λ_v * Λ_me).rootMultiplicity (α j) ≤
        poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w j)}

/-- Definitional expansion of `poleHybModel2Set`. -/
theorem poleHybModel2Set_def : poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v =
    {w | ∀ j : ι, (¬ (X - C (α j) ∣ Λ_v * Λ_me) →
        PoleWord.rep w j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
      (X - C (α j) ∣ Λ_v → PoleWord.rep w j = PoleWord.rep w_v j) ∧
      (X - C (α j) ∣ Λ_me → (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g ∧
        lam j - (Λ_v * Λ_me).rootMultiplicity (α j) ≤
          poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w j)} := by rfl

/-- Membership characterization for `poleHybModel2Set`. -/
@[simp, grind =]
theorem mem_poleHybModel2Set_iff (w : PoleWord F α lam ℓ) :
    w ∈ poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v ↔ ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ_v * Λ_me) →
        PoleWord.rep w j = PoleWord.rep (multiPrecEvalWord α lam ℓ f g) j) ∧
      (X - C (α j) ∣ Λ_v → PoleWord.rep w j = PoleWord.rep w_v j) ∧
      (X - C (α j) ∣ Λ_me → (PoleWord.rep w j).1.1 = Polynomial.truncVal (α j) (lam j) g ∧
        lam j - (Λ_v * Λ_me).rootMultiplicity (α j) ≤
          poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w j) := by rfl

/-- Over a finite index type `ι` and finite field `F`, `poleHybModel2Set` is finite. -/
theorem poleHybModel2Set_finite [Finite ι] [Finite F] :
    (poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v).Finite :=
  have := finite_poleWord α lam ℓ; Set.toFinite _
end Model2Defs

private theorem poleRelErrorCol_mem_srfHybModel2 {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (f : Fin ℓ → F[X]) (g Λ_v Λ_me : F[X])
    {w_v w : PoleWord F α lam ℓ} (hw : w ∈ poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v) :
    poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w ∈ srfHybModel2Set hℓ α lam Λ_v Λ_me
      (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w_v) :=
  (mem_srfHybModel2Set_iff ..).mpr fun j ↦ let hj := (mem_poleHybModel2Set_iff ..).mp hw j
    ⟨fun h ↦ poleRelErrorCol_eq_zero_of_rep_eq _ w (hj.1 h).symm,
      fun h ↦ poleRelErrorCol_eq_of_rep_eq _ w w_v (hj.2.1 h),
      fun h ↦ by simpa only [poleErrorVal_def] using (hj.2.2 h).2⟩

section Model2Bijection
variable {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
  {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g)
  {Λ_v Λ_me : F[X]} (hcop_ve : IsCoprime Λ_v Λ_me)
  (hμme : ∀ j : ι, X - C (α j) ∣ Λ_me →
    Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_me.rootMultiplicity (α j) ∧
    (0 < Polynomial.truncVal (α j) (lam j) g →
      Polynomial.truncVal (α j) (lam j) g < lam j - Λ_me.rootMultiplicity (α j)))
  (w_v : PoleWord F α lam ℓ)
include hα hred hcop_ve hμme

/-- `poleRelErrorCol` restricts to a bijection between `poleHybModel2Set` and
`srfHybModel2Set` under the sharp evaluation-error condition `hμme`. -/
theorem bijOn_poleRelErrorCol_hybModel2 [Finite ι] (hΛme_ne : Λ_me ≠ 0) :
    Set.BijOn (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g))
      (poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v)
      (srfHybModel2Set hℓ α lam Λ_v Λ_me
        (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w_v)) := by
  refine ⟨fun _ hw ↦ poleRelErrorCol_mem_srfHybModel2 hℓ α lam f g Λ_v Λ_me hw,
    fun _ hw₁ _ hw₂ heq ↦ poleWord_eq_of_poleRelErrorCol_eq hred
      (fun j ↦ let h := (mem_poleHybModel2Set_iff ..).mp hw₁ j; ⟨h.1, h.2.1, fun e ↦ (h.2.2 e).1⟩)
      (fun j ↦ let h := (mem_poleHybModel2Set_iff ..).mp hw₂ j; ⟨h.1, h.2.1, fun e ↦ (h.2.2 e).1⟩)
      heq, fun E hE ↦ ?_⟩
  obtain ⟨w, hEw, hw⟩ := exists_poleWord_of_srfHyb hℓ hα lam hred hcop_ve hΛme_ne hμme w_v hE
  exact ⟨w, (mem_poleHybModel2Set_iff ..).mpr fun j ↦ ⟨(hw j).1, (hw j).2.1, fun he ↦
    ⟨(hw j).2.2 he, by
      rw [poleErrorVal_def, hEw]; exact ((mem_srfHybModel2Set_iff ..).mp hE j).2.2 he⟩⟩, hEw⟩

/-- Exact cardinality of `poleHybModel2Set`. -/
theorem ncard_poleHybModel2Set [Fintype ι] [Fintype F] (hΛme_m : Λ_me.Monic)
    (hΛme_d : Λ_me ∣ nodalModulus α lam) :
    (poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v).ncard = Fintype.card F ^ (ℓ * Λ_me.natDegree) := by
  rw [Set.ncard_congr'
    (bijOn_poleRelErrorCol_hybModel2 hℓ hα lam hred hcop_ve hμme w_v hΛme_m.ne_zero).equiv]
  exact ncard_srfHybModel2Set hℓ hα lam hcop_ve hΛme_m hΛme_d _
end Model2Bijection

/-- `poleHybModel2Set` is nonempty under `IsCoprime Λ_v Λ_me`, `Λ_me ≠ 0`, and `hμme`. -/
theorem poleHybModel2Set_nonempty [Finite ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {f : Fin ℓ → F[X]} {g : F[X]}
    (hred : IsReducedTuple f g) {Λ_v Λ_me : F[X]} (hcop_ve : IsCoprime Λ_v Λ_me)
    (hΛme_ne : Λ_me ≠ 0)
    (hμme : ∀ j : ι, X - C (α j) ∣ Λ_me →
      Polynomial.truncVal (α j) (lam j) g ≤ lam j - Λ_me.rootMultiplicity (α j) ∧
      (0 < Polynomial.truncVal (α j) (lam j) g →
        Polynomial.truncVal (α j) (lam j) g < lam j - Λ_me.rootMultiplicity (α j)))
    (w_v : PoleWord F α lam ℓ) : (poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v).Nonempty := by
  have ⟨_, hE⟩ := srfHybModel2Set_nonempty hℓ α lam hcop_ve hΛme_ne
    (poleRelErrorCol α lam (multiPrecEvalWord α lam ℓ f g) w_v)
  exact let ⟨w, hw, _⟩ := (bijOn_poleRelErrorCol_hybModel2 hℓ hα lam hred hcop_ve hμme w_v
    hΛme_ne).surjOn hE; ⟨w, hw⟩

/-- Pole Hybrid Model 1 level sets for distinct monic divisors `Λ₁, Λ₂` of
`nodalModulus α lam / Λ_v` are disjoint. -/
theorem disjoint_poleHybModel1Set [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) (f : Fin ℓ → F[X]) (g : F[X])
    {Λ_v Λ₁ Λ₂ : F[X]} (hΛvm : Λ_v.Monic) (hcop₁ : IsCoprime Λ_v Λ₁) (hΛ₁m : Λ₁.Monic)
    (hΛ₁d : Λ_v * Λ₁ ∣ nodalModulus α lam) (hcop₂ : IsCoprime Λ_v Λ₂) (hΛ₂m : Λ₂.Monic)
    (hΛ₂d : Λ_v * Λ₂ ∣ nodalModulus α lam) {w_v : PoleWord F α lam ℓ}
    (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j)) (hne : Λ₁ ≠ Λ₂) :
    Disjoint (poleHybModel1Set hℓ α lam f g Λ_v Λ₁ w_v)
      (poleHybModel1Set hℓ α lam f g Λ_v Λ₂ w_v) :=
  Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne <| mul_left_cancel₀ hΛvm.ne_zero <|
    ((mem_poleHybModel1Set_iff_poleErrorLocator_eq hℓ hα lam f g hcop₁ hΛvm hΛ₁m hΛ₁d hwv w).mp
      hw₁).1.symm.trans ((mem_poleHybModel1Set_iff_poleErrorLocator_eq hℓ hα lam f g hcop₂ hΛvm
        hΛ₂m hΛ₂d hwv w).mp hw₂).1

/-- Partition of `poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v` into Pole Hybrid Model 1 level sets
indexed by monic divisors `Λ_e ∣ Λ_me`. -/
theorem poleHybModel2Set_eq_biUnion [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {f : Fin ℓ → F[X]} {g : F[X]}
    (hred : IsReducedTuple f g) {Λ_v Λ_me : F[X]} (hcop_ve : IsCoprime Λ_v Λ_me)
    (hΛvm : Λ_v.Monic) (hΛme_m : Λ_me.Monic) (hΛmd : Λ_v * Λ_me ∣ nodalModulus α lam)
    {w_v : PoleWord F α lam ℓ} (hwv : ∀ j : ι, X - C (α j) ∣ Λ_v →
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ f g) w_v j =
        lam j - Λ_v.rootMultiplicity (α j)) :
    poleHybModel2Set hℓ α lam f g Λ_v Λ_me w_v =
      ⋃ Λ_e ∈ (Polynomial.finite_monicDvd hΛme_m.ne_zero).toFinset,
        poleHybModel1Set hℓ α lam f g Λ_v Λ_e w_v := by
  set Cw := multiPrecEvalWord α lam ℓ f g
  have heps := fun j hv ↦ by simpa only [poleErrorVal_def] using hwv j hv
  ext w; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hw ↦ ?_, fun ⟨Λ_e, ⟨_, hΛed⟩, hw⟩ ↦ ?_⟩
  · have hE2 := (srfHybModel2Set_eq_biUnion hℓ hα lam hcop_ve hΛvm hΛme_m hΛmd heps).subset
      (poleRelErrorCol_mem_srfHybModel2 hℓ α lam f g Λ_v Λ_me hw)
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop] at hE2
    obtain ⟨Λ_e, ⟨hΛem, hΛed⟩, hE1⟩ := hE2
    have hcop_e : IsCoprime Λ_v Λ_e := by obtain ⟨k, rfl⟩ := hΛed; exact hcop_ve.of_mul_right_left
    have hΛed_nodal := (mul_dvd_mul_left Λ_v hΛed).trans hΛmd
    exact ⟨Λ_e, ⟨hΛem, hΛed⟩, (mem_poleHybModel1Set_iff_poleErrorLocator_eq hℓ hα lam f g hcop_e
      hΛvm hΛem hΛed_nodal hwv w).mpr ⟨poleErrorLocator_eq_srfErrorLocator hℓ α lam Cw w ▸
        ((mem_srfHybModel1Set_iff_srfErrorLocator_eq hℓ hα lam hcop_e hΛvm hΛem
          hΛed_nodal heps _).mp hE1).1,
        fun j hv ↦ ((mem_poleHybModel2Set_iff ..).mp hw j).2.1 hv,
        fun j he ↦ (((mem_poleHybModel2Set_iff ..).mp hw j).2.2 (he.trans hΛed)).1⟩⟩
  · have hw' := (mem_poleHybModel1Set_iff ..).mp hw
    have hΛ_dvd : Λ_v * Λ_e ∣ Λ_v * Λ_me := mul_dvd_mul_left Λ_v hΛed
    refine (mem_poleHybModel2Set_iff ..).mpr fun j ↦
      ⟨fun hnd ↦ (hw' j).1 fun h ↦ hnd (h.trans hΛ_dvd), fun hv ↦ (hw' j).2.1 hv, fun hme ↦ ?_⟩
    by_cases he : X - C (α j) ∣ Λ_e
    · refine ⟨((hw' j).2.2 he).1, ?_⟩; rw [((hw' j).2.2 he).2]
      have := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
        (mul_ne_zero hΛvm.ne_zero hΛme_m.ne_zero) hΛ_dvd (α j); omega
    · have hrep := (hw' j).1 fun h ↦ ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim
        (not_dvd_of_isCoprime hcop_ve.symm hme) he
      refine ⟨by rw [hrep, rep_multiPrecEvalWord α lam ℓ hred, multiPrecEval_fst], ?_⟩
      rw [poleErrorVal_def, poleRelErrorCol_eq_zero_of_rep_eq Cw w hrep.symm,
        Polynomial.vecTruncVal_zero]; exact Nat.sub_le _ _
end PoleHybridModel2

end Papers.arxiv_2508_05284
