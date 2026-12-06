module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvira Lupoian, "Modular Units on $X_{1}(
   p)$ and Quotients of the Cuspidal Group", arXiv:2502.04084 (v1),
   https://arxiv.org/abs/2502.04084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ModularCurve.CuspWidth
public import Papers.arxiv_2502_04084.Defs
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Cusps of $X_1(p)$, Modular Curve Projections, and the Cyclotomic Galois Action

Parametrization, distinctness, exhaustion, and cusp widths of the $2n = p - 1$ cusps
$P_0, \dots, P_{n-1}, Q_0, \dots, Q_{n-1}$ of $X_1(p)$ for prime $p \ge 5$, general cusp
classifications on $X_0(N)$ and $X_1(N)$ (including the repaired Galois-orbit characterization and
coprime integer lift remark), projections $X_1(p) \to X_0(p)$, and the cyclotomic Galois action on
cusps and cuspidal divisors for the formalization of Lupoian (`arXiv:2502.04084v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_04084.PrimeData.cuspOrbitP_injective`,
  `Papers.arxiv_2502_04084.PrimeData.cuspOrbitQ_injective`,
  `Papers.arxiv_2502_04084.PrimeData.cuspOrbitP_ne_cuspOrbitQ`,
  `Papers.arxiv_2502_04084.PrimeData.cuspEquiv`,
  `Papers.arxiv_2502_04084.PrimeData.cuspOrbit_Gamma1_eq_P_or_Q`,
  `Papers.arxiv_2502_04084.PrimeData.range_ofCusp_X1`: explicit parametrization and exhaustion of
  the $p - 1$ cusps of $X_1(p)$.
* `Papers.arxiv_2502_04084.PrimeData.cuspTranslationOrbitWidth_P`,
  `Papers.arxiv_2502_04084.PrimeData.cuspTranslationOrbitWidth_Q`,
  `Papers.arxiv_2502_04084.PrimeData.cuspDatum_P`,
  `Papers.arxiv_2502_04084.PrimeData.cuspDatum_Q`: cusp widths $w(P_i) = 1$ and $w(Q_j) = p$.
* `Papers.arxiv_2502_04084.cuspOrbits_Gamma0_classification`,
  `Papers.arxiv_2502_04084.exists_coprime_lift_ne_zero`,
  `Papers.arxiv_2502_04084.zmodCuspAction`,
  `Papers.arxiv_2502_04084.cuspOrbits_Gamma1_classification`: general classifications of $X_0(N)$
  and $X_1(N)$ cusps, coprime integer lifts, and exact $(\mathbb{Z}/N\mathbb{Z})^\times$-orbits.
* `Papers.arxiv_2502_04084.PrimeData.galActCusp`,
  `Papers.arxiv_2502_04084.PrimeData.neg_one_zmodCuspAction`,
  `Papers.arxiv_2502_04084.PrimeData.galActCusp_P`,
  `Papers.arxiv_2502_04084.PrimeData.galActCusp_Q_shift`,
  `Papers.arxiv_2502_04084.PrimeData.galActDiv`,
  `Papers.arxiv_2502_04084.PrimeData.div_fixed_iff_Q_const`: cyclotomic Galois action on cusps
  and degree-zero cuspidal divisors.
-/

public section

open Matrix Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup MulAction Subgroup
open TauCeti TauCeti.AlgebraicGeometry
open scoped MatrixGroups ModularForm

namespace Papers.arxiv_2502_04084

/-! ### 1. Parametrization, Distinctness, Exhaustion, and Widths of `X₁(p)` Cusps -/

namespace PrimeData

private theorem int_gcd_alpha_pow_p (d : PrimeData) (k : ℕ) :
    Int.gcd (d.α ^ k) (d.p : ℤ) = 1 := by
  have hdvd : Int.gcd (d.α ^ k) (d.p : ℤ) ∣ d.p :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (d.α ^ k) (d.p : ℤ))
  rcases d.hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp
  · exact h1
  · exfalso
    have h1 := Int.gcd_dvd_left (d.α ^ k) (d.p : ℤ)
    rw [hp] at h1
    exact d.not_p_dvd_alpha_pow k h1

/-- Since `det (d.gammaP i) = 1` and `d.gammaP i 1 0 = p`, we have
`(d.gammaP i 1 1) * α^i ≡ 1 [ZMOD p]`. -/
theorem gammaP_one_one_mod (d : PrimeData) (i : Fin d.n) :
    (d.gammaP i 1 1 : ZMod d.p) * (d.α : ZMod d.p) ^ (i : ℕ) = 1 := by
  have hdet : d.gammaP i 0 0 * d.gammaP i 1 1 - d.gammaP i 0 1 * d.gammaP i 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one (d.gammaP i)
  have hmod := congrArg (Int.cast : ℤ → ZMod d.p) hdet
  push_cast at hmod
  rw [d.gammaP_apply_zero_zero, d.gammaP_apply_one_zero, Int.cast_pow, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, sub_zero, mul_comm] at hmod
  exact hmod

private theorem alpha_pow_eq_neg_alpha_pow_impossible (d : PrimeData) {i j : Fin d.n}
    (h : (d.α : ZMod d.p) ^ (i : ℕ) = -((d.α : ZMod d.p) ^ (j : ℕ))) : False := by
  have hneg : -((d.α : ZMod d.p) ^ (j : ℕ)) = (d.α : ZMod d.p) ^ (d.n + (j : ℕ)) := by
    rw [pow_add, d.alpha_pow_n_eq_neg_one, neg_one_mul]
  rw [hneg] at h
  have hi : (i : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
  have hj : d.n + (j : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
  have heq : (i : ℕ) = d.n + (j : ℕ) :=
    d.hα.injOn_pow (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) h
  omega

/-- The infinity cusps `P₀, ..., P_{n-1}` are pairwise distinct cusp orbits of `Γ₁(p)`. -/
theorem cuspOrbitP_injective (d : PrimeData) : Function.Injective d.cuspOrbitP := by
  intro i j hij
  rw [d.cuspOrbitP_def, d.cuspOrbitP_def, TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff] at hij
  rcases hij with ⟨k, ⟨-, hd⟩ | ⟨-, hd⟩⟩
  · simp only [d.gammaP_apply_one_zero, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero] at hd
    have hpow : (d.α : ZMod d.p) ^ (i : ℕ) = (d.α : ZMod d.p) ^ (j : ℕ) := by
      calc (d.α : ZMod d.p) ^ (i : ℕ)
          = ((d.gammaP j 1 1 : ZMod d.p) * (d.α : ZMod d.p) ^ (j : ℕ)) *
              (d.α : ZMod d.p) ^ (i : ℕ) := by rw [d.gammaP_one_one_mod j, one_mul]
        _ = (d.gammaP i 1 1 : ZMod d.p) * (d.α : ZMod d.p) ^ (i : ℕ) *
              (d.α : ZMod d.p) ^ (j : ℕ) := by rw [hd]; ring
        _ = (d.α : ZMod d.p) ^ (j : ℕ) := by rw [d.gammaP_one_one_mod i, one_mul]
    have hi : (i : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
    have hj : (j : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
    exact Fin.ext (d.hα.injOn_pow (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hpow)
  · simp only [d.gammaP_apply_one_zero, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      sub_zero] at hd
    have hpow : (d.α : ZMod d.p) ^ (i : ℕ) = -((d.α : ZMod d.p) ^ (j : ℕ)) := by
      calc (d.α : ZMod d.p) ^ (i : ℕ)
          = ((d.gammaP j 1 1 : ZMod d.p) * (d.α : ZMod d.p) ^ (j : ℕ)) *
              (d.α : ZMod d.p) ^ (i : ℕ) := by rw [d.gammaP_one_one_mod j, one_mul]
        _ = -((d.gammaP i 1 1 : ZMod d.p) * (d.α : ZMod d.p) ^ (i : ℕ)) *
              (d.α : ZMod d.p) ^ (j : ℕ) := by rw [hd]; ring
        _ = -((d.α : ZMod d.p) ^ (j : ℕ)) := by rw [d.gammaP_one_one_mod i]; ring
    exact False.elim (d.alpha_pow_eq_neg_alpha_pow_impossible hpow)

/-- The zero cusps `Q₀, ..., Q_{n-1}` are pairwise distinct cusp orbits of `Γ₁(p)`. -/
theorem cuspOrbitQ_injective (d : PrimeData) : Function.Injective d.cuspOrbitQ := by
  intro i j hij
  rw [d.cuspOrbitQ_def, d.cuspOrbitQ_def, TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff] at hij
  rcases hij with ⟨k, ⟨hc, -⟩ | ⟨hc, -⟩⟩
  · simp only [d.gammaQ_apply_one_zero, Int.cast_pow] at hc
    have hi : (i : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
    have hj : (j : ℕ) < d.p - 1 := by have := d.two_mul_n; omega
    exact Fin.ext (d.hα.injOn_pow (Finset.mem_range.mpr hj) (Finset.mem_range.mpr hi) hc).symm
  · simp only [d.gammaQ_apply_one_zero, Int.cast_pow] at hc
    exact False.elim (d.alpha_pow_eq_neg_alpha_pow_impossible hc)

/-- No `P_i` equals any `Q_j` as cusp orbits of `Γ₁(p)`. -/
theorem cuspOrbitP_ne_cuspOrbitQ (d : PrimeData) (i j : Fin d.n) :
    d.cuspOrbitP i ≠ d.cuspOrbitQ j := by
  intro hij
  rw [d.cuspOrbitP_def, d.cuspOrbitQ_def, TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff] at hij
  rcases hij with ⟨k, ⟨hc, -⟩ | ⟨hc, -⟩⟩
  · simp only [d.gammaQ_apply_one_zero, d.gammaP_apply_one_zero, Int.cast_pow,
      Int.cast_natCast, ZMod.natCast_self] at hc
    exact pow_ne_zero (j : ℕ) d.alpha_zmod_ne_zero hc
  · simp only [d.gammaQ_apply_one_zero, d.gammaP_apply_one_zero, Int.cast_pow,
      Int.cast_natCast, ZMod.natCast_self, neg_zero] at hc
    exact pow_ne_zero (j : ℕ) d.alpha_zmod_ne_zero hc

/-- The points `P₀, ..., P_{n-1} ∈ X₁(p)` are pairwise distinct. -/
theorem pointP_injective (d : PrimeData) : Function.Injective d.pointP := by
  intro i j hij
  rw [d.pointP_def, d.pointP_def] at hij
  exact d.cuspOrbitP_injective (Subgroup.CompactifiedQuotient.ofCusp.inj hij)

/-- The points `Q₀, ..., Q_{n-1} ∈ X₁(p)` are pairwise distinct. -/
theorem pointQ_injective (d : PrimeData) : Function.Injective d.pointQ := by
  intro i j hij
  rw [d.pointQ_def, d.pointQ_def] at hij
  exact d.cuspOrbitQ_injective (Subgroup.CompactifiedQuotient.ofCusp.inj hij)

/-- Every `P_i` is distinct from every `Q_j` on `X₁(p)`. -/
theorem pointP_ne_pointQ (d : PrimeData) (i j : Fin d.n) : d.pointP i ≠ d.pointQ j := by
  intro hij
  rw [d.pointP_def, d.pointQ_def] at hij
  exact d.cuspOrbitP_ne_cuspOrbitQ i j (Subgroup.CompactifiedQuotient.ofCusp.inj hij)

/-- The canonical indexing map from `Fin d.n ⊕ Fin d.n` to the cusp orbits of `X₁(p)`, sending
`Sum.inl i ↦ P_i` and `Sum.inr j ↦ Q_j`. -/
noncomputable def cuspIndexMap (d : PrimeData) : Fin d.n ⊕ Fin d.n → X1Cusp d.p :=
  Sum.elim d.cuspOrbitP d.cuspOrbitQ

theorem cuspIndexMap_def (d : PrimeData) :
    d.cuspIndexMap = Sum.elim d.cuspOrbitP d.cuspOrbitQ := by rfl

@[simp]
theorem cuspIndexMap_inl (d : PrimeData) (i : Fin d.n) :
    d.cuspIndexMap (Sum.inl i) = d.cuspOrbitP i := by rfl

@[simp]
theorem cuspIndexMap_inr (d : PrimeData) (j : Fin d.n) :
    d.cuspIndexMap (Sum.inr j) = d.cuspOrbitQ j := by rfl

/-- Injectivity of `PrimeData.cuspIndexMap`. -/
theorem cuspIndexMap_injective (d : PrimeData) : Function.Injective d.cuspIndexMap := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (d.cuspOrbitP_injective h)
  · exact False.elim (d.cuspOrbitP_ne_cuspOrbitQ i j h)
  · exact False.elim (d.cuspOrbitP_ne_cuspOrbitQ j i h.symm)
  · exact congrArg Sum.inr (d.cuspOrbitQ_injective h)

/-- Bijectivity of `PrimeData.cuspIndexMap`, showing `{P_i} ⊔ {Q_j}` exhausts all `p - 1` cusps
of `X₁(p)`. -/
theorem cuspIndexMap_bijective (d : PrimeData) : Function.Bijective d.cuspIndexMap := by
  have hp2 : d.p ≠ 2 := by have := d.hp5; omega
  have hcard_dom : Nat.card (Fin d.n ⊕ Fin d.n) = d.p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, ← two_mul, d.two_mul_n]
  have hcard_cod : Nat.card (X1Cusp d.p) = d.p - 1 :=
    TauCeti.card_cuspOrbit_Gamma1_of_prime hp2
  have hinj := d.cuspIndexMap_injective
  have := Fintype.ofFinite (X1Cusp d.p)
  exact (Fintype.bijective_iff_injective_and_card d.cuspIndexMap).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom, hcard_cod]⟩

/-- The canonical equivalence `Fin d.n ⊕ Fin d.n ≃ X1Cusp d.p` parametrizing the cusps of
`X₁(p)`. -/
noncomputable def cuspEquiv (d : PrimeData) : Fin d.n ⊕ Fin d.n ≃ X1Cusp d.p :=
  Equiv.ofBijective d.cuspIndexMap d.cuspIndexMap_bijective

theorem cuspEquiv_def (d : PrimeData) :
    d.cuspEquiv = Equiv.ofBijective d.cuspIndexMap d.cuspIndexMap_bijective := by rfl

@[simp]
theorem cuspEquiv_inl (d : PrimeData) (i : Fin d.n) :
    d.cuspEquiv (Sum.inl i) = d.cuspOrbitP i := by rfl

@[simp]
theorem cuspEquiv_inr (d : PrimeData) (j : Fin d.n) :
    d.cuspEquiv (Sum.inr j) = d.cuspOrbitQ j := by rfl

@[simp]
theorem cuspEquiv_symm_P (d : PrimeData) (i : Fin d.n) :
    d.cuspEquiv.symm (d.cuspOrbitP i) = Sum.inl i :=
  d.cuspEquiv.symm_apply_eq.mpr rfl

@[simp]
theorem cuspEquiv_symm_Q (d : PrimeData) (j : Fin d.n) :
    d.cuspEquiv.symm (d.cuspOrbitQ j) = Sum.inr j :=
  d.cuspEquiv.symm_apply_eq.mpr rfl

/-- Every cusp orbit of `Γ₁(p)` equals `P_i` or `Q_j` for some `i, j : Fin d.n`. -/
theorem cuspOrbit_Gamma1_eq_P_or_Q (d : PrimeData) (C : X1Cusp d.p) :
    (∃ i : Fin d.n, C = d.cuspOrbitP i) ∨ (∃ j : Fin d.n, C = d.cuspOrbitQ j) := by
  obtain ⟨x | y, rfl⟩ := d.cuspIndexMap_bijective.surjective C
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-- The cusps of `X₁(p)` are precisely the points `{P_0, ..., P_{n-1}} ∪ {Q_0, ..., Q_{n-1}}`. -/
theorem range_ofCusp_X1 (d : PrimeData) :
    Set.range (Subgroup.CompactifiedQuotient.ofCusp : X1Cusp d.p → X1 d.p) =
      Set.range d.pointP ∪ Set.range d.pointQ := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨C, rfl⟩
    rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨i, d.pointP_def i⟩
    · exact Or.inr ⟨j, d.pointQ_def j⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨d.cuspOrbitP i, (d.pointP_def i).symm⟩
    · exact ⟨d.cuspOrbitQ j, (d.pointQ_def j).symm⟩

/-- The cusp translation orbit width of `P_i` on `X₁(p)` equals `1`. -/
theorem cuspTranslationOrbitWidth_P (d : PrimeData) (i : Fin d.n) :
    TauCeti.ModularForm.cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk
        ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict (d.gammaP i)⁻¹) :
        𝒮ℒ ⧸
          ((CongruenceSubgroup.Gamma1 d.p).map
            (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
        TauCeti.ModularForm.CuspTranslationOrbit
          ((CongruenceSubgroup.Gamma1 d.p).map
            (Matrix.SpecialLinearGroup.mapGL ℝ))) = 1 := by
  rw [TauCeti.ModularForm.cuspTranslationOrbitWidth_Gamma1]
  have h10 : ((d.gammaP i)⁻¹ 1 0 : ℤ) = -(d.p : ℤ) := by
    simp [d.gammaP_apply_one_zero]
  rw [h10, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_self, Nat.div_self d.hp.pos]

/-- The cusp translation orbit width of `Q_j` on `X₁(p)` equals `p`. -/
theorem cuspTranslationOrbitWidth_Q (d : PrimeData) (j : Fin d.n) :
    TauCeti.ModularForm.cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk
        ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict (d.gammaQ j)⁻¹) :
        𝒮ℒ ⧸
          ((CongruenceSubgroup.Gamma1 d.p).map
            (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
        TauCeti.ModularForm.CuspTranslationOrbit
          ((CongruenceSubgroup.Gamma1 d.p).map
            (Matrix.SpecialLinearGroup.mapGL ℝ))) = d.p := by
  rw [TauCeti.ModularForm.cuspTranslationOrbitWidth_Gamma1]
  have h10 : ((d.gammaQ j)⁻¹ 1 0 : ℤ) = -(d.α ^ (j : ℕ)) := by
    simp [d.gammaQ_apply_one_zero]
  have hcop : Nat.gcd d.p (d.α ^ (j : ℕ)).natAbs = 1 := by
    rw [Nat.gcd_comm]
    simpa [Int.gcd] using d.int_gcd_alpha_pow_p j
  rw [h10, Int.natAbs_neg, hcop, Nat.div_one]

private theorem trace_eq_two_mod_of_mem_Gamma1 {N : ℕ} {h : SL(2, ℤ)}
    (hh : h ∈ CongruenceSubgroup.Gamma1 N) :
    ((h 0 0 + h 1 1 : ℤ) : ZMod N) = 2 := by
  rw [CongruenceSubgroup.mem_Gamma1_iff_dvd_lowerRow] at hh
  have hc : (h 1 0 : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh.1
  have hd : (h 1 1 : ZMod N) = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh.2
    push_cast at this
    exact sub_eq_zero.mp this
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one h
  have ha : (h 0 0 : ZMod N) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) hdet
    push_cast at this
    rw [hc, hd, mul_one, mul_zero, sub_zero] at this
    exact this
  push_cast
  rw [ha, hd]
  norm_num

/-- General `CuspDatum` identification on `Γ₁(p)`: if `D.scaling = (sl2zToPSL2R γ)⁻¹`, then
`D.cuspOrbit = (Gamma1 d.p).cuspOrbitOfSL2Z γ` and `D.width = d.p / gcd(d.p, |γ₁₀|)`. -/
private theorem cuspDatum_of_scaling_inv_sl2z (d : PrimeData)
    (D : ((CongruenceSubgroup.Gamma1 d.p).map sl2zToPSL2R).CuspDatum) (γ : SL(2, ℤ))
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹) :
    D.cuspOrbit = (CongruenceSubgroup.Gamma1 d.p).cuspOrbitOfSL2Z γ ∧
      D.width = ((d.p / Nat.gcd d.p (γ 1 0).natAbs : ℕ) : ℝ) := by
  have hcusp : D.cusp = sl2zToPSL2R γ • (OnePoint.infty : OnePoint ℝ) := by
    have hs := D.scaling_smul_cusp
    rw [hσ] at hs
    exact inv_smul_eq_iff.mp hs
  have horbit : D.cuspOrbit = (CongruenceSubgroup.Gamma1 d.p).cuspOrbitOfSL2Z γ := by
    apply Subtype.ext
    rw [D.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hcusp]
  refine ⟨horbit, ?_⟩
  let w : ℕ := d.p / Nat.gcd d.p (γ 1 0).natAbs
  have hw_pos : 0 < w :=
    Nat.div_pos (Nat.le_of_dvd d.hp.pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ d.hp.pos)
  have hg_mem : sl2zToPSL2R (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹) ∈
      (CongruenceSubgroup.Gamma1 d.p).map sl2zToPSL2R :=
    Subgroup.mem_map_of_mem _
      ((TauCeti.conj_T_zpow_mem_Gamma1_iff_width_dvd d.p γ (w : ℤ)).mpr dvd_rfl)
  let g₀ : ((CongruenceSubgroup.Gamma1 d.p).map sl2zToPSL2R) := ⟨_, hg_mem⟩
  have hg₀_conj : D.scaling * (g₀ : PSL(2, ℝ)) * D.scaling⁻¹ = upperRightHom (w : ℝ) := by
    simp only [g₀, hσ, map_mul, map_inv, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow,
      Int.cast_natCast]
    group
  have hc : D.cusp = D.scaling⁻¹ • (OnePoint.infty : OnePoint ℝ) := by
    rw [← D.scaling_smul_cusp, inv_smul_smul]
  have hg₀_stab : g₀ ∈ stabilizer ((CongruenceSubgroup.Gamma1 d.p).map sl2zToPSL2R) D.cusp := by
    rw [mem_stabilizer_iff, Subgroup.smul_def, hc]
    calc (g₀ : PSL(2, ℝ)) • D.scaling⁻¹ • (OnePoint.infty : OnePoint ℝ)
        = (D.scaling⁻¹ * (D.scaling * (g₀ : PSL(2, ℝ)) * D.scaling⁻¹)) •
            (OnePoint.infty : OnePoint ℝ) := by
          simp only [← mul_smul]
          congr 1
          group
      _ = D.scaling⁻¹ • upperRightHom (w : ℝ) • (OnePoint.infty : OnePoint ℝ) := by
            rw [hg₀_conj, mul_smul]
      _ = D.scaling⁻¹ • (OnePoint.infty : OnePoint ℝ) := by
            rw [upperRightHom_smul_infty]
  obtain ⟨k, hk⟩ := D.mem_stabilizer_iff_conj.mp hg₀_stab
  rw [hg₀_conj] at hk
  have hk_real : (w : ℝ) = (k : ℝ) * D.width := upperRightHom_injective hk
  obtain ⟨h, hh, hgen⟩ := Subgroup.mem_map.mp D.generator.2
  let m : SL(2, ℤ) := γ⁻¹ * h * γ
  have hγσ : sl2zToPSL2R γ = D.scaling⁻¹ := by rw [hσ, inv_inv]
  have hm_psl : sl2zToPSL2R m = upperRightHom D.width := by
    simp only [m, map_mul, map_inv, hgen]
    rw [← hσ, hγσ, D.scaling_mul_generator_mul_inv]
  have hm10 : m 1 0 = 0 := by
    refine (TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff m).mp ?_
    rw [hm_psl, upperRightHom_smul_infty]
  rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hm10 with hm_eq | hm_eq
  · let j : ℤ := m 0 1
    have hj_eq : γ * ModularGroup.T ^ j * γ⁻¹ = h := by
      simp only [j, ← hm_eq, m]
      group
    have hj_dvd : (w : ℤ) ∣ j :=
      (TauCeti.conj_T_zpow_mem_Gamma1_iff_width_dvd d.p γ j).mp (hj_eq.symm ▸ hh)
    have hwidth_j : D.width = (j : ℝ) := by
      have h1 : upperRightHom D.width = upperRightHom (j : ℝ) := by
        rw [← hm_psl, hm_eq, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow]
      exact upperRightHom_injective h1
    rcases hj_dvd with ⟨t, ht⟩
    have hwt : (w : ℝ) * ((k : ℝ) * (t : ℝ)) = (w : ℝ) * 1 := by
      calc (w : ℝ) * ((k : ℝ) * (t : ℝ))
          = (k : ℝ) * ((w : ℝ) * (t : ℝ)) := by ring
        _ = (k : ℝ) * (j : ℝ) := by rw [← Int.cast_natCast w, ← Int.cast_mul, ← ht]
        _ = (w : ℝ) * 1 := by rw [← hwidth_j, ← hk_real, mul_one]
    have hkt : k * t = 1 := by
      have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
      exact_mod_cast mul_left_cancel₀ hw0 hwt
    have ht_pos : 0 < t := by
      have hj_pos : (0 : ℝ) < (j : ℝ) := hwidth_j ▸ D.width_pos
      have hj_pos' : 0 < j := by exact_mod_cast hj_pos
      rw [ht] at hj_pos'
      nlinarith [show (0 : ℤ) < (w : ℤ) from by exact_mod_cast hw_pos]
    have hk_pos : 0 < k := by
      by_contra hk0
      nlinarith [ht_pos, hkt]
    have ht1 : t = 1 := by nlinarith [hk_pos, ht_pos, hkt]
    rw [hwidth_j, ht, ht1, mul_one, Int.cast_natCast]
  · exfalso
    have htrace : (h : Matrix (Fin 2) (Fin 2) ℤ).trace = (m : Matrix (Fin 2) (Fin 2) ℤ).trace := by
      have hm_eq' : h = γ * m * γ⁻¹ := by simp only [m]; group
      have hhm : (h : Matrix (Fin 2) (Fin 2) ℤ) =
          (γ : Matrix (Fin 2) (Fin 2) ℤ) * (m : Matrix (Fin 2) (Fin 2) ℤ) *
            ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [hm_eq']; rfl
      rw [hhm, Matrix.trace_mul_cycle]
      have hinv : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [hinv, one_mul]
    have hm_trace : (m : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
      rw [hm_eq]
      simp [Matrix.trace, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
    have hh_trace : (((h : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ZMod d.p) = 2 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using trace_eq_two_mod_of_mem_Gamma1 hh
    have h2eq : (2 : ZMod d.p) = -2 := calc
      (2 : ZMod d.p) = (((h : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ZMod d.p) := hh_trace.symm
      _ = -2 := by rw [htrace, hm_trace]; push_cast; rfl
    have h4 : (4 : ZMod d.p) = 0 := by
      linear_combination h2eq
    have hdvd : d.p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 d.p).mp (by simpa using h4)
    have hle : d.p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have := d.hp5
    omega

/-- Any `CuspDatum` for `Γ₁(p)` with scaling `(sl2zToPSL2R (d.gammaP i))⁻¹` represents `P_i` and
has cusp width `1`. -/
theorem cuspDatum_P (d : PrimeData) (i : Fin d.n)
    (D : ((CongruenceSubgroup.Gamma1 d.p).map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = (sl2zToPSL2R (d.gammaP i))⁻¹) :
    D.cuspOrbit = d.cuspOrbitP i ∧ D.width = 1 := by
  obtain ⟨h1, h2⟩ := d.cuspDatum_of_scaling_inv_sl2z D (d.gammaP i) hσ
  refine ⟨h1.trans (d.cuspOrbitP_def i).symm, ?_⟩
  rw [h2, d.gammaP_apply_one_zero, Int.natAbs_natCast, Nat.gcd_self, Nat.div_self d.hp.pos,
    Nat.cast_one]

/-- Any `CuspDatum` for `Γ₁(p)` with scaling `(sl2zToPSL2R (d.gammaQ j))⁻¹` represents `Q_j` and
has cusp width `p`. -/
theorem cuspDatum_Q (d : PrimeData) (j : Fin d.n)
    (D : ((CongruenceSubgroup.Gamma1 d.p).map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = (sl2zToPSL2R (d.gammaQ j))⁻¹) :
    D.cuspOrbit = d.cuspOrbitQ j ∧ D.width = d.p := by
  obtain ⟨h1, h2⟩ := d.cuspDatum_of_scaling_inv_sl2z D (d.gammaQ j) hσ
  refine ⟨h1.trans (d.cuspOrbitQ_def j).symm, ?_⟩
  have hcop : Nat.gcd d.p (d.gammaQ j 1 0).natAbs = 1 := by
    rw [d.gammaQ_apply_one_zero, Nat.gcd_comm]
    simpa [Int.gcd] using d.int_gcd_alpha_pow_p j
  rw [h2, hcop, Nat.div_one]

end PrimeData

/-! ### 2. General `X₀(N)` Cusps, `X₁(p) → X₀(p)` Projections, and Coprime Lifts -/

/-- Classification and cardinality of cusps of `X₀(N)` (`main.tex` §2). -/
theorem cuspOrbits_Gamma0_classification (N : ℕ) [NeZero N] :
    Nonempty (((CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R).CuspOrbit ≃
        Σ g : N.divisors, (ZMod (Nat.gcd g (N / g)))ˣ) ∧
      Nat.card ((CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R).CuspOrbit =
        ∑ g ∈ N.divisors, Nat.totient (Nat.gcd g (N / g)) :=
  ⟨⟨TauCeti.gamma0CuspOrbitEquiv N⟩, TauCeti.card_cuspOrbit_Gamma0 N⟩

namespace PrimeData

/-- Under the natural projection `X₁(p) → X₀(p)`, every `P_i` maps to the cusp `∞` of `X₀(p)`. -/
theorem cuspOrbitMap_P_eq_infty (d : PrimeData) (i : Fin d.n) :
    Subgroup.cuspOrbitMap (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 d.p))
        (d.cuspOrbitP i) =
      (CongruenceSubgroup.Gamma0 d.p).cuspOrbitOfSL2Z 1 := by
  have hmap : Subgroup.cuspOrbitMap (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 d.p))
      (d.cuspOrbitP i) = (CongruenceSubgroup.Gamma0 d.p).cuspOrbitOfSL2Z (d.gammaP i) := by
    apply Subtype.ext
    rw [Subgroup.cuspOrbitMap_val, d.cuspOrbitP_def, Subgroup.cuspOrbitOfSL2Z_val,
      Subgroup.cuspOrbitOfSL2Z_val]
    rfl
  rw [hmap, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff]
  refine ⟨0, ?_⟩
  simp [d.gammaP_apply_one_zero]

/-- Under the natural projection `X₁(p) → X₀(p)`, every `Q_j` maps to the cusp `0` of `X₀(p)`. -/
theorem cuspOrbitMap_Q_eq_zero (d : PrimeData) (j : Fin d.n) :
    Subgroup.cuspOrbitMap (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 d.p))
        (d.cuspOrbitQ j) =
      (CongruenceSubgroup.Gamma0 d.p).cuspOrbitOfSL2Z ModularGroup.S := by
  have hmap : Subgroup.cuspOrbitMap (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 d.p))
      (d.cuspOrbitQ j) = (CongruenceSubgroup.Gamma0 d.p).cuspOrbitOfSL2Z (d.gammaQ j) := by
    apply Subtype.ext
    rw [Subgroup.cuspOrbitMap_val, d.cuspOrbitQ_def, Subgroup.cuspOrbitOfSL2Z_val,
      Subgroup.cuspOrbitOfSL2Z_val]
    rfl
  rw [hmap, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff]
  have hu : IsUnit ((d.α : ZMod d.p) ^ (j : ℕ)) :=
    (pow_ne_zero (j : ℕ) d.alpha_zmod_ne_zero).isUnit
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective
    ((d.gammaQ j 1 1 : ZMod d.p) * ((hu.unit⁻¹ : (ZMod d.p)ˣ) : ZMod d.p))
  refine ⟨k, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ModularGroup.coe_S, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Int.cast_zero, Int.cast_one, mul_zero, one_mul, mul_one, zero_sub,
    d.gammaQ_apply_one_zero, Int.cast_pow]
  have hmul : ((hu.unit⁻¹ : (ZMod d.p)ˣ) : ZMod d.p) * (d.α : ZMod d.p) ^ (j : ℕ) = 1 := by
    conv_lhs => rhs; rw [← hu.unit_spec]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hk, mul_assoc, hmul, mul_one, neg_add_cancel]

/-- The two cusps `∞` and `0` of `X₀(p)` are distinct. -/
theorem cuspOrbit_Gamma0_infty_ne_zero (d : PrimeData) :
    (CongruenceSubgroup.Gamma0 d.p).cuspOrbitOfSL2Z 1 ≠
      (CongruenceSubgroup.Gamma0 d.p).cuspOrbitOfSL2Z ModularGroup.S := by
  intro h
  rw [← TauCeti.gamma0CuspLabel_eq_iff] at h
  have hf := congrArg (fun x ↦ (x.1 : ℕ)) h
  have h1 : ((1 : SL(2, ℤ)) 1 0 : ℤ) = 0 := by simp
  have hS : (ModularGroup.S 1 0 : ℤ) = 1 := by simp [ModularGroup.coe_S]
  rw [TauCeti.coe_gamma0CuspLabel_fst, TauCeti.coe_gamma0CuspLabel_fst, h1, hS] at hf
  simp only [Int.gcd_zero_left, Int.natAbs_natCast, Int.gcd_one_left] at hf
  have := d.hp5
  omega

end PrimeData

/-- Remark (`main.tex` §2): any `(x, y) ∈ ℤ²` with `gcd(x, y, N) = 1` lifts modulo `N ≥ 1` to
coprime integers `(x', y')` with `y' ≠ 0`, representing the rational cusp `x' / y'`. -/
theorem exists_coprime_lift_ne_zero {N : ℕ} (hN : 1 ≤ N) (x y : ℤ)
    (hcop : Int.gcd (Int.gcd x y) N = 1) :
    ∃ x' y' : ℤ, y' ≠ 0 ∧ IsCoprime x' y' ∧ x' ≡ x [ZMOD N] ∧ y' ≡ y [ZMOD N] := by
  let y' : ℤ := if y = 0 then (N : ℤ) else y
  let S : Finset ℕ := y'.natAbs.primeFactors.filter (fun q ↦ ¬ q ∣ N ∧ ¬ (q : ℤ) ∣ x)
  let P : ℤ := ∏ q ∈ S, (q : ℤ)
  let x' : ℤ := x + (N : ℤ) * P
  have hy'_ne : y' ≠ 0 := by
    dsimp [y']
    split_ifs with hy
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact hy
  have hy'_mod : y' ≡ y [ZMOD N] := by
    dsimp [y']
    split_ifs with hy
    · rw [hy]; exact (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
    · rfl
  have hx'_mod : x' ≡ x [ZMOD N] := by
    change x + (N : ℤ) * P ≡ x [ZMOD N]
    rw [Int.modEq_iff_dvd]
    exact ⟨-P, by ring⟩
  have hcop' : IsCoprime x' y' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqx : (q : ℤ) ∣ x' :=
      Int.natCast_dvd.mpr (hq_dvd.trans (Int.natCast_dvd.mp (Int.gcd_dvd_left x' y')))
    have hqy : (q : ℤ) ∣ y' :=
      Int.natCast_dvd.mpr (hq_dvd.trans (Int.natCast_dvd.mp (Int.gcd_dvd_right x' y')))
    have hq_mem : q ∈ y'.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, Int.natCast_dvd.mp hqy, Int.natAbs_ne_zero.mpr hy'_ne⟩
    by_cases hqN : q ∣ N
    · have hqNP : (q : ℤ) ∣ (N : ℤ) * P :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqN) P
      have hqx0 : (q : ℤ) ∣ x := (dvd_add_left hqNP).mp hqx
      have hqy0 : (q : ℤ) ∣ y := by
        have hsub : (N : ℤ) ∣ y' - y := Int.modEq_iff_dvd.mp hy'_mod.symm
        exact (dvd_sub_right hqy).mp ((Int.natCast_dvd_natCast.mpr hqN).trans hsub)
      have hqdvd1 : q ∣ Int.gcd (Int.gcd x y) N := by
        have hqxy : q ∣ Int.gcd x y :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hqx0) (Int.natCast_dvd.mp hqy0)
        exact Nat.dvd_gcd hqxy hqN
      rw [hcop] at hqdvd1
      exact hq_prime.not_dvd_one hqdvd1
    · by_cases hqx0 : (q : ℤ) ∣ x
      · have hqNP : (q : ℤ) ∣ (N : ℤ) * P := (dvd_add_right hqx0).mp hqx
        have hq_mul : q ∣ N * (∏ r ∈ S, r) := by
          have : (N : ℤ) * P = ((N * ∏ r ∈ S, r : ℕ) : ℤ) := by
            simp only [P, Nat.cast_mul, Nat.cast_prod]
          rw [this] at hqNP
          exact Int.natCast_dvd_natCast.mp hqNP
        rcases hq_prime.dvd_mul.mp hq_mul with hqN' | hqP
        · exact hqN hqN'
        · have hprod_dvd : ∀ (T : Finset ℕ), q ∣ ∏ r ∈ T, r → ∃ r ∈ T, q ∣ r := by
            intro T
            induction T using Finset.induction with
            | empty => simp [hq_prime.not_dvd_one]
            | insert a T ha ih =>
              rw [Finset.prod_insert ha]
              intro h
              rcases hq_prime.dvd_mul.mp h with hqa | hqT
              · exact ⟨a, Finset.mem_insert_self _ _, hqa⟩
              · obtain ⟨r, hrT, hqr⟩ := ih hqT
                exact ⟨r, Finset.mem_insert_of_mem hrT, hqr⟩
          obtain ⟨r, hrS, hqr⟩ := hprod_dvd S hqP
          have hr_prime : r.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hrS).1).1
          have hr_not : ¬ (r : ℤ) ∣ x := (Finset.mem_filter.mp hrS).2.2
          have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hqr
          exact hr_not (hqr_eq ▸ hqx0)
      · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq_mem, hqN, hqx0⟩
        have hqP : (q : ℤ) ∣ P := Finset.dvd_prod_of_mem _ hqS
        have hqNP : (q : ℤ) ∣ (N : ℤ) * P := dvd_mul_of_dvd_right hqP _
        exact hqx0 ((dvd_add_left hqNP).mp hqx)
  exact ⟨x', y', hy'_ne, hcop', hx'_mod, hy'_mod⟩

/-! ### 3. `(ZMod N)ˣ`-Action on `X₁(N)` Cusps and Repaired Classification -/

/-- The `(ZMod N)ˣ`-action on `gamma1CuspLabel N` values: `u • ⟨g, a, b⟩ = ⟨g, u * a, b⟩`. -/
def zmodCuspLabelAct (N : ℕ) (u : (ZMod N)ˣ)
    (L : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ :=
  ⟨L.1, ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors L.1.prop)) u * L.2.1, L.2.2⟩

private def labelNeg (N : ℕ) (L : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ :=
  ⟨L.1, -L.2.1, -L.2.2⟩

private theorem gamma1CuspLabel_neg_eq (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    TauCeti.gamma1CuspLabel N (-γ) = labelNeg N (TauCeti.gamma1CuspLabel N γ) :=
  TauCeti.gamma1CuspLabel_neg γ

private theorem zmodCuspLabelAct_labelNeg (N : ℕ) (u : (ZMod N)ˣ)
    (L : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    zmodCuspLabelAct N u (labelNeg N L) = labelNeg N (zmodCuspLabelAct N u L) := by
  rcases L with ⟨g, a, b⟩
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (mul_neg _ _) rfl))

private theorem zmodCuspLabelAct_one (N : ℕ)
    (L : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    zmodCuspLabelAct N 1 L = L := by
  rcases L with ⟨g, a, b⟩
  simp [zmodCuspLabelAct]

private theorem zmodCuspLabelAct_mul (N : ℕ) (u v : (ZMod N)ˣ)
    (L : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    zmodCuspLabelAct N (u * v) L = zmodCuspLabelAct N u (zmodCuspLabelAct N v L) := by
  rcases L with ⟨g, a, b⟩
  dsimp only [zmodCuspLabelAct]
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (by rw [map_mul, mul_assoc]) rfl))

private theorem labelNeg_invol (N : ℕ)
    (L : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    labelNeg N (labelNeg N L) = L := by
  rcases L with ⟨g, a, b⟩
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (neg_neg a) (neg_neg b)))

/-- Action of `(ZMod N)ˣ` on cusp orbits of `Γ₁(N)`, corresponding to `P = ±[x; y] ↦ ±[x; u y]`.
-/
noncomputable def zmodCuspSMul {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    (C : ((CongruenceSubgroup.Gamma1 N).map sl2zToPSL2R).CuspOrbit) :
    ((CongruenceSubgroup.Gamma1 N).map sl2zToPSL2R).CuspOrbit :=
  (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z
    (Function.surjInv TauCeti.gamma1CuspLabel_surjective
      (zmodCuspLabelAct N u (TauCeti.gamma1CuspLabel N
        (Function.surjInv (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z_surjective C))))

private theorem zmodCuspSMul_cuspOrbitOfSL2Z_eq {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    {γ γ' : SL(2, ℤ)}
    (hL : zmodCuspLabelAct N u (TauCeti.gamma1CuspLabel N γ) = TauCeti.gamma1CuspLabel N γ') :
    zmodCuspSMul u ((CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ) =
      (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ' := by
  let γ₀ := Function.surjInv (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z_surjective
    ((CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ)
  have hγ₀ : (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₀ =
      (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ :=
    Function.surjInv_eq (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z_surjective _
  let γ₁ := Function.surjInv TauCeti.gamma1CuspLabel_surjective
    (zmodCuspLabelAct N u (TauCeti.gamma1CuspLabel N γ₀))
  have hγ₁ : TauCeti.gamma1CuspLabel N γ₁ =
      zmodCuspLabelAct N u (TauCeti.gamma1CuspLabel N γ₀) :=
    Function.surjInv_eq TauCeti.gamma1CuspLabel_surjective _
  change (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₁ =
    (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ'
  rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel]
  rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel] at hγ₀
  rcases hγ₀ with h0 | h0
  · left
    rw [hγ₁, h0, hL]
  · right
    have h0' : TauCeti.gamma1CuspLabel N γ₀ = labelNeg N (TauCeti.gamma1CuspLabel N γ) := by
      have hneg := congrArg (labelNeg N) h0
      rw [gamma1CuspLabel_neg_eq, labelNeg_invol] at hneg
      exact hneg
    rw [gamma1CuspLabel_neg_eq, hγ₁, h0', zmodCuspLabelAct_labelNeg, hL, labelNeg_invol]

/-- The canonical `(ZMod N)ˣ`-`MulAction` on cusp orbits of `X₁(N)`. -/
@[instance_reducible]
noncomputable def zmodCuspAction (N : ℕ) [NeZero N] :
    MulAction (ZMod N)ˣ (((CongruenceSubgroup.Gamma1 N).map sl2zToPSL2R).CuspOrbit) where
  smul := zmodCuspSMul
  one_smul C := by
    obtain ⟨γ, rfl⟩ := (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z_surjective C
    exact zmodCuspSMul_cuspOrbitOfSL2Z_eq 1 (zmodCuspLabelAct_one N _)
  mul_smul u v C := by
    obtain ⟨γ, rfl⟩ := (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z_surjective C
    obtain ⟨γ₁, hγ₁⟩ := TauCeti.gamma1CuspLabel_surjective
      (zmodCuspLabelAct N v (TauCeti.gamma1CuspLabel N γ))
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.gamma1CuspLabel_surjective
      (zmodCuspLabelAct N u (TauCeti.gamma1CuspLabel N γ₁))
    have h1 : zmodCuspSMul (u * v) ((CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ) =
        (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₂ :=
      zmodCuspSMul_cuspOrbitOfSL2Z_eq (u * v) (by
        rw [zmodCuspLabelAct_mul, ← hγ₁, ← hγ₂])
    have h2 : zmodCuspSMul v ((CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ) =
        (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₁ :=
      zmodCuspSMul_cuspOrbitOfSL2Z_eq v hγ₁.symm
    have h3 : zmodCuspSMul u ((CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₁) =
        (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₂ :=
      zmodCuspSMul_cuspOrbitOfSL2Z_eq u hγ₂.symm
    change zmodCuspSMul (u * v) _ = zmodCuspSMul u (zmodCuspSMul v _)
    rw [h1, h2, h3]

/-- Scoped `(ZMod N)ˣ` multiplicative action on cusp orbits of `X₁(N)`. -/
noncomputable scoped instance instMulActionZModCuspOrbit (N : ℕ) [NeZero N] :
    MulAction (ZMod N)ˣ (((CongruenceSubgroup.Gamma1 N).map sl2zToPSL2R).CuspOrbit) :=
  zmodCuspAction N

/-- Action formula for `u • (Gamma1 N).cuspOrbitOfSL2Z γ` via `gamma1CuspLabel`. -/
theorem zmodCuspAction_smul_eq_of_label {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {γ γ' : SL(2, ℤ)}
    (hL : zmodCuspLabelAct N u (TauCeti.gamma1CuspLabel N γ) = TauCeti.gamma1CuspLabel N γ') :
    u • (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ =
      (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ' :=
  zmodCuspSMul_cuspOrbitOfSL2Z_eq u hL

private theorem zmod_eq_pm_of_mul_eq_one {g : ℕ} {a₁ d₁ a₂ d₂ : ZMod g}
    (h₁ : a₁ * d₁ = 1) (h₂ : a₂ * d₂ = 1) (hd : d₂ = d₁ ∨ d₂ = -d₁) :
    a₂ = a₁ ∨ a₂ = -a₁ := by
  rcases hd with h | h
  · left
    calc a₂ = a₂ * (a₁ * d₁) := by rw [h₁, mul_one]
      _ = (a₂ * d₂) * a₁ := by rw [h]; ring
      _ = a₁ := by rw [h₂, one_mul]
  · right
    calc a₂ = a₂ * (a₁ * d₁) := by rw [h₁, mul_one]
      _ = -(a₂ * d₂) * a₁ := by rw [h]; ring
      _ = -a₁ := by rw [h₂]; ring

private theorem intCast_zero_zero_eq_mod_gcd {N : ℕ} {γ₁ γ₂ : SL(2, ℤ)}
    (hg : Int.gcd (γ₁ 1 0) N = Int.gcd (γ₂ 1 0) N) :
    (((γ₂ 1 1 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = (γ₁ 1 1 : ℤ) ∨
      ((γ₂ 1 1 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = -(γ₁ 1 1 : ℤ)) ↔
    (((γ₂ 0 0 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = (γ₁ 0 0 : ℤ) ∨
      ((γ₂ 0 0 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = -(γ₁ 0 0 : ℤ)) := by
  let g := Int.gcd (γ₁ 1 0) N
  have hmul (γ : SL(2, ℤ)) (hdvd : (g : ℤ) ∣ γ 1 0) :
      ((γ 0 0 : ℤ) : ZMod g) * ((γ 1 1 : ℤ) : ZMod g) = 1 := by
    have hm := congrArg (Int.cast : ℤ → ZMod g)
      (Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ)
    push_cast at hm
    have hc : (γ 1 0 : ZMod g) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rwa [hc, mul_zero, sub_zero] at hm
  have hmul₁ := hmul γ₁ (Int.gcd_dvd_left _ _)
  have hmul₂ := hmul γ₂ (by dsimp [g]; rw [hg]; exact Int.gcd_dvd_left _ _)
  exact ⟨zmod_eq_pm_of_mul_eq_one hmul₁ hmul₂,
    zmod_eq_pm_of_mul_eq_one (by rw [mul_comm]; exact hmul₁) (by rw [mul_comm]; exact hmul₂)⟩

private theorem intCast_zmod_congr {g₁ g₂ : ℕ} (hg : g₁ = g₂) {a b : ℤ}
    (h : (a : ZMod g₁) = (b : ZMod g₁)) : (a : ZMod g₂) = (b : ZMod g₂) := by
  subst hg
  exact h

private theorem zmod_units_heq_of_eq {g₁ g₂ : ℕ} (hg : g₁ = g₂)
    (u₁ : (ZMod g₁)ˣ) (u₂ : (ZMod g₂)ˣ) {z₁ z₂ : ℤ}
    (h₁ : (u₁ : ZMod g₁) = (z₁ : ZMod g₁))
    (h₂ : (u₂ : ZMod g₂) = (z₂ : ZMod g₂))
    (hz : (z₂ : ZMod g₁) = (z₁ : ZMod g₁)) : HEq u₁ u₂ := by
  subst hg
  exact heq_of_eq (Units.ext (by rw [h₁, h₂, hz]))

private theorem zmod_cast_eq_of_heq {g₁ g₂ : ℕ} (hg : g₁ = g₂)
    {u₁ : (ZMod g₁)ˣ} {u₂ : (ZMod g₂)ˣ} (hu : HEq u₁ u₂) {z₁ z₂ : ℤ}
    (h₁ : (u₁ : ZMod g₁) = (z₁ : ZMod g₁))
    (h₂ : (u₂ : ZMod g₂) = (z₂ : ZMod g₂)) :
    (z₁ : ZMod g₁) = (z₂ : ZMod g₁) := by
  subst hg
  rw [heq_iff_eq] at hu
  rw [← h₁, ← h₂, hu]

private theorem exists_zmod_smul_label_eq {N : ℕ} [NeZero N]
    (L₁ L₂ : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ)
    (h1 : L₁.1 = L₂.1) (h2 : HEq L₁.2.2 L₂.2.2) :
    ∃ u : (ZMod N)ˣ, zmodCuspLabelAct N u L₁ = L₂ := by
  rcases L₁ with ⟨g₁, a₁, b₁⟩
  rcases L₂ with ⟨g₂, a₂, b₂⟩
  dsimp only at h1 h2
  subst h1
  rw [heq_iff_eq] at h2
  subst h2
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors g₁.prop))
    (a₂ * a₁⁻¹)
  refine ⟨u, ?_⟩
  simp [zmodCuspLabelAct, hu]

/-- Exact characterization of `(ZMod N)ˣ`-orbits (Galois orbits) on cusps of `X₁(N)`. Two cusps
`γ₁ • ∞` and `γ₂ • ∞` lie in the same orbit iff `gcd(γ₁ 1 0, N) = gcd(γ₂ 1 0, N) (=: g)` and
`γ₂ 0 0 ≡ ± γ₁ 0 0 (mod g)` (equivalently `γ₂ 1 1 ≡ ± γ₁ 1 1 (mod g)`). -/
theorem zmodCuspAction_orbit_iff {N : ℕ} [NeZero N] (γ₁ γ₂ : SL(2, ℤ)) :
    (∃ u : (ZMod N)ˣ, u • (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₁ =
        (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₂) ↔
      Int.gcd (γ₁ 1 0) N = Int.gcd (γ₂ 1 0) N ∧
        (((γ₂ 0 0 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = (γ₁ 0 0 : ℤ) ∨
          ((γ₂ 0 0 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = -(γ₁ 0 0 : ℤ)) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨γ', hγ'⟩ := TauCeti.gamma1CuspLabel_surjective
      (zmodCuspLabelAct N u (TauCeti.gamma1CuspLabel N γ₁))
    rw [zmodCuspAction_smul_eq_of_label u hγ'.symm] at hu
    have hL1' : (TauCeti.gamma1CuspLabel N γ').1 = (TauCeti.gamma1CuspLabel N γ₁).1 := by
      rw [hγ']; rfl
    have hgL1' : ((TauCeti.gamma1CuspLabel N γ').1 : ℕ) =
        ((TauCeti.gamma1CuspLabel N γ₁).1 : ℕ) := congrArg Subtype.val hL1'
    have hg1' : Int.gcd (γ₁ 1 0) N = Int.gcd (γ' 1 0) N := by
      simpa [TauCeti.coe_gamma1CuspLabel_fst] using hgL1'.symm
    have h11' : ((γ' 1 1 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = (γ₁ 1 1 : ℤ) := by
      have hb : HEq (TauCeti.gamma1CuspLabel N γ').2.2
          (TauCeti.gamma1CuspLabel N γ₁).2.2 := by
        rw [hγ']; exact HEq.rfl
      have h11_raw := zmod_cast_eq_of_heq hgL1' hb
        (TauCeti.coe_gamma1CuspLabel_snd_snd γ')
        (TauCeti.coe_gamma1CuspLabel_snd_snd γ₁)
      exact intCast_zmod_congr ((TauCeti.coe_gamma1CuspLabel_fst γ').trans hg1'.symm) h11_raw
    rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel] at hu
    have hg'2 : Int.gcd (γ' 1 0) N = Int.gcd (γ₂ 1 0) N := by
      rcases hu with h | h <;>
        simpa [TauCeti.coe_gamma1CuspLabel_fst] using congrArg (fun x ↦ (x.1 : ℕ)) h
    have hg12 : Int.gcd (γ₁ 1 0) N = Int.gcd (γ₂ 1 0) N := hg1'.trans hg'2
    refine ⟨hg12, (intCast_zero_zero_eq_mod_gcd hg12).mp ?_⟩
    rw [← TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel] at hu
    rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff] at hu
    rcases hu with ⟨j, ⟨-, hd⟩ | ⟨-, hd⟩⟩
    · left
      have hgN : Int.gcd (γ₁ 1 0) N ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      have hd' := congrArg (ZMod.castHom hgN (ZMod (Int.gcd (γ₁ 1 0) N))) hd
      simp only [map_intCast, map_add, map_mul] at hd'
      have hγ'0 : ((γ' 1 0 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [hg1']; exact Int.gcd_dvd_left _ _)
      rw [hγ'0, mul_zero, add_zero] at hd'
      simpa [TauCeti.coe_gamma1CuspLabel_fst] using hd'.trans h11'
    · right
      have hgN : Int.gcd (γ₁ 1 0) N ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      have hd' := congrArg (ZMod.castHom hgN (ZMod (Int.gcd (γ₁ 1 0) N))) hd
      simp only [map_intCast, map_neg, map_sub, map_mul] at hd'
      have hγ'0 : ((γ' 1 0 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [hg1']; exact Int.gcd_dvd_left _ _)
      rw [hγ'0, mul_zero, sub_zero] at hd'
      simpa [TauCeti.coe_gamma1CuspLabel_fst] using hd'.trans (congrArg Neg.neg h11')
  · rintro ⟨hg, hx⟩
    have hd := (intCast_zero_zero_eq_mod_gcd hg).mpr hx
    have hL1 : (TauCeti.gamma1CuspLabel N γ₁).1 = (TauCeti.gamma1CuspLabel N γ₂).1 :=
      Subtype.ext (by simpa [TauCeti.coe_gamma1CuspLabel_fst] using hg)
    rcases hd with hd | hd
    · have hgL : ((TauCeti.gamma1CuspLabel N γ₁).1 : ℕ) =
          ((TauCeti.gamma1CuspLabel N γ₂).1 : ℕ) := congrArg Subtype.val hL1
      have hdL : ((γ₂ 1 1 : ℤ) : ZMod (TauCeti.gamma1CuspLabel N γ₁).1) = (γ₁ 1 1 : ℤ) :=
        intCast_zmod_congr (TauCeti.coe_gamma1CuspLabel_fst γ₁).symm hd
      have h2 : HEq (TauCeti.gamma1CuspLabel N γ₁).2.2
          (TauCeti.gamma1CuspLabel N γ₂).2.2 :=
        zmod_units_heq_of_eq hgL _ _ (TauCeti.coe_gamma1CuspLabel_snd_snd γ₁)
          (TauCeti.coe_gamma1CuspLabel_snd_snd γ₂) hdL
      obtain ⟨u, hu⟩ := exists_zmod_smul_label_eq
        (TauCeti.gamma1CuspLabel N γ₁) (TauCeti.gamma1CuspLabel N γ₂) hL1 h2
      exact ⟨u, zmodCuspAction_smul_eq_of_label u hu⟩
    · have hgn : Int.gcd (γ₁ 1 0) N = Int.gcd ((-γ₂ : SL(2, ℤ)) 1 0) N := by
        have hneg10 : ((-γ₂ : SL(2, ℤ)) 1 0) = -(γ₂ 1 0) := rfl
        rw [hneg10, Int.gcd_comm (-(γ₂ 1 0)) N, Int.gcd_neg, Int.gcd_comm (N : ℤ) (γ₂ 1 0)]
        exact hg
      have hL1n : (TauCeti.gamma1CuspLabel N γ₁).1 = (TauCeti.gamma1CuspLabel N (-γ₂)).1 :=
        Subtype.ext (by simpa [TauCeti.coe_gamma1CuspLabel_fst] using hgn)
      have hgLn : ((TauCeti.gamma1CuspLabel N γ₁).1 : ℕ) =
          ((TauCeti.gamma1CuspLabel N (-γ₂)).1 : ℕ) := congrArg Subtype.val hL1n
      have hdLn : (((-γ₂ : SL(2, ℤ)) 1 1 : ℤ) : ZMod (TauCeti.gamma1CuspLabel N γ₁).1) =
          (γ₁ 1 1 : ℤ) := by
        have hneg11 : ((-γ₂ : SL(2, ℤ)) 1 1) = -(γ₂ 1 1) := rfl
        rw [hneg11]
        exact intCast_zmod_congr (TauCeti.coe_gamma1CuspLabel_fst γ₁).symm
          (by push_cast; exact neg_eq_iff_eq_neg.mpr hd)
      have h2 : HEq (TauCeti.gamma1CuspLabel N γ₁).2.2
          (TauCeti.gamma1CuspLabel N (-γ₂)).2.2 :=
        zmod_units_heq_of_eq hgLn _ _ (TauCeti.coe_gamma1CuspLabel_snd_snd γ₁)
          (TauCeti.coe_gamma1CuspLabel_snd_snd (-γ₂)) hdLn
      obtain ⟨u, hu⟩ := exists_zmod_smul_label_eq
        (TauCeti.gamma1CuspLabel N γ₁) (TauCeti.gamma1CuspLabel N (-γ₂)) hL1n h2
      exact ⟨u, (zmodCuspAction_smul_eq_of_label u hu).trans (Subgroup.cuspOrbitOfSL2Z_neg _ γ₂)⟩

/-- Repaired classification of cusps and Galois orbits on `X₁(N)` (`main.tex` Prop `cuspsX1p`,
valid for all `2 < N` with `N ≠ 4`). Every cusp has two distinct `gamma1CuspLabel` labels
(modulo `±1`), total count `(1/2) ∑_{g ∣ N} φ(g) φ(N/g)`, and two cusps `γ₁ • ∞`, `γ₂ • ∞`
are Galois conjugate iff `gcd(γ₁ 1 0, N) = gcd(γ₂ 1 0, N) =: g` and `γ₂ 0 0 ≡ ± γ₁ 0 0 (mod g)`
(rather than merely having the same `± y mod N`). -/
theorem cuspOrbits_Gamma1_classification (N : ℕ) [NeZero N] (hN : 2 < N) (hN4 : N ≠ 4) :
    Function.Surjective (TauCeti.gamma1CuspLabel N) ∧
      (∀ γ γ' : SL(2, ℤ),
        (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ =
            (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ' ↔
          TauCeti.gamma1CuspLabel N γ = TauCeti.gamma1CuspLabel N γ' ∨
            TauCeti.gamma1CuspLabel N (-γ) = TauCeti.gamma1CuspLabel N γ') ∧
      (∀ γ : SL(2, ℤ), TauCeti.gamma1CuspLabel N (-γ) ≠ TauCeti.gamma1CuspLabel N γ) ∧
      2 * Nat.card ((CongruenceSubgroup.Gamma1 N).map sl2zToPSL2R).CuspOrbit =
        ∑ g ∈ N.divisors, Nat.totient g * Nat.totient (N / g) ∧
      (∀ γ₁ γ₂ : SL(2, ℤ),
        (∃ u : (ZMod N)ˣ, u • (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₁ =
            (CongruenceSubgroup.Gamma1 N).cuspOrbitOfSL2Z γ₂) ↔
          Int.gcd (γ₁ 1 0) N = Int.gcd (γ₂ 1 0) N ∧
            (((γ₂ 0 0 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = (γ₁ 0 0 : ℤ) ∨
              ((γ₂ 0 0 : ℤ) : ZMod (Int.gcd (γ₁ 1 0) N)) = -(γ₁ 0 0 : ℤ))) :=
  ⟨TauCeti.gamma1CuspLabel_surjective,
    TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel,
    TauCeti.gamma1CuspLabel_neg_ne hN hN4,
    TauCeti.card_cuspOrbit_Gamma1 N hN hN4,
    zmodCuspAction_orbit_iff⟩

/-! ### 4. Cyclotomic Galois Action on `X₁(p)` Cusps and Divisors -/

namespace PrimeData

/-- `(-1 : (ZMod p)ˣ)` acts trivially on every cusp orbit of `X₁(p)`, so the Galois action
factors through `Gal(ℚ(ζ_p)^+ / ℚ)`. -/
theorem neg_one_zmodCuspAction (d : PrimeData) (C : X1Cusp d.p) :
    (-1 : (ZMod d.p)ˣ) • C = C := by
  obtain ⟨γ, rfl⟩ := (CongruenceSubgroup.Gamma1 d.p).cuspOrbitOfSL2Z_surjective C
  have hg : ((TauCeti.gamma1CuspLabel d.p γ).1 : ℕ) = 1 ∨
      ((TauCeti.gamma1CuspLabel d.p γ).1 : ℕ) = d.p :=
    d.hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mem_divisors (TauCeti.gamma1CuspLabel d.p γ).1.2)
  rcases hg with hg1 | hgp
  · have hL : zmodCuspLabelAct d.p (-1) (TauCeti.gamma1CuspLabel d.p γ) =
        TauCeti.gamma1CuspLabel d.p (-γ) := by
      rw [gamma1CuspLabel_neg_eq]
      rcases L : TauCeti.gamma1CuspLabel d.p γ with ⟨g, a, b⟩
      have hg_val : (g : ℕ) = 1 := (congrArg (fun x ↦ (x.1 : ℕ)) L.symm).trans hg1
      have hsub : Subsingleton (ZMod (g : ℕ))ˣ := by rw [hg_val]; infer_instance
      dsimp only [zmodCuspLabelAct, labelNeg]
      refine Sigma.ext rfl (heq_of_eq (Prod.ext (Units.ext ?_) (Subsingleton.elim _ _)))
      have hdvd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors g.prop)
      have hcast : ((-1 : ZMod d.p)).cast = (-1 : ZMod (d.p / g)) := by
        rw [← ZMod.castHom_apply (R := ZMod (d.p / g)) (h := hdvd), map_neg, map_one]
      rw [Units.val_mul, ZMod.unitsMap_val, Units.val_neg, Units.val_one, hcast, Units.val_neg,
        neg_one_mul]
    exact (zmodCuspAction_smul_eq_of_label (-1) hL).trans (Subgroup.cuspOrbitOfSL2Z_neg _ γ)
  · have hL : zmodCuspLabelAct d.p (-1) (TauCeti.gamma1CuspLabel d.p γ) =
        TauCeti.gamma1CuspLabel d.p γ := by
      rcases L : TauCeti.gamma1CuspLabel d.p γ with ⟨g, a, b⟩
      have hg_val : (g : ℕ) = d.p := (congrArg (fun x ↦ (x.1 : ℕ)) L.symm).trans hgp
      have hdiv1 : d.p / (g : ℕ) = 1 := by rw [hg_val, Nat.div_self d.hp.pos]
      have hsub : Subsingleton (ZMod (d.p / (g : ℕ)))ˣ := by rw [hdiv1]; infer_instance
      dsimp only [zmodCuspLabelAct]
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subsingleton.elim _ _) rfl))
    exact zmodCuspAction_smul_eq_of_label (-1) hL

/-- The fixed generator `uα = (α : ZMod p)ˣ` of `(ZMod p)ˣ`. -/
def uα (d : PrimeData) : (ZMod d.p)ˣ :=
  Units.mk0 (d.α : ZMod d.p) d.alpha_zmod_ne_zero

theorem uα_def (d : PrimeData) :
    d.uα = Units.mk0 (d.α : ZMod d.p) d.alpha_zmod_ne_zero := by rfl

@[simp]
theorem coe_uα (d : PrimeData) : ((d.uα : (ZMod d.p)ˣ) : ZMod d.p) = (d.α : ZMod d.p) := by rfl

/-- `uα ^ n = -1` in `(ZMod p)ˣ`. -/
theorem uα_pow_n (d : PrimeData) : d.uα ^ d.n = -1 := by
  ext
  simp [d.alpha_pow_n_eq_neg_one]

/-- `uα` generates `(ZMod p)ˣ`. -/
theorem zpowers_uα_eq_top (d : PrimeData) : Subgroup.zpowers d.uα = ⊤ := by
  have hord : orderOf d.uα = d.p - 1 := by
    rw [← orderOf_units, d.coe_uα]
    exact d.hα.eq_orderOf.symm
  have hcard : Nat.card (ZMod d.p)ˣ = d.p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime d.hp]
  exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])

/-- The subgroup `⟨-1⟩ ≤ (ZMod p)ˣ` acts trivially on `X₁(p)` cusps. -/
theorem zmodCuspAction_zpowers_neg_one_trivial (d : PrimeData) {u : (ZMod d.p)ˣ}
    (hu : u ∈ Subgroup.zpowers (-1 : (ZMod d.p)ˣ)) (C : X1Cusp d.p) : u • C = C := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hk : ((-1 : (ZMod d.p)ˣ) ^ k) = 1 ∨ ((-1 : (ZMod d.p)ˣ) ^ k) = -1 := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, _root_.zpow_mul, zpow_two, neg_one_mul, neg_neg, _root_.one_zpow]
    · right
      rw [_root_.zpow_add, _root_.zpow_mul, zpow_two, neg_one_mul, neg_neg, _root_.one_zpow,
        one_mul, zpow_one]
  rcases hk with h | h
  · rw [h, one_smul]
  · rw [h, d.neg_one_zmodCuspAction]

/-- `(ZMod p)ˣ ⧸ ⟨-1⟩` has cardinality `n = (p - 1) / 2` and is generated by the image of `uα`. -/
theorem card_zmod_quotient_neg_one (d : PrimeData) :
    Nat.card ((ZMod d.p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod d.p)ˣ)) = d.n := by
  have hne : (-1 : (ZMod d.p)ˣ) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod d.p) = 0 := by
      have := congrArg Units.val h
      simp only [Units.val_neg, Units.val_one] at this
      linear_combination -this
    have hdvd : d.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d.p).mp (by simpa using h2)
    have hle : d.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have := d.hp5
    omega
  have hord : orderOf (-1 : (ZMod d.p)ˣ) = 2 :=
    orderOf_eq_prime (by simp) hne
  have hcard_sub : Nat.card (Subgroup.zpowers (-1 : (ZMod d.p)ˣ)) = 2 := by
    rw [Nat.card_zpowers, hord]
  have hlag := (Subgroup.zpowers (-1 : (ZMod d.p)ˣ)).card_mul_index
  rw [hcard_sub, Subgroup.index_eq_card, Nat.card_eq_fintype_card (α := (ZMod d.p)ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime d.hp, ← d.two_mul_n] at hlag
  exact mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) hlag

/-- The `(ZMod p)ˣ`-action on `X₁(p)` cusps descends to `(ZMod p)ˣ ⧸ ⟨-1⟩` (order `n`, cyclic). -/
@[instance_reducible]
noncomputable def zmodQuotientCuspAction (d : PrimeData) :
    MulAction ((ZMod d.p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod d.p)ˣ)) (X1Cusp d.p) where
  smul q C := Quotient.liftOn' q (fun u ↦ u • C) fun u₁ u₂ h ↦ by
    have hmem : u₁⁻¹ * u₂ ∈ Subgroup.zpowers (-1 : (ZMod d.p)ˣ) :=
      (QuotientGroup.leftRel_apply).mp h
    have hmul : u₂ = u₁ * (u₁⁻¹ * u₂) := by group
    rw [hmul, mul_smul, d.zmodCuspAction_zpowers_neg_one_trivial hmem]
  one_smul C := one_smul (ZMod d.p)ˣ C
  mul_smul q₁ q₂ C := by
    induction q₁ using QuotientGroup.induction_on with | _ u₁ =>
    induction q₂ using QuotientGroup.induction_on with | _ u₂ =>
    exact mul_smul u₁ u₂ C

/-- The canonical isomorphism `Gal(ℚ(ζ_p) / ℚ) ≃* (ZMod p)ˣ`. -/
noncomputable def galToZMod (d : PrimeData) :
    (CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) ≃* (ZMod d.p)ˣ :=
  @IsCyclotomicExtension.autEquivPow d.p _ ℚ _ (CyclotomicField d.p ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension d.p ℚ) (Polynomial.cyclotomic.irreducible_rat d.hp.pos)

theorem galToZMod_def (d : PrimeData) :
    d.galToZMod =
      @IsCyclotomicExtension.autEquivPow d.p _ ℚ _ (CyclotomicField d.p ℚ) _ _ _
        (CyclotomicField.isCyclotomicExtension d.p ℚ)
        (Polynomial.cyclotomic.irreducible_rat d.hp.pos) := by rfl

/-- The action of `Gal(ℚ(ζ_p) / ℚ)` on `X₁(p)` cusps, induced via `galToZMod` and
`zmodCuspAction`. -/
noncomputable def galActCusp (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) : X1Cusp d.p → X1Cusp d.p :=
  fun C ↦ (d.galToZMod σ) • C

theorem galActCusp_def (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (C : X1Cusp d.p) :
    d.galActCusp σ C = (d.galToZMod σ) • C := by rfl

@[simp]
theorem galActCusp_one (d : PrimeData) (C : X1Cusp d.p) : d.galActCusp 1 C = C := by
  rw [galActCusp_def, map_one, one_smul]

@[simp]
theorem galActCusp_mul (d : PrimeData)
    (σ τ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (C : X1Cusp d.p) :
    d.galActCusp (σ * τ) C = d.galActCusp σ (d.galActCusp τ C) := by
  rw [galActCusp_def, galActCusp_def, galActCusp_def, map_mul, mul_smul]

/-- Each `σ ∈ Gal(ℚ(ζ_p) / ℚ)` acts as a bijection on `X1Cusp d.p`. -/
noncomputable def galActCuspEquiv (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) : X1Cusp d.p ≃ X1Cusp d.p where
  toFun := d.galActCusp σ
  invFun := d.galActCusp σ⁻¹
  left_inv C := by rw [← d.galActCusp_mul, inv_mul_cancel, d.galActCusp_one]
  right_inv C := by rw [← d.galActCusp_mul, mul_inv_cancel, d.galActCusp_one]

@[simp]
theorem galActCuspEquiv_apply (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (C : X1Cusp d.p) :
    d.galActCuspEquiv σ C = d.galActCusp σ C := by rfl

/-- `MulAction` of `Gal(ℚ(ζ_p) / ℚ)` on `X1Cusp d.p`. -/
@[instance_reducible]
noncomputable def galActCuspMulAction (d : PrimeData) :
    MulAction (CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (X1Cusp d.p) where
  smul := d.galActCusp
  one_smul := d.galActCusp_one
  mul_smul := d.galActCusp_mul

/-- Every `(ZMod p)ˣ`-element fixes every `P_i`. -/
theorem zmodCuspAction_P (d : PrimeData) (u : (ZMod d.p)ˣ) (i : Fin d.n) :
    u • d.cuspOrbitP i = d.cuspOrbitP i := by
  rw [d.cuspOrbitP_def]
  have hgp : ((TauCeti.gamma1CuspLabel d.p (d.gammaP i)).1 : ℕ) = d.p := by
    rw [TauCeti.coe_gamma1CuspLabel_fst, d.gammaP_apply_one_zero, Int.gcd_natCast_natCast,
      Nat.gcd_self]
  have hL : zmodCuspLabelAct d.p u (TauCeti.gamma1CuspLabel d.p (d.gammaP i)) =
      TauCeti.gamma1CuspLabel d.p (d.gammaP i) := by
    rcases L : TauCeti.gamma1CuspLabel d.p (d.gammaP i) with ⟨g, a, b⟩
    have hg_val : (g : ℕ) = d.p := (congrArg (fun x ↦ (x.1 : ℕ)) L.symm).trans hgp
    have hdiv1 : d.p / (g : ℕ) = 1 := by rw [hg_val, Nat.div_self d.hp.pos]
    have hsub : Subsingleton (ZMod (d.p / (g : ℕ)))ˣ := by rw [hdiv1]; infer_instance
    dsimp only [zmodCuspLabelAct]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subsingleton.elim _ _) rfl))
  exact zmodCuspAction_smul_eq_of_label u hL

/-- Every `σ ∈ Gal(ℚ(ζ_p) / ℚ)` fixes every cusp `P_i` (so `P_0, ..., P_{n-1} ∈ X₁(p)(ℚ)`). -/
theorem galActCusp_P (d : PrimeData) (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ)
    (i : Fin d.n) : d.galActCusp σ (d.cuspOrbitP i) = d.cuspOrbitP i :=
  d.zmodCuspAction_P (d.galToZMod σ) i

private theorem zmodCuspLabelAct_gamma1CuspLabel_of_gcd_one (d : PrimeData) (u : (ZMod d.p)ˣ)
    {γ γ' : SL(2, ℤ)} (hγ : Int.gcd (γ 1 0) d.p = 1) (hγ' : Int.gcd (γ' 1 0) d.p = 1)
    (heq : ((γ' 1 0 : ℤ) : ZMod d.p) = (u : ZMod d.p) * (γ 1 0 : ℤ)) :
    zmodCuspLabelAct d.p u (TauCeti.gamma1CuspLabel d.p γ) = TauCeti.gamma1CuspLabel d.p γ' := by
  let g₁ : d.p.divisors := ⟨1, Nat.one_mem_divisors.mpr d.hp.ne_zero⟩
  have hdiv1 : d.p / (g₁ : ℕ) = d.p := Nat.div_one d.p
  have hcop : IsCoprime (γ 1 0 / ((1 : ℕ) : ℤ)) ((d.p / (g₁ : ℕ) : ℕ) : ℤ) := by
    rw [hdiv1, Nat.cast_one, Int.ediv_one, Int.isCoprime_iff_gcd_eq_one]
    exact hγ
  have hcop' : IsCoprime (γ' 1 0 / ((1 : ℕ) : ℤ)) ((d.p / (g₁ : ℕ) : ℕ) : ℤ) := by
    rw [hdiv1, Nat.cast_one, Int.ediv_one, Int.isCoprime_iff_gcd_eq_one]
    exact hγ'
  let a : (ZMod (d.p / g₁))ˣ := ZMod.unitOfIsCoprime _ hcop
  let a' : (ZMod (d.p / g₁))ˣ := ZMod.unitOfIsCoprime _ hcop'
  have hL : TauCeti.gamma1CuspLabel d.p γ = ⟨g₁, a, 1⟩ := by
    refine TauCeti.gamma1CuspLabel_eq_mk g₁.2 hγ ?_ (Subsingleton.elim _ _)
    change ((γ 1 0 / (1 : ℕ) : ℤ) : ZMod (d.p / g₁)) = (a : ZMod (d.p / g₁))
    simp [a, ZMod.coe_unitOfIsCoprime]
  have hL' : TauCeti.gamma1CuspLabel d.p γ' = ⟨g₁, a', 1⟩ := by
    refine TauCeti.gamma1CuspLabel_eq_mk g₁.2 hγ' ?_ (Subsingleton.elim _ _)
    change ((γ' 1 0 / (1 : ℕ) : ℤ) : ZMod (d.p / g₁)) = (a' : ZMod (d.p / g₁))
    simp [a', ZMod.coe_unitOfIsCoprime]
  rw [hL, hL']
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Units.ext ?_) rfl))
  dsimp only [zmodCuspLabelAct]
  have hdvd : d.p / (g₁ : ℕ) ∣ d.p := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors g₁.prop)
  rw [Units.val_mul, ZMod.unitsMap_val, ZMod.coe_unitOfIsCoprime, ZMod.coe_unitOfIsCoprime]
  have hcast := congrArg (ZMod.castHom hdvd (ZMod (d.p / g₁))) heq
  simp only [map_mul, map_intCast, ZMod.castHom_apply] at hcast
  simpa [Int.ediv_one] using hcast.symm

/-- `uα` cyclically shifts `Q_j ↦ Q_{j + 1}` on `X₁(p)`. -/
theorem zmodCuspAction_uα_Q (d : PrimeData) (j : Fin d.n) :
    d.uα • d.cuspOrbitQ j = d.cuspOrbitQ (j + 1) := by
  rw [d.cuspOrbitQ_def, d.cuspOrbitQ_def]
  have hg_j : Int.gcd (d.gammaQ j 1 0) d.p = 1 := by
    rw [d.gammaQ_apply_one_zero]
    exact d.int_gcd_alpha_pow_p j
  by_cases hj : (j : ℕ) + 1 < d.n
  · have hj_val : ((j + 1 : Fin d.n) : ℕ) = (j : ℕ) + 1 := by
      rw [Fin.val_add, Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n, Nat.mod_eq_of_lt hj]
    have hg_next : Int.gcd (d.gammaQ (j + 1) 1 0) d.p = 1 := by
      rw [d.gammaQ_apply_one_zero, hj_val]
      exact d.int_gcd_alpha_pow_p (j.1 + 1)
    have heq : ((d.gammaQ (j + 1) 1 0 : ℤ) : ZMod d.p) =
        (d.uα : ZMod d.p) * (d.gammaQ j 1 0 : ℤ) := by
      simp only [d.gammaQ_apply_one_zero, hj_val, coe_uα]
      push_cast
      rw [pow_succ']
    exact zmodCuspAction_smul_eq_of_label d.uα
      (d.zmodCuspLabelAct_gamma1CuspLabel_of_gcd_one d.uα hg_j hg_next heq)
  · have hj_eq : (j : ℕ) + 1 = d.n := by omega
    have hj_zero : j + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' d.n, Nat.mod_eq_of_lt d.two_le_n, hj_eq, Nat.mod_self,
        Fin.val_zero]
    rw [hj_zero]
    have hg_zero : Int.gcd ((-(d.gammaQ 0) : SL(2, ℤ)) 1 0) d.p = 1 := by
      have hneg : ((-(d.gammaQ 0) : SL(2, ℤ)) 1 0) = -(d.gammaQ 0 1 0) := rfl
      rw [hneg, d.gammaQ_apply_one_zero, Fin.val_zero, pow_zero]
      simp [Int.gcd]
    have heq : (((-(d.gammaQ 0) : SL(2, ℤ)) 1 0 : ℤ) : ZMod d.p) =
        (d.uα : ZMod d.p) * (d.gammaQ j 1 0 : ℤ) := by
      have hneg : ((-(d.gammaQ 0) : SL(2, ℤ)) 1 0) = -(d.gammaQ 0 1 0) := rfl
      rw [hneg]
      simp only [d.gammaQ_apply_one_zero, Fin.val_zero, pow_zero, Int.cast_neg, Int.cast_one,
        coe_uα, Int.cast_pow, ← pow_succ', hj_eq, d.alpha_pow_n_eq_neg_one]
    exact (zmodCuspAction_smul_eq_of_label d.uα
      (d.zmodCuspLabelAct_gamma1CuspLabel_of_gcd_one d.uα hg_j hg_zero heq)).trans
      (Subgroup.cuspOrbitOfSL2Z_neg _ _)

/-- The generator `galToZMod.symm d.uα` of `Gal(ℚ(ζ_p) / ℚ)` shifts `Q_j ↦ Q_{j + 1}`. -/
theorem galActCusp_Q_shift (d : PrimeData) (j : Fin d.n) :
    d.galActCusp (d.galToZMod.symm d.uα) (d.cuspOrbitQ j) = d.cuspOrbitQ (j + 1) := by
  rw [galActCusp_def, MulEquiv.apply_symm_apply]
  exact d.zmodCuspAction_uα_Q j

private theorem zmodCuspAction_uα_pow_Q (d : PrimeData) (k : ℕ) (j : Fin d.n) :
    (d.uα ^ k) • d.cuspOrbitQ j = d.cuspOrbitQ (j + Fin.ofNat d.n k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, d.zmodCuspAction_uα_Q, ih, add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt d.two_le_n, Nat.add_mod, Nat.add_comm]

/-- Every `(ZMod p)ˣ`-element maps `Q_j` into `{Q_0, ..., Q_{n-1}}`. -/
theorem zmodCuspAction_Q_mem_range (d : PrimeData) (u : (ZMod d.p)ˣ) (j : Fin d.n) :
    ∃ j' : Fin d.n, u • d.cuspOrbitQ j = d.cuspOrbitQ j' := by
  have hu : u ∈ Subgroup.zpowers d.uα := d.zpowers_uα_eq_top ▸ Subgroup.mem_top u
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hpow : ∃ m : ℕ, d.uα ^ k = d.uα ^ m := by
    have hord : d.uα ^ (d.p - 1) = 1 := by
      ext; simp [d.hα.pow_eq_one]
    let p1 : ℤ := ((d.p - 1 : ℕ) : ℤ)
    have hp1 : (0 : ℤ) < p1 := by dsimp [p1]; have := d.hp5; omega
    refine ⟨(k % p1).toNat, ?_⟩
    have hdiv := Int.mul_ediv_add_emod k p1
    have h1 : d.uα ^ p1 = 1 := by simpa [p1] using hord
    conv_lhs => rw [← hdiv, _root_.zpow_add, _root_.zpow_mul, h1, _root_.one_zpow, one_mul,
      ← Int.toNat_of_nonneg (Int.emod_nonneg k hp1.ne'), zpow_natCast]
  obtain ⟨m, hm⟩ := hpow
  refine ⟨j + Fin.ofNat d.n m, ?_⟩
  rw [hm]
  exact d.zmodCuspAction_uα_pow_Q m j

/-- Every `σ ∈ Gal(ℚ(ζ_p) / ℚ)` maps `Q_j` into `{Q_0, ..., Q_{n-1}}`. -/
theorem galActCusp_Q_mem_range (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (j : Fin d.n) :
    ∃ j' : Fin d.n, d.galActCusp σ (d.cuspOrbitQ j) = d.cuspOrbitQ j' :=
  d.zmodCuspAction_Q_mem_range (d.galToZMod σ) j

/-- `Gal(ℚ(ζ_p) / ℚ)` acts transitively on `{Q_0, ..., Q_{n-1}}`. -/
theorem galActCusp_Q_transitive (d : PrimeData) (i j : Fin d.n) :
    ∃ σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ,
      d.galActCusp σ (d.cuspOrbitQ i) = d.cuspOrbitQ j := by
  let k : ℕ := (j - i : Fin d.n).1
  refine ⟨d.galToZMod.symm (d.uα ^ k), ?_⟩
  rw [galActCusp_def, MulEquiv.apply_symm_apply, d.zmodCuspAction_uα_pow_Q]
  congr 1
  have hk : Fin.ofNat d.n k = j - i := by
    apply Fin.ext
    simp [k]
  rw [hk, add_sub_cancel]

/-- Injectivity of the cusp inclusion `X1Cusp d.p → X1 d.p`. -/
theorem ofCusp_injective (d : PrimeData) :
    Function.Injective (Subgroup.CompactifiedQuotient.ofCusp : X1Cusp d.p → X1 d.p) :=
  fun _ _ h ↦ Subgroup.CompactifiedQuotient.ofCusp.inj h

private theorem coeff_Div_c_ofQuotient (d : PrimeData) (D : Div_c d)
    (q : orbitRel.Quotient ((CongruenceSubgroup.Gamma1 d.p).map sl2zToPSL2R) UpperHalfPlane) :
    WeilDivisor.coeff (D : WeilDivisor (X1 d.p))
      (Subgroup.CompactifiedQuotient.ofQuotient q) = 0 := by
  by_contra hne
  obtain ⟨C, hC⟩ := ((mem_Div_c d).mp D.2).2
    (Finset.mem_coe.mpr (WeilDivisor.mem_support_iff.mpr hne))
  cases hC

private noncomputable def zmodActDivAux (d : PrimeData) (u : (ZMod d.p)ˣ) :
    Div_c d →+ Div_c d where
  toFun D :=
    ⟨WeilDivisor.pushforward (Subgroup.CompactifiedQuotient.ofCusp ∘ (u • ·))
        (WeilDivisor.pullback d.ofCusp_injective D.1), by
      have hpull : WeilDivisor.pushforward Subgroup.CompactifiedQuotient.ofCusp
          (WeilDivisor.pullback d.ofCusp_injective D.1) = D.1 := by
        ext x
        rw [WeilDivisor.coeff, WeilDivisor.pushforward_apply, WeilDivisor.coeff]
        by_cases hx : x ∈ Set.range (Subgroup.CompactifiedQuotient.ofCusp : X1Cusp d.p → X1 d.p)
        · obtain ⟨C, rfl⟩ := hx
          rw [Finsupp.mapDomain_apply_of_injective d.ofCusp_injective,
            ← WeilDivisor.coeff, WeilDivisor.coeff_pullback]
          rfl
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hx]
          symm
          exact Finsupp.notMem_support_iff.mp fun hs ↦
            hx (((mem_Div_c d).mp D.2).2 (Finset.mem_coe.mpr hs))
      rw [mem_Div_c]
      refine ⟨?_, ?_⟩
      · rw [WeilDivisor.degree_pushforward, ← WeilDivisor.degree_pushforward
          Subgroup.CompactifiedQuotient.ofCusp, hpull]
        exact ((mem_Div_c d).mp D.2).1
      · intro x hx
        rw [Finset.mem_coe, WeilDivisor.mem_support_iff, WeilDivisor.coeff,
          WeilDivisor.pushforward_apply] at hx
        by_contra hnot
        exact hx (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨C, hC⟩ ↦
          hnot ⟨u • C, hC⟩)⟩
  map_zero' := by
    apply Subtype.ext; apply WeilDivisor.ext; intro x; simp
  map_add' D E := by
    apply Subtype.ext; apply WeilDivisor.ext; intro x
    simp [AddSubgroup.coe_add, map_add]

/-- The additive action of `σ ∈ Gal(ℚ(ζ_p) / ℚ)` on `Div_c(p)`, extending `galActCusp` by
linearity (`Finsupp.mapDomain` via `WeilDivisor.pushforward`). -/
noncomputable def galActDiv (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) : Div_c d →+ Div_c d :=
  d.zmodActDivAux (d.galToZMod σ)

theorem galActDiv_def (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (D : Div_c d) :
    (d.galActDiv σ D : WeilDivisor (X1 d.p)) =
      WeilDivisor.pushforward (Subgroup.CompactifiedQuotient.ofCusp ∘ d.galActCusp σ)
        (WeilDivisor.pullback d.ofCusp_injective (D : WeilDivisor (X1 d.p))) := by
  rfl

@[simp]
theorem coeff_galActDiv_ofCusp (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (D : Div_c d) (C : X1Cusp d.p) :
    WeilDivisor.coeff ((d.galActDiv σ D : Div_c d) : WeilDivisor (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofCusp C) =
      WeilDivisor.coeff (D : WeilDivisor (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofCusp (d.galActCusp σ⁻¹ C)) := by
  have hinj : Function.Injective (Subgroup.CompactifiedQuotient.ofCusp ∘ d.galActCusp σ) :=
    d.ofCusp_injective.comp (d.galActCuspEquiv σ).injective
  have hC : Subgroup.CompactifiedQuotient.ofCusp C =
      (Subgroup.CompactifiedQuotient.ofCusp ∘ d.galActCusp σ) (d.galActCusp σ⁻¹ C) := by
    change Subgroup.CompactifiedQuotient.ofCusp C =
      Subgroup.CompactifiedQuotient.ofCusp (d.galActCusp σ (d.galActCusp σ⁻¹ C))
    rw [← d.galActCusp_mul, mul_inv_cancel, d.galActCusp_one]
  rw [galActDiv_def, hC, WeilDivisor.coeff, WeilDivisor.pushforward_apply,
    Finsupp.mapDomain_apply_of_injective hinj, ← WeilDivisor.coeff, WeilDivisor.coeff_pullback]

@[simp]
theorem coeff_galActDiv_pointP (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (D : Div_c d) (i : Fin d.n) :
    WeilDivisor.coeff ((d.galActDiv σ D : Div_c d) : WeilDivisor (X1 d.p)) (d.pointP i) =
      WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP i) := by
  rw [d.pointP_def, d.coeff_galActDiv_ofCusp, d.galActCusp_P]

theorem coeff_galActDiv_pointQ (d : PrimeData)
    (σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (D : Div_c d) (j : Fin d.n) :
    WeilDivisor.coeff ((d.galActDiv σ D : Div_c d) : WeilDivisor (X1 d.p)) (d.pointQ j) =
      WeilDivisor.coeff (D : WeilDivisor (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofCusp (d.galActCusp σ⁻¹ (d.cuspOrbitQ j))) := by
  rw [d.pointQ_def, d.coeff_galActDiv_ofCusp]

@[simp]
theorem galActDiv_one (d : PrimeData) (D : Div_c d) : d.galActDiv 1 D = D := by
  apply Subtype.ext; apply WeilDivisor.ext; intro x
  cases x with
  | ofQuotient p =>
    exact (d.coeff_Div_c_ofQuotient (d.galActDiv 1 D) p).trans
      (d.coeff_Div_c_ofQuotient D p).symm
  | ofCusp C =>
    rw [d.coeff_galActDiv_ofCusp, inv_one, d.galActCusp_one]

@[simp]
theorem galActDiv_mul (d : PrimeData)
    (σ τ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (D : Div_c d) :
    d.galActDiv (σ * τ) D = d.galActDiv σ (d.galActDiv τ D) := by
  apply Subtype.ext; apply WeilDivisor.ext; intro x
  cases x with
  | ofQuotient p =>
    exact (d.coeff_Div_c_ofQuotient (d.galActDiv (σ * τ) D) p).trans
      (d.coeff_Div_c_ofQuotient (d.galActDiv σ (d.galActDiv τ D)) p).symm
  | ofCusp C =>
    rw [d.coeff_galActDiv_ofCusp, d.coeff_galActDiv_ofCusp, d.coeff_galActDiv_ofCusp,
      _root_.mul_inv_rev, d.galActCusp_mul]

/-- `DistribMulAction` of `Gal(ℚ(ζ_p) / ℚ)` on `Div_c(p)`. -/
@[instance_reducible]
noncomputable def galActDivDistribMulAction (d : PrimeData) :
    DistribMulAction (CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (Div_c d) where
  smul σ D := d.galActDiv σ D
  one_smul := d.galActDiv_one
  mul_smul := d.galActDiv_mul
  smul_zero σ := map_zero (d.galActDiv σ)
  smul_add σ := map_add (d.galActDiv σ)

/-- Characterization of Galois-invariant cuspidal divisors (`main.tex` §6, eq. `(Qdivisors)`):
a divisor `D ∈ Div_c(p)` is fixed by all `σ ∈ Gal(ℚ(ζ_p) / ℚ)` if and only if its coefficients at
`Q_0, ..., Q_{n-1}` are all equal to some constant `c : ℤ`. -/
theorem div_fixed_iff_Q_const (d : PrimeData) (D : Div_c d) :
    (∀ σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ, d.galActDiv σ D = D) ↔
      ∃ c : ℤ, ∀ i : Fin d.n,
        WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ i) = c := by
  constructor
  · intro hfix
    refine ⟨WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointQ 0), fun i ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := d.galActCusp_Q_transitive 0 i
    have hD := congrArg (fun E : Div_c d ↦
      WeilDivisor.coeff (E : WeilDivisor (X1 d.p)) (d.pointQ i)) (hfix σ)
    conv_lhs at hD =>
      rw [d.pointQ_def, d.coeff_galActDiv_ofCusp, ← hσ, ← d.galActCusp_mul, inv_mul_cancel,
        d.galActCusp_one, ← d.pointQ_def]
    exact hD.symm
  · rintro ⟨c, hc⟩ σ
    apply Subtype.ext; apply WeilDivisor.ext; intro x
    cases x with
    | ofQuotient p =>
      exact (d.coeff_Div_c_ofQuotient (d.galActDiv σ D) p).trans
        (d.coeff_Div_c_ofQuotient D p).symm
    | ofCusp C =>
      rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [← d.pointP_def, d.coeff_galActDiv_pointP]
      · obtain ⟨j', hj'⟩ := d.galActCusp_Q_mem_range σ⁻¹ j
        rw [← d.pointQ_def, d.coeff_galActDiv_pointQ, hj', ← d.pointQ_def, hc j', hc j]

/-- Decomposition of a Galois-invariant divisor `D ∈ Div_c(p)` into the explicit basis
`∑ d_i P_i + d ∑ Q_i` (`main.tex` eq. `(Qdivisors)`). -/
theorem eq_sum_P_add_smul_sum_Q_of_gal_fixed (d : PrimeData) {D : Div_c d}
    (hfix : ∀ σ : CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ, d.galActDiv σ D = D) :
    ∃ c : ℤ,
      (D : WeilDivisor (X1 d.p)) =
        (∑ i : Fin d.n,
            WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP i) •
              WeilDivisor.ofPoint (d.pointP i)) +
          c • ∑ i : Fin d.n, WeilDivisor.ofPoint (d.pointQ i) := by
  classical
  obtain ⟨c, hc⟩ := (d.div_fixed_iff_Q_const D).mp hfix
  refine ⟨c, ?_⟩
  apply WeilDivisor.ext; intro x
  simp only [WeilDivisor.coeff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    smul_eq_mul]
  change (D : WeilDivisor (X1 d.p)) x =
    (∑ i : Fin d.n,
        WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP i) *
          WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointP i)) x) +
      c * ∑ i : Fin d.n, WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointQ i)) x
  cases x with
  | ofQuotient p =>
    have hx0 : (D : WeilDivisor (X1 d.p)) (Subgroup.CompactifiedQuotient.ofQuotient p) = 0 :=
      d.coeff_Div_c_ofQuotient D p
    have hP (i : Fin d.n) :
        WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointP i))
          (Subgroup.CompactifiedQuotient.ofQuotient p) = 0 := by
      apply WeilDivisor.coeff_ofPoint_of_ne
      rw [d.pointP_def]
      intro h; cases h
    have hQ (i : Fin d.n) :
        WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointQ i))
          (Subgroup.CompactifiedQuotient.ofQuotient p) = 0 := by
      apply WeilDivisor.coeff_ofPoint_of_ne
      rw [d.pointQ_def]
      intro h; cases h
    simp [hx0, hP, hQ]
  | ofCusp C =>
    rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [← d.pointP_def]
      have hQ (k : Fin d.n) :
          WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointQ k)) (d.pointP i) = 0 :=
        WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ i k)
      have hP : (∑ k : Fin d.n,
          WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP k) *
            WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointP k)) (d.pointP i)) =
          WeilDivisor.coeff (D : WeilDivisor (X1 d.p)) (d.pointP i) := by
        rw [Finset.sum_eq_single i]
        · rw [WeilDivisor.coeff_ofPoint_self, mul_one]
        · intro k _ hki
          rw [WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hki (d.pointP_injective h).symm), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      simp only [hQ, mul_zero, Finset.sum_const_zero, add_zero, hP]; rfl
    · rw [← d.pointQ_def]
      have hP (k : Fin d.n) :
          WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointP k)) (d.pointQ j) = 0 :=
        WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ k j).symm
      have hQ : (∑ k : Fin d.n,
          WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointQ k)) (d.pointQ j)) = 1 := by
        rw [Finset.sum_eq_single j]
        · exact WeilDivisor.coeff_ofPoint_self _
        · intro k _ hkj
          exact WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hkj (d.pointQ_injective h).symm)
        · intro hm; exact absurd (Finset.mem_univ j) hm
      simp only [hP, mul_zero, Finset.sum_const_zero, zero_add, hQ, mul_one]
      exact hc j

end PrimeData

/-- Scoped Galois action on cusp orbits of `X₁(p)`. -/
noncomputable scoped instance instMulActionGalCuspOrbit (d : PrimeData) :
    MulAction (CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (X1Cusp d.p) :=
  d.galActCuspMulAction

/-- Scoped Galois action on cuspidal divisors `Div_c d`. -/
noncomputable scoped instance instDistribMulActionGalDiv (d : PrimeData) :
    DistribMulAction (CyclotomicField d.p ℚ ≃ₐ[ℚ] CyclotomicField d.p ℚ) (Div_c d) :=
  d.galActDivDistribMulAction

end Papers.arxiv_2502_04084
