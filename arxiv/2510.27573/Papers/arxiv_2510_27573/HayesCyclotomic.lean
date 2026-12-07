module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Kowalska, "Sárközy's theorem
   in $\mathbf{F}_2[x]$", arXiv:2510.27573v1, https://arxiv.org/abs/2510.27573v1. Original paper
   copyright (c) 2025 Aleksandra Kowalska, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.CarlitzModule
public import Papers.arxiv_2510_27573.HayesPrimeSum
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Carlitz Cyclotomic Extensions, Infinity Involution, and Ray-Class Compositum

This module formalizes the Carlitz cyclotomic extension theory over $\mathbf{F}_2(x)$ needed
for Lemma 6.2 (Hayes 1966, Theorem 5.3 & Lemma 7.1) in Aleksandra Kowalska,
*"Sárközy's theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573v1`):

1. **Carlitz congruence and cyclotomic extensions $K(\Lambda_s)$**:
   - `carlitzPolyMap_quot_eq_X_pow` ($C_q(Y) \equiv Y^{2^{\deg q}} \pmod q$), `cField`,
     `cGalUnits`, `isUnramified_adicOfIrreducible_cField`, and
     `carlitzGalToUnits_eq_of_residueAut_frob`.
2. **Infinity Carlitz extension & involution $X \mapsto X^{-1}$**:
   - $E_\infty = \iota(K(\Lambda_{x^{\ell+1}}))$ is unramified at all finite places and has
     Frobenius symbol $q^{\mathrm{rev}} \bmod x^{\ell+1}$
     (`isUnramified_and_frobenius_carlitzInfField`).
3. **Ray-class Carlitz compositum $E = E_{\mathrm{fin}} \cdot E_\infty$**:
   - `rField`, `rayGalHom`, `rayGalHom_injective`, and `isUnramified_and_frobenius_rayCarlitzField`.
-/

public section

open scoped BigOperators IntermediateField Polynomial
open TauCeti

namespace Papers.arxiv_2510_27573

open Finset IntermediateField IsLocalRing Place Polynomial FunctionField

/-! ### 1. Carlitz congruence and cyclotomic extensions $K(\Lambda_s)$ -/

section CarlitzExtensions

lemma injF2X : Function.Injective (algebraMap F2X K2) := IsFractionRing.injective F2X K2

private lemma pow_two_pow_add_of_char_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    ∀ k (a b : R), (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k)
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ, pow_mul, pow_two_pow_add_of_char_two h2 k]
    calc (a ^ (2 ^ k) + b ^ (2 ^ k)) ^ 2
        = (a ^ (2 ^ k)) ^ 2 + (b ^ (2 ^ k)) ^ 2 + 2 * (a ^ (2 ^ k) * b ^ (2 ^ k)) := by ring
      _ = a ^ (2 ^ (k + 1)) + b ^ (2 ^ (k + 1)) := by
        rw [h2, zero_mul, add_zero, ← pow_mul, ← pow_mul, ← pow_succ]

private lemma finset_sum_sq_eq_sum_of_char_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    {ι : Type*} (s : Finset ι) (g : ι → R) : (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    simpa [pow_one] using pow_two_pow_add_of_char_two h2 1 (g a) (∑ i ∈ s, g i)

private lemma pow_two_pow_ne_self_of_irreducible {q : F2X} (hq : Irreducible q)
    {m : ℕ} (hm1 : 1 ≤ m) (hmd : m < q.natDegree) : (mkMod q X) ^ (2 ^ m) ≠ mkMod q X := by
  classical
  have : (modSpan q).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  let L := F2X ⧸ modSpan q; let : Field L := Ideal.Quotient.field _
  have _ : Module.Finite F2 L := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have _ : Finite L := Module.finite_of_finite F2; let : Fintype L := Fintype.ofFinite L
  let mkQ : F2X →+* L := algebraMap F2X L
  have h2L : (2 : L) = 0 := by
    have h2p : (2 : F2X) = 0 := CharP.cast_eq_zero _ 2; change mkQ 2 = 0; rw [h2p, map_zero]
  intro heq; have heq' : mkQ X ^ (2 ^ m) = mkQ X := heq
  have hall : ∀ y : L, y ^ (2 ^ m) = y := fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      change mkQ p₁ ^ (2 ^ m) = mkQ p₁ at hp₁; change mkQ p₂ ^ (2 ^ m) = mkQ p₂ at hp₂
      change mkQ (p₁ + p₂) ^ (2 ^ m) = mkQ (p₁ + p₂)
      rw [map_add, pow_two_pow_add_of_char_two h2L, hp₁, hp₂]
    | monomial n c =>
      change mkQ (monomial n c) ^ (2 ^ m) = mkQ (monomial n c)
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow]
      have hc : mkQ (C c) ^ (2 ^ m) = mkQ (C c) := by
        rcases zmod2_cases c with rfl | rfl <;> simp [zero_pow (by positivity : 2 ^ m ≠ 0)]
      have hxp : (mkQ X ^ n) ^ (2 ^ m) = mkQ X ^ n := by
        rw [← pow_mul, mul_comm n (2 ^ m), pow_mul]; exact congrArg (· ^ n) heq'
      rw [hc, hxp]
  let P : L[X] := X ^ (2 ^ m) - X
  have hP_deg : P.natDegree = 2 ^ m := by
    have hlt : (X : L[X]).natDegree < (X ^ (2 ^ m) : L[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; exact Nat.one_lt_pow (by omega) (by norm_num)
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hP_ne : P ≠ 0 := fun h0 ↦
    pow_ne_zero m (by norm_num : 2 ≠ 0) (by rw [← hP_deg, h0, natDegree_zero])
  have hcard_le : Fintype.card L ≤ P.natDegree := by
    have hsub : (univ : Finset L) ⊆ P.roots.toFinset := fun y _ ↦ by
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def,
        eval_sub, eval_pow, eval_X, hall y, sub_self]
    exact (card_univ.symm.trans_le (card_le_card hsub)).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' P))
  have hcardL : Fintype.card L = 2 ^ q.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F2) (V := L), ZMod.card,
      finrank_quotient_span_eq_natDegree]
  rw [hcardL, hP_deg] at hcard_le
  have hlt_pow : 2 ^ m < 2 ^ q.natDegree := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr hmd
  omega

lemma carlitzPolyMap_quot_eq_X_pow {q : F2X} (hq : Irreducible q) :
    carlitzPolyMap F2 (F2X ⧸ Ideal.span {q}) q = X ^ (2 ^ q.natDegree) := by
  have : (modSpan q).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  let L := F2X ⧸ modSpan q; let : Field L := Ideal.Quotient.field _
  let mkQ : F2X →+* L := algebraMap F2X L; let xbar : L := mkQ X
  let H : L[X] := carlitzPolyMap F2 L q
  have h2L : (2 : L) = 0 := by
    have h2p : (2 : F2X) = 0 := CharP.cast_eq_zero _ 2; change mkQ 2 = 0; rw [h2p, map_zero]
  have h2LX : (2 : L[X]) = 0 := by rw [← C_ofNat, h2L, map_zero]
  have hqlin := isQLinearized_carlitzPoly q; rw [Nat.card_zmod] at hqlin
  obtain ⟨f, hf⟩ := (isQLinearized_iff_mem_range_qLinearizedMap (by norm_num)).mp hqlin
  have hf_ne : f ≠ 0 := fun h0 ↦ carlitzPoly_ne_zero hq.ne_zero (by rw [← hf, h0, map_zero])
  let b : ℕ → L := fun j ↦ mkQ (f.coeff j)
  have hH_sum : H = ∑ j ∈ range (q.natDegree + 1), C (b j) * X ^ (2 ^ j) := by
    have hf_deg : f.natDegree ≤ q.natDegree := by
      have hdeg := congrArg natDegree hf
      rw [natDegree_qLinearizedMap (by norm_num) hf_ne,
        natDegree_carlitzPoly hq.ne_zero, Nat.card_zmod] at hdeg
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
    have hcar_eq :
        carlitzPoly F2 q = ∑ j ∈ range (q.natDegree + 1), C (f.coeff j) * X ^ (2 ^ j) := by
      rw [← hf, qLinearizedMap_apply, sum_def]
      refine (sum_subset
        (fun j hj ↦ mem_range.mpr (by have := le_natDegree_of_mem_supp j hj; omega))
        fun j _ hj_not ↦ by rw [notMem_support_iff.mp hj_not, map_zero]).trans
        (sum_congr rfl fun _ _ ↦ C_mul_X_pow_eq_monomial.symm)
    change (carlitzPoly F2 q).map mkQ = _; rw [hcar_eq, Polynomial.map_sum]
    exact sum_congr rfl fun _ _ ↦ by simp [b]
  have hb0 : b 0 = 0 := by
    have hc1 := coeff_carlitzPoly_one (F := F2) q
    rw [← hf, show (1 : ℕ) = 2 ^ 0 by norm_num,
      coeff_qLinearizedMap_pow (by norm_num : 1 < 2) f 0] at hc1
    change mkQ (f.coeff 0) = 0; rw [hc1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton q))
  have hbd : b q.natDegree = 1 := by
    have hlc := leadingCoeff_carlitzPoly (F := F2) hq.ne_zero
    rw [leadingCoeff, natDegree_carlitzPoly hq.ne_zero, Nat.card_zmod, ← hf,
      coeff_qLinearizedMap_pow (by norm_num : 1 < 2),
      (monic_of_ne_zero hq.ne_zero).leadingCoeff, map_one] at hlc
    change mkQ (f.coeff q.natDegree) = 1; rw [hlc, map_one]
  have hcomm : C xbar * H + H ^ 2 = H.comp (C xbar * X + X ^ 2) := by
    have hcomp := congrArg (Polynomial.map mkQ) (carlitzPoly_comp_comm (F := F2) X q)
    rw [Polynomial.map_comp, Polynomial.map_comp, carlitzPoly_X, Nat.card_zmod,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, add_comp, mul_comp, C_comp, X_comp, pow_comp] at hcomp
    simpa [H, xbar, carlitzPolyMap_def] using hcomp
  have hb_zero : ∀ m, 1 ≤ m → m < q.natDegree → b m = 0 := by
    intro m hm1 hmd; induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hc_eq := congrArg (fun P : L[X] ↦ P.coeff (2 ^ m)) hcomm
      have hH_pow2 : H ^ 2 = ∑ j ∈ range (q.natDegree + 1), C (b j ^ 2) * X ^ (2 ^ (j + 1)) := by
        rw [hH_sum, finset_sum_sq_eq_sum_of_char_two h2LX]
        exact sum_congr rfl fun _ _ ↦ by rw [mul_pow, ← C_pow, ← pow_mul, ← pow_succ]
      have hlhs : (C xbar * H + H ^ 2).coeff (2 ^ m) = xbar * b m := by
        rw [coeff_add, hH_pow2]; conv_lhs => rw [hH_sum]
        rw [coeff_C_mul, finsetSum_coeff, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
        have hs1 : ∑ j ∈ range (q.natDegree + 1), (if 2 ^ m = 2 ^ j then b j else 0) = b m := by
          rw [sum_eq_single m (fun _ _ hj ↦ ite_eq_right fun h2 ↦
              hj (Nat.pow_right_injective (by norm_num) h2.symm))
            (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot), ite_eq_left rfl]
        have hs2 : ∑ j ∈ range (q.natDegree + 1),
            (if 2 ^ m = 2 ^ (j + 1) then b j ^ 2 else 0) = 0 := by
          rcases eq_or_lt_of_le hm1 with rfl | hm2
          · refine sum_eq_zero fun j _ ↦ ?_; rcases eq_or_ne j 0 with rfl | hj0
            · simp [hb0]
            · exact ite_eq_right fun h2 ↦ absurd
                (Nat.pow_right_injective (by norm_num) (h2.symm.trans (pow_one 2).symm)) (by omega)
          · rw [sum_eq_single (m - 1) (fun _ _ hj ↦ ite_eq_right fun h2 ↦ by
                have := Nat.pow_right_injective (by norm_num) h2; omega)
              (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot),
              ite_eq_left (by congr 1; omega), ih (m - 1) (by omega) (by omega) (by omega),
              zero_pow (by norm_num)]
        rw [hs1, hs2, add_zero]
      have hrhs : (H.comp (C xbar * X + X ^ 2)).coeff (2 ^ m) = b m * xbar ^ (2 ^ m) := by
        conv_lhs => rw [hH_sum]; rw [Polynomial.sum_comp, finsetSum_coeff]
        have hterm (j : ℕ) : ((C (b j) * X ^ (2 ^ j)).comp (C xbar * X + X ^ 2)).coeff (2 ^ m) =
            if j = m then b m * xbar ^ (2 ^ m) else 0 := by
          simp only [mul_comp, C_comp, pow_comp, X_comp]
          have hpow_bin : (C xbar * X + X ^ 2) ^ (2 ^ j) =
              C (xbar ^ (2 ^ j)) * X ^ (2 ^ j) + X ^ (2 ^ (j + 1)) := by
            rw [pow_two_pow_add_of_char_two h2LX, mul_pow, ← C_pow, ← pow_mul,
              mul_comm 2 (2 ^ j), ← pow_succ]
          rw [hpow_bin, mul_add, coeff_add, ← mul_assoc, ← C_mul,
            coeff_C_mul_X_pow, coeff_C_mul_X_pow]
          by_cases hjm : j = m
          · subst hjm; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun h2 ↦ by
              have := Nat.pow_right_injective (by norm_num) h2; omega), add_zero]
          · rw [ite_eq_right hjm, ite_eq_right (fun h2 ↦ hjm (Nat.pow_right_injective (by norm_num)
              h2.symm)), zero_add]
            by_cases hjm1 : j + 1 = m
            · subst hjm1; rcases eq_or_ne j 0 with rfl | hj0
              · rw [ite_eq_left rfl, hb0]
              · rw [ite_eq_left rfl, ih j (by omega) (by omega) (by omega)]
            · rw [ite_eq_right (fun h2 ↦ hjm1 (Nat.pow_right_injective (by norm_num) h2).symm)]
        simp_rw [hterm]; rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
      rw [hlhs, hrhs] at hc_eq
      exact (mul_eq_zero.mp
          (by linear_combination -hc_eq : b m * (xbar ^ (2 ^ m) - xbar) = 0)).resolve_right
        (sub_ne_zero.mpr (pow_two_pow_ne_self_of_irreducible hq hm1 hmd))
  change H = X ^ (2 ^ q.natDegree)
  rw [hH_sum, sum_range_succ, hbd, map_one, one_mul, sum_eq_zero fun j hj ↦ by
    have hj_lt : j < q.natDegree := mem_range.mp hj; rcases eq_or_ne j 0 with rfl | hj0
    · rw [hb0, map_zero, zero_mul]
    · rw [hb_zero j (Nat.one_le_iff_ne_zero.mpr hj0) hj_lt, map_zero, zero_mul], zero_add]

lemma split_adjoin_rootSet {f : K2[X]} (hsep : f.Separable) :
    IsSplittingField K2 (adjoin K2 (f.rootSet Ω2)) f := by
  classical
  let E := adjoin K2 (f.rootSet Ω2); have hf_ne : f ≠ 0 := hsep.ne_zero
  have hcard_Ω : (f.map (algebraMap K2 Ω2)).roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
      ← Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
      natDegree_map_eq_of_injective (algebraMap K2 Ω2).injective]
  have hdeg_map : (f.map (algebraMap K2 E)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap K2 E).injective f
  have hcard_E : (f.map (algebraMap K2 E)).roots.card = f.natDegree := by
    refine le_antisymm ((card_roots' _).trans_eq hdeg_map) ?_; rw [← hcard_Ω]
    let emb : (f.map (algebraMap K2 Ω2)).roots.toFinset →
        (f.map (algebraMap K2 E)).roots.toFinset := fun x ↦
      ⟨⟨x.1, subset_adjoin K2 _ ((mem_rootSet_of_ne hf_ne).mpr (by
        rw [aeval_def, ← eval_map]
        exact (mem_roots (map_ne_zero hf_ne)).mp (Multiset.mem_toFinset.mp x.2)))⟩, by
        rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hf_ne)]
        apply (algebraMap E Ω2).injective
        rw [map_zero, eval_map, hom_eval₂, ← IsScalarTower.algebraMap_eq K2 E Ω2, ← eval_map]
        exact (mem_roots (map_ne_zero hf_ne)).mp (Multiset.mem_toFinset.mp x.2)⟩
    have hemb_inj : Function.Injective emb := fun a b hab ↦
      Subtype.ext (congrArg (fun z : (f.map (algebraMap K2 E)).roots.toFinset ↦ (z.1 : Ω2)) hab)
    calc (f.map (algebraMap K2 Ω2)).roots.toFinset.card
        = Fintype.card (f.map (algebraMap K2 Ω2)).roots.toFinset := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (f.map (algebraMap K2 E)).roots.toFinset :=
          Fintype.card_le_of_injective emb hemb_inj
      _ = (f.map (algebraMap K2 E)).roots.toFinset.card := Fintype.card_coe _
      _ ≤ (f.map (algebraMap K2 E)).roots.card := Multiset.toFinset_card_le _
  exact (isSplittingField_iff (K := K2) (L := Ω2)).mpr
    ⟨splits_iff_card_roots.mpr (hcard_E.trans hdeg_map.symm), rfl⟩

lemma algEquiv_eq_one_on_rootSet {f : K2[X]}
    (σ : adjoin K2 (f.rootSet Ω2) ≃ₐ[K2] adjoin K2 (f.rootSet Ω2))
    (hroot_fix : ∀ (α : Ω2) (hα : α ∈ f.rootSet Ω2), (σ ⟨α, subset_adjoin _ _ hα⟩ : Ω2) = α) :
    σ = 1 := by
  let E := adjoin K2 (f.rootSet Ω2); ext ⟨z, hz⟩; simp only [AlgEquiv.one_apply]
  have hmemE : ∀ y : Ω2, y ∈ Algebra.adjoin K2 (f.rootSet Ω2) → y ∈ E := fun y hy ↦ by
    rw [← mem_toSubalgebra]; dsimp only [E]
    rw [adjoin_toSubalgebra_of_isAlgebraic fun w _ ↦ Algebra.IsAlgebraic.isAlgebraic w]; exact hy
  have hP : ∀ y : Ω2, y ∈ E.toSubalgebra → ∀ hy : y ∈ E, (σ ⟨y, hy⟩ : Ω2) = y := by
    intro y hy
    rw [adjoin_toSubalgebra_of_isAlgebraic fun w _ ↦ Algebra.IsAlgebraic.isAlgebraic w] at hy
    refine Algebra.adjoin_induction (fun α hα _ ↦ hroot_fix α hα)
      (fun r _ ↦ congrArg Subtype.val (σ.commutes r))
      (fun a b ha hb hiha hihb _ ↦
        (congrArg Subtype.val (map_add σ ⟨a, hmemE a ha⟩ ⟨b, hmemE b hb⟩)).trans
          (congrArg₂ (· + ·) (hiha (hmemE a ha)) (hihb (hmemE b hb))))
      (fun a b ha hb hiha hihb _ ↦
        (congrArg Subtype.val (map_mul σ ⟨a, hmemE a ha⟩ ⟨b, hmemE b hb⟩)).trans
          (congrArg₂ (· * ·) (hiha (hmemE a ha)) (hihb (hmemE b hb)))) hy
  exact hP z hz hz

/-- The Carlitz $s$-torsion cyclotomic field $K(\Lambda_s)$ inside $\overline{\mathbf{F}_2(X)}$. -/
@[expose]
noncomputable def cField (s : F2X) : IntermediateField K2 Ω2 :=
  adjoin K2 (rootSet (carlitzPolyMap F2 K2 s) Ω2)

/-- Natural $\mathbf{F}_2[x]$-algebra structure on $K(\Lambda_s)$ via $\mathbf{F}_2(x)$. -/
noncomputable local instance instAlgebraPolyCarlitzField (s : F2X) : Algebra F2X (cField s) :=
  RingHom.toAlgebra ((algebraMap K2 (cField s)).comp (algebraMap F2X K2))
local instance instIsScalarTowerPolyRatFuncCarlitz (s : F2X) : IsScalarTower F2X K2 (cField s) :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance instIsScalarTowerZModPolyCarlitz (s : F2X) : IsScalarTower F2 F2X (cField s) :=
  IsScalarTower.of_algebraMap_eq' rfl

private lemma cHom_zero_of_root {s : F2X} {α : Ω2} (hα : α ∈ (carlitzPolyMap F2 K2 s).rootSet Ω2) :
    carlitzHom F2 _ s (⟨α, subset_adjoin _ _ hα⟩ : cField s) = 0 := by
  let αE : cField s := ⟨α, subset_adjoin _ _ hα⟩
  rw [← eval_carlitzPolyMap s αE, carlitzPolyMap_def]; apply (algebraMap (cField s) Ω2).injective
  have hring : (algebraMap (cField s) Ω2).comp (algebraMap F2X (cField s)) =
      (algebraMap K2 Ω2).comp (algebraMap F2X K2) := RingHom.ext fun _ ↦ rfl
  rw [map_zero, eval_map, hom_eval₂, hring, ← eval₂_map]
  have hα0 := (mem_rootSet.mp hα).2; rw [aeval_def, carlitzPolyMap_def] at hα0; exact hα0

lemma cField_isSplittingField {s : F2X} (hs : s ≠ 0) :
    IsSplittingField K2 (cField s) (carlitzPolyMap F2 K2 s) :=
  split_adjoin_rootSet (separable_carlitzPolyMap injF2X hs)

lemma carlitzPolyMap_carl_splits {s : F2X} (hs : s ≠ 0) :
    (carlitzPolyMap F2 (cField s) s).Splits := by
  have h1 := (cField_isSplittingField hs).splits
  have hmap : carlitzPolyMap F2 (cField s) s =
      (carlitzPolyMap F2 K2 s).map (algebraMap K2 (cField s)) := by
    rw [carlitzPolyMap_def, carlitzPolyMap_def, Polynomial.map_map]; rfl
  rwa [hmap]

lemma finiteDimensional_cField {s : F2X} (hs : s ≠ 0) : FiniteDimensional K2 (cField s) :=
  let _ := cField_isSplittingField hs
  IsSplittingField.finiteDimensional (cField s) (carlitzPolyMap F2 K2 s)

lemma isGalois_cField {s : F2X} (hs : s ≠ 0) : IsGalois K2 (cField s) :=
  let _ := cField_isSplittingField hs
  IsGalois.of_separable_splitting_field (separable_carlitzPolyMap injF2X hs)

/-- The $\mathbf{F}_2[x]$-linear automorphism of the Carlitz $s$-torsion module induced by
$\sigma \in \mathrm{Gal}(K(\Lambda_s)/K)$. -/
@[expose]
noncomputable def cTorsionAut {s : F2X} (σ : cField s ≃ₐ[K2] cField s) :
    Carlitz.torsion F2 (cField s) s ≃ₗ[F2X] Carlitz.torsion F2 (cField s) s :=
  let toA (τ : cField s ≃ₐ[K2] cField s) : cField s →ₐ[F2X] cField s :=
    { toRingHom := τ.toRingHom, commutes' := fun p ↦ τ.commutes (algebraMap F2X K2 p) }
  { toFun := fun x ↦ ⟨Carlitz.toCarlitz (σ x.1.ofCarlitz), Carlitz.mem_torsion_iff.mpr (by
      change carlitzHom F2 _ s (toA σ x.1.ofCarlitz) = 0
      rw [← algHom_carlitzHom (toA σ) s x.1.ofCarlitz, Carlitz.mem_torsion_iff.mp x.2, map_zero])⟩
    invFun := fun x ↦ ⟨Carlitz.toCarlitz (σ.symm x.1.ofCarlitz), Carlitz.mem_torsion_iff.mpr (by
      change carlitzHom F2 _ s (toA σ.symm x.1.ofCarlitz) = 0
      rw [← algHom_carlitzHom (toA σ.symm) s x.1.ofCarlitz,
        Carlitz.mem_torsion_iff.mp x.2, map_zero])⟩
    left_inv := fun x ↦ Subtype.ext (Carlitz.ext (σ.symm_apply_apply _))
    right_inv := fun x ↦ Subtype.ext (Carlitz.ext (σ.apply_symm_apply _))
    map_add' := fun _ _ ↦ Subtype.ext (Carlitz.ext (map_add σ _ _))
    map_smul' := fun p x ↦ Subtype.ext (Carlitz.ext (by
      change toA σ (carlitzHom F2 (cField s) p x.1.ofCarlitz) =
        carlitzHom F2 (cField s) p (toA σ x.1.ofCarlitz)
      exact algHom_carlitzHom (toA σ) p x.1.ofCarlitz)) }

/-- The cyclotomic Artin homomorphism
$\mathrm{Gal}(K(\Lambda_s)/K) \to (\mathbf{F}_2[x]/(s))^\times$. -/
@[expose]
noncomputable def cGalUnits {s : F2X} (hs : s ≠ 0) :
    (cField s ≃ₐ[K2] cField s) →* (ModFin s)ˣ :=
  have hinj : Function.Injective (algebraMap F2X (cField s)) :=
    (algebraMap K2 (cField s)).injective.comp injF2X
  (Carlitz.torsionAutMulEquivUnits hinj hs (carlitzPolyMap_carl_splits hs)).symm.toMonoidHom.comp
    { toFun := cTorsionAut, map_one' := LinearEquiv.ext fun _ ↦ Subtype.ext (Carlitz.ext rfl),
      map_mul' := fun _ _ ↦ LinearEquiv.ext fun _ ↦ Subtype.ext (Carlitz.ext rfl) }

lemma carlitzGalToUnits_injective {s : F2X} (hs : s ≠ 0) : Function.Injective (cGalUnits hs) := by
  have hinj : Function.Injective (algebraMap F2X (cField s)) :=
    (algebraMap K2 (cField s)).injective.comp injF2X
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro σ hσ; rw [Subgroup.mem_bot]
  rw [MonoidHom.mem_ker] at hσ; refine algEquiv_eq_one_on_rootSet σ fun α hα ↦ ?_
  let αE : cField s := ⟨α, subset_adjoin _ _ hα⟩
  let x : Carlitz.torsion F2 (cField s) s :=
    ⟨Carlitz.toCarlitz αE, Carlitz.mem_torsion_iff.mpr (cHom_zero_of_root hα)⟩
  have h1 := (Carlitz.torsionAutMulEquivUnits hinj hs
    (carlitzPolyMap_carl_splits hs)).apply_symm_apply (cTorsionAut σ)
  have hact : σ x.1.ofCarlitz = (Carlitz.torsionAutOfUnits (cGalUnits hs σ) x).1.ofCarlitz :=
    (congrArg (fun g ↦ (g x).1.ofCarlitz) h1).symm
  rw [hσ, Carlitz.torsionAutOfUnits_mk (1 : (ModFin s)ˣ) rfl x, carlitzHom_one_apply] at hact
  exact congrArg Subtype.val hact

lemma unram_of_ram_one {F' : Type*} [Field F'] [Algebra F2 F'] [Algebra K2 F']
    [IsScalarTower F2 K2 F'] [FiniteDimensional K2 F'] (P : Place F2 K2)
    (hram : ∀ Q : Place F2 F', Q.restrict F2 K2 = P → ramificationIdx K2 Q = 1) :
    P.IsUnramified (k' := F2) (F' := F') := by
  have hK : IsFunctionField F2 K2 := IsFunctionField.ratFunc F2
  have hE : IsFunctionField F2 F' := hK.finite_extension
  rw [isUnramified_iff]; refine ⟨restrict_surjective hE P, fun Q hQ ↦ ?_⟩
  have _ : Module.Finite F2 (Q.restrict F2 K2).ResidueField :=
    (Q.restrict F2 K2).finiteDimensional_residueField hK
  have _ : Module.Finite F2 Q.ResidueField := Q.finiteDimensional_residueField hE
  have _ : Finite (Q.restrict F2 K2).ResidueField := Module.finite_of_finite F2
  have _ : Finite Q.ResidueField := Module.finite_of_finite F2
  exact ⟨hram Q hQ, inferInstance⟩

private lemma algMap_mem_int {s q : F2X} (hq : Irreducible q)
    (Q : Place F2 (cField s)) (hQ : Q.restrict F2 K2 = adicOfIrreducible hq) (p : F2X) :
    algebraMap F2X (cField s) p ∈ Q.integers := by
  rw [IsScalarTower.algebraMap_apply F2X K2 (cField s), ← mem_integers_restrict_iff F2 K2 Q, hQ,
    mem_integers_iff_ord_nonneg, ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma mem_int_of_cHom_zero {s q : F2X} (hs : s ≠ 0) (hq : Irreducible q)
    (Q : Place F2 (cField s)) (hQ : Q.restrict F2 K2 = adicOfIrreducible hq)
    {α : cField s} (hα : carlitzHom F2 _ s α = 0) : α ∈ Q.integers := by
  let φ : F2X →+* Q.integers :=
    (algebraMap F2X (cField s)).codRestrict Q.integers (algMap_mem_int hq Q hQ)
  let P : Polynomial Q.integers := (carlitzPoly F2 s).map φ
  have hP_monic : P.Monic := (monic_carlitzPoly_iff.mpr (monic_of_ne_zero hs)).map φ
  have hP_eval : eval₂ (algebraMap Q.integers (cField s)) α P = 0 := by
    rw [eval₂_map]; change eval₂ (algebraMap F2X (cField s)) α _ = 0
    rw [← aeval_def, aeval_carlitzPoly, hα]
  exact Q.mem_integers_of_isIntegral (R := Q.integers) (fun a ↦ a.2) ⟨P, hP_monic, hP_eval⟩

private lemma ord_zero_of_cHom_zero {s q : F2X} (hs : s ≠ 0) (hq : Irreducible q)
    (hndvd : ¬ q ∣ s) (Q : Place F2 (cField s)) (hQ : Q.restrict F2 K2 = adicOfIrreducible hq)
    {δ : cField s} (hδ0 : δ ≠ 0) (hδ : carlitzHom F2 _ s δ = 0) : Q.ord δ = 0 := by
  obtain ⟨G, hG⟩ := X_dvd_carlitzPoly (F := F2) s
  have hG0 : G.coeff 0 = s := by rw [← coeff_X_mul, ← hG, coeff_carlitzPoly_one]
  obtain ⟨H, hH⟩ : X ∣ G - C s := by rw [X_dvd_iff, coeff_sub, hG0, coeff_C_zero, sub_self]
  have hev : aeval δ (carlitzPoly F2 s) = 0 := by rw [aeval_carlitzPoly, hδ]
  rw [hG, show G = C s + X * H by linear_combination hH, map_mul, aeval_X, map_add, aeval_C,
    map_mul, aeval_X, mul_eq_zero] at hev
  have hs_eq : algebraMap F2X (cField s) s = δ * (-(aeval δ H)) := by
    linear_combination hev.resolve_left hδ0
  have hδ_int := mem_int_of_cHom_zero hs hq Q hQ hδ
  have hH_int : -(aeval δ H) ∈ Q.integers := Q.integers.toSubring.neg_mem (by
    rw [aeval_def, eval₂_eq_sum_range]
    exact Q.integers.toSubring.sum_mem fun _ _ ↦ Q.integers.toSubring.mul_mem
      (algMap_mem_int hq Q hQ _) (Q.integers.toSubring.pow_mem hδ_int _))
  have hord_s : Q.ord (algebraMap F2X (cField s) s) = 0 := by
    rw [IsScalarTower.algebraMap_apply F2X K2 (cField s), ord_algebraMap_restrict F2 K2 Q, hQ,
      ord_adicOfIrreducible_algebraMap hq, multiplicity_eq_zero_of_not_dvd hndvd,
      Nat.cast_zero, mul_zero]
  have hs_ne : algebraMap F2X (cField s) s ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply F2X K2 (cField s)]
    exact fun h0 ↦ hs
      (injF2X ((algebraMap K2 (cField s)).injective (by rw [h0, map_zero, map_zero])))
  have hH_ne : -(aeval δ H) ≠ 0 := fun h0 ↦ hs_ne (by rw [hs_eq, h0, mul_zero])
  rw [hs_eq, Q.ord_mul hδ0 hH_ne] at hord_s
  have h1 := Q.mem_integers_iff_ord_nonneg.mp hδ_int
  have h2 := Q.mem_integers_iff_ord_nonneg.mp hH_int; omega

private lemma eq_zero_of_cHom_zero_of_mem_max {s q : F2X} (hs : s ≠ 0) (hq : Irreducible q)
    (hndvd : ¬ q ∣ s) (Q : Place F2 (cField s)) (hQ : Q.restrict F2 K2 = adicOfIrreducible hq)
    {x : Q.integers} (hmax : x ∈ maximalIdeal Q.integers) (hx : carlitzHom F2 _ s x.1 = 0) :
    x.1 = 0 := by
  by_contra hδ0; have hval_lt := (mem_maximalIdeal_iff_valuation_lt_one Q).mp hmax
  rw [Q.valuation_eq_exp_neg_ord hδ0, ord_zero_of_cHom_zero hs hq hndvd Q hQ hδ0 hx,
    neg_zero, WithZero.exp_zero] at hval_lt; exact lt_irrefl _ hval_lt

lemma isUnramified_adicOfIrreducible_cField {s q : F2X} (hs : s ≠ 0)
    (hq : Irreducible q) (hndvd : ¬ q ∣ s) :
    (adicOfIrreducible hq).IsUnramified (k' := F2) (F' := cField s) := by
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  refine unram_of_ram_one _ fun Q hQ ↦ ?_
  have hcard := card_inertiaSubgroup_eq_ramificationIdx_mul_finInsepDegree K2 Q
  have hbot : Q.integers.inertiaSubgroup K2 = ⊥ := by
    rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]; apply Subtype.ext
    let σ : cField s ≃ₐ[K2] cField s := g.1; refine algEquiv_eq_one_on_rootSet σ fun α hα ↦ ?_
    let αE : cField s := ⟨α, subset_adjoin _ _ hα⟩; have hroot := cHom_zero_of_root hα
    let x₀ : Q.integers := ⟨αE, mem_int_of_cHom_zero hs hq Q hQ hroot⟩
    rw [ValuationSubring.mem_inertiaSubgroup_iff] at hg
    have hmem_max : g • x₀ - x₀ ∈ maximalIdeal Q.integers := by
      rw [← residue_eq_zero_iff, (residue Q.integers).map_sub, hg x₀, sub_self]
    have hσ_root : carlitzHom F2 _ s (σ αE) = 0 := by
      let σA : cField s →ₐ[F2X] cField s :=
        { toRingHom := σ.toRingHom, commutes' := fun p ↦ σ.commutes (algebraMap F2X K2 p) }
      change carlitzHom F2 _ s (σA αE) = 0; rw [← algHom_carlitzHom σA s αE, hroot, map_zero]
    exact congrArg Subtype.val (sub_eq_zero.mp (eq_zero_of_cHom_zero_of_mem_max hs hq hndvd Q hQ
      hmem_max
      (by change carlitzHom F2 _ s (σ αE - αE) = 0; rw [map_sub, hσ_root, hroot, sub_zero])))
  rw [hbot, Nat.card_eq_fintype_card, Fintype.card_unique] at hcard
  exact Nat.eq_one_of_mul_eq_one_right hcard.symm

lemma carlitzGalToUnits_eq_of_residueAut_frob {s q : F2X} (hs : s ≠ 0)
    (hq : Irreducible q) (hndvd : ¬ q ∣ s) (Q : Place F2 (cField s))
    (hQ : Q.restrict F2 K2 = adicOfIrreducible hq) (g : Q.integers.decompositionSubgroup K2)
    (hg : ∀ y : Q.ResidueField, residueAut K2 Q g y = y ^ (2 ^ q.natDegree)) :
    cGalUnits hs g.1 =
      (isUnit_mk_modFin_iff (s := s).mpr (hq.coprime_iff_not_dvd.mpr hndvd)).unit := by
  classical
  let σ : cField s ≃ₐ[K2] cField s := g.1
  let u_q := (isUnit_mk_modFin_iff (s := s).mpr (hq.coprime_iff_not_dvd.mpr hndvd)).unit
  have hinj : Function.Injective (algebraMap F2X (cField s)) :=
    (algebraMap K2 (cField s)).injective.comp injF2X
  apply (Carlitz.torsionAutMulEquivUnits hinj hs (carlitzPolyMap_carl_splits hs)).injective; ext x
  have h1 := (Carlitz.torsionAutMulEquivUnits hinj hs
    (carlitzPolyMap_carl_splits hs)).apply_symm_apply (cTorsionAut σ)
  have hact : σ x.1.ofCarlitz = (Carlitz.torsionAutOfUnits (cGalUnits hs σ) x).1.ofCarlitz :=
    (congrArg (fun f ↦ (f x).1.ofCarlitz) h1).symm
  rw [Carlitz.torsionAutMulEquivUnits_apply, Carlitz.torsionAutMulEquivUnits_apply,
    ← hact, Carlitz.torsionAutOfUnits_mk u_q rfl x]
  let α : cField s := x.1.ofCarlitz; have hα_root := Carlitz.mem_torsion_iff.mp x.2
  have hα_int := mem_int_of_cHom_zero hs hq Q hQ hα_root
  let L := F2X ⧸ modSpan q; have hmod := carlitzPolyMap_quot_eq_X_pow hq
  have hcoeff_dvd (i : ℕ) : q ∣ (carlitzPoly F2 q - X ^ (2 ^ q.natDegree)).coeff i := by
    have hc := congrArg (fun P : L[X] ↦ P.coeff i) hmod
    simp only [carlitzPolyMap_def, coeff_map, coeff_X_pow, Ideal.Quotient.algebraMap_eq] at hc
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, coeff_sub,
      map_sub, coeff_X_pow, hc]; split_ifs <;> simp
  let R : Polynomial F2X := ∑ i ∈ range (2 ^ q.natDegree + 1),
    monomial i ((carlitzPoly F2 q - X ^ (2 ^ q.natDegree)).coeff i / q)
  have hCq : carlitzPoly F2 q = X ^ (2 ^ q.natDegree) + C q * R := by
    have hR_mul : C q * R = carlitzPoly F2 q - X ^ (2 ^ q.natDegree) := by
      dsimp only [R]; rw [mul_sum, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]; intro i
      rw [finsetSum_coeff]; simp_rw [C_mul_monomial, coeff_monomial, Finsupp.single_apply]
      by_cases hi : i < 2 ^ q.natDegree + 1
      · rw [sum_eq_single i (fun _ _ hj ↦ ite_eq_right hj)
            (fun hnot ↦ absurd (mem_range.mpr hi) hnot),
          ite_eq_left rfl, EuclideanDomain.mul_div_cancel' hq.ne_zero (hcoeff_dvd i)]
      · rw [sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega),
          coeff_sub, coeff_X_pow, ite_eq_right (by omega), sub_zero]
        symm; exact coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_carlitzPoly hq.ne_zero, Nat.card_zmod]; omega)
    linear_combination -hR_mul
  have hq_ne_E : algebraMap F2X (cField s) q ≠ 0 := fun h0 ↦
    hq.ne_zero (hinj (h0.trans (map_zero _).symm))
  have hq_max : (⟨algebraMap F2X (cField s) q, algMap_mem_int hq Q hQ q⟩ : Q.integers) ∈
      maximalIdeal Q.integers := by
    rw [Q.mem_maximalIdeal_iff_ord_pos hq_ne_E]; change 0 < Q.ord (algebraMap F2X (cField s) q)
    rw [IsScalarTower.algebraMap_apply F2X K2 (cField s), ord_algebraMap_restrict F2 K2 Q, hQ,
      ord_adicOfIrreducible_algebraMap hq]
    have hmult_pos : (0 : ℤ) < multiplicity q q := by
      rw [multiplicity_self (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hq.ne_zero)]; norm_num
    exact mul_pos (Nat.cast_pos.mpr (ramificationIdx_pos K2 Q)) hmult_pos
  have heval_int (P : Polynomial F2X) : aeval α P ∈ Q.integers := by
    rw [aeval_def, eval₂_eq_sum_range]
    exact Q.integers.toSubring.sum_mem fun _ _ ↦ Q.integers.toSubring.mul_mem
      (algMap_mem_int hq Q hQ _) (Q.integers.toSubring.pow_mem hα_int _)
  let α₀ : Q.integers := ⟨α, hα_int⟩
  let β₀ : Q.integers := ⟨carlitzHom F2 _ q α, by rw [← aeval_carlitzPoly]; exact heval_int _⟩
  have hres_car : residue Q.integers β₀ = (residue Q.integers α₀) ^ (2 ^ q.natDegree) := by
    have hdiff : β₀ - α₀ ^ (2 ^ q.natDegree) ∈ maximalIdeal Q.integers := by
      have hev : β₀ - α₀ ^ (2 ^ q.natDegree) =
          ⟨algebraMap F2X (cField s) q, algMap_mem_int hq Q hQ q⟩ * ⟨aeval α R, heval_int R⟩ :=
        Subtype.ext (by
          change carlitzHom F2 _ q α - α ^ (2 ^ q.natDegree) =
            algebraMap F2X (cField s) q * aeval α R
          rw [← aeval_carlitzPoly, hCq, map_add, map_pow, aeval_X, map_mul, aeval_C,
            add_sub_cancel_left])
      rw [hev]; exact Ideal.mul_mem_right _ (maximalIdeal Q.integers) hq_max
    rw [← sub_eq_zero, ← (residue Q.integers).map_pow, ← (residue Q.integers).map_sub,
      residue_eq_zero_iff]; exact hdiff
  have hδ_max : g • α₀ - β₀ ∈ maximalIdeal Q.integers := by
    rw [← residue_eq_zero_iff, (residue Q.integers).map_sub, ← residueAut_residue K2 Q g α₀, hg,
      hres_car, sub_self]
  have hσ_root : carlitzHom F2 _ s (σ α) = 0 := by
    let σA : cField s →ₐ[F2X] cField s :=
      { toRingHom := σ.toRingHom, commutes' := fun p ↦ σ.commutes (algebraMap F2X K2 p) }
    change carlitzHom F2 _ s (σA α) = 0; rw [← algHom_carlitzHom σA s α, hα_root, map_zero]
  have hq_root : carlitzHom F2 _ s (carlitzHom F2 _ q α) = 0 := by
    rw [← carlitzHom_mul_apply, mul_comm s q, carlitzHom_mul_apply, hα_root, map_zero]
  exact congrArg (fun z : cField s ↦ (z : Ω2))
    (sub_eq_zero.mp (eq_zero_of_cHom_zero_of_mem_max hs hq hndvd Q hQ hδ_max (by
      change carlitzHom F2 _ s (σ α - carlitzHom F2 _ q α) = 0
      rw [map_sub, hσ_root, hq_root, sub_zero])))

end CarlitzExtensions

/-! ### 2. Carlitz Extension at Infinity and Involution $X \mapsto X^{-1}$ -/

section CarlitzInfinity

private lemma decompositionSubgroup_cField_X_pow_eq_bot {m : ℕ}
    (Q : Place F2 (cField ((X : F2X) ^ m))) (hQ : Q.restrict F2 K2 = infty F2) :
    Q.integers.decompositionSubgroup K2 = ⊥ := by
  have hs : (X : F2X) ^ m ≠ 0 := pow_ne_zero m X_ne_zero
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  let E := cField ((X : F2X) ^ m); let XE : E := algebraMap K2 E RatFunc.X
  have hXE_ne : XE ≠ 0 := fun h0 ↦
    RatFunc.X_ne_zero ((algebraMap K2 E).injective (h0.trans (map_zero _).symm))
  have hord_XE : Q.ord XE = -(ramificationIdx K2 Q : ℤ) := by
    rw [ord_algebraMap_restrict F2 K2 Q, hQ, ord_infty, RatFunc.intDegree_X]; ring
  have hind : ∀ j : ℕ, ∀ β : E, carlitzHom F2 E ((X : F2X) ^ j) β = 0 →
      -(ramificationIdx K2 Q : ℤ) ≤ Q.ord β ∧
        ∀ g ∈ Q.integers.decompositionSubgroup K2, g β = β := by
    intro j; induction j with
    | zero =>
      intro β hβ; rw [pow_zero, carlitzHom_one_apply] at hβ; subst hβ; rw [ord_zero]
      exact ⟨by have := ramificationIdx_pos K2 Q; omega, fun g _ ↦ map_zero g⟩
    | succ j ih =>
      intro β hβ; rw [pow_succ, carlitzHom_mul_apply] at hβ
      set γ : E := carlitzHom F2 _ X β; obtain ⟨hγ_ord, hγ_fix⟩ := ih γ hβ
      have hγ_eq : γ = XE * β + β ^ 2 := by
        dsimp only [γ, XE]; rw [carlitzHom_X_apply, Nat.card_zmod,
          IsScalarTower.algebraMap_apply F2X K2 E, RatFunc.algebraMap_X]
      have hβ_ord : -(ramificationIdx K2 Q : ℤ) ≤ Q.ord β := by
        by_contra hlt; push Not at hlt; have hram_pos := ramificationIdx_pos K2 Q
        have hβ_ne : β ≠ 0 := fun h0 ↦ by rw [h0, ord_zero] at hlt; omega
        have hord_lt : Q.ord (β ^ 2) < Q.ord (XE * β) := by
          rw [ord_pow, Q.ord_mul hXE_ne hβ_ne, hord_XE]; omega
        have hval_lt : Q.valuation (XE * β) < Q.valuation (β ^ 2) := by
          rw [Q.valuation_eq_exp_neg_ord (mul_ne_zero hXE_ne hβ_ne),
            Q.valuation_eq_exp_neg_ord (pow_ne_zero 2 hβ_ne), WithZero.exp_lt_exp]; omega
        have hval_eq : Q.valuation γ = Q.valuation (β ^ 2) := by
          rw [hγ_eq]; exact Valuation.map_add_eq_of_lt_right Q.valuation hval_lt
        have hγ_ne : γ ≠ 0 := fun h0 ↦ pow_ne_zero 2 hβ_ne ((Valuation.zero_iff Q.valuation).mp
          (hval_eq.symm.trans (h0 ▸ Q.valuation.map_zero)))
        have hord_γ : Q.ord γ = Q.ord (β ^ 2) := by
          rw [Q.valuation_eq_exp_neg_ord hγ_ne,
            Q.valuation_eq_exp_neg_ord (pow_ne_zero 2 hβ_ne), WithZero.exp_inj] at hval_eq; omega
        rw [ord_pow] at hord_γ; omega
      refine ⟨hβ_ord, fun g hg ↦ ?_⟩
      let z : E := β * XE⁻¹; have h2_zero : (2 : E) = 0 := CharP.cast_eq_zero _ 2
      have hrel : z ^ 2 - z = (γ * XE⁻¹ - 2 * β) * XE⁻¹ := by
        dsimp only [z]; rw [hγ_eq]; field_simp [hXE_ne]; ring
      have hσ_XE : g XE = XE := g.commutes RatFunc.X
      have hgz_eq_z (hgz : g z = z) : g β = β := by
        have h1 := congrArg (· * XE) hgz; dsimp only [z] at h1
        rw [map_mul, map_inv₀, hσ_XE, mul_assoc, inv_mul_cancel₀ hXE_ne, mul_one,
          mul_assoc, inv_mul_cancel₀ hXE_ne, mul_one] at h1; exact h1
      rcases eq_or_ne γ 0 with hγ0 | hγ0
      · have hz_fac : z * (z - 1) = 0 := by
          rw [hγ0, zero_mul, zero_sub, h2_zero, zero_mul, neg_zero, zero_mul] at hrel
          linear_combination hrel
        rcases mul_eq_zero.mp hz_fac with hz0 | hz1
        · exact hgz_eq_z (hz0.symm ▸ map_zero g)
        · exact hgz_eq_z (by rw [sub_eq_zero.mp hz1, map_one])
      · have hz_int : z ∈ Q.integers := by
          rw [Q.mem_integers_iff_ord_nonneg]; rcases eq_or_ne β 0 with rfl | hβ0
          · simp [z]
          · rw [Q.ord_mul hβ0 (inv_ne_zero hXE_ne), ord_inv, hord_XE]; omega
        have hγX_ne : γ * XE⁻¹ ≠ 0 := mul_ne_zero hγ0 (inv_ne_zero hXE_ne)
        have hγX_int : γ * XE⁻¹ ∈ Q.integers := by
          rw [Q.mem_integers_iff_ord_nonneg, Q.ord_mul hγ0 (inv_ne_zero hXE_ne), ord_inv, hord_XE]
          omega
        have hz2_ne : z ^ 2 - z ≠ 0 := by
          rw [hrel, h2_zero, zero_mul, sub_zero]; exact mul_ne_zero hγX_ne (inv_ne_zero hXE_ne)
        let z₀ : Q.integers := ⟨z, hz_int⟩
        have hz_quad_max : z₀ ^ 2 - z₀ ∈ maximalIdeal Q.integers := by
          rw [Q.mem_maximalIdeal_iff_ord_pos hz2_ne]; change 0 < Q.ord (z ^ 2 - z)
          rw [hrel, h2_zero, zero_mul, sub_zero,
            Q.ord_mul hγX_ne (inv_ne_zero hXE_ne), ord_inv, hord_XE]
          have h1 := Q.mem_integers_iff_ord_nonneg.mp hγX_int
          have hram_pos := ramificationIdx_pos K2 Q; omega
        have hres_sq : residue Q.integers z₀ ^ 2 = residue Q.integers z₀ := by
          rw [← sub_eq_zero, ← (residue Q.integers).map_pow,
            ← (residue Q.integers).map_sub, residue_eq_zero_iff]; exact hz_quad_max
        have hres_fix : residue Q.integers z₀ = 0 ∨ residue Q.integers z₀ = 1 := by
          have hfac : residue Q.integers z₀ * (residue Q.integers z₀ - 1) = 0 := by
            linear_combination hres_sq
          rcases mul_eq_zero.mp hfac with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        let g' : Q.integers.decompositionSubgroup K2 := ⟨g, hg⟩
        have hres_σ : residue Q.integers (g' • z₀) = residue Q.integers z₀ := by
          rw [← residueAut_residue K2 Q g' z₀]; rcases hres_fix with h0 | h1
          · simp [h0]
          · simp [h1]
        have hu_max : g' • z₀ - z₀ ∈ maximalIdeal Q.integers := by
          rw [← residue_eq_zero_iff, (residue Q.integers).map_sub, hres_σ, sub_self]
        let u : E := g z - z
        have hu_quad : u * (u + 1) = 0 := by
          have hγ_sub : (XE * g β + (g β) ^ 2) - (XE * β + β ^ 2) = 0 := by
            have h1 : g γ = XE * g β + (g β) ^ 2 := by rw [hγ_eq, map_add, map_mul, map_pow, hσ_XE]
            rw [← h1, hγ_fix g hg, hγ_eq, sub_self]
          have hu_eq : u = (g β - β) * XE⁻¹ := by
            dsimp only [u, z]; rw [map_mul, map_inv₀, hσ_XE, ← sub_mul]
          rw [hu_eq]; have hexp : ((g β - β) * XE⁻¹) * ((g β - β) * XE⁻¹ + 1) =
              ((XE * g β + (g β) ^ 2) - (XE * β + β ^ 2) - 2 * β * (g β - β)) * (XE⁻¹) ^ 2 := by
            field_simp [hXE_ne]; ring
          rw [hexp, hγ_sub, h2_zero, zero_mul, zero_mul, sub_self, zero_mul]
        rcases mul_eq_zero.mp hu_quad with hu0 | hu1
        · exact hgz_eq_z (sub_eq_zero.mp hu0)
        · exfalso; have h1_mem : (1 : Q.integers) ∈ maximalIdeal Q.integers := by
            have h1_eq : (1 : Q.integers) = g' • z₀ - z₀ :=
              Subtype.ext (by change (1 : E) = u; linear_combination -hu1 + h2_zero)
            rw [h1_eq]; exact hu_max
          exact (maximalIdeal.isMaximal Q.integers).ne_top
            (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
  refine algEquiv_eq_one_on_rootSet g fun α hα ↦ ?_
  let αE : E := ⟨α, subset_adjoin _ _ hα⟩
  have hα0 : carlitzHom F2 E ((X : F2X) ^ m) αE = 0 := by
    rw [← eval_carlitzPolyMap ((X : F2X) ^ m) αE, carlitzPolyMap_def]
    apply (algebraMap E Ω2).injective
    have hring : (algebraMap E Ω2).comp (algebraMap F2X E) =
        (algebraMap K2 Ω2).comp (algebraMap F2X K2) := RingHom.ext fun _ ↦ rfl
    rw [map_zero, eval_map, hom_eval₂, hring, ← eval₂_map]
    have h1 := (mem_rootSet.mp hα).2; rw [aeval_def, carlitzPolyMap_def] at h1; exact h1
  exact congrArg Subtype.val ((hind m αE hα0).2 g hg)

private lemma isUnramified_infty_cField_X_pow (m : ℕ) :
    (infty F2).IsUnramified (k' := F2) (F' := cField ((X : F2X) ^ m)) := by
  have hs : (X : F2X) ^ m ≠ 0 := pow_ne_zero m X_ne_zero
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  refine unram_of_ram_one _ fun Q hQ ↦ ?_
  have hsplit : (infty F2).IsSplitCompletely (k' := F2) (F' := cField ((X : F2X) ^ m)) := by
    rw [← hQ, isSplitCompletely_iff_decompositionSubgroup_eq_bot]
    exact decompositionSubgroup_cField_X_pow_eq_bot Q hQ
  exact hsplit.ramificationIdx_eq_one hQ

private lemma natDegree_reverse_of_coeff_zero_ne_zero {p : F2X} (hc0 : p.coeff 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree :=
  le_antisymm (reverse_natDegree_le p) (le_natDegree_of_ne_zero (by
    rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]; exact hc0))

private lemma reverse_reverse_of_coeff_zero_ne_zero {p : F2X} (hc0 : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have hdeg := natDegree_reverse_of_coeff_zero_ne_zero hc0; ext k; by_cases hk : k ≤ p.natDegree
  · rw [coeff_reverse, revAt_le (by omega), hdeg,
      coeff_reverse, revAt_le (by omega), Nat.sub_sub_self hk]
  · rw [coeff_eq_zero_of_natDegree_lt
          ((reverse_natDegree_le p.reverse).trans_lt (by rw [hdeg]; omega)),
      coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The $\mathbf{F}_2$-algebra homomorphism $\mathbf{F}_2[x] \to \mathbf{F}_2(x)$ sending
$x \mapsto x^{-1}$. -/
@[expose]
noncomputable def invPolyHom : F2X →ₐ[F2] K2 := aeval (RatFunc.X⁻¹)

private lemma invPolyHom_eq_reverse_mul (p : F2X) :
    invPolyHom p = algebraMap F2X K2 p.reverse * ((RatFunc.X : K2) ^ p.natDegree)⁻¹ := by
  have hrev_sum : p.reverse = ∑ i ∈ range (p.natDegree + 1),
      C (p.coeff (p.natDegree - i)) * X ^ i := by
    ext k; rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]; by_cases hk : k < p.natDegree + 1
    · rw [sum_eq_single k (fun _ _ hj ↦ ite_eq_right hj.symm)
        (fun h ↦ absurd (mem_range.mpr hk) h), ite_eq_left rfl, coeff_reverse, revAt_le (by omega)]
    · rw [sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le p) (by omega))]
  dsimp only [invPolyHom]
  rw [aeval_def, eval₂_eq_sum_range, hrev_sum, map_sum, sum_mul, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, inv_pow, mul_assoc,
    Nat.add_sub_cancel]; congr 1
  have hpow : (RatFunc.X : K2) ^ p.natDegree =
      (RatFunc.X : K2) ^ (p.natDegree - i) * (RatFunc.X : K2) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), one_mul]

lemma isUnit_invPolyHom {p : F2X} (hp : p ≠ 0) : IsUnit (invPolyHom p) := by
  rw [isUnit_iff_ne_zero, invPolyHom_eq_reverse_mul]; have hrev_ne : p.reverse ≠ 0 := fun h0 ↦
    leadingCoeff_ne_zero.mpr hp (by rw [← coeff_zero_reverse, h0, coeff_zero])
  exact mul_ne_zero (fun h0 ↦ hrev_ne (injF2X (by rw [h0, map_zero])))
    (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero))

lemma invPolyHom_injective : Function.Injective invPolyHom := by
  rw [injective_iff_map_eq_zero]; intro p hp; by_contra hp0
  exact (isUnit_invPolyHom hp0).ne_zero hp

/-- The endomorphism of $K = \mathbf{F}_2(x)$ induced by $x \mapsto x^{-1}$. -/
@[expose]
noncomputable def invRatFuncHom : K2 →ₐ[F2] K2 :=
  IsFractionRing.liftAlgHom invPolyHom_injective

private lemma invRatFuncHom_X : invRatFuncHom RatFunc.X = RatFunc.X⁻¹ := by
  rw [← RatFunc.algebraMap_X]; dsimp only [invRatFuncHom]; rw [IsFractionRing.liftAlgHom_apply,
    IsFractionRing.lift_algebraMap]; exact aeval_X _

lemma ratFunc_algHom_ext {f g : K2 →ₐ[F2] K2} (hX : f RatFunc.X = g RatFunc.X) : f = g :=
  IsLocalization.algHom_ext (nonZeroDivisors F2X) (algHom_ext (by
    simp only [AlgHom.comp_apply]; exact hX))

/-- The involutive $\mathbf{F}_2$-automorphism $\iota : K \simeq_{\mathbf{F}_2} K$ sending
$x \mapsto x^{-1}$. -/
@[expose]
noncomputable def invRatFunc : K2 ≃ₐ[F2] K2 :=
  AlgEquiv.ofAlgHom invRatFuncHom invRatFuncHom
    (ratFunc_algHom_ext (by simp [invRatFuncHom_X]))
    (ratFunc_algHom_ext (by simp [invRatFuncHom_X]))

/-- The Carlitz polynomial $\Lambda_{x^{\ell+1}}(T)$ transported along $X \mapsto X^{-1}$. -/
@[expose]
noncomputable def cInfPoly (ℓ : ℕ) : K2[X] :=
  (carlitzPolyMap F2 K2 ((X : F2X) ^ (ℓ + 1))).map invRatFunc.toRingHom
private lemma carlitzInfPoly_separable (ℓ : ℕ) : (cInfPoly ℓ).Separable :=
  (separable_carlitzPolyMap injF2X (pow_ne_zero (ℓ + 1) X_ne_zero)).map

/-- The Carlitz extension at infinity $E_\infty = \iota(K(\Lambda_{x^{\ell+1}}))$. -/
@[expose]
noncomputable def cInfField (ℓ : ℕ) : IntermediateField K2 Ω2 :=
  adjoin K2 ((cInfPoly ℓ).rootSet Ω2)
private lemma carlitzInfField_isSplittingField (ℓ : ℕ) :
    (cInfPoly ℓ).IsSplittingField K2 (cInfField ℓ) :=
  split_adjoin_rootSet (carlitzInfPoly_separable ℓ)
lemma finiteDimensional_carlitzInfField (ℓ : ℕ) :
    FiniteDimensional K2 (cInfField ℓ) := let _ := carlitzInfField_isSplittingField ℓ
  IsSplittingField.finiteDimensional (cInfField ℓ) (cInfPoly ℓ)
lemma isGalois_carlitzInfField (ℓ : ℕ) : IsGalois K2 (cInfField ℓ) :=
  let _ := carlitzInfField_isSplittingField ℓ
  IsGalois.of_separable_splitting_field (carlitzInfPoly_separable ℓ)
private noncomputable def TwistedInfField (ℓ : ℕ) := cInfField ℓ
private noncomputable instance instFieldTwistedInfField (ℓ : ℕ) : Field (TwistedInfField ℓ) :=
  inferInstanceAs (Field (cInfField ℓ))
lemma exists_cInfEquiv (ℓ : ℕ) :
    ∃ e : cField ((X : F2X) ^ (ℓ + 1)) ≃+* cInfField ℓ,
      ∀ x : K2, e (algebraMap K2 _ x) = algebraMap K2 _ (invRatFunc x) := by
  let f : K2[X] := carlitzPolyMap F2 K2 ((X : F2X) ^ (ℓ + 1))
  have hs : (X : F2X) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hsplit1 := cField_isSplittingField hs; have hsplit_inf := carlitzInfField_isSplittingField ℓ
  let twHom : K2 →+* TwistedInfField ℓ := (algebraMap K2 (cInfField ℓ)).comp invRatFunc.toRingHom
  let twAlg : Algebra K2 (TwistedInfField ℓ) := RingHom.toAlgebra twHom
  have hmap_eq : f.map (algebraMap K2 (TwistedInfField ℓ)) =
      (cInfPoly ℓ).map (algebraMap K2 (cInfField ℓ)) := by
    change f.map twHom = _; dsimp only [f, cInfPoly, twHom]; simp only [Polynomial.map_map]; rfl
  have hsplit2 : IsSplittingField K2 (TwistedInfField ℓ) f := by
    refine ⟨by rw [hmap_eq]; exact hsplit_inf.splits, ?_⟩
    rw [eq_top_iff]; intro z _; let S := Algebra.adjoin K2 (f.rootSet (TwistedInfField ℓ))
    let S0 : Subalgebra K2 (cInfField ℓ) :=
      { carrier := {y : cInfField ℓ | (y : TwistedInfField ℓ) ∈ S}
        mul_mem' := fun ha hb ↦ S.mul_mem ha hb, one_mem' := S.one_mem
        add_mem' := fun ha hb ↦ S.add_mem ha hb, zero_mem' := S.zero_mem
        algebraMap_mem' := fun r ↦ by
          have hr : (algebraMap K2 (cInfField ℓ) r : TwistedInfField ℓ) =
              algebraMap K2 (TwistedInfField ℓ) (invRatFunc.symm r) := by
            change algebraMap K2 (cInfField ℓ) r =
              algebraMap K2 (cInfField ℓ) (invRatFunc (invRatFunc.symm r))
            rw [AlgEquiv.apply_symm_apply]
          rw [hr]; exact S.algebraMap_mem (invRatFunc.symm r) }
    have hle : Algebra.adjoin K2 ((cInfPoly ℓ).rootSet (cInfField ℓ)) ≤ S0 := by
      refine Algebra.adjoin_le fun x hx ↦ ?_
      let x' : TwistedInfField ℓ := x; change x' ∈ S
      refine @Algebra.subset_adjoin K2 (TwistedInfField ℓ) _ _ twAlg _ _ ?_
      rw [mem_rootSet (S := TwistedInfField ℓ)]
      refine ⟨(separable_carlitzPolyMap injF2X hs).ne_zero, ?_⟩
      have hx0 := (mem_rootSet.mp hx).2
      rw [aeval_def, ← eval_map, hmap_eq]; rw [aeval_def, ← eval_map] at hx0; exact hx0
    have hadj := hsplit_inf.adjoin_rootSet; rw [eq_top_iff] at hadj; exact hle (hadj trivial)
  let e1 : cField ((X : F2X) ^ (ℓ + 1)) ≃ₐ[K2] f.SplittingField :=
    IsSplittingField.algEquiv (L := cField ((X : F2X) ^ (ℓ + 1))) f
  let e2 : TwistedInfField ℓ ≃ₐ[K2] f.SplittingField :=
    IsSplittingField.algEquiv (L := TwistedInfField ℓ) f
  let e2' : f.SplittingField ≃+* cInfField ℓ := e2.symm.toRingEquiv
  refine ⟨e1.toRingEquiv.trans e2', fun x ↦ ?_⟩
  have h1 := e1.commutes x
  have h2 : e2 (algebraMap K2 (TwistedInfField ℓ) x) =
      algebraMap K2 f.SplittingField x := e2.commutes x
  change e2.symm (e1 (algebraMap K2 _ x)) = twHom x
  rw [h1, ← h2, AlgEquiv.symm_apply_apply]; rfl
/-- Field isomorphism $K(\Lambda_{x^{\ell+1}}) \simeq E_\infty$ lying over $\iota : K \simeq K$. -/
@[expose]
noncomputable def cInfEquiv (ℓ : ℕ) : cField ((X : F2X) ^ (ℓ + 1)) ≃+* cInfField ℓ :=
  (exists_cInfEquiv ℓ).choose
private lemma cInfEquiv_algMap (ℓ : ℕ) (x : K2) :
    cInfEquiv ℓ (algebraMap K2 _ x) = algebraMap K2 _ (invRatFunc x) :=
  (exists_cInfEquiv ℓ).choose_spec x
private lemma cInfEquiv_symm_algMap (ℓ : ℕ) (x : K2) :
    (cInfEquiv ℓ).symm (algebraMap K2 _ x) = algebraMap K2 _ (invRatFunc.symm x) := by
  apply (cInfEquiv ℓ).injective
  rw [RingEquiv.apply_symm_apply, cInfEquiv_algMap, AlgEquiv.apply_symm_apply]
/-- Conjugation isomorphism
$\mathrm{Gal}(E_\infty/K) \simeq^* \mathrm{Gal}(K(\Lambda_{x^{\ell+1}})/K)$
induced by `cInfEquiv ℓ`. -/
@[expose]
noncomputable def cInfConj (ℓ : ℕ) :
    (cInfField ℓ ≃ₐ[K2] cInfField ℓ) ≃* (cField ((X : F2X) ^ (ℓ + 1)) ≃ₐ[K2]
        cField ((X : F2X) ^ (ℓ + 1))) where
  toFun τ := AlgEquiv.ofRingEquiv
    (f := ((cInfEquiv ℓ).trans τ.toRingEquiv).trans (cInfEquiv ℓ).symm)
    fun x ↦ by simp [cInfEquiv_algMap, cInfEquiv_symm_algMap]
  invFun σ := AlgEquiv.ofRingEquiv
    (f := ((cInfEquiv ℓ).symm.trans σ.toRingEquiv).trans (cInfEquiv ℓ))
    fun x ↦ by simp [cInfEquiv_algMap, cInfEquiv_symm_algMap]
  left_inv _ := AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.ofRingEquiv]
  right_inv _ := AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.ofRingEquiv]
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.ofRingEquiv]
/-- The infinity-place Carlitz Artin homomorphism
$\mathrm{Gal}(E_\infty/K) \to (\mathbf{F}_2[x]/(x^{\ell+1}))^\times$. -/
@[expose]
noncomputable def cInfGalUnits (ℓ : ℕ) :
    (cInfField ℓ ≃ₐ[K2] cInfField ℓ) →* (ModInf ℓ)ˣ :=
  (cGalUnits (pow_ne_zero (ℓ + 1) X_ne_zero)).comp (cInfConj ℓ).toMonoidHom
lemma carlitzInfGalToUnits_injective (ℓ : ℕ) :
    Function.Injective (cInfGalUnits ℓ) :=
  fun _ _ h ↦ (cInfConj ℓ).injective
    (carlitzGalToUnits_injective (pow_ne_zero (ℓ + 1) X_ne_zero) h)
private lemma invRatFunc_reverse_eq {q : F2X} (hq : Irreducible q) (hqX : q ≠ X) :
    invRatFunc (algebraMap F2X K2 q.reverse) =
      algebraMap F2X K2 q * ((RatFunc.X : K2) ^ q.natDegree)⁻¹ := by
  have hc0 : q.coeff 0 = 1 := (zmod2_cases _).resolve_left fun h ↦ hqX (eq_of_associated
    (irreducible_X.associated_of_dvd hq (X_dvd_iff.mpr h)).symm)
  dsimp only [invRatFunc]; rw [AlgEquiv.ofAlgHom_apply]
  dsimp only [invRatFuncHom]; rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  change invPolyHom q.reverse = _
  rw [invPolyHom_eq_reverse_mul, reverse_reverse_of_coeff_zero_ne_zero (by rw [hc0]; exact
    one_ne_zero), natDegree_reverse_of_coeff_zero_ne_zero (by rw [hc0]; exact one_ne_zero)]
private lemma reverse_irreducible_of_ne_X {q : F2X} (hq : Irreducible q)
    (hqX : q ≠ X) : Irreducible q.reverse ∧ ¬ X ∣ q.reverse := by
  have hc0 : q.coeff 0 = 1 := (zmod2_cases _).resolve_left fun h ↦ hqX (eq_of_associated
    (irreducible_X.associated_of_dvd hq (X_dvd_iff.mpr h)).symm)
  have hndvd : ¬ X ∣ q.reverse := by
    rw [X_dvd_iff, coeff_zero_reverse,
      (monic_of_ne_zero hq.ne_zero).leadingCoeff]; exact one_ne_zero
  have hrev_rev : q.reverse.reverse = q :=
    reverse_reverse_of_coeff_zero_ne_zero (by rw [hc0]; exact one_ne_zero)
  refine ⟨⟨fun hu ↦ hq.not_isUnit (by
    rw [isUnit_iff_eq_one] at hu ⊢; rw [← hrev_rev, hu]; ext (_ | k) <;> simp [reverse]),
    fun a b hab ↦ ?_⟩, hndvd⟩
  have hrev_mul := congrArg reverse hab; rw [hrev_rev, reverse_mul_of_domain] at hrev_mul
  rcases hq.isUnit_or_isUnit hrev_mul with hua | hub
  · left; rw [isUnit_iff_eq_one] at hua ⊢
    have ha_c0 : a.coeff 0 ≠ 0 := fun h ↦ hndvd (hab ▸ dvd_mul_of_dvd_left (X_dvd_iff.mpr h) b)
    rw [← reverse_reverse_of_coeff_zero_ne_zero ha_c0, hua]; ext (_ | k) <;> simp [reverse]
  · right; rw [isUnit_iff_eq_one] at hub ⊢
    have hb_c0 : b.coeff 0 ≠ 0 := fun h ↦ hndvd (hab ▸ dvd_mul_of_dvd_right (X_dvd_iff.mpr h) a)
    rw [← reverse_reverse_of_coeff_zero_ne_zero hb_c0, hub]; ext (_ | k) <;> simp [reverse]

private lemma carlitzInf_eInv_const (ℓ : ℕ) (c : F2) :
    (cInfEquiv ℓ).symm (algebraMap F2 (cInfField ℓ) c) =
      algebraMap F2 (cField ((X : F2X) ^ (ℓ + 1))) (RingEquiv.refl F2 c) := by
  rw [RingEquiv.refl_apply, IsScalarTower.algebraMap_apply F2 K2 (cInfField ℓ),
    cInfEquiv_symm_algMap, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply F2 K2 _]

private lemma carlitzInf_inv_const (c : F2) :
    invRatFunc.symm.toRingEquiv (algebraMap F2 K2 c) =
      algebraMap F2 K2 (RingEquiv.refl F2 c) := invRatFunc.symm.commutes c

private noncomputable abbrev carlitzInfMapPlace (ℓ : ℕ) :
    Place F2 (cInfField ℓ) ≃ Place F2 (cField ((X : F2X) ^ (ℓ + 1))) :=
  equivOfRingEquiv (RingEquiv.refl F2) (cInfEquiv ℓ).symm (carlitzInf_eInv_const ℓ)

private noncomputable abbrev carlitzInfMapBase : Place F2 K2 ≃ Place F2 K2 :=
  equivOfRingEquiv (RingEquiv.refl F2) invRatFunc.symm.toRingEquiv carlitzInf_inv_const

private noncomputable def carlitzInfLiftDecomp (ℓ : ℕ) (Q : Place F2 (cInfField ℓ))
    (g : Q.integers.decompositionSubgroup K2) :
    (carlitzInfMapPlace ℓ Q).integers.decompositionSubgroup K2 :=
  let _ := finiteDimensional_carlitzInfField ℓ; let _ := isGalois_carlitzInfField ℓ
  have _ : Algebra.IsIntegral K2 (cInfField ℓ) := Algebra.IsIntegral.of_finite _ _
  have hs : (X : F2X) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ X_ne_zero
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  have _ : Algebra.IsIntegral K2 (cField ((X : F2X) ^ (ℓ + 1))) := Algebra.IsIntegral.of_finite _ _
  ⟨cInfConj ℓ g.1, by
    rw [← stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
    refine Place.ext (Valuation.ext fun z ↦ ?_)
    rw [valuation_smul, valuation_equivOfRingEquiv, valuation_equivOfRingEquiv]
    have hsymm : ((cInfConj ℓ g.1).restrictScalars F2).symm z =
        (cInfEquiv ℓ).symm ((g⁻¹).1 ((cInfEquiv ℓ).symm.symm z)) := by
      simp [cInfConj, AlgEquiv.ofRingEquiv]
    change Q.valuation ((cInfEquiv ℓ).symm.symm (((cInfConj ℓ g.1).restrictScalars F2).symm z)) =
      Q.valuation ((cInfEquiv ℓ).symm.symm z)
    rw [hsymm, RingEquiv.symm_apply_apply, valuation_decompositionSubgroup_apply K2 Q g⁻¹]⟩

private lemma carlitzInf_mapBase_rev {q : F2X} (hq : Irreducible q) (hqX : q ≠ X)
    (hq_rev : Irreducible q.reverse) :
    carlitzInfMapBase (adicOfIrreducible hq) = adicOfIrreducible hq_rev := by
  have hord1 :
      (carlitzInfMapBase (adicOfIrreducible hq)).ord (algebraMap F2X K2 q.reverse) = 1 := by
    dsimp only [carlitzInfMapBase]; rw [ord_equivOfRingEquiv]
    change (adicOfIrreducible hq).ord (invRatFunc (algebraMap F2X K2 q.reverse)) = 1
    rw [invRatFunc_reverse_eq hq hqX]
    have hq_alg_ne : algebraMap F2X K2 q ≠ 0 := fun h0 ↦ hq.ne_zero (injF2X (by rw [h0, map_zero]))
    have hX_pow_ne : ((RatFunc.X : K2) ^ q.natDegree)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
    rw [(adicOfIrreducible hq).ord_mul hq_alg_ne hX_pow_ne, ord_inv, ord_pow,
      ord_adicOfIrreducible_algebraMap hq, ← RatFunc.algebraMap_X,
      ord_adicOfIrreducible_algebraMap hq,
      multiplicity_self (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hq.ne_zero),
      multiplicity_eq_zero_of_not_dvd (fun hd ↦ hqX (eq_of_associated
        (hq.associated_of_dvd irreducible_X hd)))]; norm_num
  rcases eq_infty_or_exists_eq_adicOfIrreducible
      (carlitzInfMapBase (adicOfIrreducible hq)) with hinf | ⟨q', hq', heq'⟩
  · exfalso; rw [hinf, ord_infty, RatFunc.intDegree_polynomial] at hord1; omega
  · rw [heq'] at hord1 ⊢; rw [ord_adicOfIrreducible_algebraMap_irreducible hq' hq_rev] at hord1
    have hassoc : Associated q' q.reverse := by by_contra hna; simp [hna] at hord1
    have hq'_eq : q' = q.reverse := eq_of_monic_of_associated
      (monic_of_ne_zero hq'.ne_zero) (monic_of_ne_zero hq_rev.ne_zero) hassoc
    subst hq'_eq; rfl

private noncomputable def carlitzInfEInt (ℓ : ℕ) (Q : Place F2 (cInfField ℓ)) :
    Q.integers ≃+* (carlitzInfMapPlace ℓ Q).integers :=
  integersEquivOfRingEquiv (RingEquiv.refl F2) (cInfEquiv ℓ).symm (carlitzInf_eInv_const ℓ) Q

private lemma carlitzInf_eInt_smul (ℓ : ℕ) (Q : Place F2 (cInfField ℓ))
    (g : Q.integers.decompositionSubgroup K2) (a : Q.integers) :
    carlitzInfEInt ℓ Q (g • a) = carlitzInfLiftDecomp ℓ Q g • carlitzInfEInt ℓ Q a := by
  apply Subtype.ext
  rw [carlitzInfEInt, coe_integersEquivOfRingEquiv (RingEquiv.refl F2) (cInfEquiv ℓ).symm
    (carlitzInf_eInv_const ℓ) Q (g • a)]
  change (cInfEquiv ℓ).symm (g.1 a.1) =
    (carlitzInfLiftDecomp ℓ Q g).1 ((integersEquivOfRingEquiv (RingEquiv.refl F2)
      (cInfEquiv ℓ).symm (carlitzInf_eInv_const ℓ) Q a : _))
  rw [coe_integersEquivOfRingEquiv (RingEquiv.refl F2) (cInfEquiv ℓ).symm
    (carlitzInf_eInv_const ℓ) Q a]
  simp [carlitzInfLiftDecomp, cInfConj, AlgEquiv.ofRingEquiv]

private lemma residueField_mapEquiv_carlitzInf (ℓ : ℕ) (Q : Place F2 (cInfField ℓ))
    (r : Q.integers) :
    IsLocalRing.ResidueField.mapEquiv (carlitzInfEInt ℓ Q) (IsLocalRing.residue Q.integers r) =
      IsLocalRing.residue (carlitzInfMapPlace ℓ Q).integers (carlitzInfEInt ℓ Q r) := rfl

private lemma carlitzInf_frob_step (ℓ : ℕ) {q : F2X} (hq : Irreducible q) (hqX : q ≠ X)
    (Q : Place F2 (cInfField ℓ)) (g : Q.integers.decompositionSubgroup K2)
    (hg : ∀ y : Q.ResidueField, residueAut K2 Q g y = y ^ (2 ^ q.natDegree))
    (y : (carlitzInfMapPlace ℓ Q).ResidueField) :
    residueAut K2 (carlitzInfMapPlace ℓ Q) (carlitzInfLiftDecomp ℓ Q g) y =
      y ^ (2 ^ q.reverse.natDegree) := by
  have hrev_deg : q.reverse.natDegree = q.natDegree := natDegree_reverse_of_coeff_zero_ne_zero
    (fun h ↦ hqX (eq_of_associated (irreducible_X.associated_of_dvd hq (X_dvd_iff.mpr h)).symm))
  let eRes := ResidueField.mapEquiv (carlitzInfEInt ℓ Q)
  obtain ⟨a, ha⟩ := residue_surjective (eRes.symm y)
  have hy_eq : eRes (residue Q.integers a) = y := by
    rw [ha, RingEquiv.apply_symm_apply]
  have h0 : residue (carlitzInfMapPlace ℓ Q).integers (carlitzInfEInt ℓ Q a) = y :=
    (residueField_mapEquiv_carlitzInf ℓ Q a).symm.trans hy_eq
  have h1 :
      residueAut K2 (carlitzInfMapPlace ℓ Q) (carlitzInfLiftDecomp ℓ Q g)
          (residue (carlitzInfMapPlace ℓ Q).integers (carlitzInfEInt ℓ Q a)) =
        residue (carlitzInfMapPlace ℓ Q).integers
          (carlitzInfLiftDecomp ℓ Q g • carlitzInfEInt ℓ Q a) :=
    residueAut_residue K2 (carlitzInfMapPlace ℓ Q) (carlitzInfLiftDecomp ℓ Q g)
      (carlitzInfEInt ℓ Q a)
  have h2 :
      residue (carlitzInfMapPlace ℓ Q).integers
          (carlitzInfLiftDecomp ℓ Q g • carlitzInfEInt ℓ Q a) =
        eRes (residue Q.integers (g • a)) :=
    (congrArg (residue (carlitzInfMapPlace ℓ Q).integers)
      (carlitzInf_eInt_smul ℓ Q g a)).symm.trans
      (residueField_mapEquiv_carlitzInf ℓ Q (g • a)).symm
  have h3 :
      eRes (residue Q.integers (g • a)) = eRes (residueAut K2 Q g (residue Q.integers a)) :=
    congrArg eRes (residueAut_residue K2 Q g a).symm
  have h4 :
      eRes (residueAut K2 Q g (residue Q.integers a)) =
        (eRes (residue Q.integers a)) ^ (2 ^ q.natDegree) :=
    (congrArg eRes (hg (residue Q.integers a))).trans (map_pow eRes _ _)
  have h5 :
      (eRes (residue Q.integers a)) ^ (2 ^ q.natDegree) = y ^ (2 ^ q.reverse.natDegree) := by
    rw [hy_eq, hrev_deg]
  exact ((congrArg _ h0.symm).trans (h1.trans (h2.trans (h3.trans (h4.trans h5)))))

private lemma carlitzInf_frob_aux (ℓ : ℕ) {q : F2X} (hq : Irreducible q) (hqX : q ≠ X)
    (hq_rev : Irreducible q.reverse) (hndvd_pow : ¬ q.reverse ∣ (X : F2X) ^ (ℓ + 1))
    (Q : Place F2 (cInfField ℓ)) (hQ0 : (carlitzInfMapPlace ℓ Q).restrict F2 K2 =
      adicOfIrreducible hq_rev)
    (g : Q.integers.decompositionSubgroup K2)
    (hg : ∀ y : Q.ResidueField, residueAut K2 Q g y = y ^ (2 ^ q.natDegree)) :
    cInfGalUnits ℓ g.1 = (isUnit_mk_modInf_reverse hq.ne_zero ℓ).unit := by
  have hs : (X : F2X) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ X_ne_zero
  exact Units.ext (congrArg Units.val (carlitzGalToUnits_eq_of_residueAut_frob hs hq_rev
    hndvd_pow (carlitzInfMapPlace ℓ Q) hQ0 (carlitzInfLiftDecomp ℓ Q g)
    (carlitzInf_frob_step ℓ hq hqX Q g hg)))

-- Place transport and residue-field Frobenius comparison across X ↦ X⁻¹
lemma isUnramified_and_frobenius_carlitzInfField (ℓ : ℕ) {q : F2X} (hq : Irreducible q) :
    (adicOfIrreducible hq).IsUnramified (k' := F2) (F' := cInfField ℓ) ∧
      ∀ (Q : Place F2 (cInfField ℓ)), Q.restrict F2 K2 = adicOfIrreducible hq →
        ∀ (g : Q.integers.decompositionSubgroup K2),
          (∀ y : Q.ResidueField, residueAut K2 Q g y = y ^ (2 ^ q.natDegree)) →
          cInfGalUnits ℓ g.1 = (isUnit_mk_modInf_reverse hq.ne_zero ℓ).unit := by
  classical
  let _ := finiteDimensional_carlitzInfField ℓ; let _ := isGalois_carlitzInfField ℓ
  have _ : Algebra.IsIntegral K2 (cInfField ℓ) := Algebra.IsIntegral.of_finite _ _
  have hs : (X : F2X) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ X_ne_zero
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  have _ : Algebra.IsIntegral K2 (cField ((X : F2X) ^ (ℓ + 1))) := Algebra.IsIntegral.of_finite _ _
  have hram_eq (Q : Place F2 (cInfField ℓ)) :=
    ramificationIdx_equivOfRingEquiv_of_comm (RingEquiv.refl F2) (cInfEquiv ℓ).symm
      (carlitzInf_eInv_const ℓ) invRatFunc.symm.toRingEquiv (cInfEquiv_symm_algMap ℓ) Q
  have hres_eq (Q : Place F2 (cInfField ℓ)) :=
    restrict_equivOfRingEquiv (RingEquiv.refl F2) (cInfEquiv ℓ).symm (carlitzInf_eInv_const ℓ)
      invRatFunc.symm.toRingEquiv (cInfEquiv_symm_algMap ℓ) carlitzInf_inv_const Q
  by_cases hqX : q = X
  · subst hqX; have hbase_inf : carlitzInfMapBase (adicOfIrreducible hq) = infty F2 := by
      rw [← X_notMem_integers_iff_eq_infty, mem_integers_iff_ord_nonneg, not_le]
      dsimp only [carlitzInfMapBase]; rw [ord_equivOfRingEquiv]
      change (adicOfIrreducible hq).ord (invRatFuncHom RatFunc.X) < 0
      rw [invRatFuncHom_X, ord_inv, ← RatFunc.algebraMap_X, ord_adicOfIrreducible_algebraMap hq,
        multiplicity_self (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hq.ne_zero)]; norm_num
    refine ⟨unram_of_ram_one _ fun Q hQ ↦ ?_, fun Q hQ g _ ↦ ?_⟩
    · have hQ0 : (carlitzInfMapPlace ℓ Q).restrict F2 K2 = infty F2 := by
        rw [hres_eq, hQ, hbase_inf]
      exact (hram_eq Q).symm.trans (((isUnramified_iff _).mp
        (isUnramified_infty_cField_X_pow (ℓ + 1))).2 (carlitzInfMapPlace ℓ Q) hQ0 |>.1)
    · have hQ0 : (carlitzInfMapPlace ℓ Q).restrict F2 K2 = infty F2 := by
        rw [hres_eq, hQ, hbase_inf]
      have hg₀_eq : carlitzInfLiftDecomp ℓ Q g = 1 := by
        rw [← OneMemClass.coe_eq_one, ← Subgroup.mem_bot,
          ← decompositionSubgroup_cField_X_pow_eq_bot (carlitzInfMapPlace ℓ Q) hQ0]
        exact (carlitzInfLiftDecomp ℓ Q g).2
      have hconj1 : cInfConj ℓ g.1 = 1 := congrArg Subtype.val hg₀_eq; apply Units.ext
      have hrevX : (X : F2X).reverse = 1 := by ext (_ | k) <;> simp [reverse]
      simp [cInfGalUnits, hconj1, hrevX]
  · obtain ⟨hq_rev, hndvd_rev⟩ := reverse_irreducible_of_ne_X hq hqX
    have hndvd_pow : ¬ q.reverse ∣ (X : F2X) ^ (ℓ + 1) := fun hd ↦
      hndvd_rev ((eq_of_associated (hq_rev.associated_of_dvd irreducible_X
        (hq_rev.prime.dvd_of_dvd_pow hd))) ▸ dvd_rfl)
    have hbase_rev := carlitzInf_mapBase_rev hq hqX hq_rev
    refine ⟨unram_of_ram_one _ fun Q hQ ↦ ?_, fun Q hQ g hg ↦ ?_⟩
    · have hQ0 : (carlitzInfMapPlace ℓ Q).restrict F2 K2 = adicOfIrreducible hq_rev := by
        rw [hres_eq, hQ, hbase_rev]
      exact (hram_eq Q).symm.trans (((isUnramified_iff _).mp
        (isUnramified_adicOfIrreducible_cField hs hq_rev hndvd_pow)).2
          (carlitzInfMapPlace ℓ Q) hQ0 |>.1)
    · have hQ0 : (carlitzInfMapPlace ℓ Q).restrict F2 K2 = adicOfIrreducible hq_rev := by
        rw [hres_eq, hQ, hbase_rev]
      exact carlitzInf_frob_aux ℓ hq hqX hq_rev hndvd_pow Q hQ0 g hg

end CarlitzInfinity

/-! ### 3. Ray Compositum and Galois Group Identification -/

section RayCompositumGalois

/-- The ray-class Carlitz compositum $E = K(\Lambda_{s'}) \cdot \iota(K(\Lambda_{x^{\ell+1}}))$. -/
noncomputable abbrev rField (s : F2X) (ℓ : ℕ) : IntermediateField K2 Ω2 :=
  cField s ⊔ cInfField ℓ

lemma finiteDimensional_rayCarlitzField {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) :
    FiniteDimensional K2 (rField s ℓ) := by
  let _ := finiteDimensional_cField hs; let _ := finiteDimensional_carlitzInfField ℓ
  exact finiteDimensional_sup (cField s) (cInfField ℓ)

lemma isGalois_rayCarlitzField {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) :
    IsGalois K2 (rField s ℓ) := by
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  let _ := finiteDimensional_carlitzInfField ℓ; let _ := isGalois_carlitzInfField ℓ
  have _ : Normal K2 (rField s ℓ) := normal_sup (E := cField s) (E' := cInfField ℓ)
  have _ : Algebra.IsSeparable K2 (rField s ℓ) :=
    isSeparable_sup (L1 := cField s) (L2 := cInfField ℓ)
  exact ⟨⟩

/-- The product Artin homomorphism $\mathrm{Gal}(E/K) \to \mathrm{RayGroup}(s, \ell)$ on the
ray-class Carlitz compositum $E = K(\Lambda_s) \cdot E_\infty$. -/
@[expose]
noncomputable def rayGalHom {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) :
    (rField s ℓ ≃ₐ[K2] rField s ℓ) →* RayGroup s ℓ :=
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  let _ := finiteDimensional_carlitzInfField ℓ; let _ := isGalois_carlitzInfField ℓ
  let _ : Algebra (cField s) (rField s ℓ) := (inclusion le_sup_left).toAlgebra
  have _ : IsScalarTower K2 (cField s) (rField s ℓ) := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (cInfField ℓ) (rField s ℓ) := (inclusion le_sup_right).toAlgebra
  have _ : IsScalarTower K2 (cInfField ℓ) (rField s ℓ) := IsScalarTower.of_algebraMap_eq' rfl
  MonoidHom.prod ((cGalUnits hs).comp (AlgEquiv.restrictNormalHom (cField s)))
    ((cInfGalUnits ℓ).comp (AlgEquiv.restrictNormalHom (cInfField ℓ)))

lemma rayGalHom_injective {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) :
    Function.Injective (rayGalHom hs ℓ) := by
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  let _ := finiteDimensional_carlitzInfField ℓ; let _ := isGalois_carlitzInfField ℓ
  let _ : Algebra (cField s) (rField s ℓ) := (inclusion le_sup_left).toAlgebra
  have _ : IsScalarTower K2 (cField s) (rField s ℓ) := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (cInfField ℓ) (rField s ℓ) := (inclusion le_sup_right).toAlgebra
  have _ : IsScalarTower K2 (cInfField ℓ) (rField s ℓ) := IsScalarTower.of_algebraMap_eq' rfl
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro σ hσ; rw [MonoidHom.mem_ker] at hσ
  have h1' := congrArg Prod.fst hσ; have h2' := congrArg Prod.snd hσ
  dsimp only [rayGalHom, MonoidHom.prod_apply, MonoidHom.comp_apply,
    AlgEquiv.restrictNormalHom_apply] at h1' h2'
  have hr1 := carlitzGalToUnits_injective hs (h1'.trans (map_one _).symm)
  have hr2 := carlitzInfGalToUnits_injective ℓ (h2'.trans (map_one _).symm)
  rw [Subgroup.mem_bot]; let Efix : IntermediateField K2 (rField s ℓ) :=
    { carrier := {z | σ z = z},
      mul_mem' := fun ha hb ↦ by change σ (_ * _) = _; rw [map_mul, ha, hb], one_mem' := map_one σ,
      add_mem' := fun ha hb ↦ by change σ (_ + _) = _; rw [map_add, ha, hb],
      zero_mem' := map_zero σ, algebraMap_mem' := fun r ↦ σ.commutes r,
      inv_mem' := fun {a} ha ↦ by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  have hsup : (cField s).restrict (le_sup_left : cField s ≤ rField s ℓ) ⊔
      (cInfField ℓ).restrict (le_sup_right : cInfField ℓ ≤ rField s ℓ) = ⊤ := by
    apply lift_injective (rField s ℓ); rw [lift_sup, lift_restrict, lift_restrict, lift_top]
  have hle : (cField s).restrict (le_sup_left : cField s ≤ rField s ℓ) ⊔
      (cInfField ℓ).restrict (le_sup_right : cInfField ℓ ≤ rField s ℓ) ≤ Efix := by
    have hr1' : σ.restrictNormal (cField s) = 1 := hr1
    have hr2' : σ.restrictNormal (cInfField ℓ) = 1 := hr2
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩; have hc := AlgEquiv.restrictNormal_commutes σ (cField s) x
      rw [hr1', AlgEquiv.one_apply] at hc; exact hc.symm
    · rintro _ ⟨y, rfl⟩; have hc := AlgEquiv.restrictNormal_commutes σ (cInfField ℓ) y
      rw [hr2', AlgEquiv.one_apply] at hc; exact hc.symm
  refine AlgEquiv.ext fun z ↦ ?_; rw [hsup] at hle; exact hle trivial

private noncomputable def rayRestrictDecomp {s : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    (Q : Place F2 (rField s ℓ)) (g : Q.integers.decompositionSubgroup K2)
    (L : IntermediateField K2 Ω2) [IsGalois K2 L]
    [Algebra L (rField s ℓ)] [IsScalarTower K2 L (rField s ℓ)]
    [Algebra.IsIntegral L (rField s ℓ)] :
    (Q.restrict F2 L).integers.decompositionSubgroup K2 :=
  let _ := finiteDimensional_rayCarlitzField hs ℓ; let _ := isGalois_rayCarlitzField hs ℓ
  have _ : Algebra.IsIntegral K2 (rField s ℓ) := Algebra.IsIntegral.of_finite _ _
  ⟨g.1.restrictNormal L, by
    rw [← stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
    refine Place.ext (Valuation.ext fun x ↦ ?_)
    rw [valuation_smul]; rcases eq_or_ne x 0 with rfl | hx0
    · simp only [map_zero]
    · set y := ((g⁻¹).1.restrictNormal L) x; have hy0 : y ≠ 0 := by
        simpa [y] using (AlgEquiv.injective ((g⁻¹).1.restrictNormal L)).ne hx0
      have hram : (ramificationIdx L Q : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr (ramificationIdx_pos L Q).ne'
      have hval := valuation_decompositionSubgroup_apply K2 Q g⁻¹ (algebraMap L (rField s ℓ) x)
      have hsymm : algebraMap L (rField s ℓ) y = (g⁻¹).1 (algebraMap L (rField s ℓ) x) :=
        AlgEquiv.restrictNormal_commutes (g⁻¹).1 L x
      have h_inv_eq : (g.1.restrictNormal L).symm x = y := by
        have hinv_hom : (g.1.restrictNormal L)⁻¹ = (g⁻¹).1.restrictNormal L := by
          change (AlgEquiv.restrictNormalHom L g.1)⁻¹ = AlgEquiv.restrictNormalHom L (g⁻¹).1
          rw [← map_inv]; rfl
        exact congrArg (fun τ : L ≃ₐ[K2] L ↦ τ x) hinv_hom
      have hyE : algebraMap L (rField s ℓ) y ≠ 0 := by
        simpa using (algebraMap L (rField s ℓ)).injective.ne hy0
      have hxE : algebraMap L (rField s ℓ) x ≠ 0 := by
        simpa using (algebraMap L (rField s ℓ)).injective.ne hx0
      rw [← hsymm, Q.valuation_eq_exp_neg_ord hyE, Q.valuation_eq_exp_neg_ord hxE,
        WithZero.exp_inj, neg_inj, ord_algebraMap_restrict F2 L Q,
        ord_algebraMap_restrict F2 L Q, mul_eq_mul_left_iff] at hval
      rw [h_inv_eq, (Q.restrict F2 L).valuation_eq_exp_neg_ord hy0,
        (Q.restrict F2 L).valuation_eq_exp_neg_ord hx0, WithZero.exp_inj, neg_inj]
      exact hval.resolve_right hram⟩

private lemma rayRestrictDecomp_frob {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) {n : ℕ}
    (Q : Place F2 (rField s ℓ)) (g : Q.integers.decompositionSubgroup K2)
    (hg_frob : ∀ y : Q.ResidueField, residueAut K2 Q g y = y ^ n)
    (L : IntermediateField K2 Ω2) [IsGalois K2 L]
    [Algebra L (rField s ℓ)] [IsScalarTower K2 L (rField s ℓ)]
    [Algebra.IsIntegral L (rField s ℓ)] (y : (Q.restrict F2 L).ResidueField) :
    residueAut K2 (Q.restrict F2 L) (rayRestrictDecomp hs ℓ Q g L) y = y ^ n := by
  let _ := finiteDimensional_rayCarlitzField hs ℓ; let _ := isGalois_rayCarlitzField hs ℓ
  have _ : Algebra.IsIntegral K2 (rField s ℓ) := Algebra.IsIntegral.of_finite _ _
  apply (algebraMap (Q.restrict F2 L).ResidueField Q.ResidueField).injective
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  rw [map_pow, residueAut_residue, IsLocalRing.ResidueField.algebraMap_residue,
    IsLocalRing.ResidueField.algebraMap_residue]
  have hcomm : IsLocalRing.residue Q.integers
      ⟨algebraMap L (rField s ℓ) ((rayRestrictDecomp hs ℓ Q g L) • x).1,
        (mem_integers_restrict_iff F2 L Q ((rayRestrictDecomp hs ℓ Q g L) • x).1).mp
          ((rayRestrictDecomp hs ℓ Q g L) • x).2⟩ =
      residueAut K2 Q g (IsLocalRing.residue Q.integers ⟨algebraMap L (rField s ℓ) x.1,
          (mem_integers_restrict_iff F2 L Q x.1).mp x.2⟩) := by
    rw [residueAut_residue]; congr 1; apply Subtype.ext
    exact AlgEquiv.restrictNormal_commutes g.1 L x.1
  exact hcomm.trans (hg_frob _)

-- Compositum unramifiedness and simultaneous Frobenius restriction to cField and cInfField
lemma isUnramified_and_frobenius_rayCarlitzField {s q : F2X} (hs : s ≠ 0)
    (ℓ : ℕ) (hq : Irreducible q) (hndvd : ¬ q ∣ s) :
    (adicOfIrreducible hq).IsUnramified (k' := F2) (F' := rField s ℓ) ∧
      ∃ (Q : Place F2 (rField s ℓ)) (g : Q.integers.decompositionSubgroup K2),
        Q.restrict F2 K2 = adicOfIrreducible hq ∧
        (∀ y : Q.ResidueField, residueAut K2 Q g y = y ^ (2 ^ q.natDegree)) ∧
        rayGalHom hs ℓ g.1 = rayClassOf s ℓ q hq.ne_zero (hq.coprime_iff_not_dvd.mpr hndvd) := by
  classical
  let _ := finiteDimensional_cField hs; let _ := isGalois_cField hs
  let _ := finiteDimensional_carlitzInfField ℓ; let _ := isGalois_carlitzInfField ℓ
  let _ := finiteDimensional_rayCarlitzField hs ℓ; let _ := isGalois_rayCarlitzField hs ℓ
  have hK : IsFunctionField F2 K2 := IsFunctionField.ratFunc F2
  have hE : IsFunctionField F2 (rField s ℓ) := hK.finite_extension
  obtain ⟨hunr2, hfrob2⟩ := isUnramified_and_frobenius_carlitzInfField ℓ hq
  have hunr := (isUnramified_sup_iff hK (adicOfIrreducible hq) (cField s)
    (cInfField ℓ)).mpr ⟨isUnramified_adicOfIrreducible_cField hs hq hndvd, hunr2⟩
  obtain ⟨Q, hQ⟩ := restrict_surjective hE (adicOfIrreducible hq)
  let FP := (Q.restrict F2 K2).ResidueField; let FQ := Q.ResidueField
  have _ : Module.Finite F2 FP := (Q.restrict F2 K2).finiteDimensional_residueField hK
  have _ : Module.Finite F2 FQ := Q.finiteDimensional_residueField hE
  have _ : Finite FP := Module.finite_of_finite F2
  have _ : Finite FQ := Module.finite_of_finite F2
  let _ : Fintype FP := Fintype.ofFinite FP; let _ : Fintype FQ := Fintype.ofFinite FQ
  have _ : CharP FQ 2 := charP_of_injective_algebraMap (algebraMap F2 FQ).injective 2
  have _ : ExpChar FQ 2 := ExpChar.prime Nat.prime_two
  have hcard_FP : Fintype.card FP = 2 ^ q.natDegree := by
    change restrict F2 K2 Q = _ at hQ
    rw [Module.card_eq_pow_finrank (K := F2) (V := FP), ZMod.card,
      ← degree_eq_finrank, hQ, degree_adicOfIrreducible hq]
  let φ_qHom : FQ →ₐ[FP] FQ :=
    { toFun := fun y ↦ y ^ (2 ^ q.natDegree), map_one' := one_pow _,
      map_mul' := fun a b ↦ mul_pow a b _, map_zero' := zero_pow (by positivity),
      map_add' := fun a b ↦ add_pow_expChar_pow a b 2 q.natDegree, commutes' := fun c ↦ by
        change (algebraMap FP FQ c) ^ (2 ^ q.natDegree) = algebraMap FP FQ c
        rw [← map_pow, ← hcard_FP, FiniteField.pow_card] }
  let φ_q : FQ ≃ₐ[FP] FQ :=
    AlgEquiv.ofBijective φ_qHom (Finite.injective_iff_bijective.mp φ_qHom.injective)
  obtain ⟨g, hg⟩ := residueAut_surjective K2 Q φ_q
  have hg_frob : ∀ y : FQ, residueAut K2 Q g y = y ^ (2 ^ q.natDegree) := fun y ↦ by rw [hg]; rfl
  let _ : Algebra (cField s) (rField s ℓ) := (inclusion le_sup_left).toAlgebra
  have _ : IsScalarTower K2 (cField s) (rField s ℓ) := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.IsIntegral (cField s) (rField s ℓ) := Algebra.IsIntegral.tower_top (R := K2)
  let _ : Algebra (cInfField ℓ) (rField s ℓ) := (inclusion le_sup_right).toAlgebra
  have _ : IsScalarTower K2 (cInfField ℓ) (rField s ℓ) := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.IsIntegral (cInfField ℓ) (rField s ℓ) := Algebra.IsIntegral.tower_top (R := K2)
  let Q₁ := Q.restrict F2 (cField s)
  have hQ₁ : Q₁.restrict F2 K2 = adicOfIrreducible hq := by rw [Q.restrict_restrict]; exact hQ
  let Q₂ := Q.restrict F2 (cInfField ℓ)
  have hQ₂ : Q₂.restrict F2 K2 = adicOfIrreducible hq := by rw [Q.restrict_restrict]; exact hQ
  refine ⟨hunr, Q, g, hQ, hg_frob, ?_⟩
  dsimp only [rayGalHom, MonoidHom.prod_apply, MonoidHom.comp_apply,
    AlgEquiv.restrictNormalHom_apply]
  ext
  · exact congrArg Units.val (carlitzGalToUnits_eq_of_residueAut_frob hs hq hndvd Q₁ hQ₁
      (rayRestrictDecomp hs ℓ Q g (cField s))
      (rayRestrictDecomp_frob hs ℓ Q g hg_frob (cField s)))
  · exact congrArg Units.val (hfrob2 Q₂ hQ₂
      (rayRestrictDecomp hs ℓ Q g (cInfField ℓ))
      (rayRestrictDecomp_frob hs ℓ Q g hg_frob (cInfField ℓ)))

end RayCompositumGalois

end Papers.arxiv_2510_27573
