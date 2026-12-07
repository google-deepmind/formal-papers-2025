module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, "Computing the Elementary
   Symmetric Polynomials in Positive Characteristics", arXiv:2509.05009v3,
   https://arxiv.org/abs/2509.05009v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05009.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

/-!
# The Symmetric Model and Reduction from Border Depth-Three Formulas

Formalization of the structural results of Section 3 of Ian Orzel, *"Computing the Elementary
Symmetric Polynomials in Positive Characteristics"* (`arXiv:2509.05009v3`):

* Lemma 3.1 (`lem:powers_free`, `powers_free` and `powers_free_border`): adding `q^d` for a
  linear form `q` preserves `Sym` and `overline{Sym}` when `z^d + 1` splits over `F`.
* Claim 3.2 (`clm:char_two_deg_two`, `char_two_deg_two_in_sym`): in characteristic 2, every
  homogeneous quadratic polynomial is `e_2^m(L)` with `e_1^m(L) = 0`.
* Claim 3.3 (`clm:char_two_esp_to_reduc`, `char_two_deg_three_in_sym_iff`) and Corollary 3.4
  (`cor:esp_sums_to_reduce`, `char_two_deg_three_in_sum_sym_iff`): characterization of
  degree-3 polynomials in `Sym` and `Σ^[k] Sym` in characteristic 2.
* Claim 3.7 (`clm:esr_to_reduce`, `pos_char_sym_to_reducibles`): in any positive characteristic
  `p`, every polynomial in `Sym_{p+1}` is a sum of `p - 1` reducible degree-`(p + 1)` polynomials
  and `(p + 1)`-th powers of linear forms.
* Lemma 3.10 (`border_shift_linear_factor`) and Theorem 3.9 (`thm:depth_three_to_sym`,
  `border_depth_three_to_border_sum_sym`): every homogeneous degree-`d` polynomial in
  `overline{Σ^[k] Π Σ}` belongs to `overline{Σ^[k] Sym}`.
-/

public section

namespace Papers.arxiv_2509_05009

open MvPolynomial

/-! ### Lemma 3.1 (`lem:powers_free`) -/

section PowersFree

/-- If `z^d + 1 = ∏_{i : Fin d} (z - ω_i)` in `F[z]` (`d ≥ 1`), then `e_d^d(-ω) = 1` and
`e_k^d(-ω) = 0` for `1 ≤ k < d`. -/
private theorem esymm_neg_roots_pow_add_one {F : Type*} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (ω : Fin d → F)
    (hsplit : Polynomial.X ^ d + 1 = ∏ i : Fin d, (Polynomial.X - Polynomial.C (ω i))) :
    (Finset.univ.val.map fun i ↦ -ω i).esymm d = 1 ∧
      ∀ k : ℕ, 1 ≤ k → k < d → (Finset.univ.val.map fun i ↦ -ω i).esymm k = 0 := by
  have hprod : ∏ i : Fin d, (Polynomial.X - Polynomial.C (ω i)) =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C ((Finset.univ.val.map fun i ↦ -ω i).esymm k) * Polynomial.X ^ (d - k) := by
    have h1 := prod_X_add_C_eq_esymm (fun i : Fin d ↦ -ω i)
    rw [Fintype.card_fin] at h1
    simpa [sub_eq_add_neg, map_neg] using h1
  rw [hprod] at hsplit
  have hcoeff : ∀ k ≤ d,
      (Finset.univ.val.map fun i ↦ -ω i).esymm k =
        (Polynomial.X ^ d + 1 : Polynomial F).coeff (d - k) := by
    intro k hk
    rw [hsplit]
    have hsum : (∑ x ∈ Finset.range (d + 1),
        Polynomial.C ((Finset.univ.val.map fun i ↦ -ω i).esymm x) * Polynomial.X ^ (d - x)).coeff
        (d - k) = ∑ x ∈ Finset.range (d + 1),
          (Polynomial.C ((Finset.univ.val.map fun i ↦ -ω i).esymm x) * Polynomial.X ^ (d - x)).coeff
          (d - k) := map_sum (Polynomial.lcoeff F (d - k)) _ _
    rw [hsum, Finset.sum_eq_single k]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j hj hjk
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : d - j ≠ d - k := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  refine ⟨?_, fun k hk1 hkd ↦ ?_⟩
  · rw [hcoeff d le_rfl, Nat.sub_self, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    simp [show 0 ≠ d by omega]
  · rw [hcoeff k hkd.le, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    simp [show d - k ≠ d by omega, show d - k ≠ 0 by omega]

/-- Over an algebraically closed field, for `1 ≤ d`, `z^d + 1` splits into `d` linear factors. -/
theorem exists_roots_X_pow_add_one_of_pos {F : Type*} [Field F] [IsAlgClosed F] {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ ω : Fin d → F, Polynomial.X ^ d + 1 = ∏ i : Fin d, (Polynomial.X - Polynomial.C (ω i)) := by
  have hmonic : (Polynomial.X ^ d + 1 : Polynomial F).Monic := by
    refine (Polynomial.monic_X_pow d).add_of_left ?_
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]
    exact_mod_cast hd
  have hnatdeg : (Polynomial.X ^ d + 1 : Polynomial F).natDegree = d := by
    have hlt : (1 : Polynomial F).degree < (Polynomial.X ^ d : Polynomial F).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact_mod_cast hd
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  have hsplits := IsAlgClosed.splits (Polynomial.X ^ d + 1 : Polynomial F)
  have hprod := hsplits.eq_prod_roots_of_monic hmonic
  have hcard : (Polynomial.X ^ d + 1 : Polynomial F).roots.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hnatdeg]
  let l := (Polynomial.X ^ d + 1 : Polynomial F).roots.toList
  have hl_len : l.length = d := by simp [l, hcard]
  refine ⟨fun i ↦ l.get (i.cast hl_len.symm), ?_⟩
  rw [hprod]
  have hms : (Polynomial.X ^ d + 1 : Polynomial F).roots =
      (Finset.univ : Finset (Fin d)).val.map fun i ↦ l.get (i.cast hl_len.symm) := by
    conv_lhs => rw [← Multiset.coe_toList (Polynomial.X ^ d + 1 : Polynomial F).roots]
    change (l : Multiset F) = _
    have hlist : l = List.ofFn (fun i : Fin d ↦ l.get (i.cast hl_len.symm)) :=
      List.ext_get (by simp [hl_len]) (fun i h1 h2 ↦ by simp)
    conv_lhs => rw [hlist]
    rw [← Fin.univ_val_map]
  rw [hms, Multiset.map_map]
  simp [Finset.prod_eq_multiset_prod]

/-- **Lemma 3.1** (`lem:powers_free`, `main.tex`, L730–747, exact setting):
if `1 ≤ d`, `z^d + 1` splits into linear factors over `F`, `f ∈ Sym_d`, and `q` is a linear form,
then `f + q^d ∈ Sym_d`. -/
theorem powers_free {F : Type*} [CommRing F] {n d : ℕ} (hd : 1 ≤ d)
    (ω : Fin d → F)
    (hsplit : Polynomial.X ^ d + 1 = ∏ i : Fin d, (Polynomial.X - Polynomial.C (ω i)))
    {f q : MvPolynomial (Fin n) F} (hf : InSym d f) (hq : IsLinearForm q) :
    InSym d (f + q ^ d) := by
  obtain ⟨hω_d, hω_mid⟩ := esymm_neg_roots_pow_add_one hd ω hsplit
  obtain ⟨m, L, hL, rfl⟩ := hf
  refine ⟨m + d, Fin.append L fun i ↦ C (-ω i) * q, fun j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [Fin.append_left] using hL i
    · simpa [Fin.append_right] using hq.C_mul (-ω i)
  · rw [aeval_esymm_append]
    have hq_esymm : ∀ k : ℕ,
        aeval (fun i : Fin d ↦ C (-ω i) * q) (esymm (Fin d) F k) =
          C ((Finset.univ.val.map fun i ↦ -ω i).esymm k) * q ^ k := by
      intro k
      rw [aeval_esymm_eq_multiset_esymm]
      have hmap : (Finset.univ : Finset (Fin d)).val.map (fun i ↦ C (-ω i) * q) =
          ((Finset.univ : Finset (Fin d)).val.map fun i ↦ C (-ω i)).map (q • ·) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun i _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [smul_eq_mul, mul_comm]
      rw [hmap, ← Multiset.pow_smul_esymm]
      simp only [smul_eq_mul, mul_comm (q ^ k)]
      congr 1
      have hC : ((Finset.univ : Finset (Fin d)).val.map fun i ↦
            (C (-ω i) : MvPolynomial (Fin n) F)).esymm k =
          C ((Finset.univ.val.map fun i ↦ -ω i).esymm k) := by
        simp only [Finset.esymm_map_val, map_sum, map_prod]
      exact hC
    simp_rw [hq_esymm]
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [Finset.sum_range_succ]
    have hrange : Finset.range d = Finset.range (d' + 1) := by rw [hd']
    rw [hrange, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range d',
        aeval L (esymm (Fin m) F (k + 1)) *
          (C ((Finset.univ.val.map fun i ↦ -ω i).esymm (d - (k + 1))) *
            q ^ (d - (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k < d' := Finset.mem_range.mp hk
      rw [hω_mid (d - (k + 1)) (by omega) (by omega), map_zero, zero_mul, mul_zero]
    rw [hmid, zero_add]
    simp only [Nat.sub_self, Multiset.esymm_zero, map_one, pow_zero, mul_one, esymm_zero,
      one_mul, Nat.sub_zero, hω_d]
    rw [add_comm]

private theorem eval₂_X_pow_injective {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (Polynomial.eval₂RingHom (Polynomial.C : F →+* Polynomial F)
      (Polynomial.X ^ d)) := by
  let φ : Polynomial F →+* Polynomial F :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d)
  intro p q hpq
  ext k
  have hcoeff : ∀ r : Polynomial F, (φ r).coeff (d * k) = r.coeff k := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial j a =>
      have hev : φ (Polynomial.monomial j a) = Polynomial.C a * Polynomial.X ^ (d * j) := by
        simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul, mul_comm]
      rw [hev, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
      have hiff : d * j = d * k ↔ j = k := mul_right_inj' (by omega)
      by_cases h : j = k
      · subst h; simp
      · have hne : d * j ≠ d * k := mt hiff.mp h
        simp [Ne.symm h, Ne.symm hne]
  have := congrArg (fun r : Polynomial F ↦ r.coeff (d * k)) hpq
  rwa [hcoeff p, hcoeff q] at this

/-- Field endomorphism of `RatFunc F` substituting `X ↦ X ^ d` (for `1 ≤ d`). -/
private noncomputable def ratFuncSubstPow {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) :
    RatFunc F →+* RatFunc F :=
  RatFunc.mapRingHom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval₂_X_pow_injective hd))

private theorem ratFuncSubstPow_algebraMap_F {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) (a : F) :
    ratFuncSubstPow hd (algebraMap F (RatFunc F) a) = algebraMap F (RatFunc F) a := by
  have h1 : algebraMap F (RatFunc F) a = algebraMap (Polynomial F) (RatFunc F) (Polynomial.C a) :=
    rfl
  rw [h1]
  have h2 := RatFunc.map_apply_div (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval₂_X_pow_injective hd))
    (Polynomial.C a) 1
  simpa [ratFuncSubstPow, RatFunc.coe_mapRingHom_eq_coe_map] using h2

private theorem ratFuncSubstPow_X {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d) :
    ratFuncSubstPow hd (RatFunc.X : RatFunc F) = RatFunc.X ^ d := by
  have h1 : (RatFunc.X : RatFunc F) = algebraMap (Polynomial F) (RatFunc F) Polynomial.X :=
    (RatFunc.algebraMap_X).symm
  rw [h1]
  have h2 := RatFunc.map_apply_div
    (Polynomial.eval₂RingHom (Polynomial.C : F →+* Polynomial F) (Polynomial.X ^ d))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval₂_X_pow_injective hd))
    (Polynomial.X : Polynomial F) 1
  simpa [ratFuncSubstPow, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.algebraMap_X] using h2

private theorem ratFuncSubstPow_algebraMap_poly {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d)
    (g : Polynomial F) :
    ratFuncSubstPow hd (algebraMap (Polynomial F) (RatFunc F) g) =
      algebraMap (Polynomial F) (RatFunc F)
        (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d) g) := by
  have h2 := RatFunc.map_apply_div (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval₂_X_pow_injective hd)) g 1
  simpa [ratFuncSubstPow, RatFunc.coe_mapRingHom_eq_coe_map] using h2

/-- **Lemma 3.1** (`lem:powers_free`, `main.tex`, L730–747, border setting):
if `1 ≤ d`, `z^d + 1` splits into linear factors over `F`, `f ∈ overline{Sym}_d`, and `q` is
linear, then `f + q^d ∈ overline{Sym}_d`. -/
theorem powers_free_border {F : Type*} [Field F] {n d : ℕ} (hd : 1 ≤ d)
    (ω : Fin d → F)
    (hsplit : Polynomial.X ^ d + 1 = ∏ i : Fin d, (Polynomial.X - Polynomial.C (ω i)))
    {f q : MvPolynomial (Fin n) F} (hf : InBorderSym d f) (hq : IsLinearForm q) :
    InBorderSym d (f + q ^ d) := by
  obtain ⟨P, ⟨m, L, hL, hLP⟩, N, Q, hP⟩ := hf
  -- Substitute `ε ↦ ε^d` in `P` to make the leading exponent `d * N` divisible by `d`.
  let σ : RatFunc F →+* RatFunc F := ratFuncSubstPow hd
  let P' : MvPolynomial (Fin n) (RatFunc F) := MvPolynomial.map σ P
  have hP'_sym : InSym d P' := by
    refine ⟨m, fun i ↦ MvPolynomial.map σ (L i), fun i ↦ (hL i).map σ, ?_⟩
    simp only [P', ← hLP, esymm, map_sum, map_prod, aeval_X]
  -- Lift `ω` to `RatFunc F` and apply exact `powers_free` with `ε^N * q`.
  let ω' : Fin d → RatFunc F := fun i ↦ algebraMap F (RatFunc F) (ω i)
  have hsplit' : Polynomial.X ^ d + 1 =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (ω' i)) := by
    have hmap := congrArg (Polynomial.map (algebraMap F (RatFunc F))) hsplit
    simpa [ω', Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hmap
  let q' : MvPolynomial (Fin n) (RatFunc F) :=
    C (RatFunc.X ^ N) * MvPolynomial.map (algebraMap F (RatFunc F)) q
  have hq' : IsLinearForm q' :=
    (hq.map (algebraMap F (RatFunc F))).C_mul (RatFunc.X ^ N)
  have hsym_add := powers_free hd ω' hsplit' hP'_sym hq'
  refine ⟨P' + q' ^ d, hsym_add, d * N,
    C (Polynomial.X ^ (d - 1)) *
      MvPolynomial.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d)) Q, ?_⟩
  -- Compute `P' + q' ^ d` explicitly.
  have hmap_σ_f : MvPolynomial.map σ (MvPolynomial.map (algebraMap F (RatFunc F)) f) =
      MvPolynomial.map (algebraMap F (RatFunc F)) f := by
    have hhom : σ.comp (algebraMap F (RatFunc F)) = algebraMap F (RatFunc F) :=
      RingHom.ext fun a ↦ ratFuncSubstPow_algebraMap_F hd a
    rw [MvPolynomial.map_map, hhom]
  have hmap_σ_Q : MvPolynomial.map σ (MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) Q) =
      MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F))
        (MvPolynomial.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d)) Q) := by
    have hhom : σ.comp (algebraMap (Polynomial F) (RatFunc F)) =
        (algebraMap (Polynomial F) (RatFunc F)).comp
          (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d)) :=
      RingHom.ext fun g ↦ ratFuncSubstPow_algebraMap_poly hd g
    rw [MvPolynomial.map_map, MvPolynomial.map_map, hhom]
  have hP'_eq : P' = C (RatFunc.X ^ (d * N)) * MvPolynomial.map (algebraMap F (RatFunc F)) f +
      C (RatFunc.X ^ (d * (N + 1))) *
        MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F))
          (MvPolynomial.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d)) Q) := by
    simp only [P', hP, map_add, map_mul, map_C, map_pow, σ, ratFuncSubstPow_X, ← pow_mul,
      hmap_σ_f, hmap_σ_Q]
  have hq'_pow : q' ^ d =
      C (RatFunc.X ^ (d * N)) * MvPolynomial.map (algebraMap F (RatFunc F)) (q ^ d) := by
    simp only [q', mul_pow, ← map_pow, ← pow_mul, mul_comm N d]
  rw [hP'_eq, hq'_pow, map_add]
  have hexp : (C (RatFunc.X ^ (d * (N + 1))) : MvPolynomial (Fin n) (RatFunc F)) =
      C (RatFunc.X ^ (d * N + 1)) *
        MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) (C (Polynomial.X ^ (d - 1))) := by
    rw [map_C, ← map_mul, map_pow (algebraMap (Polynomial F) (RatFunc F)),
      RatFunc.algebraMap_X, ← pow_add]
    congr 2
    have hmul : d * (N + 1) = d * N + d := Nat.mul_succ d N
    omega
  rw [map_mul, ← mul_assoc, ← hexp]
  ring

end PowersFree

/-! ### Section 3.1: Characteristic Two (`clm:char_two_deg_two`, `clm:char_two_esp_to_reduc`,
`cor:esp_sums_to_reduce`) -/

section CharTwo

private theorem multiset_esymm_one {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.esymm 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact Multiset.esymm_of_card_lt (by simp)
  | cons a s ih =>
    rw [Multiset.esymm_cons, Multiset.esymm_zero, ih, Multiset.sum_cons, mul_one, add_comm]

/-- Core characteristic-2 identity: `e_1^7(u, u, u, v, v, v, u + v) = 0` and
`e_2^7(u, u, u, v, v, v, u + v) = u * v` in any commutative ring of characteristic 2. -/
private theorem char_two_seven_tuple {R : Type*} [CommRing R] [CharP R 2] (u v : R) :
    let t : Fin 7 → R := ![u, u, u, v, v, v, u + v]
    (Finset.univ.val.map t).esymm 1 = 0 ∧ (Finset.univ.val.map t).esymm 2 = u * v := by
  intro t
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hms : (Finset.univ : Finset (Fin 7)).val.map t =
      (u ::ₘ u ::ₘ u ::ₘ v ::ₘ v ::ₘ v ::ₘ {u + v}) := by
    have hu : (Finset.univ : Finset (Fin 7)).val =
        (0 : Fin 7) ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ {6} := by decide
    rw [hu]
    simp [t]
  rw [hms]
  constructor
  · simp only [multiset_esymm_one, Multiset.sum_cons, Multiset.sum_singleton]
    have hcalc : u + (u + (u + (v + (v + (v + (u + v)))))) =
        2 * (2 * u + 2 * v) := by ring
    rw [hcalc, h2, zero_mul]
  · have hlt : ({u + v} : Multiset R).card < 2 := by simp
    simp only [Multiset.esymm_cons, multiset_esymm_one, Multiset.sum_cons,
      Multiset.sum_singleton, Multiset.esymm_of_card_lt hlt]
    have hcalc : 0 + v * (u + v) + v * (v + (u + v)) + v * (v + (v + (u + v))) +
        u * (v + (v + (v + (u + v)))) + u * (u + (v + (v + (v + (u + v))))) +
        u * (u + (u + (v + (v + (v + (u + v)))))) =
        u * v + 2 * (3 * u ^ 2 + 3 * v ^ 2 + 7 * u * v) := by ring
    rw [hcalc, h2, zero_mul, add_zero]

/-- **Claim 3.2** (`clm:char_two_deg_two`, `main.tex`, L767–778):
in characteristic 2, for every homogeneous degree-2 polynomial `f ∈ F[x₁,…,xₙ]`, there exist
linear forms `L₁,…,L_m` such that `e_2^m(L) = f` and `e_1^m(L) = 0`. -/
theorem char_two_deg_two_in_sym {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous 2) :
    ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin n) F),
      (∀ i, IsLinearForm (L i)) ∧
      aeval L (esymm (Fin m) F 2) = f ∧
      aeval L (esymm (Fin m) F 1) = 0 := by
  classical
  have : CharP (MvPolynomial (Fin n) F) 2 :=
    ⟨fun k ↦ by
      rw [← map_natCast C, map_eq_zero_iff C (C_injective (Fin n) F), CharP.cast_eq_zero_iff F 2]⟩
  -- First, any single degree-2 monomial `monomial d a` (`d.degree = 2`) has such a 7-tuple.
  have hmono : ∀ (d : Fin n →₀ ℕ) (a : F), d.degree = 2 →
      ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin n) F),
        (∀ i, IsLinearForm (L i)) ∧
        aeval L (esymm (Fin m) F 2) = monomial d a ∧
        aeval L (esymm (Fin m) F 1) = 0 := by
    intro d a hd
    -- Extract two (not necessarily distinct) indices `i, j` with `d = single i 1 + single j 1`.
    have hex_i : ∃ i : Fin n, 1 ≤ d i := by
      by_contra hall; push Not at hall
      have hd0 : d = 0 := by
        ext i; have := hall i; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      rw [hd0, map_zero] at hd; omega
    obtain ⟨i, hi⟩ := hex_i
    let d' : Fin n →₀ ℕ := d - Finsupp.single i 1
    have hd'_deg : d'.degree = 1 := by
      have hadd : d' + Finsupp.single i 1 = d := by
        ext k
        simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hdeg := congrArg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single, hd] at hdeg
      omega
    have hex_j : ∃ j : Fin n, 1 ≤ d' j := by
      by_contra hall; push Not at hall
      have hd0 : d' = 0 := by
        ext k; have := hall k; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      rw [hd0, map_zero] at hd'_deg; omega
    obtain ⟨j, hj⟩ := hex_j
    have hd_eq : d = Finsupp.single i 1 + Finsupp.single j 1 := by
      have hd'_eq : d' = Finsupp.single j 1 := by
        have hle : Finsupp.single j 1 ≤ d' := by
          intro k
          simp only [Finsupp.single_apply]
          split_ifs with h
          · subst h; exact hj
          · exact Nat.zero_le _
        have hsub : d' - Finsupp.single j 1 = 0 := by
          let rem : Fin n →₀ ℕ := d' - Finsupp.single j 1
          have hdeg0 : rem.degree = 0 := by
            have hadd : rem + Finsupp.single j 1 = d' := tsub_add_cancel_of_le hle
            have := congrArg Finsupp.degree hadd
            rw [map_add, Finsupp.degree_single, hd'_deg] at this
            omega
          change rem = 0
          ext k
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          by_contra hne
          have hmem : k ∈ rem.support := Finsupp.mem_support_iff.mpr hne
          have hge : 1 ≤ rem.degree := by
            rw [Finsupp.degree_apply]
            have : rem k ≤ ∑ r ∈ rem.support, rem r :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
            omega
          omega
        exact (tsub_add_cancel_of_le hle).symm.trans (by rw [hsub, zero_add])
      ext k
      have h1 : d' + Finsupp.single i 1 = d := by
        ext r
        simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      rw [← h1, hd'_eq, add_comm]
    let u : MvPolynomial (Fin n) F := C a * X i
    let v : MvPolynomial (Fin n) F := X j
    have hu : IsLinearForm u := (isLinearForm_X (F := F) i).C_mul a
    have hv : IsLinearForm v := isHomogeneous_X F j
    let L : Fin 7 → MvPolynomial (Fin n) F := ![u, u, u, v, v, v, u + v]
    have h7 := char_two_seven_tuple u v
    refine ⟨7, L, fun k ↦ ?_, ?_, ?_⟩
    · fin_cases k <;> simp [L, hu, hv, hu.add hv]
    · rw [aeval_esymm_eq_multiset_esymm, h7.2, hd_eq]
      simp only [u, v, X, C_mul_monomial, monomial_mul_monomial, mul_one]
    · rw [aeval_esymm_eq_multiset_esymm, h7.1]
  -- Closure under finite sums by concatenating tuples with `e_1 = 0`.
  have hadd : ∀ {f₁ f₂ : MvPolynomial (Fin n) F},
      (∃ (m₁ : ℕ) (L₁ : Fin m₁ → MvPolynomial (Fin n) F),
        (∀ i, IsLinearForm (L₁ i)) ∧ aeval L₁ (esymm (Fin m₁) F 2) = f₁ ∧
          aeval L₁ (esymm (Fin m₁) F 1) = 0) →
      (∃ (m₂ : ℕ) (L₂ : Fin m₂ → MvPolynomial (Fin n) F),
        (∀ i, IsLinearForm (L₂ i)) ∧ aeval L₂ (esymm (Fin m₂) F 2) = f₂ ∧
          aeval L₂ (esymm (Fin m₂) F 1) = 0) →
      ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin n) F),
        (∀ i, IsLinearForm (L i)) ∧ aeval L (esymm (Fin m) F 2) = f₁ + f₂ ∧
          aeval L (esymm (Fin m) F 1) = 0 := by
    rintro f₁ f₂ ⟨m₁, L₁, hL₁, he2₁, he1₁⟩ ⟨m₂, L₂, hL₂, he2₂, he1₂⟩
    refine ⟨m₁ + m₂, Fin.append L₁ L₂, fun k ↦ Fin.addCases
      (fun i ↦ by simpa [Fin.append_left] using hL₁ i)
      (fun i ↦ by simpa [Fin.append_right] using hL₂ i) k, ?_, ?_⟩
    · rw [aeval_esymm_append, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub, esymm_zero, map_one, one_mul, mul_one,
        he2₁, he1₁, he2₂, he1₂, mul_zero, add_zero]
      ring
    · rw [aeval_esymm_append, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_self, Nat.sub_zero, esymm_zero, map_one, one_mul, mul_one, he1₁, he1₂,
        add_zero]
  -- Induct over `f.support` via `f.as_sum`.
  rw [f.as_sum]
  have hsupp : ∀ d ∈ f.support, d.degree = 2 := fun d hd ↦ by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hd)
  revert hsupp
  induction f.support using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, Fin.elim0, fun i ↦ i.elim0,
      by rw [aeval_esymm_eq_multiset_esymm]; exact Multiset.esymm_of_card_lt (by simp),
      by rw [aeval_esymm_eq_multiset_esymm]; exact Multiset.esymm_of_card_lt (by simp)⟩
  | insert d s hds ih =>
    intro hsupp
    rw [Finset.sum_insert hds]
    exact hadd (hmono d (f.coeff d) (hsupp d (Finset.mem_insert_self d s)))
      (ih fun d' hd' ↦ hsupp d' (Finset.mem_insert_of_mem hd'))

/-- Characteristic-2 Newton identity for `e_3^m(L)` (`main.tex`, L795–798):
`e_3^m(L) = e_2^m(L) * e_1^m(L) + (e_1^m(L))^3 + ∑ i, (L i)^3`. -/
private theorem char_two_aeval_esymm_three {F : Type*} [CommRing F] [CharP F 2] {n m : ℕ}
    (L : Fin m → MvPolynomial (Fin n) F) :
    aeval L (esymm (Fin m) F 3) =
      aeval L (esymm (Fin m) F 2) * aeval L (esymm (Fin m) F 1) +
        (aeval L (esymm (Fin m) F 1)) ^ 3 + ∑ i : Fin m, (L i) ^ 3 := by
  have : CharP (MvPolynomial (Fin n) F) 2 :=
    ⟨fun k ↦ by
      rw [← map_natCast C, map_eq_zero_iff C (C_injective (Fin n) F), CharP.cast_eq_zero_iff F 2]⟩
  have h2 : (2 : MvPolynomial (Fin n) F) = 0 := CharP.cast_eq_zero _ 2
  have hneg : (-1 : MvPolynomial (Fin n) F) = 1 := by
    have : (-1 : MvPolynomial (Fin n) F) + 2 = 1 := by ring
    rw [h2, add_zero] at this
    exact this
  have hnewt := congrArg (aeval L) (mul_esymm_eq_newton_sum (σ := Fin m) (R := F) 3)
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc] at hnewt
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, map_mul, map_add,
    map_natCast, map_pow, map_neg, map_one, hneg, one_pow, one_mul] at hnewt
  have h3 : ((3 : ℕ) : MvPolynomial (Fin n) F) = 1 := by
    have : ((3 : ℕ) : MvPolynomial (Fin n) F) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  rw [h3, one_mul] at hnewt
  have hp1 : aeval L (psum (Fin m) F 1) = aeval L (esymm (Fin m) F 1) := by
    simp [psum, esymm_one]
  have hp2 : aeval L (psum (Fin m) F 2) = (aeval L (esymm (Fin m) F 1)) ^ 2 := by
    simp only [psum, esymm_one, map_sum, map_pow, aeval_X]
    rw [sum_pow_char (R := MvPolynomial (Fin n) F) (p := 2)]
  have hp3 : aeval L (psum (Fin m) F 3) = ∑ i : Fin m, (L i) ^ 3 := by
    simp [psum]
  rw [hp1, hp2, hp3] at hnewt
  rw [hnewt]
  simp only [Nat.reduceSub, Nat.sub_self, esymm_zero, map_one, one_mul]
  ring

/-- **Claim 3.3** (`clm:char_two_esp_to_reduc`, `main.tex`, L785–809):
in characteristic 2 (assuming `z^3 + 1` splits in `F`, e.g. `IsAlgClosed F`), a homogeneous
degree-3 polynomial `f` belongs to `Sym_3` if and only if `f = g + ∑ j, (q j)^3` for a reducible
homogeneous degree-3 polynomial `g` and linear forms `q₁,…,q_k`. -/
theorem char_two_deg_three_in_sym_iff {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (ω : Fin 3 → F)
    (hsplit : Polynomial.X ^ 3 + 1 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ω i)))
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous 3) :
    InSym 3 f ↔
      ∃ (g : MvPolynomial (Fin n) F) (k : ℕ) (q : Fin k → MvPolynomial (Fin n) F),
        IsReducibleHomogeneous 3 g ∧ (∀ j, IsLinearForm (q j)) ∧
          f = g + ∑ j : Fin k, (q j) ^ 3 := by
  have : CharP (MvPolynomial (Fin n) F) 2 :=
    ⟨fun k ↦ by
      rw [← map_natCast C, map_eq_zero_iff C (C_injective (Fin n) F), CharP.cast_eq_zero_iff F 2]⟩
  have h2 : (2 : MvPolynomial (Fin n) F) = 0 := CharP.cast_eq_zero _ 2
  constructor
  · rintro ⟨m, L, hL, rfl⟩
    have hnewt := char_two_aeval_esymm_three L
    have he2_hom : (aeval L (esymm (Fin m) F 2)).IsHomogeneous 2 := by
      rw [esymm, map_sum]
      refine IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
      rw [map_prod]
      have hcard := (Finset.mem_powersetCard.mp ht).2
      simpa [hcard] using IsHomogeneous.prod t (fun i ↦ L i) (fun _ ↦ 1) (fun i _ ↦ hL i)
    have he1_hom : (aeval L (esymm (Fin m) F 1)).IsHomogeneous 1 := by
      rw [esymm_one, map_sum]
      exact IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (hL i).isHomogeneous
    refine ⟨aeval L (esymm (Fin m) F 2) * aeval L (esymm (Fin m) F 1), m + 1,
      Fin.cons (aeval L (esymm (Fin m) F 1)) L,
      ⟨2, 1, by omega, by omega, rfl, _, _, he2_hom, he1_hom, rfl⟩,
      fun j ↦ Fin.cases he1_hom hL j, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hnewt]
    ring
  · rintro ⟨g, k, q, ⟨d₁, d₂, hd₁, hd₂, hd12, g₁, g₂, hg₁, hg₂, rfl⟩, hq, rfl⟩
    -- Since `d₁, d₂ ≥ 1` and `d₁ + d₂ = 3`, one factor has degree 2 and the other has degree 1.
    have hswap : ∃ (h₂ h₁ : MvPolynomial (Fin n) F),
        h₂.IsHomogeneous 2 ∧ h₁.IsHomogeneous 1 ∧ g₁ * g₂ = h₂ * h₁ := by
      by_cases h1 : d₁ = 2
      · have h2' : d₂ = 1 := by omega
        exact ⟨g₁, g₂, h1 ▸ hg₁, h2' ▸ hg₂, rfl⟩
      · have h1' : d₁ = 1 := by omega
        have h2' : d₂ = 2 := by omega
        exact ⟨g₂, g₁, h2' ▸ hg₂, h1' ▸ hg₁, mul_comm g₁ g₂⟩
    obtain ⟨h₂, h₁, hh₂, hh₁, hmul_eq⟩ := hswap
    rw [hmul_eq]
    obtain ⟨m, L, hL, hLe2, hLe1⟩ := char_two_deg_two_in_sym hh₂
    -- Form `L' = Fin.cons h₁ L`: `e_1(L') = h₁`, `e_2(L') = h₂`, so
    -- `e_3(L') = h₂ * h₁ + ∑ (L i)^3`.
    let L' : Fin (m + 1) → MvPolynomial (Fin n) F := Fin.cons h₁ L
    have hL'_lin : ∀ i, IsLinearForm (L' i) := fun i ↦ Fin.cases hh₁ hL i
    have hL'_e1 : aeval L' (esymm (Fin (m + 1)) F 1) = h₁ := by
      rw [esymm_one, map_sum, Fin.sum_univ_succ]
      simp only [L', Fin.cons_zero, Fin.cons_succ, aeval_X]
      have hsumL : ∑ i : Fin m, L i = 0 := by simpa [esymm_one] using hLe1
      rw [hsumL, add_zero]
    have hL'_e2 : aeval L' (esymm (Fin (m + 1)) F 2) = h₂ := by
      have happ : aeval L' (esymm (Fin (m + 1)) F 2) =
          aeval (Fin.append (fun _ : Fin 1 ↦ h₁) L) (esymm (Fin (1 + m)) F 2) := by
        let e : Fin (m + 1) ≃ Fin (1 + m) := finCongr (add_comm m 1)
        have hren := congrArg (aeval (Fin.append (fun _ : Fin 1 ↦ h₁) L))
          (MvPolynomial.rename_esymm _ F 2 e)
        rw [aeval_rename] at hren
        rw [← hren]
        congr 1
        congr 1
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [L', Fin.cons_zero, Function.comp_apply]
          have h0 : e 0 = Fin.castAdd m (0 : Fin 1) := Fin.ext rfl
          rw [h0, Fin.append_left]
        · simp only [L', Fin.cons_succ, Function.comp_apply]
          have hj : e j.succ = Fin.natAdd 1 j := Fin.ext (by simp [e]; omega)
          rw [hj, Fin.append_right]
      rw [happ, aeval_esymm_append, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      have h0 : aeval (fun _ : Fin 1 ↦ h₁) (esymm (Fin 1) F 2) = 0 := by
        rw [aeval_esymm_eq_multiset_esymm, Multiset.esymm_of_card_lt (by simp)]
      have h1 : aeval (fun _ : Fin 1 ↦ h₁) (esymm (Fin 1) F 1) = h₁ := by
        simp [esymm_one]
      simp only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub, esymm_zero, map_one, one_mul, mul_one,
        h0, h1, hLe2, hLe1, mul_zero, add_zero]
    have hL'_e3 : aeval L' (esymm (Fin (m + 1)) F 3) = h₂ * h₁ + ∑ i : Fin m, (L i) ^ 3 := by
      rw [char_two_aeval_esymm_three L', hL'_e2, hL'_e1, Fin.sum_univ_succ]
      simp only [L', Fin.cons_zero, Fin.cons_succ]
      have hcancel : h₂ * h₁ + h₁ ^ 3 + (h₁ ^ 3 + ∑ i : Fin m, L i ^ 3) =
          h₂ * h₁ + ∑ i : Fin m, L i ^ 3 + 2 * h₁ ^ 3 := by ring
      rw [hcancel, h2, zero_mul, add_zero]
    -- Iteratively add `L_i^3` (canceling `∑ L_i^3` in char 2) and `q_j^3` via Lemma 3.1.
    have hadd_sum : ∀ {p0 : MvPolynomial (Fin n) F}, InSym 3 p0 →
        ∀ {r : ℕ} (v : Fin r → MvPolynomial (Fin n) F), (∀ j, IsLinearForm (v j)) →
        InSym 3 (p0 + ∑ j : Fin r, (v j) ^ 3) := by
      intro p0 hp0 r
      induction r generalizing p0 with
      | zero => intro _ _; simpa using hp0
      | succ r ih =>
        intro v hv
        rw [Fin.sum_univ_succ, ← add_assoc]
        exact ih (powers_free (by omega) ω hsplit hp0 (hv 0)) (fun j ↦ v j.succ)
          (fun j ↦ hv j.succ)
    have hbase : InSym 3 (h₂ * h₁ + ∑ i : Fin m, (L i) ^ 3) := ⟨m + 1, L', hL'_lin, hL'_e3⟩
    have hclean : InSym 3 (h₂ * h₁) := by
      have h1 := hadd_sum hbase L hL
      have h2eq : (h₂ * h₁ + ∑ i : Fin m, (L i) ^ 3) + ∑ i : Fin m, (L i) ^ 3 = h₂ * h₁ := by
        have : (h₂ * h₁ + ∑ i : Fin m, (L i) ^ 3) + ∑ i : Fin m, (L i) ^ 3 =
            h₂ * h₁ + 2 * ∑ i : Fin m, (L i) ^ 3 := by ring
        rw [this, h2, zero_mul, add_zero]
      rwa [h2eq] at h1
    exact hadd_sum hclean q hq

/-- **Corollary 3.4** (`cor:esp_sums_to_reduce`, `main.tex`, L812–817):
over an algebraically closed field of characteristic 2, a homogeneous degree-3 polynomial `f`
belongs to `Σ^[k] Sym_3` if and only if `f = ∑_{i=1}^k g_i + ∑_{j=1}^ℓ q_j^3` for reducible
homogeneous degree-3 polynomials `g_i` and linear forms `q_j`. -/
theorem char_two_deg_three_in_sum_sym_iff {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]
    {n k : ℕ} (hk : 1 ≤ k) {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous 3) :
    InSumSym k 3 f ↔
      ∃ (g : Fin k → MvPolynomial (Fin n) F) (ℓ : ℕ) (q : Fin ℓ → MvPolynomial (Fin n) F),
        (∀ i, IsReducibleHomogeneous 3 (g i)) ∧ (∀ j, IsLinearForm (q j)) ∧
          f = (∑ i : Fin k, g i) + ∑ j : Fin ℓ, (q j) ^ 3 := by
  obtain ⟨ω, hsplit⟩ := exists_roots_X_pow_add_one_of_pos (F := F) (d := 3) (by omega)
  constructor
  · rintro ⟨c, m, L, hL, rfl⟩
    -- Absorb each scalar `c i` via a cube root `α i` (`α i ^ 3 = c i`) using `IsAlgClosed F`.
    have hcube : ∀ i : Fin k, ∃ α : F, α ^ 3 = c i := fun i ↦ by
      have hdeg : (Polynomial.X ^ 3 - Polynomial.C (c i) : Polynomial F).degree ≠ 0 := by
        have hlt : (Polynomial.C (c i) : Polynomial F).degree <
            (Polynomial.X ^ 3 : Polynomial F).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
        rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt (by simpa using hlt),
          Polynomial.degree_X_pow]
        norm_num
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
      exact ⟨α, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hα)⟩
    choose α hα using hcube
    have hterm : ∀ i : Fin k,
        ∃ (g : MvPolynomial (Fin n) F) (r : ℕ) (q : Fin r → MvPolynomial (Fin n) F),
          IsReducibleHomogeneous 3 g ∧ (∀ j, IsLinearForm (q j)) ∧
          C (c i) * aeval (L i) (esymm (Fin (m i)) F 3) = g + ∑ j : Fin r, (q j) ^ 3 := by
      intro i
      let L' : Fin (m i) → MvPolynomial (Fin n) F := fun j ↦ C (α i) * L i j
      have hL' : ∀ j, IsLinearForm (L' j) := fun j ↦ (hL i j).C_mul (α i)
      have heq : aeval L' (esymm (Fin (m i)) F 3) =
          C (c i) * aeval (L i) (esymm (Fin (m i)) F 3) := by
        rw [aeval_esymm_eq_multiset_esymm, aeval_esymm_eq_multiset_esymm]
        have hmap : (Finset.univ : Finset (Fin (m i))).val.map L' =
            ((Finset.univ : Finset (Fin (m i))).val.map (L i)).map
              ((C (α i) : MvPolynomial (Fin n) F) • ·) := by
          rw [Multiset.map_map]
          refine Multiset.map_congr rfl fun j _ ↦ by
            dsimp only [Function.comp_apply]
            rw [smul_eq_mul]
        rw [hmap, ← Multiset.pow_smul_esymm]
        simp only [smul_eq_mul, ← map_pow, hα i]
      have hhom : (aeval L' (esymm (Fin (m i)) F 3)).IsHomogeneous 3 := by
        rw [esymm, map_sum]
        refine IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
        rw [map_prod]
        have hc := (Finset.mem_powersetCard.mp ht).2
        simpa [hc] using IsHomogeneous.prod t L' (fun _ ↦ 1) (fun j _ ↦ hL' j)
      have ⟨g, r, q, hg, hq, hfeq⟩ :=
        (char_two_deg_three_in_sym_iff ω hsplit hhom).mp ⟨m i, L', hL', rfl⟩
      exact ⟨g, r, q, hg, hq, heq ▸ hfeq⟩
    choose g r q hg hq hfeq using hterm
    -- Flatten the family `q : ∀ i : Fin k, Fin (r i) → _` into a single `Fin ℓ`.
    let ℓ := ∑ i : Fin k, r i
    let e : (Σ i : Fin k, Fin (r i)) ≃ Fin ℓ :=
      (Fintype.equivFinOfCardEq (by simp [ℓ, Fintype.card_sigma]))
    refine ⟨g, ℓ, fun u ↦ q (e.symm u).1 (e.symm u).2, hg,
      fun u ↦ hq (e.symm u).1 (e.symm u).2, ?_⟩
    simp_rw [hfeq, Finset.sum_add_distrib]
    congr 1
    rw [← Fintype.sum_sigma (fun p : Σ i : Fin k, Fin (r i) ↦ (q p.1 p.2) ^ 3)]
    exact Fintype.sum_equiv e (fun p : Σ i : Fin k, Fin (r i) ↦ (q p.1 p.2) ^ 3)
      (fun u : Fin ℓ ↦ (q (e.symm u).1 (e.symm u).2) ^ 3)
      (fun p ↦ by rw [Equiv.symm_apply_apply])
  · rintro ⟨g, ℓ, q, hg, hq, rfl⟩
    have hkpos : 0 < k := by omega
    have hterm : ∀ i : Fin k,
        InSym 3 (if i.val = 0 then g i + ∑ j : Fin ℓ, (q j) ^ 3 else g i) := by
      intro i
      split_ifs with hi0
      · have hg0_hom : (g i).IsHomogeneous 3 := by
          obtain ⟨d₁, d₂, _, _, hd12, g₁, g₂, hg₁, hg₂, heq⟩ := hg i
          exact heq ▸ hd12 ▸ hg₁.mul hg₂
        have hq_hom : (∑ j : Fin ℓ, (q j) ^ 3).IsHomogeneous 3 :=
          IsHomogeneous.sum _ _ _ fun j _ ↦ by simpa using (hq j).pow 3
        exact (char_two_deg_three_in_sym_iff ω hsplit (hg0_hom.add hq_hom)).mpr
          ⟨g i, ℓ, q, hg i, hq, rfl⟩
      · have hgi_hom : (g i).IsHomogeneous 3 := by
          obtain ⟨d₁, d₂, _, _, hd12, g₁, g₂, hg₁, hg₂, heq⟩ := hg i
          exact heq ▸ hd12 ▸ hg₁.mul hg₂
        exact (char_two_deg_three_in_sym_iff ω hsplit hgi_hom).mpr
          ⟨g i, 0, Fin.elim0, hg i, fun j ↦ j.elim0, by simp⟩
    choose m L hL hLeq using hterm
    refine ⟨fun _ ↦ 1, m, L, hL, ?_⟩
    simp only [map_one, one_mul, hLeq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hkpos⟩ : Fin k))]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hkpos⟩ : Fin k),
        (if i.val = 0 then g i + ∑ j : Fin ℓ, (q j) ^ 3 else g i) =
        ∑ i ∈ Finset.univ.erase (⟨0, hkpos⟩ : Fin k), g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
      simp [hne]
    rw [hrest]
    rw [← Finset.add_sum_erase _ g (Finset.mem_univ (⟨0, hkpos⟩ : Fin k))]
    ring

end CharTwo

/-! ### Section 3.2: Claim 3.7 (`clm:esr_to_reduce`) -/

section HigherCharReduce

/-- **Claim 3.7** (`clm:esr_to_reduce`, `main.tex`, L926–939):
in any positive prime characteristic `p`, if `f ∈ F[x₁,…,xₙ]` lies in `Sym_{p+1}`, then
`f = ∑_{i=1}^{p-1} g_i + ∑_{j=1}^ℓ q_j^{p+1}` for `p - 1` reducible homogeneous degree-`(p + 1)`
polynomials `g_i` and linear forms `q_j`. -/
theorem pos_char_sym_to_reducibles {F : Type*} [Field F] {p n : ℕ}
    [hp : Fact p.Prime] [CharP F p] {f : MvPolynomial (Fin n) F}
    (hf : InSym (p + 1) f) :
    ∃ (g : Fin (p - 1) → MvPolynomial (Fin n) F) (ℓ : ℕ) (q : Fin ℓ → MvPolynomial (Fin n) F),
      (∀ i, IsReducibleHomogeneous (p + 1) (g i)) ∧ (∀ j, IsLinearForm (q j)) ∧
        f = (∑ i : Fin (p - 1), g i) + ∑ j : Fin ℓ, (q j) ^ (p + 1) := by
  have : CharP (MvPolynomial (Fin n) F) p :=
    ⟨fun k ↦ by
      rw [← map_natCast C, map_eq_zero_iff C (C_injective (Fin n) F), CharP.cast_eq_zero_iff F p]⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : (p : MvPolynomial (Fin n) F) = 0 := CharP.cast_eq_zero _ p
  obtain ⟨m, L, hL, rfl⟩ := hf
  -- Apply Newton's identity at `d = p + 1`: `(p + 1) * e_{p+1} = e_{p+1}`.
  have hnewt := congrArg (aeval L) (mul_esymm_eq_newton_sum (σ := Fin m) (R := F) (p + 1))
  have hp1 : ((p + 1 : ℕ) : MvPolynomial (Fin n) F) = 1 := by
    rw [Nat.cast_add, hp0, Nat.cast_one, zero_add]
  rw [map_mul, map_natCast, hp1, one_mul, map_sum] at hnewt
  -- Split `Finset.Icc 1 (p + 1)` into `Icc 1 (p - 1)` + `{p}` + `{p + 1}`.
  have hIcc1 : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp; omega)] at hnewt
  -- Evaluate the `k = p` term: `(-1)^(p-1) * e_1 * p_p = (e_1)^(p+1)`.
  have hsign_p : (-1 : MvPolynomial (Fin n) F) ^ (p - 1) = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · have h2 : (2 : MvPolynomial (Fin n) F) = 0 := hp0
      have : (-1 : MvPolynomial (Fin n) F) + 2 = 1 := by ring
      rw [h2, add_zero] at this
      simpa using this
    · have heven : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
      exact heven.neg_one_pow
  have hterm_p : aeval L ((-1 : MvPolynomial (Fin m) F) ^ (p - 1) *
      esymm (Fin m) F (p + 1 - p) * psum (Fin m) F p) =
      (aeval L (esymm (Fin m) F 1)) ^ (p + 1) := by
    simp only [map_mul, map_pow, map_neg, map_one, hsign_p, one_mul,
      show p + 1 - p = 1 by omega]
    have hpp : aeval L (psum (Fin m) F p) = (aeval L (esymm (Fin m) F 1)) ^ p := by
      simp only [psum, esymm_one, map_sum, map_pow, aeval_X]
      rw [sum_pow_char (R := MvPolynomial (Fin n) F) (p := p)]
    rw [hpp, pow_succ']
  -- Evaluate the `k = p + 1` term: `(-1)^p * e_0 * p_{p+1} = c * ∑ (L i)^{p+1}` (`c ∈ {1, p-1}`).
  have hterm_p1 : aeval L ((-1 : MvPolynomial (Fin m) F) ^ (p + 1 - 1) *
      esymm (Fin m) F (p + 1 - (p + 1)) * psum (Fin m) F (p + 1)) =
      (-1 : MvPolynomial (Fin n) F) ^ p * ∑ i : Fin m, (L i) ^ (p + 1) := by
    simp [psum]
  -- Write `(-1)^p` as a natural number `r ∈ {1, p - 1}` in characteristic `p`!
  let r : ℕ := if p = 2 then 1 else p - 1
  have hr_eq : (r : MvPolynomial (Fin n) F) = (-1 : MvPolynomial (Fin n) F) ^ p := by
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · simp only [r, ↓reduceIte, Nat.cast_one]
      norm_num
    · have hpne2 : p ≠ 2 := by omega
      simp only [r, hpne2, ↓reduceIte]
      have hodd' : Odd p := ⟨p / 2, by omega⟩
      rw [hodd'.neg_one_pow]
      have hcast : ((p - 1 : ℕ) : MvPolynomial (Fin n) F) + 1 = 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), hp0]
      exact eq_neg_of_add_eq_zero_left hcast
  -- Define the `p - 1` reducible polynomials `g i` for `i : Fin (p - 1)` (`k = i + 1`).
  let g : Fin (p - 1) → MvPolynomial (Fin n) F := fun i ↦
    aeval L ((-1 : MvPolynomial (Fin m) F) ^ i.val *
      esymm (Fin m) F (p - i.val) * psum (Fin m) F (i.val + 1))
  have hg_red : ∀ i : Fin (p - 1), IsReducibleHomogeneous (p + 1) (g i) := by
    intro i
    have hi_le : i.val + 1 ≤ p - 1 := by omega
    refine ⟨p - i.val, i.val + 1, by omega, by omega, by omega,
      C ((-1 : F) ^ i.val) * aeval L (esymm (Fin m) F (p - i.val)),
      aeval L (psum (Fin m) F (i.val + 1)), ?_, ?_, ?_⟩
    · have he_hom : (aeval L (esymm (Fin m) F (p - i.val))).IsHomogeneous (p - i.val) := by
        rw [esymm, map_sum]
        refine IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
        rw [map_prod]
        have hc := (Finset.mem_powersetCard.mp ht).2
        simpa [hc] using IsHomogeneous.prod t L (fun _ ↦ 1) (fun j _ ↦ hL j)
      simpa using (isHomogeneous_C (Fin n) ((-1 : F) ^ i.val)).mul he_hom
    · rw [psum, map_sum]
      refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
      simpa using (hL j).pow (i.val + 1)
    · simp only [g, map_mul, map_pow, map_neg, map_one]
  -- Assemble the `1 + r * m` linear forms: `e_1(L)` plus `r` copies of each `L_j`.
  let e_unit : Unit ≃ Fin 1 := ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun x ↦ (Fin.eq_zero x).symm⟩
  let e_lin : (Unit ⊕ (Fin r × Fin m)) ≃ Fin (1 + r * m) :=
    (Equiv.sumCongr e_unit finProdFinEquiv).trans finSumFinEquiv
  let q : Fin (1 + r * m) → MvPolynomial (Fin n) F := fun u ↦
    match e_lin.symm u with
    | Sum.inl () => aeval L (esymm (Fin m) F 1)
    | Sum.inr (_, j) => L j
  have hq_lin : ∀ u, IsLinearForm (q u) := by
    intro u
    dsimp [q]
    cases h : e_lin.symm u with
    | inl _ =>
      rw [esymm_one, map_sum]
      exact isLinearForm_of_isHomogeneous
        (IsHomogeneous.sum _ _ _ fun j _ ↦ by simpa using (hL j).isHomogeneous)
    | inr x => exact hL x.2
  refine ⟨g, 1 + r * m, q, hg_red, hq_lin, ?_⟩
  rw [hnewt, hterm_p, hterm_p1]
  have hsum_g : ∑ k ∈ Finset.Icc 1 (p - 1),
      aeval L ((-1 : MvPolynomial (Fin m) F) ^ (k - 1) *
        esymm (Fin m) F (p + 1 - k) * psum (Fin m) F k) = ∑ i : Fin (p - 1), g i := by
    refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by
        have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := Finset.mem_Icc.mp hk₁
        have h2 := Finset.mem_Icc.mp hk₂
        have hv := congrArg Fin.val heq; dsimp at hv; omega)
      (fun i _ ↦ ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
      (fun k hk ↦ by
        have h1 := Finset.mem_Icc.mp hk
        dsimp [g]
        have hsub1 : p + 1 - k = p - (k - 1) := by omega
        have hsub2 : k - 1 + 1 = k := by omega
        rw [hsub1, hsub2])
  have hsum_q : ∑ u : Fin (1 + r * m), (q u) ^ (p + 1) =
      (aeval L (esymm (Fin m) F 1)) ^ (p + 1) +
        (r : MvPolynomial (Fin n) F) * ∑ j : Fin m, (L j) ^ (p + 1) := by
    rw [Fintype.sum_equiv e_lin.symm (fun u ↦ (q u) ^ (p + 1))
      (fun x ↦ match x with
        | Sum.inl () => (aeval L (esymm (Fin m) F 1)) ^ (p + 1)
        | Sum.inr (_, j) => (L j) ^ (p + 1))
      (fun u ↦ by dsimp [q]; cases e_lin.symm u <;> rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_g, hsum_q, hr_eq]
  ring

end HigherCharReduce

/-! ### Section 3.3: Lemma 3.10 and Theorem 3.9 (`thm:depth_three_to_sym`) -/

section DepthThreeToSym

/-- **Lemma 3.10** (`main.tex`, L1023–1032):
given `F_poly, G_poly, ℓ ∈ F(ε)[x₁,…,xₙ]` with `ℓ` linear, there exists a nonzero `α ∈ F(ε)`
such that for every `f ∈ F[x₁,…,xₙ]`, if `F_poly * ℓ + G_poly ≃ f`, then
`F_poly * (ℓ + C α) + G_poly ≃ f`. -/
theorem border_shift_linear_factor {F : Type*} [Field F] {n : ℕ}
    (F_poly G_poly ℓ : MvPolynomial (Fin n) (RatFunc F)) (_hℓ : IsLinearForm ℓ) :
    ∃ α : RatFunc F, α ≠ 0 ∧
      ∀ f : MvPolynomial (Fin n) F,
        BorderApprox (F_poly * ℓ + G_poly) f →
        BorderApprox (F_poly * (ℓ + C α) + G_poly) f := by
  classical
  -- Step 1: Clear denominators of all coefficients of `F_poly` by a nonzero `D ∈ F[ε]`.
  have hden : ∀ m ∈ F_poly.support,
      ∃ (num den : Polynomial F), den ≠ 0 ∧
        F_poly.coeff m = algebraMap (Polynomial F) (RatFunc F) num /
          algebraMap (Polynomial F) (RatFunc F) den := fun m _ ↦
    RatFunc.induction_on
      (P := fun x ↦ ∃ (num den : Polynomial F), den ≠ 0 ∧
        x = algebraMap (Polynomial F) (RatFunc F) num /
          algebraMap (Polynomial F) (RatFunc F) den)
      (F_poly.coeff m) fun a b hb ↦ ⟨a, b, hb, rfl⟩
  choose num den hden_ne hcoeff using hden
  let D : Polynomial F := ∏ m ∈ F_poly.support.attach, den m.1 m.2
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden_ne m.1 m.2
  let F_int : MvPolynomial (Fin n) (Polynomial F) :=
    ∑ m ∈ F_poly.support.attach,
      monomial m.1 (num m.1 m.2 * ∏ m' ∈ F_poly.support.attach.erase m, den m'.1 m'.2)
  have hDF : C (algebraMap (Polynomial F) (RatFunc F) D) * F_poly =
      MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) F_int := by
    ext m
    rw [coeff_C_mul, coeff_map]
    by_cases hm : m ∈ F_poly.support
    · simp only [F_int, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp only [↓reduceIte, map_mul]
        rw [hcoeff m hm]
        have hD_split : D = den m hm *
            ∏ m' ∈ F_poly.support.attach.erase ⟨m, hm⟩, den m'.1 m'.2 := by
          dsimp [D]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨m, hm⟩)]
        rw [hD_split, map_mul]
        have hden0 : algebraMap (Polynomial F) (RatFunc F) (den m hm) ≠ 0 :=
          RatFunc.algebraMap_ne_zero (hden_ne m hm)
        field_simp [hden0]
      · intro m' _ hmne
        have hne : m'.1 ≠ m := fun h ↦ hmne (Subtype.ext h)
        simp [hne]
      · intro hnot
        exact (hnot (Finset.mem_attach _ ⟨m, hm⟩)).elim
    · simp only [MvPolynomial.notMem_support_iff.mp hm, mul_zero, F_int, coeff_sum, coeff_monomial]
      have h0 : ∀ m' ∈ F_poly.support.attach, (if m'.1 = m then
          num m'.1 m'.2 * ∏ m'' ∈ F_poly.support.attach.erase m', den m''.1 m''.2 else 0) = 0 := by
        intro m' _
        have hne : m'.1 ≠ m := fun h ↦ hm (h ▸ m'.2)
        simp [hne]
      rw [Finset.sum_eq_zero h0, map_zero]
  -- Step 2: Determine `N₀` from `H := F_poly * ℓ + G_poly` (independent of `f`!):
  -- if `H` approximates some nonzero `f`, `N` is uniquely determined by `H`!
  let H := F_poly * ℓ + G_poly
  let N₀ : ℕ :=
    if h : ∃ (f : MvPolynomial (Fin n) F), f ≠ 0 ∧ BorderApprox H f then
      h.choose_spec.2.choose
    else 0
  let α : RatFunc F := RatFunc.X ^ (N₀ + 1) * algebraMap (Polynomial F) (RatFunc F) D
  have hα_ne : α ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) (RatFunc.algebraMap_ne_zero hD_ne)
  refine ⟨α, hα_ne, fun f ⟨N, Q, hH⟩ ↦ ?_⟩
  have hexpand : F_poly * (ℓ + C α) + G_poly = H + C α * F_poly := by
    simp only [H]; ring
  rw [hexpand]
  have hαF : C α * F_poly = C (RatFunc.X ^ (N₀ + 1)) *
      MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) F_int := by
    simp only [α, map_mul, mul_assoc, hDF]
  by_cases hf0 : f = 0
  · subst hf0
    simp only [map_zero, mul_zero, zero_add] at hH
    refine ⟨0, C (Polynomial.X ^ N) * Q + C (Polynomial.X ^ N₀) * F_int, ?_⟩
    dsimp only [H]
    rw [hH, hαF]
    simp only [pow_zero, map_one, map_zero, mul_zero, zero_add, pow_one,
      map_add, map_mul, map_C, map_pow, RatFunc.algebraMap_X]
    rw [pow_succ', pow_succ']
    ring
  · -- When `f ≠ 0`, `N = N₀` since `N` is uniquely determined as the minimum `X`-valuation of `H`.
    have hex : ∃ (f' : MvPolynomial (Fin n) F), f' ≠ 0 ∧ BorderApprox H f' :=
      ⟨f, hf0, N, Q, hH⟩
    have hN₀_def : N₀ = hex.choose_spec.2.choose := by simp only [N₀, hex, ↓reduceDIte]
    set f' := hex.choose
    have hf'0 : f' ≠ 0 := hex.choose_spec.1
    set Q' := hex.choose_spec.2.choose_spec.choose
    have hH' : H = C (RatFunc.X ^ N₀) * MvPolynomial.map (algebraMap F (RatFunc F)) f' +
        C (RatFunc.X ^ (N₀ + 1)) * MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) Q' := by
      rw [hN₀_def]
      exact hex.choose_spec.2.choose_spec.choose_spec
    -- Prove `N = N₀` by comparing coefficients of `H` in `F[ε]`.
    have hNeq : N = N₀ := by
      -- Pick a monomial `m` with `f.coeff m ≠ 0` and a monomial `m'` with `f'.coeff m' ≠ 0`.
      have hle_of : ∀ {N₁ N₂ : ℕ} {f₁ f₂ : MvPolynomial (Fin n) F}
          {Q₁ Q₂ : MvPolynomial (Fin n) (Polynomial F)}, f₁ ≠ 0 →
          C (RatFunc.X ^ N₁) * MvPolynomial.map (algebraMap F (RatFunc F)) f₁ +
            C (RatFunc.X ^ (N₁ + 1)) * MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) Q₁ =
          C (RatFunc.X ^ N₂) * MvPolynomial.map (algebraMap F (RatFunc F)) f₂ +
            C (RatFunc.X ^ (N₂ + 1)) * MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) Q₂ →
          N₂ ≤ N₁ := by
        intro N₁ N₂ f₁ f₂ Q₁ Q₂ hf₁ hEq
        by_contra hlt
        have hN1_lt : N₁ < N₂ := not_le.mp hlt
        have hexm : ∃ m : Fin n →₀ ℕ, f₁.coeff m ≠ 0 := by
          by_contra hall; push Not at hall
          exact hf₁ (by ext m; simpa using hall m)
        obtain ⟨m, hm⟩ := hexm
        have hc := congrArg (lcoeff (RatFunc F) m) hEq
        simp only [map_add, lcoeff_apply, coeff_C_mul, coeff_map] at hc
        have hpoly : Polynomial.X ^ N₁ * Polynomial.C (f₁.coeff m) +
            Polynomial.X ^ (N₁ + 1) * Q₁.coeff m =
            Polynomial.X ^ N₂ * Polynomial.C (f₂.coeff m) +
            Polynomial.X ^ (N₂ + 1) * Q₂.coeff m := by
          apply RatFunc.algebraMap_injective F
          simpa [map_add, map_mul, map_pow, RatFunc.algebraMap_X, mul_comm (RatFunc.X ^ _)] using hc
        have hcN1 := congrArg (fun p : Polynomial F ↦ p.coeff N₁) hpoly
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', le_rfl, ↓reduceIte,
          Nat.sub_self, Polynomial.coeff_C_zero,
          show ¬ N₁ + 1 ≤ N₁ by omega, show ¬ N₂ ≤ N₁ by omega, show ¬ N₂ + 1 ≤ N₁ by omega,
          add_zero] at hcN1
        exact hm hcN1
      exact le_antisymm (hle_of hf'0 (hH'.symm.trans hH)) (hle_of hf0 (hH.symm.trans hH'))
    refine ⟨N, Q + F_int, ?_⟩
    dsimp only [H]
    rw [hH, hαF, hNeq, map_add, mul_add]
    ring

/-- **Theorem 3.9** (`thm:depth_three_to_sym`, `main.tex`, L1007–1009):
if `f ∈ F[x₁,…,xₙ]` is homogeneous of degree `d` and belongs to `overline{Σ^[k] Π Σ}`, then
`f` belongs to `overline{Σ^[k] Sym}_d`. -/
theorem border_depth_three_to_border_sum_sym {F : Type*} [Field F] {n k d : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (hd3 : InBorderDepthThree k f) :
    InBorderSumSym k d f := by
  classical
  obtain ⟨P, ⟨c, m, L, hL, hPeq⟩, happrox⟩ := hd3
  -- Step 1: By induction on the number of constant-free affine factors `(i, j)` with
  -- `constantCoeff (L i j) = 0`, perturb all constant-free factors via Lemma 3.10.
  have hperturb : ∀ (cnt : ℕ) (L : ∀ i : Fin k, Fin (m i) → MvPolynomial (Fin n) (RatFunc F)),
      (∀ i j, IsAffineForm (L i j)) →
      BorderApprox (∑ i : Fin k, C (c i) * ∏ j : Fin (m i), L i j) f →
      (Finset.univ.filter fun p : Σ i : Fin k, Fin (m i) ↦
        constantCoeff (L p.1 p.2) = 0).card ≤ cnt →
      ∃ L' : ∀ i : Fin k, Fin (m i) → MvPolynomial (Fin n) (RatFunc F),
        (∀ i j, IsAffineForm (L' i j)) ∧
        (∀ i j, constantCoeff (L' i j) ≠ 0) ∧
        BorderApprox (∑ i : Fin k, C (c i) * ∏ j : Fin (m i), L' i j) f := by
    intro cnt
    induction cnt with
    | zero =>
      intro L hL hB hcard
      refine ⟨L, hL, fun i j h0 ↦ ?_, hB⟩
      have hpos : 0 < (Finset.univ.filter fun p : Σ i : Fin k, Fin (m i) ↦
          constantCoeff (L p.1 p.2) = 0).card :=
        Finset.card_pos.mpr ⟨⟨i, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      omega
    | succ cnt ih =>
      intro L hL hB hcard
      by_cases hall : ∀ i j, constantCoeff (L i j) ≠ 0
      · exact ⟨L, hL, hall, hB⟩
      · push Not at hall
        obtain ⟨i₀, j₀, h0⟩ := hall
        have hlin : IsLinearForm (L i₀ j₀) := by
          have hsp := (hL i₀ j₀).eq_linear_add_C
          rw [h0, map_zero, add_zero] at hsp
          rw [hsp]
          exact homogeneousComponent_isHomogeneous 1 _
        let F_poly : MvPolynomial (Fin n) (RatFunc F) :=
          C (c i₀) * ∏ j ∈ Finset.univ.erase j₀, L i₀ j
        let G_poly : MvPolynomial (Fin n) (RatFunc F) :=
          ∑ i ∈ Finset.univ.erase i₀, C (c i) * ∏ j : Fin (m i), L i j
        have hsplit_sum : ∑ i : Fin k, C (c i) * ∏ j : Fin (m i), L i j =
            F_poly * L i₀ j₀ + G_poly := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
          dsimp [F_poly]
          ring
        rw [hsplit_sum] at hB
        obtain ⟨α, hα_ne, hshift⟩ := border_shift_linear_factor F_poly G_poly (L i₀ j₀) hlin
        have hB' := hshift f hB
        let L₁ : ∀ i : Fin k, Fin (m i) → MvPolynomial (Fin n) (RatFunc F) :=
          fun i j ↦ if h : i = i₀ then
            if j = h.symm ▸ j₀ then L i j + C α else L i j
          else L i j
        have hL₁_eq_at : L₁ i₀ j₀ = L i₀ j₀ + C α := by simp [L₁]
        have hL₁_ne : ∀ i j, (⟨i, j⟩ : Σ i : Fin k, Fin (m i)) ≠ ⟨i₀, j₀⟩ → L₁ i j = L i j := by
          intro i j hne
          by_cases hi : i = i₀
          · subst hi
            have hj : j ≠ j₀ := fun h ↦ hne (by subst h; rfl)
            simp [L₁, hj]
          · simp [L₁, hi]
        have hL₁_aff : ∀ i j, IsAffineForm (L₁ i j) := by
          intro i j
          by_cases hij : (⟨i, j⟩ : Σ i : Fin k, Fin (m i)) = ⟨i₀, j₀⟩
          · obtain ⟨rfl, hjeq⟩ := Sigma.mk.inj_iff.mp hij
            have rfl_j : j = j₀ := eq_of_heq hjeq
            subst rfl_j
            rw [hL₁_eq_at]
            exact (totalDegree_add _ _).trans (max_le (hL i j) (by simp))
          · rw [hL₁_ne i j hij]
            exact hL i j
        have hsum_L₁ : ∑ i : Fin k, C (c i) * ∏ j : Fin (m i), L₁ i j =
            F_poly * (L i₀ j₀ + C α) + G_poly := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hL₁_eq_at]
            have hprod : ∏ j ∈ Finset.univ.erase j₀, L₁ i₀ j =
                ∏ j ∈ Finset.univ.erase j₀, L i₀ j :=
              Finset.prod_congr rfl fun j hj ↦
                hL₁_ne i₀ j (fun h ↦
                  (Finset.ne_of_mem_erase hj) (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
            rw [hprod]
            dsimp [F_poly]
            ring
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            congr 1
            refine Finset.prod_congr rfl fun j _ ↦
              hL₁_ne i j (fun h ↦ (Finset.ne_of_mem_erase hi) (Sigma.mk.inj_iff.mp h).1)
        have hcard' : (Finset.univ.filter fun p : Σ i : Fin k, Fin (m i) ↦
            constantCoeff (L₁ p.1 p.2) = 0).card ≤ cnt := by
          have hss : (Finset.univ.filter fun p : Σ i : Fin k, Fin (m i) ↦
              constantCoeff (L₁ p.1 p.2) = 0) ⊂
              (Finset.univ.filter fun p : Σ i : Fin k, Fin (m i) ↦
              constantCoeff (L p.1 p.2) = 0) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨⟨i₀, j₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, ?_⟩
              simp [hL₁_eq_at, h0, hα_ne]
            · intro p hp
              rw [Finset.mem_filter] at hp ⊢
              by_cases hp0 : p = ⟨i₀, j₀⟩
              · subst hp0; exact ⟨Finset.mem_univ _, h0⟩
              · rw [hL₁_ne p.1 p.2 hp0] at hp
                exact hp
          have hlt := Finset.card_lt_card hss
          omega
        exact ih L₁ hL₁_aff (hsum_L₁.symm ▸ hB') hcard'
  rw [← hPeq] at happrox
  obtain ⟨L', hL'_aff, hL'_nz, N, Q, happrox'⟩ := hperturb _ L hL happrox le_rfl
  -- Step 2: Factor out nonzero constant terms `β i j = constantCoeff (L' i j)` so each factor is
  -- `β i j * (1 + M i j)` with `M i j` linear, then take `homogeneousComponent d`.
  let β : ∀ i : Fin k, Fin (m i) → RatFunc F := fun i j ↦ constantCoeff (L' i j)
  let M : ∀ i : Fin k, Fin (m i) → MvPolynomial (Fin n) (RatFunc F) :=
    fun i j ↦ C ((β i j)⁻¹) * homogeneousComponent 1 (L' i j)
  have hM_lin : ∀ i j, IsLinearForm (M i j) := fun i j ↦
    (isLinearForm_homogeneousComponent_one (L' i j)).C_mul ((β i j)⁻¹)
  let c' : Fin k → RatFunc F := fun i ↦ c i * ∏ j : Fin (m i), β i j
  have hL'_eq : ∀ i j, L' i j = C (β i j) * (1 + M i j) := by
    intro i j
    have hsp := (hL'_aff i j).eq_linear_add_C
    rw [hsp, mul_add, mul_one]
    simp only [M, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hL'_nz i j), map_one, one_mul, β]
    ring
  have hhom_prod : ∀ i : Fin k,
      homogeneousComponent d (∏ j : Fin (m i), (1 + M i j)) =
        aeval (M i) (esymm (Fin (m i)) (RatFunc F) d) := by
    intro i
    rw [prod_one_add_eq_sum_esymm, map_sum]
    have hterm : ∀ r ∈ Finset.range (Fintype.card (Fin (m i)) + 1),
        homogeneousComponent d ((Finset.univ.val.map (M i)).esymm r) =
          if r = d then (Finset.univ.val.map (M i)).esymm r else 0 := by
      intro r _
      have hr_hom : ((Finset.univ.val.map (M i)).esymm r).IsHomogeneous r := by
        rw [← aeval_esymm_eq_multiset_esymm (σ := Fin (m i)) (R := RatFunc F), esymm, map_sum]
        refine IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
        rw [map_prod]
        have hc := (Finset.mem_powersetCard.mp ht).2
        simpa [hc] using IsHomogeneous.prod t (M i) (fun _ ↦ 1) (fun j _ ↦ hM_lin i j)
      rw [homogeneousComponent_of_mem hr_hom]
      by_cases h : d = r
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, aeval_esymm_eq_multiset_esymm]
    by_cases hdm : d ≤ m i
    · rw [Finset.sum_eq_single d]
      · simp
      · intro r _ hrd; simp [hrd]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by rw [Fintype.card_fin]; omega))).elim
    · have hgt : m i < d := not_le.mp hdm
      rw [Finset.sum_eq_zero]
      · symm
        exact Multiset.esymm_of_card_lt (by simpa using hgt)
      · intro r hr
        have hrm : r ≤ m i := by
          have := Finset.mem_range.mp hr
          rw [Fintype.card_fin] at this
          omega
        simp [show r ≠ d by omega]
  -- Apply `homogeneousComponent d` to `happrox'`.
  have hHd := congrArg (homogeneousComponent d) happrox'
  rw [map_sum, map_add, homogeneousComponent_C_mul, homogeneousComponent_C_mul,
    ← map_homogeneousComponent, homogeneousComponent_eq_self hf, ← map_homogeneousComponent] at hHd
  have hLHS : ∑ i : Fin k, homogeneousComponent d (C (c i) * ∏ j : Fin (m i), L' i j) =
      ∑ i : Fin k, C (c' i) * aeval (M i) (esymm (Fin (m i)) (RatFunc F) d) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod : C (c i) * ∏ j : Fin (m i), L' i j =
        C (c' i) * ∏ j : Fin (m i), (1 + M i j) := by
      simp_rw [hL'_eq, Finset.prod_mul_distrib, ← map_prod, c', map_mul, mul_assoc]
    rw [hprod, homogeneousComponent_C_mul, hhom_prod]
  rw [hLHS] at hHd
  exact ⟨∑ i : Fin k, C (c' i) * aeval (M i) (esymm (Fin (m i)) (RatFunc F) d),
    ⟨c', m, M, hM_lin, rfl⟩, N, homogeneousComponent d Q, hHd⟩

end DepthThreeToSym

end Papers.arxiv_2509_05009
