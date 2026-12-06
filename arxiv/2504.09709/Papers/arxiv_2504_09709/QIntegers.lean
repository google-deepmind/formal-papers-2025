module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709,
   https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum

/-!
# $q$-Integers, Subsequence Product Identities, and Generalized $p$-Fibonacci Numbers

This module formalizes the $q$-integer arithmetic (built directly on `QAnalogue.qInt` from
`PaperLib.RingTheory.HabiroRing.QAnalogue`), alternating subsequence identity, and generalized
order-$p$ Fibonacci recurrence (`s_n^{(p)} = |\Comp_n^{(p)}|`) needed for Sections 2.2, 3.2, and
3.3 of Grinberg and Vassilieva (`arXiv:2504.09709`).

## Main declarations

- **$q$-integers** (using `QAnalogue.qInt`): `qInt_neg_one`, `qInt_inv_mul_pow`,
  `qInt_mul_add_eq_of_pow_eq_one`, `qInt_dvd_add_eq`, `qInt_eq_zero_iff_of_ne_one`,
  `qInt_eq_zero_iff_dvd_of_isPrimitiveRoot`, `prod_one_sub_pow_eq_sum_subseq`,
  `sum_subseq_qInt_eq_neg_prod_qInt`.
- **Generalized $p$-Fibonacci numbers and restricted compositions**: `pFib`, `pFib_zero`,
  `pFib_of_lt`, `pFib_of_le`, `compsAvoidMult`, `mem_compsAvoidMult_iff`,
  `card_compsAvoidMult_eq_pFib`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 2.2 (lines 504, 520–532): `QAnalogue.qInt`, `qInt_inv_mul_pow`,
  `prod_one_sub_pow_eq_sum_subseq`, `sum_subseq_qInt_eq_neg_prod_qInt`.
- Section 3.3 (`corollary.rank`, lines 636–660): `pFib`, `compsAvoidMult`,
  `card_compsAvoidMult_eq_pFib`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset

/-! ### 1. $q$-Integers `[v]_q` and Subsequence Identities -/

section QInteger

variable {R : Type*}

/-- Evaluation `[-1]_v` in any ring `R`: `0` when `v` is even and `1` when `v` is odd. -/
theorem qInt_neg_one [Ring R] (v : ℕ) :
    QAnalogue.qInt (-1 : R) v = if Even v then 0 else 1 := by
  rw [QAnalogue.qInt_def, neg_one_geom_sum]

/-- Identity `[v]_{q⁻¹} * q^{v - 1} = [v]_q` for `1 ≤ v` whenever `q * qInv = 1`. -/
theorem qInt_inv_mul_pow [CommRing R] {q qInv : R} (hq : q * qInv = 1) {v : ℕ} (hv : 1 ≤ v) :
    QAnalogue.qInt qInv v * q ^ (v - 1) = QAnalogue.qInt q v := by
  simp only [QAnalogue.qInt_def, Finset.sum_mul]
  refine Finset.sum_bij (fun j _ ↦ v - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨v - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hexp : v - 1 = j + (v - 1 - j) := by omega
    conv_lhs => rw [hexp, pow_add, ← mul_assoc, ← mul_pow, mul_comm qInv q, hq, one_pow, one_mul]

/-- If `q^p = 1` and `q ≠ 1` in a domain, then `[m * p + b]_q = [b]_q`. -/
theorem qInt_mul_add_eq_of_pow_eq_one [CommRing R] [IsDomain R] {q : R} (hq1 : q ≠ 1)
    {p : ℕ} (hqp : q ^ p = 1) (m b : ℕ) :
    QAnalogue.qInt q (m * p + b) = QAnalogue.qInt q b := by
  have hqp0 : QAnalogue.qInt q p = 0 := by
    have hmul : (1 - q) * QAnalogue.qInt q p = 0 := by
      rw [QAnalogue.one_sub_mul_qInt, hqp, sub_self]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm hq1
    · exact h2
  have hmp : QAnalogue.qInt q (m * p) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.succ_mul, QAnalogue.qInt_add, ih, hqp0, mul_zero, add_zero]
  rw [QAnalogue.qInt_add, hmp, zero_add, Nat.mul_comm m p, pow_mul, hqp, one_pow, one_mul]

/-- If `q^p = 1` and `q ≠ 1` in a domain, then `[a + b]_q = [b]_q` whenever `p ∣ a`. -/
theorem qInt_dvd_add_eq [CommRing R] [IsDomain R] {q : R} (hq1 : q ≠ 1)
    {p : ℕ} (hqp : q ^ p = 1) {a : ℕ} (hpa : p ∣ a) (b : ℕ) :
    QAnalogue.qInt q (a + b) = QAnalogue.qInt q b := by
  rcases hpa with ⟨m, rfl⟩
  rw [Nat.mul_comm p m]
  exact qInt_mul_add_eq_of_pow_eq_one hq1 hqp m b

/-- Over a domain with `q ≠ 1`, `[v]_q = 0` if and only if `q^v = 1`. -/
theorem qInt_eq_zero_iff_of_ne_one [CommRing R] [IsDomain R] {q : R} (hq1 : q ≠ 1) (v : ℕ) :
    QAnalogue.qInt q v = 0 ↔ q ^ v = 1 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  constructor
  · intro hv
    have h0 : (1 - q) * QAnalogue.qInt q v = 0 := by rw [hv, mul_zero]
    rw [QAnalogue.one_sub_mul_qInt] at h0
    exact (sub_eq_zero.mp h0).symm
  · intro hqv
    have h0 : (1 - q) * QAnalogue.qInt q v = 0 := by
      rw [QAnalogue.one_sub_mul_qInt, hqv, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left h1q

/-- Over a domain, if `q` is a primitive `p`-th root of unity with `1 < p`, then `[v]_q = 0` if
and only if `p ∣ v`. -/
theorem qInt_eq_zero_iff_dvd_of_isPrimitiveRoot [CommRing R] [IsDomain R] {q : R} {p : ℕ}
    (hp : 1 < p) (hq : IsPrimitiveRoot q p) (v : ℕ) :
    QAnalogue.qInt q v = 0 ↔ p ∣ v := by
  have hq1 : q ≠ 1 := hq.ne_one hp
  rw [qInt_eq_zero_iff_of_ne_one hq1 v, hq.pow_eq_one_iff_dvd]

/-- Key alternating subsequence product identity `\prod_{s ∈ S} (1 - x^s) = \sum_{U} (-1)^{|U|}
x^{\Sigma U}` over a commutative ring. -/
theorem prod_one_sub_pow_eq_sum_subseq [CommRing R] (x : R) :
    ∀ S : List ℕ,
      (S.map fun s ↦ 1 - x ^ s).prod =
        ∑ U : Finset (Fin S.length),
          (-1 : R) ^ U.card * x ^ (∑ i ∈ U, S[i])
  | [] => by
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext s
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finset.eq_empty_of_isEmpty s
      rw [huniv]
      simp
  | s :: S => by
      have ih := prod_one_sub_pow_eq_sum_subseq x S
      simp only [List.map_cons, List.prod_cons, ih, List.length_cons]
      let f₀ : Finset (Fin S.length) → Finset (Fin (S.length + 1)) :=
        fun U ↦ U.map (Fin.succEmb S.length)
      let f₁ : Finset (Fin S.length) → Finset (Fin (S.length + 1)) :=
        fun U ↦ insert 0 (U.map (Fin.succEmb S.length))
      have hf₀_inj : Function.Injective f₀ := fun U₁ U₂ h ↦
        Finset.map_injective (Fin.succEmb S.length) h
      have hf₁_inj : Function.Injective f₁ := by
        intro U₁ U₂ h
        have h0₁ : (0 : Fin (S.length + 1)) ∉ f₀ U₁ := by simp [f₀]
        have h0₂ : (0 : Fin (S.length + 1)) ∉ f₀ U₂ := by simp [f₀]
        have h1 : (insert (0 : Fin (S.length + 1)) (f₀ U₁)).erase 0 =
            (insert 0 (f₀ U₂)).erase 0 := congrArg (fun A ↦ A.erase 0) h
        rw [Finset.erase_insert h0₁, Finset.erase_insert h0₂] at h1
        exact hf₀_inj h1
      have hdisj : Disjoint (Finset.univ.image f₀) (Finset.univ.image f₁) := by
        rw [Finset.disjoint_left]
        intro A hA₀ hA₁
        rcases Finset.mem_image.mp hA₀ with ⟨U₁, _, rfl⟩
        rcases Finset.mem_image.mp hA₁ with ⟨U₂, _, hEq⟩
        have h0 : (0 : Fin (S.length + 1)) ∈ f₁ U₂ := Finset.mem_insert_self ..
        rw [hEq] at h0
        simp [f₀] at h0
      have huniv : (Finset.univ : Finset (Finset (Fin (S.length + 1)))) =
          Finset.univ.image f₀ ∪ Finset.univ.image f₁ := by
        ext A
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        by_cases h0 : (0 : Fin (S.length + 1)) ∈ A
        · refine Or.inr ⟨(A.erase 0).preimage Fin.succ (fun _ _ _ _ h ↦ Fin.succ_inj.mp h), ?_⟩
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [f₁, h0]
          · dsimp only [f₁]
            rw [Finset.mem_insert, Finset.mem_map]
            refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
            · rcases hmem with hzero | ⟨a, ha, hae⟩
              · exact absurd hzero (Fin.succ_ne_zero j)
              · have haeq : a = j := Fin.succ_inj.mp hae
                subst haeq
                exact (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2
            · refine Or.inr ⟨j, Finset.mem_preimage.mpr ?_, rfl⟩
              exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hmem⟩
        · refine Or.inl ⟨A.preimage Fin.succ (fun _ _ _ _ h ↦ Fin.succ_inj.mp h), ?_⟩
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [f₀, h0]
          · dsimp only [f₀]
            rw [Finset.mem_map]
            refine ⟨fun ⟨a, ha, hae⟩ ↦ ?_, fun hmem ↦ ⟨j, Finset.mem_preimage.mpr hmem, rfl⟩⟩
            have haeq : a = j := Fin.succ_inj.mp hae
            subst haeq
            exact Finset.mem_preimage.mp ha
      rw [huniv, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hf₀_inj h),
        Finset.sum_image (fun _ _ _ _ h ↦ hf₁_inj h), sub_mul, one_mul, Finset.mul_sum,
        sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun U _ ↦ ?_
        have hcard : (f₀ U).card = U.card := Finset.card_map _
        have hsum : ∑ i ∈ f₀ U, (s :: S)[i] = ∑ i ∈ U, S[i] := by
          dsimp only [f₀]
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
        rw [hcard, hsum]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        have h0 : (0 : Fin (S.length + 1)) ∉ U.map (Fin.succEmb S.length) := by simp
        have hcard : (f₁ U).card = U.card + 1 := by
          dsimp only [f₁]
          rw [Finset.card_insert_of_notMem h0, Finset.card_map]
        have hsum : ∑ i ∈ f₁ U, (s :: S)[i] = s + ∑ i ∈ U, S[i] := by
          dsimp only [f₁]
          rw [Finset.sum_insert h0, Finset.sum_map]
          rfl
        rw [hcard, hsum, pow_succ, pow_add]
        ring

private theorem sum_neg_one_pow_card_univ {m : ℕ} (hm : 0 < m) [CommRing R] :
    ∑ U : Finset (Fin m), (-1 : R) ^ U.card = 0 := by
  have h := prod_one_sub_pow_eq_sum_subseq (1 : R) (List.replicate m 0)
  simp only [sub_self, List.map_replicate, List.prod_replicate, zero_pow hm.ne', one_pow,
    mul_one] at h
  have hbij :
      (∑ U : Finset (Fin (List.replicate m 0).length), (-1 : R) ^ U.card) =
        ∑ U : Finset (Fin m), (-1 : R) ^ U.card :=
    Finset.sum_bij
      (fun U _ ↦ U.map (finCongr List.length_replicate).toEmbedding)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h' ↦ Finset.map_injective _ h')
      (fun U _ ↦ ⟨U.map (finCongr List.length_replicate.symm).toEmbedding, Finset.mem_univ _, by
        ext i; simp⟩)
      (fun U _ ↦ by simp)
  exact hbij.symm.trans h.symm

private theorem prod_map_mul_qInt [CommRing R] (r : R) (S : List ℕ) :
    (1 - r) ^ S.length * (S.map (QAnalogue.qInt r)).prod =
      (S.map fun s ↦ 1 - r ^ s).prod := by
  induction S with
  | nil => simp
  | cons s S ih =>
      simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
      calc (1 - r) ^ S.length * (1 - r) *
            (QAnalogue.qInt r s * (S.map (QAnalogue.qInt r)).prod)
          = ((1 - r) * QAnalogue.qInt r s) *
              ((1 - r) ^ S.length * (S.map (QAnalogue.qInt r)).prod) := by ring
        _ = (1 - r ^ s) * (S.map fun s ↦ 1 - r ^ s).prod := by
          rw [QAnalogue.one_sub_mul_qInt, ih]

/-- Over any commutative ring `R`, for any nonempty `S : List ℕ` and `r : R`,
`\sum_{U \subseteq S} (-1)^{|U|} [\Sigma U]_r = -(1 - r)^{|S| - 1} \prod_{v \in S} [v]_r`. -/
theorem sum_subseq_qInt_eq_neg_prod_qInt [CommRing R] (r : R) {S : List ℕ} (hS : S ≠ []) :
    ∑ U : Finset (Fin S.length), (-1 : R) ^ U.card * QAnalogue.qInt r (∑ i ∈ U, S[i]) =
      -(1 - r) ^ (S.length - 1) * (S.map (QAnalogue.qInt r)).prod := by
  have hpoly :
      ∑ U : Finset (Fin S.length),
          (-1 : Polynomial ℤ) ^ U.card * QAnalogue.qInt Polynomial.X (∑ i ∈ U, S[i]) =
        -(1 - Polynomial.X) ^ (S.length - 1) * (S.map (QAnalogue.qInt Polynomial.X)).prod := by
    have hne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_one,
        Polynomial.coeff_zero] at h1
      omega
    apply mul_right_cancel₀ hne
    have hlen : 1 ≤ S.length := List.length_pos_of_ne_nil hS
    calc (∑ U : Finset (Fin S.length),
            (-1 : Polynomial ℤ) ^ U.card * QAnalogue.qInt Polynomial.X (∑ i ∈ U, S[i])) *
          (1 - Polynomial.X)
        = ∑ U : Finset (Fin S.length),
            (-1 : Polynomial ℤ) ^ U.card * (1 - Polynomial.X ^ (∑ i ∈ U, S[i])) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [mul_assoc, mul_comm (QAnalogue.qInt Polynomial.X _) _, QAnalogue.one_sub_mul_qInt]
      _ = ∑ U : Finset (Fin S.length), (-1 : Polynomial ℤ) ^ U.card -
          ∑ U : Finset (Fin S.length),
            (-1 : Polynomial ℤ) ^ U.card * Polynomial.X ^ (∑ i ∈ U, S[i]) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = -(S.map fun s ↦ 1 - (Polynomial.X : Polynomial ℤ) ^ s).prod := by
          rw [sum_neg_one_pow_card_univ hlen, zero_sub, prod_one_sub_pow_eq_sum_subseq]
      _ = -(1 - Polynomial.X) ^ (S.length - 1) * (S.map (QAnalogue.qInt Polynomial.X)).prod *
            (1 - Polynomial.X) := by
          rw [neg_mul, neg_mul, neg_inj, mul_right_comm, ← pow_succ,
            Nat.sub_add_cancel hlen, prod_map_mul_qInt]
  let φ : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) r
  have hφX : φ Polynomial.X = r := by
    simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hφ : ∀ v : ℕ, φ (QAnalogue.qInt Polynomial.X v) = QAnalogue.qInt r v := fun v ↦ by
    rw [QAnalogue.map_qInt, hφX]
  have hφ_map : (S.map (QAnalogue.qInt Polynomial.X)).map φ = S.map (QAnalogue.qInt r) := by
    simp only [List.map_map, Function.comp_def, hφ]
  have hmapped := congrArg φ hpoly
  rw [map_sum, map_mul, map_neg, map_pow, map_sub, map_one, map_list_prod, hφ_map] at hmapped
  simpa only [map_mul, map_pow, map_neg, map_one, hφX, hφ] using hmapped

end QInteger

/-! ### 2. Generalized $p$-Fibonacci Numbers and Compositions Avoiding Multiples of `p` -/

section GeneralizedFibonacci

/-- The `n`-th generalized Fibonacci number of order `p`, denoted `s_n^{(p)}`. -/
@[nolint defsWithUnderscore]
def pFib (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if n + 1 < p then 2 ^ n
      else ∑ k : Fin p, pFib p (n - k.1)
termination_by n => n

@[simp] theorem pFib_zero (p : ℕ) : pFib p 0 = 0 := by
  rw [pFib]

theorem pFib_of_lt {p n : ℕ} (hn : 0 < n) (hnp : n < p) : pFib p n = 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
      rw [pFib, ite_eq_left hnp]
      rfl

theorem pFib_of_le {p n : ℕ} (hpn : p ≤ n) (hp : 0 < p) :
    pFib p n = ∑ j ∈ Finset.Icc 1 p, pFib p (n - j) := by
  cases n with
  | zero => omega
  | succ m =>
      rw [pFib, ite_eq_right (by omega)]
      refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ heq
        exact Fin.ext (by omega)
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp; omega
      · intro k _
        rw [Nat.succ_sub_succ_eq_sub]

/-- The finite set `\Comp_n^{(p)}` of strong compositions of `n` having no part divisible by `p`.
-/
@[nolint defsWithUnderscore]
def compsAvoidMult (p n : ℕ) : Finset (List ℕ+) :=
  (NSym.compsOfWeight n).filter fun α ↦ ∀ a ∈ α, ¬ p ∣ (a : ℕ)

@[simp] theorem mem_compsAvoidMult_iff {p n : ℕ} {α : List ℕ+} :
    α ∈ compsAvoidMult p n ↔ NSym.compWeight α = n ∧ ∀ a ∈ α, ¬ p ∣ (a : ℕ) := by
  rw [compsAvoidMult, Finset.mem_filter, NSym.mem_compsOfWeight_iff]

private def mkPNat (m : ℕ) (hm : 0 < m) : ℕ+ := ⟨m, hm⟩

private theorem mkPNat_val (m : ℕ) (hm : 0 < m) : (mkPNat m hm : ℕ) = m := rfl

private theorem dropLast_append_getLast {α : List ℕ+} (h : α ≠ []) :
    α.dropLast ++ [α.getLast h] = α := by
  induction α with
  | nil => exact absurd rfl h
  | cons a t ih =>
      cases t with
      | nil => simp
      | cons b u =>
          have ht : b :: u ≠ [] := List.cons_ne_nil _ _
          simpa [List.dropLast_cons_of_ne_nil ht, List.getLast_cons ht] using ih ht

private theorem compWeight_dropLast_add_getLast {α : List ℕ+} (h : α ≠ []) :
    NSym.compWeight α.dropLast + (α.getLast h : ℕ) = NSym.compWeight α := by
  conv_rhs => rw [← dropLast_append_getLast h, NSym.compWeight_append, NSym.compWeight_singleton]

private theorem mem_dropLast_of_mem {α : List ℕ+} {x : ℕ+} (hx : x ∈ α.dropLast) : x ∈ α := by
  cases α with
  | nil => simp at hx
  | cons a t =>
      cases t with
      | nil => simp at hx
      | cons b u =>
          have hcat : (a :: b :: u).dropLast ++ [(a :: b :: u).getLast (List.cons_ne_nil _ _)] =
              a :: b :: u := dropLast_append_getLast _
          rw [← hcat]
          exact List.mem_append_left _ hx

private theorem mem_le_compWeight {α : List ℕ+} {a : ℕ+} (ha : a ∈ α) :
    (a : ℕ) ≤ NSym.compWeight α := by
  induction α with
  | nil => simp at ha
  | cons b t ih =>
      rcases List.mem_cons.mp ha with rfl | hat
      · simp [NSym.compWeight_cons]
      · exact (ih hat).trans (by simp [NSym.compWeight_cons])

private theorem dropLast_append_singleton (β : List ℕ+) (x : ℕ+) :
    (β ++ [x]).dropLast = β := by
  induction β with
  | nil => simp
  | cons a t ih =>
      have ht : t ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil _ _)
      rw [List.cons_append, List.dropLast_cons_of_ne_nil ht, ih]

private theorem getLast_append_singleton (β : List ℕ+) (x : ℕ+) :
    (β ++ [x]).getLast (List.append_ne_nil_of_right_ne_nil β (List.cons_ne_nil _ _)) = x := by
  simp

private theorem card_compsAvoidMult_lt (p n : ℕ) (hnp : n < p) :
    (compsAvoidMult p n).card = 2 ^ (n - 1) := by
  have heq : compsAvoidMult p n = NSym.compsOfWeight n := by
    ext α
    rw [mem_compsAvoidMult_iff, NSym.mem_compsOfWeight_iff, and_iff_left_iff_imp]
    intro hw a ha hdvd
    have hle : (a : ℕ) ≤ n := hw ▸ mem_le_compWeight ha
    have hap : p ≤ (a : ℕ) := Nat.le_of_dvd a.pos hdvd
    omega
  rw [heq, NSym.card_compsOfWeight]

private theorem compsAvoidMult_eq_small_union_large (p n : ℕ) (hp : 1 < p) (hpn : p ≤ n) :
    (compsAvoidMult p n).card =
      (∑ j ∈ Finset.Icc 1 (p - 1), (compsAvoidMult p (n - j)).card) +
        (if p < n then (compsAvoidMult p (n - p)).card else 0) := by
  let step : ℕ → Finset (List ℕ+) := fun m ↦
    if hm : 1 ≤ m then (compsAvoidMult p (n - m)).image (fun β ↦ β ++ [mkPNat m hm]) else ∅
  let small : Finset (List ℕ+) := (Finset.Icc 1 (p - 1)).biUnion step
  have hsmall_card :
      small.card = ∑ j ∈ Finset.Icc 1 (p - 1), (compsAvoidMult p (n - j)).card := by
    dsimp only [small]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      dsimp only [step]
      rw [dite_eq_left hm1, Finset.card_image_of_injective _ (fun β₁ β₂ h ↦
        (List.append_left_inj _).mp h)]
    · intro m₁ hm₁ m₂ hm₂ hne
      have hm1 : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
      have hm2 : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
      change Disjoint (step m₁) (step m₂)
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      dsimp only [step] at h₁ h₂
      rw [dite_eq_left hm1] at h₁
      rw [dite_eq_left hm2] at h₂
      rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨β₂, _, heq⟩
      have hlast := congrArg List.getLast? heq
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq] at hlast
      exact hne (congrArg PNat.val hlast).symm
  have hsmall_sub : small ⊆ compsAvoidMult p n := by
    intro α hα
    dsimp only [small] at hα
    rw [Finset.mem_biUnion] at hα
    rcases hα with ⟨m, hm, hαm⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmp : m ≤ p - 1 := (Finset.mem_Icc.mp hm).2
    dsimp only [step] at hαm
    rw [dite_eq_left hm1] at hαm
    rcases Finset.mem_image.mp hαm with ⟨β, hβ, rfl⟩
    rw [mem_compsAvoidMult_iff] at hβ ⊢
    refine ⟨?_, ?_⟩
    · rw [NSym.compWeight_append, NSym.compWeight_singleton, hβ.1, mkPNat_val]; omega
    · intro a ha
      rcases List.mem_append.mp ha with haβ | ham
      · exact hβ.2 a haβ
      · rw [List.mem_singleton] at ham
        subst ham
        intro hdvd
        exact absurd (Nat.le_of_dvd hm1 hdvd) (by omega)
  have hmem_small : ∀ α ∈ compsAvoidMult p n,
      ∀ (hα : α ≠ []), (α.getLast hα : ℕ) < p → α ∈ small := by
    intro α hα hαne hlt
    rw [mem_compsAvoidMult_iff] at hα
    let m : ℕ := α.getLast hαne
    have hm1 : 1 ≤ m := (α.getLast hαne).pos
    have hm_mem : m ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
    dsimp only [small]
    rw [Finset.mem_biUnion]
    refine ⟨m, hm_mem, ?_⟩
    dsimp only [step]
    rw [dite_eq_left hm1, Finset.mem_image]
    refine ⟨α.dropLast, ?_, ?_⟩
    · rw [mem_compsAvoidMult_iff]
      refine ⟨?_, fun a ha ↦ hα.2 a (mem_dropLast_of_mem ha)⟩
      have hw := compWeight_dropLast_add_getLast hαne
      rw [hα.1] at hw
      dsimp [m]
      omega
    · have hlast : mkPNat m hm1 = α.getLast hαne := PNat.eq rfl
      rw [hlast]
      exact dropLast_append_getLast hαne
  by_cases hlt : p < n
  · rw [ite_eq_left hlt]
    let bump : List ℕ+ → List ℕ+ := fun β ↦
      if hβ : β = [] then []
      else β.dropLast ++ [mkPNat ((β.getLast hβ : ℕ) + p) (by omega)]
    let large : Finset (List ℕ+) := (compsAvoidMult p (n - p)).image bump
    have hlarge_inj : Set.InjOn bump (compsAvoidMult p (n - p)) := by
      intro β₁ hβ₁ β₂ hβ₂ heq
      rw [Finset.mem_coe, mem_compsAvoidMult_iff] at hβ₁ hβ₂
      have h1ne : β₁ ≠ [] := fun h0 ↦ by rw [h0, NSym.compWeight_nil] at hβ₁; omega
      have h2ne : β₂ ≠ [] := fun h0 ↦ by rw [h0, NSym.compWeight_nil] at hβ₂; omega
      dsimp only [bump] at heq
      rw [dite_eq_right h1ne, dite_eq_right h2ne] at heq
      have hdrop : β₁.dropLast = β₂.dropLast := by
        simpa [dropLast_append_singleton] using congrArg List.dropLast heq
      have hlast : (β₁.getLast h1ne : ℕ) + p = (β₂.getLast h2ne : ℕ) + p := by
        have hl := congrArg List.getLast? heq
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq] at hl
        exact congrArg PNat.val hl
      have hget : β₁.getLast h1ne = β₂.getLast h2ne := PNat.eq (by omega)
      rw [← dropLast_append_getLast h1ne, ← dropLast_append_getLast h2ne, hdrop, hget]
    have hlarge_card : large.card = (compsAvoidMult p (n - p)).card :=
      Finset.card_image_of_injOn hlarge_inj
    have hlarge_sub : large ⊆ compsAvoidMult p n := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
      rw [mem_compsAvoidMult_iff] at hβ
      have hβne : β ≠ [] := fun h0 ↦ by rw [h0, NSym.compWeight_nil] at hβ; omega
      dsimp only [bump]
      rw [dite_eq_right hβne, mem_compsAvoidMult_iff]
      refine ⟨?_, ?_⟩
      · rw [NSym.compWeight_append, NSym.compWeight_singleton, mkPNat_val]
        have hw := compWeight_dropLast_add_getLast hβne
        rw [hβ.1] at hw
        omega
      · intro a ha
        rcases List.mem_append.mp ha with ha' | ha'
        · exact hβ.2 a (mem_dropLast_of_mem ha')
        · rw [List.mem_singleton] at ha'
          subst ha'
          intro hdvd
          have : p ∣ (β.getLast hβne : ℕ) := (Nat.dvd_add_left (dvd_refl p)).mp hdvd
          exact hβ.2 _ (List.getLast_mem hβne) this
    have hdisj : Disjoint small large := by
      rw [Finset.disjoint_left]
      intro α hS hL
      dsimp only [small] at hS
      rw [Finset.mem_biUnion] at hS
      rcases hS with ⟨m, hm, hαm⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmp : m ≤ p - 1 := (Finset.mem_Icc.mp hm).2
      dsimp only [step] at hαm
      rw [dite_eq_left hm1] at hαm
      rcases Finset.mem_image.mp hαm with ⟨β₁, _, rfl⟩
      rcases Finset.mem_image.mp hL with ⟨β₂, hβ₂, heq⟩
      rw [mem_compsAvoidMult_iff] at hβ₂
      have hβ₂ne : β₂ ≠ [] := fun h0 ↦ by rw [h0, NSym.compWeight_nil] at hβ₂; omega
      dsimp only [bump] at heq
      rw [dite_eq_right hβ₂ne] at heq
      have hlast := congrArg List.getLast? heq
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq] at hlast
      have hval := congrArg PNat.val hlast
      rw [mkPNat_val, mkPNat_val] at hval
      have := (β₂.getLast hβ₂ne).pos
      omega
    have hunion : compsAvoidMult p n = small ∪ large := by
      refine Finset.Subset.antisymm (fun α hα ↦ ?_) (Finset.union_subset hsmall_sub hlarge_sub)
      have hαne : α ≠ [] := fun h0 ↦ by
        rw [mem_compsAvoidMult_iff, h0, NSym.compWeight_nil] at hα; omega
      by_cases hlast : (α.getLast hαne : ℕ) < p
      · exact Finset.mem_union_left _ (hmem_small α hα hαne hlast)
      · rw [mem_compsAvoidMult_iff] at hα
        have hndvd : ¬ p ∣ (α.getLast hαne : ℕ) := hα.2 _ (List.getLast_mem hαne)
        have hgt : p < (α.getLast hαne : ℕ) := by
          rcases Nat.lt_or_eq_of_le (not_lt.mp hlast) with h1 | h1
          · exact h1
          · exact absurd (h1 ▸ dvd_refl p) hndvd
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        let x : ℕ+ := mkPNat ((α.getLast hαne : ℕ) - p) (by omega)
        let β : List ℕ+ := α.dropLast ++ [x]
        have hβne : β ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        refine ⟨β, ?_, ?_⟩
        · rw [mem_compsAvoidMult_iff]
          refine ⟨?_, ?_⟩
          · dsimp only [β, x]
            rw [NSym.compWeight_append, NSym.compWeight_singleton, mkPNat_val]
            have hw := compWeight_dropLast_add_getLast hαne
            rw [hα.1] at hw
            omega
          · intro a ha
            rcases List.mem_append.mp ha with ha' | ha'
            · exact hα.2 a (mem_dropLast_of_mem ha')
            · rw [List.mem_singleton] at ha'
              subst ha'
              intro hdvd
              have hdiv : p ∣ (α.getLast hαne : ℕ) := by
                have heq : (α.getLast hαne : ℕ) = (x : ℕ) + p := by
                  dsimp [x]; rw [mkPNat_val]; omega
                rw [heq]
                exact dvd_add hdvd (dvd_refl p)
              exact hndvd hdiv
        · dsimp only [bump]
          rw [dite_eq_right hβne]
          have hdrop : β.dropLast = α.dropLast := dropLast_append_singleton _ _
          have hget : (β.getLast hβne : ℕ) = (α.getLast hαne : ℕ) - p := by
            simp [β, x, mkPNat_val]
          rw [hdrop]
          have hlast_eq : mkPNat ((β.getLast hβne : ℕ) + p) (by omega) = α.getLast hαne :=
            PNat.eq (by rw [mkPNat_val]; omega)
          rw [hlast_eq]
          exact dropLast_append_getLast hαne
    rw [hunion, Finset.card_union_of_disjoint hdisj, hsmall_card, hlarge_card]
  · rw [ite_eq_right hlt, add_zero]
    have hnp : n = p := by omega
    have huniv : compsAvoidMult p n = small := by
      refine Finset.Subset.antisymm (fun α hα ↦ ?_) hsmall_sub
      have hαne : α ≠ [] := fun h0 ↦ by
        rw [mem_compsAvoidMult_iff, h0, NSym.compWeight_nil] at hα; omega
      have hαmem := hα
      rw [mem_compsAvoidMult_iff] at hα
      have hle : (α.getLast hαne : ℕ) ≤ p := by
        have := mem_le_compWeight (List.getLast_mem hαne)
        omega
      have hne_p : (α.getLast hαne : ℕ) ≠ p := fun hEq ↦
        hα.2 _ (List.getLast_mem hαne) (hEq ▸ dvd_refl p)
      exact hmem_small α hαmem hαne (by omega)
    rw [huniv, hsmall_card]

/-- Cardinality of `\Comp_n^{(p)}` equals the generalized Fibonacci number `s_n^{(p)}`
(`pFib p n`) for all `1 ≤ n` and `1 < p`. -/
theorem card_compsAvoidMult_eq_pFib {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) :
    (compsAvoidMult p n).card = pFib p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hnp : n < p
      · rw [card_compsAvoidMult_lt p n hnp, pFib_of_lt (by omega) hnp]
      · have hpn : p ≤ n := not_lt.mp hnp
        rw [compsAvoidMult_eq_small_union_large p n hp hpn, pFib_of_le hpn (by omega)]
        have hsum1 :
            ∑ j ∈ Finset.Icc 1 (p - 1), (compsAvoidMult p (n - j)).card =
              ∑ j ∈ Finset.Icc 1 (p - 1), pFib p (n - j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjp : j ≤ p - 1 := (Finset.mem_Icc.mp hj).2
          exact ih (n - j) (by omega) (by omega)
        rw [hsum1]
        have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hp_not : p ∉ Finset.Icc 1 (p - 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hp_not]
        by_cases hlt : p < n
        · rw [ite_eq_left hlt, ih (n - p) (by omega) (by omega), add_comm]
        · have hnp_eq : n = p := by omega
          rw [ite_eq_right hlt, hnp_eq, Nat.sub_self, pFib_zero, add_zero, zero_add]

end GeneralizedFibonacci

end Papers.arxiv_2504_09709
