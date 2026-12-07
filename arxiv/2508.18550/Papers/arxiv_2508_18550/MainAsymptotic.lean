module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalization of Diophantine
   Tuples", arXiv:2508.18550 (v5), https://arxiv.org/abs/2508.18550. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_18550.ShparlinskiSeparation

import PaperLib.NumberTheory.ExponentialSum.MulCharPoly

/-!
# Weight-Stratified Character Sum Bounds and Main Asymptotic Formula

This module completes the formalization of Zijie Gu's *A Generalisation of Diophantine Tuples*
(`arXiv:2508.18550v5`, staged revision dated `2025-12-02`) by bounding the weight-$1$ and
higher-weight character sums $R(\varepsilon)$, evaluating $\mathrm{Card}(D)$, and proving the main
asymptotic formula for $N_f^{\binom{[m]}{d}}(q)$ over finite fields of odd characteristic:

1. **Real-power bridge & product fibers**: `natCast_rpow_sub_half_eq_pow_mul_sqrt`,
   `card_filter_prod_eq_of_ne_zero`, and `card_filter_prod_eq_zero`.
2. **Weight-$1$ & higher-weight character sums**: exact weight-$1$ decomposition, Weil + Bernoulli
   bounds, degree-regime bounds, and Shparlinski + Weil $O(|F|^{m - 1})$ higher-weight bounds.
3. **Main asymptotic formulas & witnesses**: $\mathrm{Card}(D)$ and $N_f^{\binom{[m]}{d}}(q)$
   bounds across $\deg f \ge 2$, $\deg f = 1$, and $d = 2, f = X + 1$, plus joint witnesses over
   $\mathbb{Z}/7\mathbb{Z}$ and $\mathbb{Z}/13\mathbb{Z}$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2508_18550`:

- `weil_mulChar_eval_bound`,
  `natCast_rpow_sub_half_eq_pow_mul_sqrt`, `card_filter_prod_eq_of_ne_zero`,
  `card_filter_prod_eq_zero`, `genDiophantineCharSum_of_hammingWt_eq_one_eq`,
  `abs_genDiophantineCharSum_le_of_hammingWt_eq_one_sqrt`,
  `abs_genDiophantineCharSum_le_of_hammingWt_eq_one`,
  `genDiophantineCharSum_le_of_hammingWt_eq_one`,
  `abs_genDiophantineCharSum_le_of_hammingWt_eq_one_of_natDegree_eq_one`,
  `abs_genDiophantineCharSum_le_rpow_of_hammingWt_eq_one`,
  `abs_genDiophantineCharSum_le_of_hammingWt_eq_one_of_two_le_natDegree`,
  `abs_genDiophantineCharSum_le_natDegree_mul_rpow_of_hammingWt_eq_one`
- `higherWeightErrorConst`, `abs_genDiophantineCharSum_le_of_one_lt_hammingWt`,
  `exists_const_abs_genDiophantineCharSum_le_of_one_lt_hammingWt`
- `genDiophantineSolErrorConst`, `abs_genDiophantineSolCount_sub_pow_le`,
  `exists_const_genDiophantineSolCount_sub_pow_le_of_two_le_natDegree`,
  `exists_const_genDiophantineSolCount_sub_pow_le_of_natDegree_eq_one`,
  `exists_const_genDiophantineSolCount_sub_pow_le`
- `genDiophantineMainErrorConst`, `abs_genDiophantineTupleCount_sub_mainTerm_le_of_isAdmissible`,
  `exists_const_genDiophantineTupleCount_sub_le_of_two_le_natDegree`,
  `exists_const_genDiophantineTupleCount_sub_le_of_natDegree_eq_one`,
  `exists_const_genDiophantineTupleCount_sub_le`,
  `exists_const_classical_diophantineTupleCount_sub_le`,
  `not_exists_const_card_compl_genDiophantineConfSet_le`,
  `nonvacuity_mainTheorem_deg_one_zmod_seven`,
  `isGenDiophantineTuple_two_three_eleven_zmod_thirteen`,
  `nonvacuity_mainTheorem_deg_two_zmod_thirteen`

## Source correspondence

`A_Generalization_of_Diophantine_Tuples.tex`:
- Section 1, Eq. (1.2) (lines 58–61) & Theorem 1.5 (lines 98–109):
  `exists_const_classical_diophantineTupleCount_sub_le`, `genDiophantineMainErrorConst`,
  `abs_genDiophantineTupleCount_sub_mainTerm_le_of_isAdmissible`,
  `exists_const_genDiophantineTupleCount_sub_le_of_two_le_natDegree`,
  `exists_const_genDiophantineTupleCount_sub_le_of_natDegree_eq_one`,
  `exists_const_genDiophantineTupleCount_sub_le`, `nonvacuity_mainTheorem_deg_one_zmod_seven`,
  `nonvacuity_mainTheorem_deg_two_zmod_thirteen`.
- Section 2, Theorem 2.2 (lines 147–152): `weil_mulChar_eval_bound`.
- Section 3 & Section 4, Claim 3.2 (lines 198–208, 414–427):
  `not_exists_const_card_compl_genDiophantineConfSet_le`,
  `genDiophantineSolErrorConst`, `abs_genDiophantineSolCount_sub_pow_le`,
  `exists_const_genDiophantineSolCount_sub_pow_le_of_two_le_natDegree`,
  `exists_const_genDiophantineSolCount_sub_pow_le_of_natDegree_eq_one`,
  `exists_const_genDiophantineSolCount_sub_pow_le`.
- Section 4, Lemma 4.1 & Remark 4.3 (lines 230–271):
  `card_filter_prod_eq_of_ne_zero`, `card_filter_prod_eq_zero`,
  `genDiophantineCharSum_of_hammingWt_eq_one_eq`,
  `abs_genDiophantineCharSum_le_of_hammingWt_eq_one_sqrt`,
  `abs_genDiophantineCharSum_le_of_hammingWt_eq_one`,
  `genDiophantineCharSum_le_of_hammingWt_eq_one`,
  `abs_genDiophantineCharSum_le_of_hammingWt_eq_one_of_natDegree_eq_one`,
  `abs_genDiophantineCharSum_le_rpow_of_hammingWt_eq_one`,
  `abs_genDiophantineCharSum_le_of_hammingWt_eq_one_of_two_le_natDegree`,
  `abs_genDiophantineCharSum_le_natDegree_mul_rpow_of_hammingWt_eq_one`.
- Section 4, Lemma 4.4 (lines 273–279, 357–412):
  `higherWeightErrorConst`, `abs_genDiophantineCharSum_le_of_one_lt_hammingWt`,
  `exists_const_abs_genDiophantineCharSum_le_of_one_lt_hammingWt`.

## Formalization notes

- `not_exists_const_card_compl_genDiophantineConfSet_le` disproves the literal bound
  $\mathrm{Card}(\mathbb{F}_q^m \setminus \mathrm{Conf}_m(\mathbb{F}_q)) = O(q^{m - 1})$ stated
  on line 198 of Section 3 for the defined set $\mathrm{Conf}_m(\mathbb{F}_q) \subseteq \pi(D)$
  (repaired via the non-injective diagonal bound in `CharacterConversion`).
-/

public section

namespace Papers.arxiv_2508_18550

open Polynomial

/-! ### 1. Weil estimate recall, real-power bridge helper, and product-fiber counts -/

/-- Weil's polynomial multiplicative character sum bound (Section 2, Theorem 2.2; recalled from
`ExponentialSum.norm_sum_mulChar_eval_le_of_orderOf_eq`): if `χ : MulChar F ℂ` has order `e` and
`f : F[X]` is not an `e`-th power in `(AlgebraicClosure F)[X]`, then
`‖∑ x : F, χ (f.eval x)‖ ≤ (deg f - 1) * √|F|`. -/
theorem weil_mulChar_eval_bound {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} {e : ℕ} (he : orderOf χ = e) {f : F[X]}
    (hf : ¬ ∃ g : (AlgebraicClosure F)[X],
      f.map (algebraMap F (AlgebraicClosure F)) = g ^ e) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) :=
  ExponentialSum.norm_sum_mulChar_eval_le_of_orderOf_eq he hf

/-- For positive `q : ℕ` and `1 ≤ m`, `(q : ℝ) ^ ((m : ℝ) - 1 / 2)` equals
`(q : ℝ) ^ (m - 1) * Real.sqrt q`. -/
theorem natCast_rpow_sub_half_eq_pow_mul_sqrt {q m : ℕ} (hq : 0 < q) (hm : 1 ≤ m) :
    (q : ℝ) ^ ((m : ℝ) - 1 / 2) = (q : ℝ) ^ (m - 1) * Real.sqrt q := by
  have hexp : (m : ℝ) - 1 / 2 = ((m - 1 : ℕ) : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hexp, Real.rpow_add (Nat.cast_pos.mpr hq), Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Over a finite field `F` with `1 ≤ d`, for every nonzero `x : F`, exactly
`(Fintype.card F - 1) ^ (d - 1)` tuples `a : Fin d → F` satisfy `∏ i, a i = x`. -/
theorem card_filter_prod_eq_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) {x : F} (hx : x ≠ 0) :
    (Finset.univ.filter fun a : Fin d → F ↦ (∏ i, a i) = x).card =
      (Fintype.card F - 1) ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hcard_u : (Finset.univ : Finset (Fin k → Fˣ)).card = (Fintype.card F - 1) ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units]
  rw [Nat.succ_sub_one, ← hcard_u]; symm
  refine Finset.card_bij
    (fun (u : Fin k → Fˣ) _ ↦ Fin.cons (x * (∏ j : Fin k, (u j : F))⁻¹) (fun j ↦ (u j : F)))
    (fun u _ ↦ ?_) (fun _ _ _ _ h12 ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter, Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
    exact ⟨Finset.mem_univ _, inv_mul_cancel_right₀
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (u j).ne_zero) x⟩
  · ext j; simpa only [Fin.cons_succ] using congrFun h12 j.succ
  · have hprod : a 0 * (∏ j : Fin k, a j.succ) = x := by
      rw [← Fin.prod_univ_succ]; exact (Finset.mem_filter.mp ha).2
    have htail_ne : (∏ j : Fin k, a j.succ) ≠ 0 := fun h0 ↦ hx (by rw [← hprod, h0, mul_zero])
    let u : Fin k → Fˣ := fun j ↦
      Units.mk0 (a j.succ) (Finset.prod_ne_zero_iff.mp htail_ne j (Finset.mem_univ j))
    refine ⟨u, Finset.mem_univ _, funext fun i ↦ Fin.cases ?_ (fun j ↦ by simp [u]) i⟩
    simp only [Fin.cons_zero, u, Units.val_mk0]; rw [← hprod, mul_inv_cancel_right₀ htail_ne]

/-- Over a finite field `F`, exactly `(Fintype.card F) ^ d - (Fintype.card F - 1) ^ d` tuples
`a : Fin d → F` satisfy `∏ i, a i = 0`. -/
theorem card_filter_prod_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} :
    (Finset.univ.filter fun a : Fin d → F ↦ (∏ i, a i) = 0).card =
      (Fintype.card F) ^ d - (Fintype.card F - 1) ^ d := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d → F))) (fun a : Fin d → F ↦ (∏ i, a i) = 0)
  have huniv : (Finset.univ : Finset (Fin d → F)).card = (Fintype.card F) ^ d := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hne_zero : (Finset.univ.filter fun a : Fin d → F ↦ ¬ (∏ i, a i) = 0).card =
      (Fintype.card F - 1) ^ d := by
    have hcard_u : (Finset.univ : Finset (Fin d → Fˣ)).card = (Fintype.card F - 1) ^ d := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units]
    rw [← hcard_u]; symm
    refine Finset.card_bij (fun (u : Fin d → Fˣ) _ ↦ fun i ↦ (u i : F))
      (fun u _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.prod_ne_zero_iff.mpr fun i _ ↦ (u i).ne_zero⟩)
      (fun _ _ _ _ h12 ↦ funext fun i ↦ Units.ext (congrFun h12 i)) (fun a ha ↦ ?_)
    have ha_ne := Finset.prod_ne_zero_iff.mp (Finset.mem_filter.mp ha).2
    exact ⟨fun i ↦ Units.mk0 (a i) (ha_ne i (Finset.mem_univ i)), Finset.mem_univ _,
      funext fun _ ↦ rfl⟩
  rw [hne_zero, huniv] at hpart; omega

/-! ### 2. Weight-1 character sum evaluation and degree-dependent bounds -/

section WeightOne

private lemma le_of_hammingWt_eq_one {d m : ℕ} {ε : subsetFamily m d → Fin 2}
    (hwt : hammingWt ε = 1) : d ≤ m := by
  obtain ⟨A, -⟩ := hammingWt_eq_one_iff.mp hwt
  simpa [mem_subsetFamily_iff.mp A.2] using Finset.card_le_card (Finset.subset_univ A.1)

private lemma abs_quadraticChar_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    |(quadraticChar F a : ℝ)| ≤ 1 := by
  rcases quadraticChar_isQuadratic F a with h | h | h <;> rw [h] <;> norm_num

private lemma pow_sub_one_le_rpow_sub_half {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (q : ℝ) ^ (m - 1) ≤ (q : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  rw [natCast_rpow_sub_half_eq_pow_mul_sqrt (Nat.pos_of_ne_zero (by omega)) hm]
  exact le_mul_of_one_le_right (by positivity)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq))

private lemma pow_succ_le_mul_sub_one_pow_add {q : ℕ} (hq : 1 ≤ q) :
    ∀ k : ℕ, q ^ (k + 1) ≤ q * (q - 1) ^ k + k * q ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := Nat.mul_le_mul_left q (pow_succ_le_mul_sub_one_pow_add hq k)
    have hq_split : q * (q * (q - 1) ^ k) = q * (q - 1) ^ (k + 1) + q * (q - 1) ^ k := by
      conv_lhs => rw [show q * (q * (q - 1) ^ k) = q * ((q - 1 + 1) * (q - 1) ^ k) by
        rw [Nat.sub_add_cancel hq]]
      rw [pow_succ']; ring
    have hsub_le : q * (q - 1) ^ k ≤ q ^ (k + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_left q (Nat.pow_le_pow_left (Nat.sub_le q 1) k)
    calc
      q ^ (k + 1 + 1) ≤ q * (q * (q - 1) ^ k + k * q ^ k) := by rwa [pow_succ']
      _ = q * (q - 1) ^ (k + 1) + q * (q - 1) ^ k + k * q ^ (k + 1) := by
          rw [mul_add, hq_split, pow_succ']; ring
      _ ≤ q * (q - 1) ^ (k + 1) + q ^ (k + 1) + k * q ^ (k + 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left hsub_le _) _
      _ = q * (q - 1) ^ (k + 1) + (k + 1) * q ^ (k + 1) := by ring

private lemma sum_fiberwise_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (w : β → ℝ) :
    (∑ a : α, w (g a)) = ∑ x : β, ((Finset.univ.filter fun a : α ↦ g a = x).card : ℝ) * w x := by
  classical
  have hpart : ∀ x : β, (∑ a ∈ Finset.univ.filter (fun a : α ↦ g a = x), w (g a)) =
      ((Finset.univ.filter fun a : α ↦ g a = x).card : ℝ) * w x := fun x ↦ by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [← hpart]
  rw [← Finset.sum_biUnion fun x₁ _ x₂ _ hne ↦ Finset.disjoint_left.mpr fun a h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)]
  congr 1; ext a; simp

/-- Exact fiber decomposition of `genDiophantineCharSum` when `hammingWt ε = 1`:
$$R(\varepsilon) = |F|^{m - d} (|F| - 1)^{d - 1} \sum_{x \in F} \chi(f(x))
  + |F|^{m - d} \bigl(|F|^d - |F|(|F| - 1)^{d - 1}\bigr) \chi(f(0)).$$ -/
theorem genDiophantineCharSum_of_hammingWt_eq_one_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d m : ℕ} (hd : 1 ≤ d) (f : F[X])
    {ε : subsetFamily m d → Fin 2} (hwt : hammingWt ε = 1) :
    genDiophantineCharSum F f ε =
      (Fintype.card F : ℝ) ^ (m - d) * ((Fintype.card F : ℝ) - 1) ^ (d - 1) *
        (∑ x : F, (quadraticChar F (f.eval x) : ℝ)) +
      (Fintype.card F : ℝ) ^ (m - d) *
        ((Fintype.card F : ℝ) ^ d -
          (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ (d - 1)) *
        (quadraticChar F (f.eval 0) : ℝ) := by
  obtain ⟨A₀, hA₀_supp⟩ := Finset.card_eq_one.mp (hammingWt_def ε ▸ hwt)
  have hA₀_card : A₀.1.card = d := mem_subsetFamily_iff.mp A₀.2
  let eA : Fin d ≃ A₀.1 := (Fintype.equivOfCardEq (by simp [hA₀_card])).symm
  let splitA : ((Fin d → F) × ({j : Fin m // j ∉ A₀.1} → F)) ≃ (Fin m → F) :=
    { toFun := fun p i ↦ if hi : i ∈ A₀.1 then p.1 (eA.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
      invFun := fun a ↦ (fun k ↦ a (eA k).1, fun j ↦ a j.1)
      left_inv := fun ⟨_, _⟩ ↦ by ext k <;> [simp [(eA k).2]; simp [k.2]]
      right_inv := fun a ↦ by ext i; by_cases hi : i ∈ A₀.1 <;> simp [hi] }
  have hcompl_card : Fintype.card {j : Fin m // j ∉ A₀.1} = m - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA₀_card]
  have hprod_split : ∀ (b : Fin d → F) (c : {j : Fin m // j ∉ A₀.1} → F),
      ∏ i ∈ A₀.1, splitA (b, c) i = ∏ k : Fin d, b k := fun b c ↦ by
    rw [← Finset.prod_coe_sort A₀.1, ← Equiv.prod_comp eA]
    exact Finset.prod_congr rfl fun k _ ↦ by dsimp [splitA]; rw [dite_eq_left (eA k).2]; simp
  rw [genDiophantineCharSum_eq_sum_prod_vecSupport, hA₀_supp, Finset.sum_congr rfl fun a _ ↦
    Finset.prod_singleton _ _, ← Equiv.sum_comp splitA, Fintype.sum_prod_type]
  simp_rw [hprod_split, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcompl_card,
    nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
  set q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos (α := F)
  have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq1, Nat.cast_one]
  rw [sum_fiberwise_univ (fun b : Fin d → F ↦ ∏ k, b k)
    (fun x : F ↦ (quadraticChar F (f.eval x) : ℝ))]
  have hsum_zero := (Finset.add_sum_erase Finset.univ
    (fun x : F ↦ ((Finset.univ.filter fun b : Fin d → F ↦ (∏ k, b k) = x).card : ℝ) *
      (quadraticChar F (f.eval x) : ℝ)) (Finset.mem_univ 0)).symm
  have hchi_split := (Finset.add_sum_erase Finset.univ
    (fun x : F ↦ (quadraticChar F (f.eval x) : ℝ)) (Finset.mem_univ 0)).symm
  have herase_eq : (∑ x ∈ Finset.univ.erase (0 : F),
      ((Finset.univ.filter fun b : Fin d → F ↦ (∏ k, b k) = x).card : ℝ) *
        (quadraticChar F (f.eval x) : ℝ)) =
      ((q : ℝ) - 1) ^ (d - 1) *
        ∑ x ∈ Finset.univ.erase (0 : F), (quadraticChar F (f.eval x) : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [card_filter_prod_eq_of_ne_zero hd (Finset.mem_erase.mp hx).1, Nat.cast_pow, hq_sub]
  have hzero_card : ((Finset.univ.filter fun b : Fin d → F ↦ (∏ k, b k) = 0).card : ℝ) =
      (q : ℝ) ^ d - ((q : ℝ) - 1) ^ d := by
    rw [card_filter_prod_eq_zero,
      Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le q 1) d), Nat.cast_pow, Nat.cast_pow, hq_sub]
  have hpow_d : ((q : ℝ) - 1) ^ d + ((q : ℝ) - 1) ^ (d - 1) =
      (q : ℝ) * ((q : ℝ) - 1) ^ (d - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel hd]; rw [pow_succ']; ring
  rw [hsum_zero, herase_eq, hzero_card, hchi_split]
  linear_combination -(q : ℝ) ^ (m - d) * (quadraticChar F (f.eval 0) : ℝ) * hpow_d

/-- Weight-$1$ quadratic character sum bound (`Real.sqrt` form): for `ringChar F ≠ 2`, `1 ≤ d`,
admissible `f`, and `wt(ε) = 1`, `|R(ε)| ≤ (deg f - 1) |F|^{m - 1} √|F| + (d - 1) |F|^{m - 1}`. -/
theorem abs_genDiophantineCharSum_le_of_hammingWt_eq_one_sqrt {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d) {f : F[X]} (hf : IsAdmissible f)
    {ε : subsetFamily m d → Fin 2} (hwt : hammingWt ε = 1) :
    |genDiophantineCharSum F f ε| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) *
        ((Fintype.card F : ℝ) ^ (m - 1) * Real.sqrt (Fintype.card F)) +
      ((d - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) := by
  classical
  have hdm : d ≤ m := le_of_hammingWt_eq_one hwt
  set q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos (α := F)
  have hpow_combine : (q : ℝ) ^ (m - d) * (q : ℝ) ^ (d - 1) = (q : ℝ) ^ (m - 1) := by
    rw [← pow_add, show (m - d) + (d - 1) = m - 1 by omega]
  have hsub_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have hq_cast : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hcoeff1_le : (q : ℝ) ^ (m - d) * ((q : ℝ) - 1) ^ (d - 1) ≤ (q : ℝ) ^ (m - 1) := by
    rw [← hpow_combine]; exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsub_nonneg (by linarith) _) (by positivity)
  have hbern_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ d - (q : ℝ) * ((q : ℝ) - 1) ^ (d - 1) := by
    have hle := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsub_nonneg (sub_le_self (q : ℝ) zero_le_one) (d - 1)) (Nat.cast_nonneg q)
    have hqd : (q : ℝ) * (q : ℝ) ^ (d - 1) = (q : ℝ) ^ d := by
      conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    linarith
  have hbern_le : (q : ℝ) ^ d - (q : ℝ) * ((q : ℝ) - 1) ^ (d - 1) ≤
      ((d - 1 : ℕ) : ℝ) * (q : ℝ) ^ (d - 1) := by
    have hnat := Nat.sub_add_cancel hd ▸ pow_succ_le_mul_sub_one_pow_add hq1 (d - 1)
    have hcast : ((q ^ d : ℕ) : ℝ) ≤
        ((q * (q - 1) ^ (d - 1) + (d - 1) * q ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one,
      Nat.cast_mul, Nat.cast_pow] at hcast; linarith
  rw [genDiophantineCharSum_of_hammingWt_eq_one_eq hd f hwt]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hcoeff1_le
      (FiniteField.abs_sum_quadraticChar_eval_le hchar hf.not_isSquare_algClosure)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hbern_nonneg]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hbern_le (by positivity))
      (abs_quadraticChar_le_one (f.eval 0)) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [mul_one, ← mul_assoc, mul_comm ((q : ℝ) ^ (m - d)), mul_assoc, hpow_combine])

/-- Weight-$1$ quadratic character sum bound (`rpow` form):
`|R(ε)| ≤ (deg f - 1) |F|^{m - 1/2} + (d - 1) |F|^{m - 1}`. -/
theorem abs_genDiophantineCharSum_le_of_hammingWt_eq_one {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d) {f : F[X]} (hf : IsAdmissible f)
    {ε : subsetFamily m d → Fin 2} (hwt : hammingWt ε = 1) :
    |genDiophantineCharSum F f ε| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2) +
      ((d - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) := by
  rw [natCast_rpow_sub_half_eq_pow_mul_sqrt (Fintype.card_pos (α := F))
    (hd.trans (le_of_hammingWt_eq_one hwt))]
  exact abs_genDiophantineCharSum_le_of_hammingWt_eq_one_sqrt hchar hd hf hwt

/-- One-sided weight-$1$ quadratic character sum bound:
`R(ε) ≤ (deg f - 1) |F|^{m - 1/2} + (d - 1) |F|^{m - 1}`. -/
theorem genDiophantineCharSum_le_of_hammingWt_eq_one {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d) {f : F[X]} (hf : IsAdmissible f)
    {ε : subsetFamily m d → Fin 2} (hwt : hammingWt ε = 1) :
    genDiophantineCharSum F f ε ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2) +
      ((d - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) :=
  le_of_abs_le (abs_genDiophantineCharSum_le_of_hammingWt_eq_one hchar hd hf hwt)

/-- Linear-degree weight-$1$ bound: when `deg f = 1` and `wt(ε) = 1`,
`|R(ε)| ≤ (d - 1) |F|^{m - 1}`, with constant depending solely on `d`. -/
theorem abs_genDiophantineCharSum_le_of_hammingWt_eq_one_of_natDegree_eq_one
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d)
    {f : F[X]} (hf : IsAdmissible f) (hdeg : f.natDegree = 1)
    {ε : subsetFamily m d → Fin 2} (hwt : hammingWt ε = 1) :
    |genDiophantineCharSum F f ε| ≤ ((d - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) := by
  simpa [hdeg] using abs_genDiophantineCharSum_le_of_hammingWt_eq_one hchar hd hf hwt

/-- Uniform `|F|^{m - 1/2}` weight-$1$ bound over every finite field `F` of characteristic `≠ 2`:
`|R(ε)| ≤ (deg f - 1 + (d - 1)) |F|^{m - 1/2}`. -/
theorem abs_genDiophantineCharSum_le_rpow_of_hammingWt_eq_one
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d)
    {f : F[X]} (hf : IsAdmissible f) {ε : subsetFamily m d → Fin 2}
    (hwt : hammingWt ε = 1) :
    |genDiophantineCharSum F f ε| ≤
      ((f.natDegree - 1 + (d - 1) : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  have hpow := pow_sub_one_le_rpow_sub_half (Fintype.card_pos (α := F))
    (hd.trans (le_of_hammingWt_eq_one hwt))
  refine (abs_genDiophantineCharSum_le_of_hammingWt_eq_one hchar hd hf hwt).trans ?_
  rw [Nat.cast_add, add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))

/-- Uniform `|F|^{m - 1/2}` weight-$1$ bound when `2 ≤ deg f`:
`|R(ε)| ≤ d (deg f - 1) |F|^{m - 1/2}`. -/
theorem abs_genDiophantineCharSum_le_of_hammingWt_eq_one_of_two_le_natDegree
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d)
    {f : F[X]} (hf : IsAdmissible f) (hdeg : 2 ≤ f.natDegree)
    {ε : subsetFamily m d → Fin 2} (hwt : hammingWt ε = 1) :
    |genDiophantineCharSum F f ε| ≤
      ((d * (f.natDegree - 1) : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  have hconst : f.natDegree - 1 + (d - 1) ≤ d * (f.natDegree - 1) := by
    have hmul := Nat.le_mul_of_pos_right (d - 1) (by omega : 0 < f.natDegree - 1)
    have hsplit : 1 * (f.natDegree - 1) + (d - 1) * (f.natDegree - 1) =
        d * (f.natDegree - 1) := by rw [← add_mul, add_comm, Nat.sub_add_cancel hd]
    omega
  exact (abs_genDiophantineCharSum_le_rpow_of_hammingWt_eq_one hchar hd hf hwt).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hconst) (by positivity))

/-- Large-field weight-$1$ bound: once `(d - 1) ^ 2 ≤ |F|`, `|R(ε)| ≤ (deg f) |F|^{m - 1/2}` with
constant `deg f` depending solely on `deg f`. -/
theorem abs_genDiophantineCharSum_le_natDegree_mul_rpow_of_hammingWt_eq_one
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d)
    (hq : (d - 1) ^ 2 ≤ Fintype.card F) {f : F[X]} (hf : IsAdmissible f)
    {ε : subsetFamily m d → Fin 2} (hwt : hammingWt ε = 1) :
    |genDiophantineCharSum F f ε| ≤
      (f.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  have hm1 : 1 ≤ m := hd.trans (le_of_hammingWt_eq_one hwt)
  have hd_le_sqrt : ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (d - 1))]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hterm2 : ((d - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) ≤
      (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2) := by
    rw [natCast_rpow_sub_half_eq_pow_mul_sqrt (Fintype.card_pos (α := F)) hm1, mul_comm]
    exact mul_le_mul_of_nonneg_left hd_le_sqrt (by positivity)
  have hdeg_add : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by
    rw [Nat.cast_sub hf.one_le_natDegree, Nat.cast_one, sub_add_cancel]
  refine (abs_genDiophantineCharSum_le_of_hammingWt_eq_one hchar hd hf hwt).trans ?_
  rw [← hdeg_add, add_mul, one_mul]; exact add_le_add le_rfl hterm2

end WeightOne

/-! ### 3. Higher-weight character sum bound (`1 < wt(ε)`) -/

section HigherWeight

/-- Explicit nonnegative constant in the higher-weight character sum bound (`1 < wt(ε)`). -/
def higherWeightErrorConst (d k degF : ℕ) : ℝ :=
  (((4 * (k * degF) + 1) * ((d - 1) * k * degF) +
    (4 * (d * k * degF) + 1) * (d * k * degF) + 2 * d * (k * degF) ^ 2 : ℕ) : ℝ)

theorem higherWeightErrorConst_def (d k degF : ℕ) :
    higherWeightErrorConst d k degF =
      (((4 * (k * degF) + 1) * ((d - 1) * k * degF) +
        (4 * (d * k * degF) + 1) * (d * k * degF) + 2 * d * (k * degF) ^ 2 : ℕ) : ℝ) := by rfl

/-- `higherWeightErrorConst` is always nonnegative. -/
theorem higherWeightErrorConst_nonneg (d k degF : ℕ) : 0 ≤ higherWeightErrorConst d k degF :=
  Nat.cast_nonneg _

/-- Monotonicity of `higherWeightErrorConst` in the weight `k` and degree `degF`. -/
theorem higherWeightErrorConst_mono (d : ℕ) {k₁ k₂ deg₁ deg₂ : ℕ}
    (hk : k₁ ≤ k₂) (hdeg : deg₁ ≤ deg₂) :
    higherWeightErrorConst d k₁ deg₁ ≤ higherWeightErrorConst d k₂ deg₂ := by
  rw [higherWeightErrorConst_def, higherWeightErrorConst_def, Nat.cast_le]; gcongr

private lemma sum_units_eq_sum_sub_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F → ℝ) : (∑ u : Fˣ, g (u : F)) = (∑ x : F, g x) - g 0 := by
  have huniv := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0)).symm
  have herase : (∑ u : Fˣ, g (u : F)) = ∑ x ∈ Finset.univ.erase (0 : F), g x :=
    Finset.sum_bij (fun u _ ↦ (u : F))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  linarith

private lemma shparlinski_good_term_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {d m k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (i₀ : Fin m)
    {ℬ 𝒞 : Finset (subsetFamily m d)} (hℬ_le : ℬ.card ≤ k) (h𝒞_le : 𝒞.card ≤ k)
    {f : F[X]} (hf : IsAdmissible f) {l : Fin (m - 1) → F}
    (hlF : ¬ IsSquare ((shparlinskiPolyF i₀ ℬ f l).map (algebraMap F (AlgebraicClosure F))))
    (hlG : ¬ IsSquare ((shparlinskiPolyG i₀ d 𝒞 f l).map (algebraMap F (AlgebraicClosure F)))) :
    ((Fintype.card F : ℝ) - 1)⁻¹ *
      |(∑ a₀ : F, (quadraticChar F ((shparlinskiPolyF i₀ ℬ f l).eval a₀) : ℝ)) *
        (∑ b : Fˣ, (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval (b : F)) : ℝ))| ≤
      ((2 * d * (k * f.natDegree) ^ 2 : ℕ) : ℝ) := by
  set q := Fintype.card F
  set degF := f.natDegree
  have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hchar
  have hq_cast : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hdegF_poly : (shparlinskiPolyF i₀ ℬ f l).natDegree - 1 ≤ k * degF :=
    (Nat.sub_le _ 1).trans
      ((natDegree_shparlinskiPolyF_le i₀ ℬ f l).trans (Nat.mul_le_mul_right degF hℬ_le))
  have hSF : |∑ a₀ : F, (quadraticChar F ((shparlinskiPolyF i₀ ℬ f l).eval a₀) : ℝ)| ≤
      ((k * degF : ℕ) : ℝ) * Real.sqrt q :=
    (FiniteField.abs_sum_quadraticChar_eval_le hchar hlF).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdegF_poly) (Real.sqrt_nonneg _))
  set nG := (shparlinskiPolyG i₀ d 𝒞 f l).natDegree
  set M := d * k * degF
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hd hk) hf.one_le_natDegree
  have hnG_le : nG ≤ M := (natDegree_shparlinskiPolyG_le i₀ d 𝒞 f l).trans
    (Nat.mul_le_mul_right degF (Nat.mul_le_mul_left d h𝒞_le))
  have hdegG_poly : nG - 1 + 1 ≤ M := by omega
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ q))
  have hSG : |∑ b : Fˣ, (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval (b : F)) : ℝ)| ≤
      (M : ℝ) * Real.sqrt q := by
    rw [sum_units_eq_sum_sub_zero
      (fun x : F ↦ (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval x) : ℝ))]
    calc
      |(∑ x : F, (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval x) : ℝ)) -
          (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval 0) : ℝ)|
        ≤ ((nG - 1 : ℕ) : ℝ) * Real.sqrt q + 1 :=
          (abs_sub _ _).trans (add_le_add (FiniteField.abs_sum_quadraticChar_eval_le hchar hlG)
            (abs_quadraticChar_le_one _))
      _ ≤ ((nG - 1 + 1 : ℕ) : ℝ) * Real.sqrt q := by rw [Nat.cast_add, Nat.cast_one]; linarith
      _ ≤ (M : ℝ) * Real.sqrt q :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdegG_poly) (Real.sqrt_nonneg _)
  have hinv_mul_q : ((q : ℝ) - 1)⁻¹ * (q : ℝ) ≤ 2 := by rw [inv_mul_le_iff₀ hq_sub_pos]; linarith
  rw [abs_mul]
  calc
    ((q : ℝ) - 1)⁻¹ *
        (|∑ a₀ : F, (quadraticChar F ((shparlinskiPolyF i₀ ℬ f l).eval a₀) : ℝ)| *
          |∑ b : Fˣ, (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval (b : F)) : ℝ)|)
      ≤ ((q : ℝ) - 1)⁻¹ * ((((k * degF : ℕ) : ℝ) * Real.sqrt q) * ((M : ℝ) * Real.sqrt q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hSF hSG (abs_nonneg _) (by positivity)) (inv_nonneg.mpr hq_sub_pos.le)
    _ = ((d * (k * degF) ^ 2 : ℕ) : ℝ) * (((q : ℝ) - 1)⁻¹ * (Real.sqrt q * Real.sqrt q)) := by
        dsimp [M]; push_cast; ring
    _ ≤ ((d * (k * degF) ^ 2 : ℕ) : ℝ) * 2 := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg q)]
        exact mul_le_mul_of_nonneg_left hinv_mul_q (Nat.cast_nonneg _)
    _ = ((2 * d * (k * degF) ^ 2 : ℕ) : ℝ) := by push_cast; ring

/-- Higher-weight quadratic character sum bound: for `ringChar F ≠ 2`, `1 ≤ d`, admissible `f`,
and `1 < wt(ε)`, `|R(ε)| ≤ higherWeightErrorConst d (wt(ε)) (deg f) |F|^{m - 1}`. -/
theorem abs_genDiophantineCharSum_le_of_one_lt_hammingWt {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d) {f : F[X]} (hf : IsAdmissible f)
    {ε : subsetFamily m d → Fin 2} (hwt : 1 < hammingWt ε) :
    |genDiophantineCharSum F f ε| ≤
      higherWeightErrorConst d (hammingWt ε) f.natDegree * (Fintype.card F : ℝ) ^ (m - 1) := by
  classical
  obtain ⟨i₀, _, hm2, hℬ_ne, h𝒞_ne, _, _, hcard_add⟩ :=
    exists_separating_coord_of_one_lt_hammingWt hd hwt
  set ℬ := (vecSupport ε).filter (fun A ↦ i₀ ∈ A.1)
  set 𝒞 := (vecSupport ε).filter (fun A ↦ i₀ ∉ A.1)
  have hℬ : ∀ A ∈ ℬ, i₀ ∈ A.1 := fun _ hA ↦ (Finset.mem_filter.mp hA).2
  have h𝒞 : ∀ A ∈ 𝒞, i₀ ∉ A.1 := fun _ hA ↦ (Finset.mem_filter.mp hA).2
  set k := hammingWt ε
  set degF := f.natDegree
  set q := Fintype.card F
  set C_bad : ℕ :=
    (4 * (k * degF) + 1) * ((d - 1) * k * degF) + (4 * (d * k * degF) + 1) * (d * k * degF)
  set C_good : ℕ := 2 * d * (k * degF) ^ 2
  have hq3 : 3 ≤ q := three_le_card_of_ringChar_ne_two hchar
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq_cast : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have hℬ_le : ℬ.card ≤ k := by omega
  have h𝒞_le : 𝒞.card ≤ k := by omega
  let S_F : (Fin (m - 1) → F) → ℝ := fun l ↦
    ∑ a₀ : F, (quadraticChar F ((shparlinskiPolyF i₀ ℬ f l).eval a₀) : ℝ)
  let S_G : (Fin (m - 1) → F) → ℝ := fun l ↦
    ∑ b : Fˣ, (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval (b : F)) : ℝ)
  let Bad_F : Finset (Fin (m - 1) → F) := Finset.univ.filter fun l ↦
    IsSquare ((shparlinskiPolyF i₀ ℬ f l).map (algebraMap F (AlgebraicClosure F)))
  let Bad_G : Finset (Fin (m - 1) → F) := Finset.univ.filter fun l ↦
    IsSquare ((shparlinskiPolyG i₀ d 𝒞 f l).map (algebraMap F (AlgebraicClosure F)))
  let Bad : Finset (Fin (m - 1) → F) := Bad_F ∪ Bad_G
  let Good : Finset (Fin (m - 1) → F) := Finset.univ.filter (fun l ↦ l ∉ Bad)
  have hSF_triv : ∀ l, |S_F l| ≤ (q : ℝ) := fun l ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ abs_quadraticChar_le_one _).trans_eq (by simp [q]))
  have hSG_triv : ∀ l, |S_G l| ≤ (q : ℝ) - 1 := fun l ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ abs_quadraticChar_le_one _).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_units,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]))
  have hBad_term : ∀ l ∈ Bad, ((q : ℝ) - 1)⁻¹ * |S_F l * S_G l| ≤ (q : ℝ) := fun l _ ↦ by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (mul_le_mul (hSF_triv l) (hSG_triv l)
      (abs_nonneg _) (by positivity)) (inv_nonneg.mpr hq_sub_pos.le)).trans_eq
      (by rw [mul_comm (q : ℝ), inv_mul_cancel_left₀ hq_sub_pos.ne'])
  have hBad_card : Bad.card ≤ C_bad * q ^ (m - 2) := by
    have hBF : Bad_F.card ≤ (4 * (k * degF) + 1) * ((d - 1) * k * degF) * q ^ (m - 2) :=
      (card_filter_isSquare_shparlinskiPolyF_le hchar i₀ hℬ_ne hℬ hf).trans (by gcongr)
    have hBG : Bad_G.card ≤ (4 * (d * k * degF) + 1) * (d * k * degF) * q ^ (m - 2) :=
      (card_filter_isSquare_shparlinskiPolyG_le hchar hd i₀ h𝒞_ne h𝒞 hf).trans (by gcongr)
    exact (Finset.card_union_le Bad_F Bad_G).trans ((Nat.add_le_add hBF hBG).trans_eq (by ring))
  have hGood_term : ∀ l ∈ Good, ((q : ℝ) - 1)⁻¹ * |S_F l * S_G l| ≤ (C_good : ℝ) := fun l hl ↦ by
    have hl_not : l ∉ Bad := (Finset.mem_filter.mp hl).2
    exact shparlinski_good_term_le hchar hd (by omega : 1 ≤ k) i₀ hℬ_le h𝒞_le hf
      (fun hsq ↦ hl_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩)))
      (fun hsq ↦ hl_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩)))
  have hGood_card : Good.card ≤ q ^ (m - 1) := (Finset.card_le_card (Finset.subset_univ _)).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin])
  have hfac := genDiophantineCharSum_eq_factored_sum i₀ f ε
  change genDiophantineCharSum F f ε =
      ((q : ℝ) - 1)⁻¹ * ∑ l : Fin (m - 1) → F, S_F l * S_G l at hfac
  have hsplit_sum : (∑ l : Fin (m - 1) → F, ((q : ℝ) - 1)⁻¹ * |S_F l * S_G l|) =
      (∑ l ∈ Bad, ((q : ℝ) - 1)⁻¹ * |S_F l * S_G l|) +
        ∑ l ∈ Good, ((q : ℝ) - 1)⁻¹ * |S_F l * S_G l| := by
    conv_rhs => rw [show Bad = Finset.univ.filter (fun l ↦ l ∈ Bad) by ext l; simp]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun l ↦ l ∈ Bad) _).symm
  have hpow_m2 : (q : ℝ) ^ (m - 2) * (q : ℝ) = (q : ℝ) ^ (m - 1) := by
    rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  rw [hfac, abs_mul, abs_of_pos (inv_pos.mpr hq_sub_pos)]
  calc
    ((q : ℝ) - 1)⁻¹ * |∑ l : Fin (m - 1) → F, S_F l * S_G l|
      ≤ (Bad.card : ℝ) * (q : ℝ) + (Good.card : ℝ) * (C_good : ℝ) := by
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr hq_sub_pos.le)).trans ?_
        rw [Finset.mul_sum, hsplit_sum]
        simpa [nsmul_eq_mul] using
          add_le_add (Finset.sum_le_sum hBad_term) (Finset.sum_le_sum hGood_term)
    _ ≤ ((C_bad * q ^ (m - 2) : ℕ) : ℝ) * (q : ℝ) + ((q ^ (m - 1) : ℕ) : ℝ) * (C_good : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBad_card) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hGood_card) (Nat.cast_nonneg _))
    _ = higherWeightErrorConst d k degF * (q : ℝ) ^ (m - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_assoc (C_bad : ℝ), hpow_m2,
          higherWeightErrorConst_def]; dsimp [C_bad, C_good]; push_cast; ring

universe u in
/-- Uniform higher-weight $O(|F|^{m - 1})$ character sum bound for fixed `1 ≤ d`, `m`, `degF`. -/
theorem exists_const_abs_genDiophantineCharSum_le_of_one_lt_hammingWt {d m degF : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (f : F[X]), IsAdmissible f → f.natDegree ≤ degF →
      ∀ (ε : subsetFamily m d → Fin 2), 1 < hammingWt ε →
        |genDiophantineCharSum F f ε| ≤ C * (Fintype.card F : ℝ) ^ (m - 1) := by
  refine ⟨higherWeightErrorConst d (m.choose d) degF,
    higherWeightErrorConst_nonneg d (m.choose d) degF, fun F _ _ hchar f hf hfdeg ε hwt ↦ ?_⟩
  have hwt_le : hammingWt ε ≤ m.choose d := by
    rw [hammingWt_def]; exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  exact (abs_genDiophantineCharSum_le_of_one_lt_hammingWt hchar hd hf hwt).trans
    (mul_le_mul_of_nonneg_right (higherWeightErrorConst_mono d hwt_le hfdeg) (by positivity))

end HigherWeight

/-! ### 4. Evaluation of $\mathrm{Card}(D)$ -/

section SolCountAsymptotic

/-- Explicit nonnegative constant bounding $|\mathrm{Card}(D) - |F|^m|$ in both degree regimes. -/
def genDiophantineSolErrorConst (degF m d : ℕ) : ℝ :=
  ((m.choose d * (degF - 1 + (d - 1)) : ℕ) : ℝ) +
    (2 : ℝ) ^ (m.choose d) * higherWeightErrorConst d (m.choose d) degF

theorem genDiophantineSolErrorConst_def (degF m d : ℕ) :
    genDiophantineSolErrorConst degF m d =
      ((m.choose d * (degF - 1 + (d - 1)) : ℕ) : ℝ) +
        (2 : ℝ) ^ (m.choose d) * higherWeightErrorConst d (m.choose d) degF := by rfl

/-- `genDiophantineSolErrorConst` is always nonnegative. -/
theorem genDiophantineSolErrorConst_nonneg (degF m d : ℕ) :
    0 ≤ genDiophantineSolErrorConst degF m d := by
  rw [genDiophantineSolErrorConst_def]
  have hhw := higherWeightErrorConst_nonneg d (m.choose d) degF
  positivity

private lemma card_filter_hammingWt_eq_one_le (m d : ℕ) :
    (Finset.univ.filter fun ε : subsetFamily m d → Fin 2 ↦ hammingWt ε = 1).card ≤
      m.choose d := by
  classical
  let singleVec : subsetFamily m d → (subsetFamily m d → Fin 2) :=
    fun A B ↦ if B = A then 1 else 0
  have hsub : (Finset.univ.filter fun ε : subsetFamily m d → Fin 2 ↦ hammingWt ε = 1) ⊆
      Finset.univ.image singleVec := fun ε hε ↦ by
    obtain ⟨A, hA1, huniq⟩ := hammingWt_eq_one_iff.mp (Finset.mem_filter.mp hε).2
    refine Finset.mem_image.mpr ⟨A, Finset.mem_univ A, ?_⟩
    ext B; by_cases hBA : B = A
    · subst hBA; simp [singleVec, hA1]
    · have h0 : ε B = 0 := not_ne_iff.mp
        (mt mem_vecSupport_iff.mpr (mt mem_vecSupport_iff_eq_one.mp (mt (huniq B) hBA)))
      simp [singleVec, hBA, h0]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))

/-- Quantitative $\mathrm{Card}(D)$ bound across both admissible degree regimes. -/
theorem abs_genDiophantineSolCount_sub_pow_le {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) {f : F[X]}
    (hf : IsAdmissible f) :
    |(genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m| ≤
      if 2 ≤ f.natDegree then
        genDiophantineSolErrorConst f.natDegree m d * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2)
      else genDiophantineSolErrorConst f.natDegree m d * (Fintype.card F : ℝ) ^ (m - 1) := by
  classical
  have hm1 : 1 ≤ m := hd.trans hdm
  set q := Fintype.card F
  let S_ne : Finset (subsetFamily m d → Fin 2) := Finset.univ.filter (fun ε ↦ ε ≠ 0)
  let S₁ : Finset (subsetFamily m d → Fin 2) := S_ne.filter (fun ε ↦ hammingWt ε = 1)
  let S_gt : Finset (subsetFamily m d → Fin 2) := S_ne.filter (fun ε ↦ ¬ hammingWt ε = 1)
  have hdiff : (genDiophantineSolCount F d m f : ℝ) - (q : ℝ) ^ m =
      (∑ ε ∈ S₁, genDiophantineCharSum F f ε) + ∑ ε ∈ S_gt, genDiophantineCharSum F f ε := by
    rw [genDiophantineSolCount_eq_pow_add_sum hchar d m f, add_sub_cancel_left]
    exact (Finset.sum_filter_add_sum_filter_not S_ne (fun ε ↦ hammingWt ε = 1) _).symm
  have hS₁_card : S₁.card ≤ m.choose d := (Finset.card_le_card fun ε hε ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ ε, (Finset.mem_filter.mp hε).2⟩).trans
    (card_filter_hammingWt_eq_one_le m d)
  have hS_gt_card : S_gt.card ≤ 2 ^ (m.choose d) :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        card_subsetFamily])
  have hsum_gt : (∑ ε ∈ S_gt, |genDiophantineCharSum F f ε|) ≤
      (2 : ℝ) ^ (m.choose d) * higherWeightErrorConst d (m.choose d) f.natDegree *
        (q : ℝ) ^ (m - 1) := by
    refine (Finset.sum_le_sum (g := fun _ ↦
      higherWeightErrorConst d (m.choose d) f.natDegree * (q : ℝ) ^ (m - 1)) fun ε hε ↦ ?_).trans ?_
    · obtain ⟨hε_ne, hnot1⟩ := Finset.mem_filter.mp hε
      have h1lt := (hammingWt_eq_one_or_one_lt_of_ne_zero
        (Finset.mem_filter.mp hε_ne).2).resolve_left hnot1
      have hwt_le : hammingWt ε ≤ m.choose d := by
        rw [hammingWt_def]; exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
      exact (abs_genDiophantineCharSum_le_of_one_lt_hammingWt hchar hd hf h1lt).trans
        (mul_le_mul_of_nonneg_right (higherWeightErrorConst_mono d hwt_le le_rfl) (by positivity))
    · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hS_gt_card)
        (higherWeightErrorConst_nonneg _ _ _)) (by positivity)
  have hbase : |(genDiophantineSolCount F d m f : ℝ) - (q : ℝ) ^ m| ≤
      (∑ ε ∈ S₁, |genDiophantineCharSum F f ε|) + (∑ ε ∈ S_gt, |genDiophantineCharSum F f ε|) := by
    rw [hdiff]; exact (abs_add_le _ _).trans
      (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  split_ifs with hdeg2
  · have hpow := pow_sub_one_le_rpow_sub_half (Fintype.card_pos (α := F)) hm1
    have hsum1 : (∑ ε ∈ S₁, |genDiophantineCharSum F f ε|) ≤
        ((m.choose d * (f.natDegree - 1 + (d - 1)) : ℕ) : ℝ) * (q : ℝ) ^ ((m : ℝ) - 1 / 2) := by
      refine (Finset.sum_le_sum fun ε hε ↦ abs_genDiophantineCharSum_le_rpow_of_hammingWt_eq_one
        hchar hd hf (Finset.mem_filter.mp hε).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS₁_card)
        (Nat.cast_nonneg _)) (by positivity)
    exact hbase.trans ((add_le_add hsum1 (hsum_gt.trans (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (by positivity) (higherWeightErrorConst_nonneg _ _ _))))).trans_eq
      (by rw [genDiophantineSolErrorConst_def, add_mul]))
  · have hdeg1 : f.natDegree = 1 := by have := hf.one_le_natDegree; omega
    have hsum1 : (∑ ε ∈ S₁, |genDiophantineCharSum F f ε|) ≤
        ((m.choose d * (f.natDegree - 1 + (d - 1)) : ℕ) : ℝ) * (q : ℝ) ^ (m - 1) := by
      refine (Finset.sum_le_sum fun ε hε ↦
        abs_genDiophantineCharSum_le_of_hammingWt_eq_one_of_natDegree_eq_one hchar hd hf hdeg1
          (Finset.mem_filter.mp hε).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hdeg1, Nat.sub_self, zero_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS₁_card)
        (Nat.cast_nonneg _)) (by positivity)
    exact hbase.trans ((add_le_add hsum1 hsum_gt).trans_eq
      (by rw [genDiophantineSolErrorConst_def, add_mul]))

universe u in
/-- Uniform $\mathrm{Card}(D) = |F|^m + O(|F|^{m - 1/2})$ estimate when `2 ≤ degF`. -/
theorem exists_const_genDiophantineSolCount_sub_pow_le_of_two_le_natDegree
    {degF d m : ℕ} (hdeg : 2 ≤ degF) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (f : F[X]), IsAdmissible f → f.natDegree = degF →
        |(genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m| ≤
          C * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  refine ⟨genDiophantineSolErrorConst degF m d, genDiophantineSolErrorConst_nonneg degF m d,
    fun F _ _ hchar f hf hfdeg ↦ ?_⟩
  have h := abs_genDiophantineSolCount_sub_pow_le hchar hd hdm hf
  rwa [hfdeg, ite_eq_left hdeg] at h

universe u in
/-- Uniform $\mathrm{Card}(D) = |F|^m + O(|F|^{m - 1})$ estimate when `deg f = 1`. -/
theorem exists_const_genDiophantineSolCount_sub_pow_le_of_natDegree_eq_one
    {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (f : F[X]), IsAdmissible f → f.natDegree = 1 →
        |(genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m| ≤
          C * (Fintype.card F : ℝ) ^ (m - 1) := by
  refine ⟨genDiophantineSolErrorConst 1 m d, genDiophantineSolErrorConst_nonneg 1 m d,
    fun F _ _ hchar f hf hfdeg ↦ ?_⟩
  have h := abs_genDiophantineSolCount_sub_pow_le hchar hd hdm hf
  rwa [hfdeg, ite_eq_right (by omega : ¬ 2 ≤ 1)] at h

universe u in
/-- Combined uniform piecewise $\mathrm{Card}(D)$ asymptotic bound across both degree regimes. -/
theorem exists_const_genDiophantineSolCount_sub_pow_le
    {degF d m : ℕ} (hdeg : 1 ≤ degF) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (f : F[X]), IsAdmissible f → f.natDegree = degF →
        |(genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m| ≤
          if 2 ≤ f.natDegree then C * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2)
          else C * (Fintype.card F : ℝ) ^ (m - 1) := by
  rcases lt_or_ge degF 2 with hlt | hge
  · obtain ⟨C, hC0, hC⟩ :=
      exists_const_genDiophantineSolCount_sub_pow_le_of_natDegree_eq_one.{u} hd hdm
    refine ⟨C, hC0, fun F _ _ hchar f hf hfdeg ↦ ?_⟩
    rw [ite_eq_right (by omega : ¬ 2 ≤ f.natDegree)]; exact hC F hchar f hf (by omega)
  · obtain ⟨C, hC0, hC⟩ :=
      exists_const_genDiophantineSolCount_sub_pow_le_of_two_le_natDegree.{u} hge hd hdm
    exact ⟨C, hC0, fun F _ _ hchar f hf hfdeg ↦ by
      rw [ite_eq_left (hfdeg ▸ hge)]; exact hC F hchar f hf hfdeg⟩

end SolCountAsymptotic

/-! ### 5. Main asymptotic formula for $d$-$f$-Diophantine $m$-tuples -/

section MainTheorem

/-- Explicit nonnegative error constant in the main asymptotic formula for
$N_f^{\binom{[m]}{d}}(F)$. -/
noncomputable def genDiophantineMainErrorConst (degF m d : ℕ) : ℝ :=
  genDiophantineSolErrorConst degF m d / ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d)) +
    ((m.choose d * d * degF + m.choose 2 : ℕ) : ℝ)

theorem genDiophantineMainErrorConst_def (degF m d : ℕ) :
    genDiophantineMainErrorConst degF m d =
      genDiophantineSolErrorConst degF m d / ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d)) +
        ((m.choose d * d * degF + m.choose 2 : ℕ) : ℝ) := by rfl

/-- `genDiophantineMainErrorConst` is always nonnegative. -/
theorem genDiophantineMainErrorConst_nonneg (degF m d : ℕ) :
    0 ≤ genDiophantineMainErrorConst degF m d := by
  rw [genDiophantineMainErrorConst_def]
  have hsol := genDiophantineSolErrorConst_nonneg degF m d
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  positivity

/-- Explicit piecewise main asymptotic bound for $N_f^{\binom{[m]}{d}}(F)$ over any finite field
`F` of characteristic `≠ 2` with `1 ≤ d < m` and admissible `f : F[X]`. -/
theorem abs_genDiophantineTupleCount_sub_mainTerm_le_of_isAdmissible
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2)
    {d m : ℕ} (hd : 1 ≤ d) (hdm : d < m) {f : F[X]} (hf : IsAdmissible f) :
    |(genDiophantineTupleCount F d m f : ℝ) -
        (Fintype.card F : ℝ) ^ m / ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d))| ≤
      if 2 ≤ f.natDegree then
        genDiophantineMainErrorConst f.natDegree m d * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2)
      else genDiophantineMainErrorConst f.natDegree m d * (Fintype.card F : ℝ) ^ (m - 1) := by
  set W : ℝ := (m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d)
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hW_pos : 0 < W := by positivity
  have hconv := abs_genDiophantineTupleCount_sub_mainTerm_le hchar hd m hf.ne_zero
  have hsol := abs_genDiophantineSolCount_sub_pow_le hchar hd hdm.le hf
  split_ifs with hdeg2
  · rw [ite_eq_left hdeg2] at hsol
    have hpow := pow_sub_one_le_rpow_sub_half (Fintype.card_pos (α := F)) (Nat.one_le_of_lt hdm)
    exact hconv.trans ((add_le_add (div_le_div_of_nonneg_right hsol hW_pos.le)
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))).trans_eq
      (by rw [genDiophantineMainErrorConst_def]; dsimp [W]; ring))
  · rw [ite_eq_right hdeg2] at hsol
    exact hconv.trans ((add_le_add (div_le_div_of_nonneg_right hsol hW_pos.le) le_rfl).trans_eq
      (by rw [genDiophantineMainErrorConst_def]; dsimp [W]; ring))

universe u in
/-- Main power-saving asymptotic formula for `deg f ≥ 2`, with constant depending solely on
`degF`, `m`, and `d`. -/
theorem exists_const_genDiophantineTupleCount_sub_le_of_two_le_natDegree
    {degF d m : ℕ} (hdeg : 2 ≤ degF) (hd : 1 ≤ d) (hdm : d < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (f : F[X]), IsAdmissible f → f.natDegree = degF →
        |(genDiophantineTupleCount F d m f : ℝ) -
            (Fintype.card F : ℝ) ^ m / ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d))| ≤
          C * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2) := by
  refine ⟨genDiophantineMainErrorConst degF m d, genDiophantineMainErrorConst_nonneg degF m d,
    fun F _ _ hchar f hf hfdeg ↦ ?_⟩
  have h := abs_genDiophantineTupleCount_sub_mainTerm_le_of_isAdmissible hchar hd hdm hf
  rwa [hfdeg, ite_eq_left hdeg] at h

universe u in
/-- Main power-saving asymptotic formula for `deg f = 1`, with constant depending solely on `m`
and `d`. -/
theorem exists_const_genDiophantineTupleCount_sub_le_of_natDegree_eq_one
    {d m : ℕ} (hd : 1 ≤ d) (hdm : d < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (f : F[X]), IsAdmissible f → f.natDegree = 1 →
        |(genDiophantineTupleCount F d m f : ℝ) -
            (Fintype.card F : ℝ) ^ m / ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d))| ≤
          C * (Fintype.card F : ℝ) ^ (m - 1) := by
  refine ⟨genDiophantineMainErrorConst 1 m d, genDiophantineMainErrorConst_nonneg 1 m d,
    fun F _ _ hchar f hf hfdeg ↦ ?_⟩
  have h := abs_genDiophantineTupleCount_sub_mainTerm_le_of_isAdmissible hchar hd hdm hf
  rwa [hfdeg, ite_eq_right (by omega : ¬ 2 ≤ 1)] at h

universe u in
/-- Combined uniform main asymptotic formula for $d$-$f$-Diophantine $m$-tuples across both
admissible degree regimes (`1 ≤ degF` and `1 ≤ d < m`). -/
theorem exists_const_genDiophantineTupleCount_sub_le
    {degF d m : ℕ} (hdeg : 1 ≤ degF) (hd : 1 ≤ d) (hdm : d < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (f : F[X]), IsAdmissible f → f.natDegree = degF →
        |(genDiophantineTupleCount F d m f : ℝ) -
            (Fintype.card F : ℝ) ^ m / ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d))| ≤
          if 2 ≤ f.natDegree then C * (Fintype.card F : ℝ) ^ ((m : ℝ) - 1 / 2)
          else C * (Fintype.card F : ℝ) ^ (m - 1) := by
  rcases lt_or_ge degF 2 with hlt | hge
  · obtain ⟨C, hC0, hC⟩ :=
      exists_const_genDiophantineTupleCount_sub_le_of_natDegree_eq_one.{u} hd hdm
    refine ⟨C, hC0, fun F _ _ hchar f hf hfdeg ↦ ?_⟩
    rw [ite_eq_right (by omega : ¬ 2 ≤ f.natDegree)]; exact hC F hchar f hf (by omega)
  · obtain ⟨C, hC0, hC⟩ :=
      exists_const_genDiophantineTupleCount_sub_le_of_two_le_natDegree.{u} hge hd hdm
    exact ⟨C, hC0, fun F _ _ hchar f hf hfdeg ↦ by
      rw [ite_eq_left (hfdeg ▸ hge)]; exact hC F hchar f hf hfdeg⟩

universe u in
/-- Shparlinski's $O(|F|^{m - 1})$ asymptotic formula for classical Diophantine $m$-tuples
($d = 2$, $f(X) = X + 1$, $2 < m$). -/
theorem exists_const_classical_diophantineTupleCount_sub_le {m : ℕ} (hm : 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F], ringChar F ≠ 2 →
      |(genDiophantineTupleCount F 2 m (X + 1 : F[X]) : ℝ) -
          (Fintype.card F : ℝ) ^ m / ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose 2))| ≤
        C * (Fintype.card F : ℝ) ^ (m - 1) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_const_genDiophantineTupleCount_sub_le_of_natDegree_eq_one.{u} (by omega : 1 ≤ 2) hm
  exact ⟨C, hC0, fun F _ _ hchar ↦ hC F hchar (X + 1) isAdmissible_X_add_one (by simp)⟩

/-- Disproof of the literal Section 3 (line 198) estimate
`Card(F^m \ Conf_m(F)) = O(|F|^(m - 1))` for the defined subset
`genDiophantineConfSet F d m f ⊆ π(D)`: at `d = 2`, `m = 3`, and the admissible polynomial
`f(X) = X + 1`, `genDiophantineConfSet F 2 3 (X + 1)` has asymptotic density `1 / 8`, so its
complement in `F ^ 3` has cardinality `(7 / 8) |F| ^ 3 + O(|F| ^ 2)` and admits no uniform
`C * |F| ^ 2` upper bound over finite fields `F` of odd characteristic with `3 ≤ |F|`. -/
theorem not_exists_const_card_compl_genDiophantineConfSet_le :
    ¬ ∃ C : ℝ, ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 → 3 ≤ Fintype.card F →
      (((Set.univ \ genDiophantineConfSet F 2 3 (X + 1 : F[X])).ncard : ℕ) : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ (3 - 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ :=
    exists_const_classical_diophantineTupleCount_sub_le.{0} (m := 3) (by omega)
  let N : ℕ := max 5 (Nat.ceil (8 * (max C 0 + 6 * C₀) / 7) + 1)
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes N
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp5 : 5 ≤ p := (le_max_left _ _).trans hpN
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hcard3 : 3 ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card p]
    omega
  have hC_p := hC (ZMod p) hchar hcard3
  have hC₀_p := hC₀ (ZMod p) hchar
  rw [ZMod.card p] at hC_p hC₀_p
  have hconf_ncard :
      (genDiophantineConfSet (ZMod p) 2 3 (X + 1 : (ZMod p)[X])).ncard =
        6 * genDiophantineTupleCount (ZMod p) 2 3 (X + 1 : (ZMod p)[X]) := by
    rw [← Nat.card_coe_set_eq, natCard_genDiophantineConfSet]
    rfl
  have huniv_ncard : (Set.univ : Set (Fin 3 → ZMod p)).ncard = p ^ 3 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card p]
  have hdiff_add :
      (Set.univ \ genDiophantineConfSet (ZMod p) 2 3 (X + 1 : (ZMod p)[X])).ncard +
        (genDiophantineConfSet (ZMod p) 2 3 (X + 1 : (ZMod p)[X])).ncard = p ^ 3 := by
    rw [← huniv_ncard, Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ _) (Set.toFinite _)]
  have hdiff_real :
      ((Set.univ \ genDiophantineConfSet (ZMod p) 2 3 (X + 1 : (ZMod p)[X])).ncard : ℝ) +
        6 * (genDiophantineTupleCount (ZMod p) 2 3 (X + 1 : (ZMod p)[X]) : ℝ) = (p : ℝ) ^ 3 := by
    have h := congrArg (fun n : ℕ ↦ (n : ℝ)) hdiff_add
    rw [hconf_ncard] at h
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
  have htuple_upper :
      (genDiophantineTupleCount (ZMod p) 2 3 (X + 1 : (ZMod p)[X]) : ℝ) ≤
        (p : ℝ) ^ 3 / 48 + C₀ * (p : ℝ) ^ 2 := by
    have hle := (abs_le.mp hC₀_p).2
    have hden : ((Nat.factorial 3 : ℝ) * (2 : ℝ) ^ (Nat.choose 3 2)) = 48 := by
      norm_num [Nat.factorial, Nat.choose]
    rw [hden] at hle
    norm_num at hle
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hceil_lt : 8 * (max C 0 + 6 * C₀) / 7 < (p : ℝ) := by
    have h1 : Nat.ceil (8 * (max C 0 + 6 * C₀) / 7) + 1 ≤ p := (le_max_right _ _).trans hpN
    have h2 : (Nat.ceil (8 * (max C 0 + 6 * C₀) / 7) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    have h3 : 8 * (max C 0 + 6 * C₀) / 7 ≤ (Nat.ceil (8 * (max C 0 + 6 * C₀) / 7) : ℝ) :=
      Nat.le_ceil _
    linarith
  have hC_le_max : C * (p : ℝ) ^ (3 - 1) ≤ max C 0 * (p : ℝ) ^ 2 := by
    have hsq : (p : ℝ) ^ (3 - 1) = (p : ℝ) ^ 2 := by norm_num
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg (p : ℝ))
  have hbound : (7 / 8 : ℝ) * (p : ℝ) ^ 3 ≤ (max C 0 + 6 * C₀) * (p : ℝ) ^ 2 := by
    linarith
  have hdiv : (7 / 8 : ℝ) * (p : ℝ) ≤ max C 0 + 6 * C₀ := by
    nlinarith [sq_pos_of_pos hp_pos]
  linarith

end MainTheorem

/-! ### 6. Joint non-degenerate intended-domain inhabitation witnesses -/

section NonvacuityWitnesses

local instance instFactPrimeSevenWitness : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeThirteenWitness : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Joint intended-domain witness in the `deg f = 1` regime (`F = ZMod 7`, `d = 2`, `m = 3`,
`f = X + 1`). -/
theorem nonvacuity_mainTheorem_deg_one_zmod_seven :
    let f : (ZMod 7)[X] := X + 1
    ringChar (ZMod 7) ≠ 2 ∧ 1 ≤ 2 ∧ 2 < 3 ∧ 3 ≤ Fintype.card (ZMod 7) ∧
      IsAdmissible f ∧ f.natDegree = 1 ∧ 0 < genDiophantineTupleCount (ZMod 7) 2 3 f ∧
      |(genDiophantineTupleCount (ZMod 7) 2 3 f : ℝ) -
          (Fintype.card (ZMod 7) : ℝ) ^ 3 /
            ((Nat.factorial 3 : ℝ) * (2 : ℝ) ^ (Nat.choose 3 2))| ≤
        genDiophantineMainErrorConst 1 3 2 * (Fintype.card (ZMod 7) : ℝ) ^ (3 - 1) := by
  intro f
  have hchar : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hf_adm : IsAdmissible f := isAdmissible_X_add_one
  have hf_deg : f.natDegree = 1 := by simp [f]
  have hpos : 0 < genDiophantineTupleCount (ZMod 7) 2 3 f := by
    rw [genDiophantineTupleCount_def]; exact Finset.card_pos.mpr ⟨{0, 1, 3},
      mem_genDiophantineTupleFinset_iff.mpr isGenDiophantineTuple_zero_one_three_zmod_seven⟩
  have hbound := abs_genDiophantineTupleCount_sub_mainTerm_le_of_isAdmissible hchar
    (by omega : 1 ≤ 2) (by omega : 2 < 3) hf_adm
  rw [hf_deg, ite_eq_right (by omega : ¬ 2 ≤ 1)] at hbound
  exact ⟨hchar, by omega, by omega, by rw [ZMod.card 7]; omega, hf_adm, hf_deg, hpos, hbound⟩

/-- Over `ZMod 13`, `{2, 3, 11}` is a `2`-$(X(X + 1))$-Diophantine $3$-tuple whose pairwise
products `6, 9, 7` evaluate `X(X + 1)` to the nonzero squares `3 = 4^2`, `12 = 5^2`, `4 = 2^2`. -/
theorem isGenDiophantineTuple_two_three_eleven_zmod_thirteen :
    let f : (ZMod 13)[X] := X * (X + 1)
    let S : Finset (ZMod 13) := {2, 3, 11}
    IsGenDiophantineTuple 2 3 f S ∧ ∀ A ∈ S.powersetCard 2, f.eval (∏ a ∈ A, a) ≠ 0 := by
  intro f S
  have hpair : ∀ A ∈ S.powersetCard 2,
      IsSquare (f.eval (∏ a ∈ A, a)) ∧ f.eval (∏ a ∈ A, a) ≠ 0 := fun A hA ↦ by
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hA
    obtain ⟨hsub, x, y, hxy, rfl⟩ := hA
    have hx := hsub (Finset.mem_insert_self x {y})
    have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [Finset.prod_pair hxy]; dsimp [f]; rw [eval_mul, eval_add, eval_X, eval_one]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact ⟨⟨4, by decide⟩, by decide⟩ |
        exact ⟨⟨5, by decide⟩, by decide⟩ | exact ⟨⟨2, by decide⟩, by decide⟩
  rw [isGenDiophantineTuple_iff, isGenDiophantineSet_iff]
  exact ⟨⟨by decide, fun A hA ↦ (hpair A hA).1⟩, fun A hA ↦ (hpair A hA).2⟩

/-- Joint intended-domain witness in the `deg f ≥ 2` regime (`F = ZMod 13`, `d = 2`, `m = 3`,
`f = X(X + 1)` with `f(0) = 0`). -/
theorem nonvacuity_mainTheorem_deg_two_zmod_thirteen :
    let f : (ZMod 13)[X] := X * (X + 1)
    ringChar (ZMod 13) ≠ 2 ∧ 1 ≤ 2 ∧ 2 < 3 ∧ 3 ≤ Fintype.card (ZMod 13) ∧ IsAdmissible f ∧
      f.eval 0 = 0 ∧ f.natDegree = 2 ∧ 0 < genDiophantineTupleCount (ZMod 13) 2 3 f ∧
      |(genDiophantineTupleCount (ZMod 13) 2 3 f : ℝ) - (Fintype.card (ZMod 13) : ℝ) ^ 3 /
          ((Nat.factorial 3 : ℝ) * (2 : ℝ) ^ (Nat.choose 3 2))| ≤
        genDiophantineMainErrorConst 2 3 2 * (Fintype.card (ZMod 13) : ℝ) ^ ((3 : ℝ) - 1 / 2) := by
  intro f
  have hchar : ringChar (ZMod 13) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hf_adm : IsAdmissible f := isAdmissible_X_mul_X_add_one
  have hf_deg : f.natDegree = 2 := by
    have hX1 : (X + 1 : (ZMod 13)[X]) = X + C 1 := by simp
    dsimp [f]; rw [hX1, natDegree_mul X_ne_zero (X_add_C_ne_zero 1), natDegree_X, natDegree_X_add_C]
  have hbound := abs_genDiophantineTupleCount_sub_mainTerm_le_of_isAdmissible hchar
    (by omega : 1 ≤ 2) (by omega : 2 < 3) hf_adm
  rw [hf_deg, ite_eq_left (by omega : 2 ≤ 2)] at hbound
  refine ⟨hchar, by omega, by omega, by rw [ZMod.card 13]; omega, hf_adm, by simp [f], hf_deg, ?_,
    hbound⟩
  rw [genDiophantineTupleCount_def]; exact Finset.card_pos.mpr ⟨{2, 3, 11},
    mem_genDiophantineTupleFinset_iff.mpr isGenDiophantineTuple_two_three_eleven_zmod_thirteen.1⟩

end NonvacuityWitnesses

end Papers.arxiv_2508_18550
