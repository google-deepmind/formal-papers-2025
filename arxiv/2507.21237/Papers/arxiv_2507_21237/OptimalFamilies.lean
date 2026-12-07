module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes",
   arXiv:2507.21237, https://arxiv.org/abs/2507.21237v1, DOI:
   https://doi.org/10.1109/tit.2026.3691161. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21237.DistanceBound
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Families of `(2,2)`-Generalized Bicycle Codes

This module formalizes Section 4 (`L862–1085`) of *"(2,2)-GB Codes: Classification and Comparison
With Weight-4 Surface Codes"* (`arXiv:2507.21237v1`), establishing exact code parameters for three
explicit infinite families of `(2,2)`-Generalized Bicycle codes matching the optimal 2D weight-4
toric surface codes:

1. **Kitaev-parameter GB family** (`lemma_borne_inf_d_min_kitaev`, `L877`):
   for every $n \ge 2$, $GB(1 + X, 1 + X^n, n^2)$ has parameters $[[2n^2, 2, n]]$.
2. **Optimal even-distance GB family** (`lemma_borne_inf_d_min_paire`, `L941`):
   for every $r \ge 1$, $GB(1 + X, 1 + X^{2r - 1}, 2r^2)$ has parameters $[[4r^2, 2, 2r]]$.
3. **Optimal odd-distance GB family** (`lemma_borne_inf_d_impaire`, `L984`):
   for every $t \ge 1$, $GB(1 + X, 1 + X^{2t + 1}, t^2 + (t + 1)^2)$ has parameters
   $[[(2t + 1)^2 + 1, 2, 2t + 1]]$.
4. **Combined parameter proposition** (`prop_GB_optimaux`, `L862`): packages the physical block
   lengths, logical dimensions $k = 2$, and exact minimum distances across all three families.
-/

namespace Papers.arxiv_2507_21237

public section

open Polynomial

/-! ### 1. Polynomial, Hamming-Weight, and Dimension Helpers Over $\mathbb{F}_2[X]$ -/

private lemma zmod2_poly_add_self (P : (ZMod 2)[X]) : P + P = 0 := by
  ext k; simp [zmod2_add_self]

private lemma zmod2_poly_neg_eq_self (P : (ZMod 2)[X]) : -P = P := by
  ext k; simp only [Polynomial.coeff_neg]
  rcases zmod2_cases (P.coeff k) with h | h <;> simp [h]

private lemma X_pow_sub_one_eq_one_add (N : ℕ) : (X ^ N - 1 : (ZMod 2)[X]) = 1 + X ^ N := by
  rw [sub_eq_add_neg, zmod2_poly_neg_eq_self, add_comm]

private lemma one_add_mul_geom_sum (P : (ZMod 2)[X]) (m : ℕ) :
    (1 + P) * (∑ k ∈ Finset.range m, P ^ k) = 1 + P ^ m := by
  induction m with
  | zero => simp [zmod2_poly_add_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have hexp : (1 + P ^ m) + (1 + P) * P ^ m = 1 + (P ^ m + P ^ m) + P ^ m * P := by ring
    rw [hexp, zmod2_poly_add_self, add_zero]

private lemma one_add_X_dvd_one_add_X_pow (m : ℕ) : (1 + X : (ZMod 2)[X]) ∣ (1 + X ^ m) :=
  ⟨∑ k ∈ Finset.range m, X ^ k, (one_add_mul_geom_sum X m).symm⟩

private lemma one_add_X_dvd_X_pow_sub_one (N : ℕ) : (1 + X : (ZMod 2)[X]) ∣ (X ^ N - 1) :=
  X_pow_sub_one_eq_one_add N ▸ one_add_X_dvd_one_add_X_pow N

private lemma one_add_X_ne_zero : (1 + X : (ZMod 2)[X]) ≠ 0 := by
  intro h; have hc := congrArg (·.coeff 1) h; simp [Polynomial.coeff_one] at hc

private lemma gcd_one_add_X_eq (N m : ℕ) :
    EuclideanDomain.gcd
      (EuclideanDomain.gcd (1 + X : (ZMod 2)[X]) (1 + X ^ m)) (X ^ N - 1) = 1 + X := by
  set G : (ZMod 2)[X] := EuclideanDomain.gcd (EuclideanDomain.gcd (1 + X) (1 + X ^ m)) (X ^ N - 1)
  have h1 : (1 + X : (ZMod 2)[X]) ∣ G :=
    EuclideanDomain.dvd_gcd
      (EuclideanDomain.dvd_gcd (dvd_refl _) (one_add_X_dvd_one_add_X_pow m))
      (one_add_X_dvd_X_pow_sub_one N)
  obtain ⟨U, hU⟩ := h1
  obtain ⟨V, hV⟩ : G ∣ (1 + X : (ZMod 2)[X]) :=
    dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
  have hmul : (1 + X : (ZMod 2)[X]) * 1 = (1 + X) * (U * V) := by
    rw [mul_one, ← mul_assoc, ← hU, ← hV]
  have hUV : U * V = 1 := (mul_left_cancel₀ one_add_X_ne_zero hmul).symm
  have hU0 : U ≠ 0 := left_ne_zero_of_mul_eq_one hUV
  have hV0 : V ≠ 0 := right_ne_zero_of_mul_eq_one hUV
  have hdeg0 : U.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hUV
    rw [Polynomial.natDegree_mul hU0 hV0, Polynomial.natDegree_one] at hd; omega
  have hUC : U = C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  rcases zmod2_cases (U.coeff 0) with hc0 | hc1
  · rw [hc0, map_zero] at hUC; exact absurd hUC hU0
  · rw [hc1, map_one] at hUC; rw [hU, hUC, mul_one]

private lemma logicalDim_gbOnePlusX_eq_two {N : ℕ} [NeZero N] (m : ℕ) :
    (gbCSSCode N (1 + X) (1 + X ^ m)).logicalDim = 2 := by
  have hdeg : (1 + X : (ZMod 2)[X]).natDegree = 1 := by rw [add_comm]; simp
  rw [gbCSSCode_logicalDim_eq_two_mul_natDegree_gcd, gcd_one_add_X_eq, hdeg]

private lemma coeff_sum_X_pow {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ) :
    (∑ a ∈ S, (X ^ f a : (ZMod 2)[X])).coeff k = ∑ a ∈ S, if k = f a then (1 : ZMod 2) else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b T hb _ => simp [Finset.sum_insert hb]

private lemma degree_sum_X_pow_lt {α : Type*} {N : ℕ} (S : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ S, f a < N) : (∑ a ∈ S, (X ^ f a : (ZMod 2)[X])).degree < (N : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le S (fun a ↦ (X ^ f a : (ZMod 2)[X]))) ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr
    (fun a ha ↦ Polynomial.degree_X_pow (R := ZMod 2) (f a) ▸ WithBot.coe_lt_coe.mpr (hf a ha))

private lemma not_X_pow_sub_one_dvd_of_degree_lt {N : ℕ} [NeZero N] {P : (ZMod 2)[X]}
    (hP0 : P ≠ 0) (hdeg : P.degree < (N : WithBot ℕ)) : ¬ ((X ^ N - 1 : (ZMod 2)[X]) ∣ P) := by
  intro hdvd
  have hdeg_Xn : (X ^ N - 1 : (ZMod 2)[X]).degree = (N : WithBot ℕ) := by
    rw [← map_one C]; exact Polynomial.degree_X_pow_sub_C (NeZero.pos N) (1 : ZMod 2)
  exact not_lt_of_ge (hdeg_Xn ▸ Polynomial.degree_le_of_dvd hdvd hP0) hdeg

private lemma hammingNorm_polyToCodeword_sum_X_pow {α : Type*} {N : ℕ}
    (S : Finset α) (f : α → ℕ) (hf_lt : ∀ a ∈ S, f a < N) (hf_inj : Set.InjOn f S) :
    hammingNorm (TauCeti.polyToCodeword N (∑ a ∈ S, (X ^ f a : (ZMod 2)[X]))) = S.card := by
  classical
  let w : Fin N → ZMod 2 := TauCeti.polyToCodeword N (∑ a ∈ S, (X ^ f a : (ZMod 2)[X]))
  change (Finset.univ.filter (fun j : Fin N ↦ w j ≠ 0)).card = S.card
  symm
  refine Finset.card_bij (fun a ha ↦ (⟨f a, hf_lt a ha⟩ : Fin N)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hw : w ⟨f a, hf_lt a ha⟩ = 1 := by
      simp only [w, TauCeti.polyToCodeword_apply, coeff_sum_X_pow]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b hb hba
        have hne : f a ≠ f b := fun heq ↦ hba (hf_inj ha hb heq).symm
        simp [hne]
      · intro hnot; exact False.elim (hnot ha)
    rw [hw]; exact one_ne_zero
  · intro a₁ ha₁ a₂ ha₂ heq
    exact hf_inj ha₁ ha₂ (congrArg Fin.val heq)
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hj_ne : w j ≠ 0 := hj.2
    simp only [w, TauCeti.polyToCodeword_apply, coeff_sum_X_pow] at hj_ne
    by_contra hnone
    push Not at hnone
    refine hj_ne (Finset.sum_eq_zero fun a ha ↦ ?_)
    have hne : (j : ℕ) ≠ f a := fun heq ↦ hnone a ha (Fin.ext heq.symm)
    simp [hne]

private lemma eval_one_eq_zero_of_dvd_sub_one_add_X_pow_mul {N m : ℕ} {P H : (ZMod 2)[X]}
    (hdvd : (X ^ N - 1 : (ZMod 2)[X]) ∣ (P - (1 + X ^ m) * H)) :
    P.eval 1 = 0 := by
  obtain ⟨K, hK⟩ := hdvd
  have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hK
  simpa [zmod2_add_self] using hev

private lemma eval_one_codewordToPoly_eq_cast_hammingNorm {N : ℕ} (w : Fin N → ZMod 2) :
    (TauCeti.codewordToPoly w).eval 1 = (hammingNorm w : ZMod 2) := by
  classical
  rw [TauCeti.eval_codewordToPoly]
  have hham : (hammingNorm w : ZMod 2) = ∑ i : Fin N, (if w i ≠ 0 then (1 : ZMod 2) else 0) := by
    change (((Finset.univ.filter (fun i : Fin N ↦ w i ≠ 0)).card : ℕ) : ZMod 2) = _
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by split_ifs <;> simp)
  rw [hham]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rcases zmod2_cases (w i) with h | h <;> simp [h]

/-! ### 2. Small-Length Lower-Bound Helpers (`n = 2`, `r = 1`, `t = 1`) -/

private lemma dvd_cancel_X_pow_right {N : ℕ} [NeZero N] (m : ℕ) {P : (ZMod 2)[X]}
    (hdvd : (X ^ N - 1 : (ZMod 2)[X]) ∣ (P * X ^ m)) :
    (X ^ N - 1 : (ZMod 2)[X]) ∣ P := by
  have hNm : m + (N - 1) * m = N * m := by
    have hN1 : 1 ≤ N := NeZero.pos N
    calc
      m + (N - 1) * m = (1 + (N - 1)) * m := by ring
      _ = N * m := by rw [Nat.add_sub_of_le hN1]
  have hmul := dvd_mul_of_dvd_left hdvd (X ^ ((N - 1) * m))
  have h1 : P * X ^ m * X ^ ((N - 1) * m) = P + P * (X ^ (N * m) - 1) := by
    rw [mul_assoc, ← pow_add, hNm]; ring
  rw [h1] at hmul
  have hpow : (X ^ N - 1 : (ZMod 2)[X]) ∣ (X ^ (N * m) - 1) := by
    rw [pow_mul]; simpa using sub_dvd_pow_sub_pow (X ^ N : (ZMod 2)[X]) 1 m
  simpa using dvd_sub hmul (dvd_mul_of_dvd_right hpow P)

private lemma codeword_eq_single_of_hammingNorm_eq_one {N : ℕ} {w : Fin N → ZMod 2}
    (hw : hammingNorm w = 1) :
    ∃ j : Fin N, w = Pi.single j 1 := by
  classical
  change (Finset.univ.filter (fun i : Fin N ↦ w i ≠ 0)).card = 1 at hw
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hw
  refine ⟨j, funext fun i ↦ ?_⟩
  have hmem : i ∈ Finset.univ.filter (fun k : Fin N ↦ w k ≠ 0) ↔ i = j := by
    rw [hj, Finset.mem_singleton]
  rw [Finset.mem_filter] at hmem
  by_cases hij : i = j
  · subst hij
    rcases zmod2_cases (w i) with h0 | h1
    · exact absurd h0 (hmem.mpr rfl).2
    · simp [h1]
  · have h0 : w i = 0 := by by_contra hne; exact hij (hmem.mp ⟨Finset.mem_univ _, hne⟩)
    simp [hij, h0]

private lemma codeword_eq_add_single_of_hammingNorm_eq_two {N : ℕ} {w : Fin N → ZMod 2}
    (hw : hammingNorm w = 2) :
    ∃ i j : Fin N, i ≠ j ∧ w = Pi.single i 1 + Pi.single j 1 := by
  classical
  change (Finset.univ.filter (fun k : Fin N ↦ w k ≠ 0)).card = 2 at hw
  obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp hw
  refine ⟨i, j, hij, funext fun k ↦ ?_⟩
  have hmem : k ∈ Finset.univ.filter (fun m : Fin N ↦ w m ≠ 0) ↔ k = i ∨ k = j := by
    rw [hset, Finset.mem_insert, Finset.mem_singleton]
  rw [Finset.mem_filter] at hmem
  by_cases hki : k = i
  · subst hki
    rcases zmod2_cases (w k) with h0 | h1
    · exact absurd h0 (hmem.mpr (Or.inl rfl)).2
    · simp [h1, hij]
  · by_cases hkj : k = j
    · subst hkj
      rcases zmod2_cases (w k) with h0 | h1
      · exact absurd h0 (hmem.mpr (Or.inr rfl)).2
      · simp [h1, hki]
    · have h0 : w k = 0 := by
        by_contra hne; exact (hmem.mp ⟨Finset.mem_univ _, hne⟩).elim hki hkj
      simp [h0, hki, hkj]

private lemma codewordToPoly_single_one {N : ℕ} (j : Fin N) :
    TauCeti.codewordToPoly (Pi.single j (1 : ZMod 2)) = X ^ (j : ℕ) := by
  classical
  have hdeg : (X ^ (j : ℕ) : (ZMod 2)[X]).degree < (N : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr j.isLt
  have hpc : TauCeti.polyToCodeword N (X ^ (j : ℕ) : (ZMod 2)[X]) = Pi.single j (1 : ZMod 2) := by
    ext i; rw [TauCeti.polyToCodeword_apply, Polynomial.coeff_X_pow, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h); simp [hij, hne]
  rw [← hpc, TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg]

private lemma not_X_pow_sub_one_dvd_one_add_X_pow {N m : ℕ} (hN : 2 ≤ N)
    (hm1 : 1 ≤ m) (hm2 : m < N) :
    ¬ ((X ^ N - 1 : (ZMod 2)[X]) ∣ (1 + X ^ m)) := by
  have : NeZero N := ⟨by omega⟩
  refine not_X_pow_sub_one_dvd_of_degree_lt ?_ ?_
  · intro h0
    have hc := congrArg (fun P : (ZMod 2)[X] ↦ P.coeff 0) h0
    have hm0 : (0 : ℕ) ≠ m := by omega
    simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero,
      Polynomial.coeff_X_pow, ite_eq_right hm0, add_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  · refine lt_of_le_of_lt (Polynomial.degree_add_le 1 (X ^ m)) (max_lt ?_ ?_)
    · rw [Polynomial.degree_one]; exact Nat.cast_pos.mpr (by omega)
    · rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hm2

private lemma two_le_hammingNorm_of_mem_zNormalizerCode_gbOnePlusX {N m : ℕ}
    (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm2 : m < N) {c : Fin N ⊕ Fin N → ZMod 2}
    (hc : c ∈ (gbCSSCode N (1 + X) (1 + X ^ m)).zNormalizerCode) (hc0 : c ≠ 0) :
    2 ≤ hammingNorm c := by
  have : NeZero N := ⟨by omega⟩
  have hsum_elim : Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) = c := by ext x; cases x <;> rfl
  have hwt : hammingNorm c = hammingNorm (c ∘ Sum.inl) + hammingNorm (c ∘ Sum.inr) := by
    conv_lhs => rw [← hsum_elim]
    exact TauCeti.hammingNorm_sumElim _ _
  have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  by_contra hlt
  rw [QuantumCoding.CSSCode.zNormalizerCode_def, gbCSSCode_hX, mem_checkedBy_gbHX_iff] at hc
  rcases (by omega :
      (hammingNorm (c ∘ Sum.inl) = 1 ∧ hammingNorm (c ∘ Sum.inr) = 0) ∨
      (hammingNorm (c ∘ Sum.inl) = 0 ∧ hammingNorm (c ∘ Sum.inr) = 1)) with
    ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
  · obtain ⟨j, hj⟩ := codeword_eq_single_of_hammingNorm_eq_one hu1
    rw [hj, hammingNorm_eq_zero.mp hv0, codewordToPoly_single_one, map_zero,
      mul_zero, add_zero] at hc
    have hdvd1 : (X ^ N - 1 : (ZMod 2)[X]) ∣ (1 + X ^ 1) := by
      simpa using dvd_cancel_X_pow_right (j : ℕ) hc
    exact not_X_pow_sub_one_dvd_one_add_X_pow hN (le_refl 1) hN hdvd1
  · obtain ⟨j, hj⟩ := codeword_eq_single_of_hammingNorm_eq_one hv1
    rw [hammingNorm_eq_zero.mp hu0, hj, map_zero, mul_zero, zero_add,
      codewordToPoly_single_one] at hc
    exact not_X_pow_sub_one_dvd_one_add_X_pow hN hm1 hm2 (dvd_cancel_X_pow_right (j : ℕ) hc)

private lemma circulantPoly_five_one_add_X_pow {m : ℕ} (hm : m < 5) (w : Fin 5 → ZMod 2)
    (r : Fin 5) :
    ∑ j : Fin 5, circulantPoly 5 (1 + X ^ m) r j * w j = w r + w (r - ⟨m, hm⟩) := by
  have hdeg : (1 + X ^ m : (ZMod 2)[X]).natDegree < 5 :=
    lt_of_le_of_lt (Polynomial.natDegree_add_le 1 (X ^ m)) (by simp [hm])
  have hterm : ∀ j : Fin 5, circulantPoly 5 (1 + X ^ m) r j * w j =
      (if j = r then w j else 0) + (if j = r - ⟨m, hm⟩ then w j else 0) := by
    intro j
    rw [circulantPoly_apply_of_natDegree_lt hdeg, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X_pow, add_mul, ite_mul, ite_mul,
      one_mul, zero_mul]
    have h0 : (((r - j : Fin 5) : ℕ) = 0) ↔ j = r := by
      rw [← Fin.val_zero 5, Fin.val_eq_val, sub_eq_zero, eq_comm]
    have hm_eq : (((r - j : Fin 5) : ℕ) = m) ↔ j = r - ⟨m, hm⟩ := by
      change (((r - j : Fin 5) : ℕ) = ((⟨m, hm⟩ : Fin 5) : ℕ)) ↔ _
      rw [Fin.val_eq_val]
      exact ⟨fun h ↦ by calc j = r - (r - j) := by abel
                             _ = r - ⟨m, hm⟩ := by rw [h], fun h ↦ by rw [h]; abel⟩
    simp [h0, hm_eq]
  simp_rw [hterm]
  simp [Finset.sum_add_distrib]

private lemma gbFive_zNormalizerCode_row_eq {u v : Fin 5 → ZMod 2}
    (hc : Sum.elim u v ∈ (gbCSSCode 5 (1 + X) (1 + X ^ 3)).zNormalizerCode) (r : Fin 5) :
    u r + u (r - 1) + (v r + v (r - 3)) = 0 := by
  rw [QuantumCoding.CSSCode.zNormalizerCode_def, gbCSSCode_hX, Matrix.mem_checkedBy_iff] at hc
  have hr := congrFun hc r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gbHX_apply_inl,
    gbHX_apply_inr, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hr
  have h1 : circulantPoly 5 (1 + X) = circulantPoly 5 (1 + X ^ 1) := by simp
  rwa [h1, circulantPoly_five_one_add_X_pow (by decide),
    circulantPoly_five_one_add_X_pow (by decide)] at hr

private lemma gbFive_no_wt2_left :
    ∀ i j : Fin 5, i ≠ j → ¬ (∀ r : Fin 5,
      (Pi.single i 1 + Pi.single j 1 : Fin 5 → ZMod 2) r +
        (Pi.single i 1 + Pi.single j 1 : Fin 5 → ZMod 2) (r - 1) = 0) := by decide

private lemma gbFive_no_wt2_right :
    ∀ i j : Fin 5, i ≠ j → ¬ (∀ r : Fin 5,
      (Pi.single i 1 + Pi.single j 1 : Fin 5 → ZMod 2) r +
        (Pi.single i 1 + Pi.single j 1 : Fin 5 → ZMod 2) (r - 3) = 0) := by decide

private lemma gbFive_no_wt1_both :
    ∀ i j : Fin 5, ¬ (∀ r : Fin 5,
      (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) r +
        (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) (r - 1) +
        ((Pi.single j (1 : ZMod 2) : Fin 5 → ZMod 2) r +
          (Pi.single j (1 : ZMod 2) : Fin 5 → ZMod 2) (r - 3)) = 0) := by decide

private lemma three_le_hammingNorm_of_mem_zNormalizerCode_gbFive {c : Fin 5 ⊕ Fin 5 → ZMod 2}
    (hc : c ∈ (gbCSSCode 5 (1 + X) (1 + X ^ 3)).zNormalizerCode) (hc0 : c ≠ 0) :
    3 ≤ hammingNorm c := by
  have hge2 := two_le_hammingNorm_of_mem_zNormalizerCode_gbOnePlusX
    (by decide) (by decide) (by decide) hc hc0
  by_contra hlt
  set u : Fin 5 → ZMod 2 := c ∘ Sum.inl
  set v : Fin 5 → ZMod 2 := c ∘ Sum.inr
  have hsum_elim : Sum.elim u v = c := by ext x; cases x <;> rfl
  have hwt_uv : hammingNorm u + hammingNorm v = 2 := by
    rw [← TauCeti.hammingNorm_sumElim, hsum_elim]; omega
  have hrow : ∀ r : Fin 5, u r + u (r - 1) + (v r + v (r - 3)) = 0 :=
    fun r ↦ gbFive_zNormalizerCode_row_eq (hsum_elim.symm ▸ hc) r
  rcases (by omega :
      (hammingNorm u = 2 ∧ hammingNorm v = 0) ∨
      (hammingNorm u = 0 ∧ hammingNorm v = 2) ∨
      (hammingNorm u = 1 ∧ hammingNorm v = 1)) with
    ⟨hu2, hv0⟩ | ⟨hu0, hv2⟩ | ⟨hu1, hv1⟩
  · obtain ⟨i, j, hij, hu_eq⟩ := codeword_eq_add_single_of_hammingNorm_eq_two hu2
    exact gbFive_no_wt2_left i j hij
      (fun r ↦ by simpa [hu_eq, hammingNorm_eq_zero.mp hv0] using hrow r)
  · obtain ⟨i, j, hij, hv_eq⟩ := codeword_eq_add_single_of_hammingNorm_eq_two hv2
    exact gbFive_no_wt2_right i j hij
      (fun r ↦ by simpa [hammingNorm_eq_zero.mp hu0, hv_eq] using hrow r)
  · obtain ⟨i, hu_eq⟩ := codeword_eq_single_of_hammingNorm_eq_one hu1
    obtain ⟨j, hv_eq⟩ := codeword_eq_single_of_hammingNorm_eq_one hv1
    exact gbFive_no_wt1_both i j (fun r ↦ by simpa [hu_eq, hv_eq] using hrow r)

private lemma le_dist_gbOnePlusX_of_zNormalizerCode {N m d : ℕ} [NeZero N]
    (h : ∀ c : Fin N ⊕ Fin N → ZMod 2,
      c ∈ (gbCSSCode N (1 + X) (1 + X ^ m)).zNormalizerCode → c ≠ 0 → d ≤ hammingNorm c) :
    d ≤ (gbCSSCode N (1 + X) (1 + X ^ m)).dist := by
  rw [gbCSSCode_dist_eq_zDist]
  have hdim_pos : 0 < (gbCSSCode N (1 + X) (1 + X ^ m)).logicalDim := by
    rw [logicalDim_gbOnePlusX_eq_two]; decide
  rw [le_zDist_iff hdim_pos]
  exact fun c hc1 hc2 ↦ h c hc1 (fun h0 ↦ hc2 (h0 ▸ Submodule.zero_mem _))

/-! ### 3. Family 1: Kitaev-Parameter Codes $GB(1 + X, 1 + X^n, n^2)$ (`L874–933`) -/

private lemma le_minManhattanNorm_gbLattice {N α d : ℕ} (hN : 1 ≤ N)
    (h : ∀ x y : ℤ, ¬(x = 0 ∧ y = 0) → (d : ℤ) ≤ |x * (N : ℤ) + y * (α : ℤ)| + |y|) :
    d ≤ minManhattanNorm (latticeSpan (vec2 (N : ℤ) 0) (vec2 (α : ℤ) (-1))) := by
  have hne : ∃ u ∈ latticeSpan (vec2 (N : ℤ) 0) (vec2 (α : ℤ) (-1)), u ≠ 0 := by
    refine ⟨vec2 (N : ℤ) 0, (mem_latticeSpan_iff _ _ _).mpr ⟨1, 0, by simp⟩, fun h0 ↦ ?_⟩
    have hc := congrFun h0 0
    simp only [vec2_zero_idx, Pi.zero_apply] at hc; omega
  rw [le_minManhattanNorm_iff hne]
  intro u huL hu0
  obtain ⟨x, y, rfl⟩ := (mem_latticeSpan_iff _ _ _).mp huL
  have hxy : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; exact hu0 (by simp)
  have hu_eq : x • vec2 (N : ℤ) 0 + y • vec2 (α : ℤ) (-1) =
      vec2 (x * (N : ℤ) + y * (α : ℤ)) (-y) := by rw [vec2_zsmul, vec2_zsmul, vec2_add]; simp
  rw [hu_eq, intL1Norm_vec2, Int.natAbs_neg]
  exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using h x y hxy)

private lemma kitaev_minManhattanNorm_ge {n : ℕ} (hn : 2 ≤ n) :
    n ≤ minManhattanNorm (latticeSpan (vec2 ((n ^ 2 : ℕ) : ℤ) 0) (vec2 (n : ℤ) (-1))) := by
  refine le_minManhattanNorm_gbLattice (by nlinarith) (fun x y hxy ↦ ?_)
  have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := by positivity
  have hfac : x * ((n ^ 2 : ℕ) : ℤ) + y * (n : ℤ) = (n : ℤ) * (x * (n : ℤ) + y) := by
    push_cast; ring
  rw [hfac, abs_mul, abs_of_nonneg hn_nonneg]
  by_cases hsum : x * (n : ℤ) + y = 0
  · have hx0 : x ≠ 0 := fun hx ↦ hxy ⟨hx, by subst hx; simpa using hsum⟩
    have hx1 : 1 ≤ |x| := Int.one_le_abs hx0
    have hy_abs : |y| = |x| * (n : ℤ) := by
      have hy_eq : y = -(x * (n : ℤ)) := by linarith
      rw [hy_eq, abs_neg, abs_mul, abs_of_nonneg hn_nonneg]
    rw [hsum, abs_zero, mul_zero, zero_add, hy_abs]; nlinarith
  · have h1 : 1 ≤ |x * (n : ℤ) + y| := Int.one_le_abs hsum
    have hy0 : 0 ≤ |y| := abs_nonneg y
    nlinarith

private lemma kitaev_prod_eq_geom_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (X ^ (n * k) : (ZMod 2)[X])) * (∑ q ∈ Finset.range n, X ^ q) =
      ∑ m ∈ Finset.range (n ^ 2), X ^ m := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ n * p.1 + p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨k, q⟩ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]; nlinarith
  · rintro ⟨k₁, q₁⟩ hp₁ ⟨k₂, q₂⟩ hp₂ heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    dsimp only at hp₁ hp₂ heq
    have hk : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : k₁ + 1 ≤ k₂ := by omega
        nlinarith
      · have : k₂ + 1 ≤ k₁ := by omega
        nlinarith
    subst hk; exact Prod.ext rfl (by omega)
  · intro m hm
    rw [Finset.mem_range, sq] at hm
    refine ⟨(m / n, m % n), ?_, Nat.div_add_mod m n⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt m (by omega)⟩
    dsimp only
    by_contra hge
    have hmul : n * n ≤ n * (m / n) := Nat.mul_le_mul_left n (by omega)
    have hdiv_eq := Nat.div_add_mod m n
    omega

private lemma kitaev_dist_le {n : ℕ} (hn : 2 ≤ n) :
    (gbCSSCode (n ^ 2) (1 + X) (1 + X ^ n)).dist ≤ n := by
  have : NeZero (n ^ 2) := ⟨by nlinarith⟩
  set V : (ZMod 2)[X] := ∑ k ∈ Finset.range n, X ^ (n * k)
  let v : Fin (n ^ 2) → ZMod 2 := TauCeti.polyToCodeword (n ^ 2) V
  let c : Fin (n ^ 2) ⊕ Fin (n ^ 2) → ZMod 2 := Sum.elim 0 v
  have hV_deg : V.degree < ((n ^ 2 : ℕ) : WithBot ℕ) :=
    degree_sum_X_pow_lt (Finset.range n) (fun k ↦ n * k)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; nlinarith)
  have hc_inl : TauCeti.codewordToPoly (c ∘ Sum.inl) = 0 := map_zero _
  have hc_inr : TauCeti.codewordToPoly (c ∘ Sum.inr) = V :=
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hV_deg
  have hV_mul : (1 + X ^ n) * V = X ^ (n ^ 2) - 1 := by
    have h1 := one_add_mul_geom_sum (X ^ n : (ZMod 2)[X]) n
    have hsum : (∑ k ∈ Finset.range n, (X ^ n : (ZMod 2)[X]) ^ k) = V :=
      Finset.sum_congr rfl (fun k _ ↦ (pow_mul X n k).symm)
    rwa [hsum, ← pow_mul, ← sq, ← X_pow_sub_one_eq_one_add (n ^ 2)] at h1
  have hc_ker : c ∈ (gbCSSCode (n ^ 2) (1 + X) (1 + X ^ n)).zNormalizerCode := by
    rw [QuantumCoding.CSSCode.zNormalizerCode_def, gbCSSCode_hX,
      mem_checkedBy_gbHX_iff, hc_inl, hc_inr, mul_zero, zero_add, hV_mul]
  have hc_not_rs : c ∉ (gbCSSCode (n ^ 2) (1 + X) (1 + X ^ n)).zStabilizerCode := by
    rw [QuantumCoding.CSSCode.zStabilizerCode_def, gbCSSCode_hZ,
      mem_generatedBy_gbHZ_iff, hc_inl, hc_inr]
    rintro ⟨H, hL, hR⟩
    set Q : (ZMod 2)[X] := ∑ q ∈ Finset.range n, X ^ q
    have hL' : (X ^ (n ^ 2) - 1 : (ZMod 2)[X]) ∣ (1 + X ^ n) * H := by
      rw [zero_sub] at hL; exact dvd_neg.mp hL
    have hR_Q : (X ^ (n ^ 2) - 1 : (ZMod 2)[X]) ∣ (V * Q - (1 + X ^ n) * H) := by
      have hm := dvd_mul_of_dvd_left hR Q
      have halg : (V - (1 + X) * H) * Q = V * Q - ((1 + X) * Q) * H := by ring
      rwa [halg, one_add_mul_geom_sum X n] at hm
    have hdvd_VQ : (X ^ (n ^ 2) - 1 : (ZMod 2)[X]) ∣ V * Q := by simpa using dvd_add hR_Q hL'
    rw [kitaev_prod_eq_geom_sum (by omega)] at hdvd_VQ
    refine not_X_pow_sub_one_dvd_of_degree_lt ?_
      (degree_sum_X_pow_lt (Finset.range (n ^ 2)) id fun _ hm ↦ Finset.mem_range.mp hm) hdvd_VQ
    intro h0
    have hc0 := congrArg (fun P : (ZMod 2)[X] ↦ P.coeff 0) h0
    rw [coeff_sum_X_pow, Polynomial.coeff_zero, Finset.sum_eq_single 0] at hc0
    · simp at hc0
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by nlinarith)))
  have hwt_v : hammingNorm v = n := by
    have hinj : Set.InjOn (fun k : ℕ ↦ n * k) (Finset.range n) :=
      fun _ _ _ _ heq ↦ by dsimp only at heq; nlinarith
    simpa [v, V] using hammingNorm_polyToCodeword_sum_X_pow (N := n ^ 2)
      (Finset.range n) (fun k ↦ n * k) (fun k hk ↦ by rw [Finset.mem_range] at hk; nlinarith) hinj
  calc
    (gbCSSCode (n ^ 2) (1 + X) (1 + X ^ n)).dist
      = (gbCSSCode (n ^ 2) (1 + X) (1 + X ^ n)).zDist := gbCSSCode_dist_eq_zDist _ _ _
    _ ≤ hammingNorm c := zDist_le_hammingNorm hc_ker hc_not_rs
    _ = n := by simp [c, TauCeti.hammingNorm_sumElim, hwt_v]

/-! ### 4. Family 2: Optimal Even-Distance Codes $GB(1 + X, 1 + X^{2r - 1}, 2r^2)$ (`L936–978`) -/

private lemma paire_minManhattanNorm_ge {r : ℕ} (hr : 1 ≤ r) :
    2 * r ≤ minManhattanNorm
      (latticeSpan (vec2 ((2 * r ^ 2 : ℕ) : ℤ) 0) (vec2 ((2 * r - 1 : ℕ) : ℤ) (-1))) := by
  refine le_minManhattanNorm_gbLattice (by nlinarith) (fun x y hxy ↦ ?_)
  have hr_nonneg : (0 : ℤ) ≤ (r : ℤ) := by positivity
  have hcast : ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 := by omega
  have hcast2 : ((2 * r ^ 2 : ℕ) : ℤ) = 2 * (r : ℤ) ^ 2 := by push_cast; ring
  have hcast_lhs : ((2 * r : ℕ) : ℤ) = 2 * (r : ℤ) := by push_cast; ring
  rw [hcast, hcast2, hcast_lhs]
  by_cases hsum : (r : ℤ) * x + y = 0
  · have hx0 : x ≠ 0 := fun hx ↦ hxy ⟨hx, by subst hx; simpa using hsum⟩
    have hx1 : 1 ≤ |x| := Int.one_le_abs hx0
    have hy_eq : y = -((r : ℤ) * x) := by linarith
    have h1 : x * (2 * (r : ℤ) ^ 2) + y * (2 * (r : ℤ) - 1) = (r : ℤ) * x := by rw [hy_eq]; ring
    have h2 : |(r : ℤ) * x| = (r : ℤ) * |x| := by rw [abs_mul, abs_of_nonneg hr_nonneg]
    have h3 : |y| = (r : ℤ) * |x| := by rw [hy_eq, abs_neg, h2]
    rw [h1, h2, h3]; nlinarith
  · have h1 : 1 ≤ |(r : ℤ) * x + y| := Int.one_le_abs hsum
    set A : ℤ := 2 * (r : ℤ) * ((r : ℤ) * x + y)
    have hident : x * (2 * (r : ℤ) ^ 2) + y * (2 * (r : ℤ) - 1) = A - y := by simp only [A]; ring
    have htri : |A| ≤ |A - y| + |y| := by simpa using abs_add_le (A - y) y
    have hA_abs : |A| = (2 * (r : ℤ)) * |(r : ℤ) * x + y| := by
      simp only [A]; rw [abs_mul, abs_of_nonneg (by positivity)]
    rw [hident]; nlinarith

private lemma paire_dist_le {r : ℕ} (hr : 1 ≤ r) :
    (gbCSSCode (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))).dist ≤ 2 * r := by
  have : NeZero (2 * r ^ 2) := ⟨by nlinarith⟩
  set U : (ZMod 2)[X] := ∑ k ∈ Finset.range (2 * r - 1), X ^ k
  set V : (ZMod 2)[X] := 1
  let u : Fin (2 * r ^ 2) → ZMod 2 := TauCeti.polyToCodeword (2 * r ^ 2) U
  let v : Fin (2 * r ^ 2) → ZMod 2 := TauCeti.polyToCodeword (2 * r ^ 2) V
  let c : Fin (2 * r ^ 2) ⊕ Fin (2 * r ^ 2) → ZMod 2 := Sum.elim u v
  have hlt_N : 2 * r - 1 < 2 * r ^ 2 := by
    have : 2 * r ≤ 2 * r ^ 2 := by nlinarith
    omega
  have hU_deg : U.degree < ((2 * r ^ 2 : ℕ) : WithBot ℕ) :=
    degree_sum_X_pow_lt (Finset.range (2 * r - 1)) id
      (fun _ hk ↦ lt_trans (Finset.mem_range.mp hk) hlt_N)
  have hV_deg : V.degree < ((2 * r ^ 2 : ℕ) : WithBot ℕ) := by
    simp only [V, Polynomial.degree_one]; exact Nat.cast_pos.mpr (by nlinarith)
  have hc_inl : TauCeti.codewordToPoly (c ∘ Sum.inl) = U :=
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hU_deg
  have hc_inr : TauCeti.codewordToPoly (c ∘ Sum.inr) = V :=
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hV_deg
  have hc_ker : c ∈ (gbCSSCode (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))).zNormalizerCode := by
    rw [QuantumCoding.CSSCode.zNormalizerCode_def, gbCSSCode_hX,
      mem_checkedBy_gbHX_iff, hc_inl, hc_inr]
    have hmul : (1 + X) * U + (1 + X ^ (2 * r - 1)) * V = 0 := by
      simp only [U, V, mul_one, one_add_mul_geom_sum]; exact zmod2_poly_add_self _
    rw [hmul]; exact dvd_zero _
  have hc_not_rs : c ∉ (gbCSSCode (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))).zStabilizerCode := by
    rw [QuantumCoding.CSSCode.zStabilizerCode_def, gbCSSCode_hZ,
      mem_generatedBy_gbHZ_iff, hc_inr]
    rintro ⟨H, _, hR⟩
    have hR' : (X ^ (2 * r ^ 2) - 1 : (ZMod 2)[X]) ∣ (V - (1 + X ^ 1) * H) := by simpa using hR
    have hev := eval_one_eq_zero_of_dvd_sub_one_add_X_pow_mul hR'
    simp [V] at hev
  have hwt_u : hammingNorm u = 2 * r - 1 := by
    simpa [u, U] using hammingNorm_polyToCodeword_sum_X_pow (N := 2 * r ^ 2)
      (Finset.range (2 * r - 1)) id (fun _ hk ↦ lt_trans (Finset.mem_range.mp hk) hlt_N)
      (fun _ _ _ _ h ↦ h)
  have hwt_v : hammingNorm v = 1 := by
    have hv_sum : V = ∑ k ∈ ({0} : Finset ℕ), (X ^ k : (ZMod 2)[X]) := by simp [V]
    simpa [v, hv_sum] using hammingNorm_polyToCodeword_sum_X_pow (N := 2 * r ^ 2)
      ({0} : Finset ℕ) id (fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; dsimp; nlinarith)
      (fun _ _ _ _ h ↦ h)
  calc
    (gbCSSCode (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))).dist
      = (gbCSSCode (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))).zDist :=
        gbCSSCode_dist_eq_zDist _ _ _
    _ ≤ hammingNorm c := zDist_le_hammingNorm hc_ker hc_not_rs
    _ = 2 * r := by rw [TauCeti.hammingNorm_sumElim, hwt_u, hwt_v]; omega

/-! ### 5. Family 3: Optimal Odd-Distance Codes
$GB(1 + X, 1 + X^{2t + 1}, t^2 + (t + 1)^2)$ (`L979–1085`) -/

private lemma impaire_minManhattanNorm_ge {t : ℕ} (ht : 1 ≤ t) :
    2 * t + 1 ≤ minManhattanNorm
      (latticeSpan (vec2 ((t ^ 2 + (t + 1) ^ 2 : ℕ) : ℤ) 0)
        (vec2 ((2 * t + 1 : ℕ) : ℤ) (-1))) := by
  refine le_minManhattanNorm_gbLattice (by nlinarith) (fun x y hxy ↦ ?_)
  set T : ℤ := (t : ℤ)
  have hT1 : 1 ≤ T := by simp only [T]; exact_mod_cast ht
  have hcastN : ((t ^ 2 + (t + 1) ^ 2 : ℕ) : ℤ) = T ^ 2 + (T + 1) ^ 2 := by
    simp only [T]; push_cast; ring
  have hcastA : ((2 * t + 1 : ℕ) : ℤ) = 2 * T + 1 := by simp only [T]; push_cast; ring
  rw [hcastN, hcastA]
  by_cases hx0 : x = 0
  · subst hx0
    have hy1 : 1 ≤ |y| := Int.one_le_abs (fun hy ↦ hxy ⟨rfl, hy⟩)
    rw [zero_mul, zero_add, abs_mul, abs_of_nonneg (a := 2 * T + 1) (by linarith)]; nlinarith
  · have hx1 : 1 ≤ |x| := Int.one_le_abs hx0
    by_cases hcase : |y| ≤ T * |x|
    · set S : ℤ := x * (T ^ 2 + (T + 1) ^ 2) + y * (2 * T + 1)
      have htri : |x * (T ^ 2 + (T + 1) ^ 2)| ≤ |S| + |y * (2 * T + 1)| := by
        have ht0 := abs_add_le S (-(y * (2 * T + 1)))
        have heq : S + -(y * (2 * T + 1)) = x * (T ^ 2 + (T + 1) ^ 2) := by simp only [S]; ring
        rwa [heq, abs_neg] at ht0
      have hL : |x * (T ^ 2 + (T + 1) ^ 2)| = |x| * (2 * T ^ 2 + 2 * T + 1) := by
        rw [abs_mul, abs_of_nonneg (a := T ^ 2 + (T + 1) ^ 2) (by nlinarith)]; ring
      have hR : |y * (2 * T + 1)| = |y| * (2 * T + 1) := by
        rw [abs_mul, abs_of_nonneg (a := 2 * T + 1) (by linarith)]
      rw [hL, hR] at htri; nlinarith
    · push Not at hcase
      set S : ℤ := x * (T ^ 2 + (T + 1) ^ 2) + y * (2 * T + 1)
      have hS_eq : S = (2 * T + 1) * ((T + 1) * x + y) - T * x := by simp only [S]; ring
      by_cases hlin : (T + 1) * x + y = 0
      · have hy_abs : |y| = (T + 1) * |x| := by
          have hy_eq : y = -((T + 1) * x) := by linarith
          rw [hy_eq, abs_neg, abs_mul, abs_of_nonneg (a := T + 1) (by linarith)]
        have hS_abs : |S| = T * |x| := by
          rw [hS_eq, hlin, mul_zero, zero_sub, abs_neg, abs_mul,
            abs_of_nonneg (a := T) (by linarith)]
        rw [hS_abs, hy_abs]; nlinarith
      · have hlin1 : 1 ≤ |(T + 1) * x + y| := Int.one_le_abs hlin
        have htri : |(2 * T + 1) * ((T + 1) * x + y)| ≤ |S| + |T * x| := by
          have ht0 := abs_add_le S (T * x)
          have heq : S + T * x = (2 * T + 1) * ((T + 1) * x + y) := by rw [hS_eq]; ring
          rwa [heq] at ht0
        have hL : |(2 * T + 1) * ((T + 1) * x + y)| = (2 * T + 1) * |(T + 1) * x + y| := by
          rw [abs_mul, abs_of_nonneg (a := 2 * T + 1) (by linarith)]
        have hR : |T * x| = T * |x| := by rw [abs_mul, abs_of_nonneg (a := T) (by linarith)]
        rw [hL, hR] at htri; nlinarith

private lemma impaire_poly_identity {t : ℕ} (ht : 1 ≤ t) :
    (1 + X) * (∑ q ∈ Finset.range t, (X ^ (t + 1 + q) : (ZMod 2)[X])) +
      (1 + X ^ (2 * t + 1)) *
        (1 + ∑ k ∈ Finset.range t, X ^ (2 * t ^ 2 - k * (2 * t + 1))) =
      X ^ (t ^ 2 + (t + 1) ^ 2) - 1 := by
  have hU_mul :
      (1 + X) * (∑ q ∈ Finset.range t, (X ^ (t + 1 + q) : (ZMod 2)[X])) =
        X ^ (t + 1) + X ^ (2 * t + 1) := by
    have hfac : (∑ q ∈ Finset.range t, (X ^ (t + 1 + q) : (ZMod 2)[X])) =
        X ^ (t + 1) * (∑ q ∈ Finset.range t, X ^ q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun q _ ↦ pow_add X (t + 1) q)
    rw [hfac, ← mul_assoc, mul_comm (1 + X) (X ^ (t + 1)), mul_assoc,
      one_add_mul_geom_sum, mul_add, mul_one, ← pow_add]
    have hexp : t + 1 + t = 2 * t + 1 := by omega
    rw [hexp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  set W : (ZMod 2)[X] := ∑ k ∈ Finset.range (m + 1), X ^ (2 * (m + 1) ^ 2 - k * (2 * (m + 1) + 1))
  set S : (ZMod 2)[X] := ∑ k ∈ Finset.range m, X ^ (2 * (m + 1) ^ 2 - k * (2 * (m + 1) + 1))
  have hW_last : W = S + X ^ (m + 1 + 1) := by
    simp only [W, S]; rw [Finset.sum_range_succ]
    have hring : 2 * (m + 1) ^ 2 = (m + 1 + 1) + m * (2 * (m + 1) + 1) := by ring
    rw [hring, Nat.add_sub_cancel]
  have hW_shift : X ^ (2 * (m + 1) + 1) * W = S + X ^ ((m + 1) ^ 2 + (m + 1 + 1) ^ 2) := by
    simp only [W, S]; rw [Finset.mul_sum, Finset.sum_range_succ']
    have hsum_eq :
        (∑ k ∈ Finset.range m, (X ^ (2 * (m + 1) + 1) : (ZMod 2)[X]) *
          X ^ (2 * (m + 1) ^ 2 - (k + 1) * (2 * (m + 1) + 1))) = S := by
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      rw [Finset.mem_range] at hk; rw [← pow_add]; congr 1
      have : (k + 1) * (2 * (m + 1) + 1) ≤ 2 * (m + 1) ^ 2 := by nlinarith
      have : (k + 1) * (2 * (m + 1) + 1) = k * (2 * (m + 1) + 1) + (2 * (m + 1) + 1) := by ring
      omega
    have h0_eq : (X ^ (2 * (m + 1) + 1) : (ZMod 2)[X]) *
        X ^ (2 * (m + 1) ^ 2 - 0 * (2 * (m + 1) + 1)) = X ^ ((m + 1) ^ 2 + (m + 1 + 1) ^ 2) := by
      rw [← pow_add]; congr 1
      simpa using (by ring : (2 * (m + 1) + 1) + 2 * (m + 1) ^ 2 = (m + 1) ^ 2 + (m + 1 + 1) ^ 2)
    rw [hsum_eq, h0_eq]
  rw [hU_mul]
  have hexpand : (1 + X ^ (2 * (m + 1) + 1)) * (1 + W) =
      1 + X ^ (2 * (m + 1) + 1) + (W + X ^ (2 * (m + 1) + 1) * W) := by ring
  rw [hexpand, hW_shift, hW_last]
  have hcancel :
      X ^ (m + 1 + 1) + X ^ (2 * (m + 1) + 1) +
        (1 + X ^ (2 * (m + 1) + 1) +
          ((S + X ^ (m + 1 + 1)) + (S + X ^ ((m + 1) ^ 2 + (m + 1 + 1) ^ 2)))) =
      (X ^ (m + 1 + 1) + X ^ (m + 1 + 1)) + (X ^ (2 * (m + 1) + 1) + X ^ (2 * (m + 1) + 1)) +
        (S + S) + (1 + X ^ ((m + 1) ^ 2 + (m + 1 + 1) ^ 2)) := by ring
  rw [hcancel]; simp [zmod2_poly_add_self, X_pow_sub_one_eq_one_add]

private lemma impaire_dist_le {t : ℕ} (ht : 1 ≤ t) :
    (gbCSSCode (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))).dist ≤ 2 * t + 1 := by
  let N : ℕ := t ^ 2 + (t + 1) ^ 2
  have : NeZero N := ⟨by dsimp [N]; nlinarith⟩
  set U : (ZMod 2)[X] := ∑ q ∈ Finset.range t, X ^ (t + 1 + q)
  let eV : ℕ → ℕ := fun k ↦ if k = t then 0 else 2 * t ^ 2 - k * (2 * t + 1)
  set V : (ZMod 2)[X] := 1 + ∑ k ∈ Finset.range t, X ^ (2 * t ^ 2 - k * (2 * t + 1))
  have hV_sum : V = ∑ k ∈ Finset.range (t + 1), (X ^ eV k : (ZMod 2)[X]) := by
    rw [Finset.sum_range_succ]
    have hhead : (∑ k ∈ Finset.range t, (X ^ eV k : (ZMod 2)[X])) =
        ∑ k ∈ Finset.range t, X ^ (2 * t ^ 2 - k * (2 * t + 1)) :=
      Finset.sum_congr rfl (fun k hk ↦ by simp [eV, Nat.ne_of_lt (Finset.mem_range.mp hk)])
    have htail : (X ^ eV t : (ZMod 2)[X]) = 1 := by simp [eV]
    rw [hhead, htail, add_comm]
  have heV_lt : ∀ k ∈ Finset.range (t + 1), eV k < N := by
    intro k _; dsimp only [eV, N]; split_ifs
    · nlinarith
    · have := Nat.sub_le (2 * t ^ 2) (k * (2 * t + 1)); nlinarith
  have heV_inj : Set.InjOn eV (Finset.range (t + 1)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hlt_2t2 : ∀ k, k < t → k * (2 * t + 1) < 2 * t ^ 2 := by
      intro k _
      have : k + 1 ≤ t := by omega
      nlinarith
    have hpos_of_lt : ∀ k, k < t → 0 < 2 * t ^ 2 - k * (2 * t + 1) := by
      intro k hk; have := hlt_2t2 k hk; omega
    dsimp only [eV] at heq
    by_cases h1 : k₁ = t
    · by_cases h2 : k₂ = t
      · omega
      · simp only [h1, ↓reduceIte, h2] at heq
        exact False.elim ((Nat.ne_of_gt (hpos_of_lt k₂ (by omega))) heq.symm)
    · by_cases h2 : k₂ = t
      · simp only [h1, ↓reduceIte, h2] at heq
        exact False.elim ((Nat.ne_of_gt (hpos_of_lt k₁ (by omega))) heq)
      · simp only [h1, h2, ↓reduceIte] at heq
        have := hlt_2t2 k₁ (by omega); have := hlt_2t2 k₂ (by omega)
        have : k₁ * (2 * t + 1) = k₂ * (2 * t + 1) := by omega
        nlinarith
  let u : Fin N → ZMod 2 := TauCeti.polyToCodeword N U
  let v : Fin N → ZMod 2 := TauCeti.polyToCodeword N V
  let c : Fin N ⊕ Fin N → ZMod 2 := Sum.elim u v
  have hU_deg : U.degree < (N : WithBot ℕ) :=
    degree_sum_X_pow_lt (Finset.range t) (fun q ↦ t + 1 + q)
      (fun q hq ↦ by rw [Finset.mem_range] at hq; dsimp [N]; nlinarith)
  have hV_deg : V.degree < (N : WithBot ℕ) :=
    hV_sum ▸ degree_sum_X_pow_lt (Finset.range (t + 1)) eV heV_lt
  have hc_inl : TauCeti.codewordToPoly (c ∘ Sum.inl) = U :=
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hU_deg
  have hc_inr : TauCeti.codewordToPoly (c ∘ Sum.inr) = V :=
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hV_deg
  have hc_ker : c ∈ (gbCSSCode N (1 + X) (1 + X ^ (2 * t + 1))).zNormalizerCode := by
    rw [QuantumCoding.CSSCode.zNormalizerCode_def, gbCSSCode_hX,
      mem_checkedBy_gbHX_iff, hc_inl, hc_inr]
    have hid : (1 + X) * U + (1 + X ^ (2 * t + 1)) * V = X ^ N - 1 := impaire_poly_identity ht
    rw [hid]
  have hwt_u : hammingNorm u = t := by
    simpa [u, U] using hammingNorm_polyToCodeword_sum_X_pow (N := N)
      (Finset.range t) (fun q ↦ t + 1 + q)
      (fun q hq ↦ by rw [Finset.mem_range] at hq; dsimp [N]; nlinarith)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
  have hwt_v : hammingNorm v = t + 1 := by
    simpa [v, hV_sum] using hammingNorm_polyToCodeword_sum_X_pow (N := N)
      (Finset.range (t + 1)) eV heV_lt heV_inj
  have hc_not_rs : c ∉ (gbCSSCode N (1 + X) (1 + X ^ (2 * t + 1))).zStabilizerCode := by
    rw [QuantumCoding.CSSCode.zStabilizerCode_def, gbCSSCode_hZ, mem_generatedBy_gbHZ_iff]
    rintro ⟨H, hL, hR⟩
    have hL_ev := eval_one_eq_zero_of_dvd_sub_one_add_X_pow_mul hL
    have hR' : (X ^ N - 1 : (ZMod 2)[X]) ∣
        (TauCeti.codewordToPoly (c ∘ Sum.inr) - (1 + X ^ 1) * H) := by simpa using hR
    have hR_ev := eval_one_eq_zero_of_dvd_sub_one_add_X_pow_mul hR'
    rw [eval_one_codewordToPoly_eq_cast_hammingNorm] at hL_ev hR_ev
    change (hammingNorm u : ZMod 2) = 0 at hL_ev
    change (hammingNorm v : ZMod 2) = 0 at hR_ev
    rw [hwt_u] at hL_ev; rw [hwt_v, Nat.cast_add, Nat.cast_one, hL_ev, zero_add] at hR_ev
    exact one_ne_zero hR_ev
  calc
    (gbCSSCode N (1 + X) (1 + X ^ (2 * t + 1))).dist
      = (gbCSSCode N (1 + X) (1 + X ^ (2 * t + 1))).zDist := gbCSSCode_dist_eq_zDist _ _ _
    _ ≤ hammingNorm c := zDist_le_hammingNorm hc_ker hc_not_rs
    _ = 2 * t + 1 := by rw [TauCeti.hammingNorm_sumElim, hwt_u, hwt_v]; omega

/-! ### 6. Main Minimum-Distance Lemmas and Optimal-Family Summary
(`prop: GB optimaux`, `lemma: borne inf d_min kitaev`, `lemma: borne inf d_min paire`,
`lemma: borne inf d_impaire`, `L862–1085`) -/

/-- For every $n \ge 2$, the Generalized Bicycle code $GB(1 + X, 1 + X^n, n^2)$ has exact minimum
distance $n$. -/
theorem lemma_borne_inf_d_min_kitaev {n : ℕ} (hn : 2 ≤ n) :
    (gbCSSCode (n ^ 2) (1 + X) (1 + X ^ n)).dist = n := by
  refine le_antisymm (kitaev_dist_le hn) ?_
  by_cases hn2 : n = 2
  · subst hn2
    have : NeZero (2 ^ 2) := ⟨by decide⟩
    exact le_dist_gbOnePlusX_of_zNormalizerCode
      (fun _ hc hc0 ↦ two_le_hammingNorm_of_mem_zNormalizerCode_gbOnePlusX
        (by decide) (by decide) (by decide) hc hc0)
  · have hn3 : 3 ≤ n := by omega
    have hN : 6 ≤ n ^ 2 := by nlinarith
    have hα : n + 1 ≤ n ^ 2 := by nlinarith
    exact (kitaev_minManhattanNorm_ge hn).trans
      (main_thm_minDist_ge (n := n ^ 2) (α := n) hN (by omega) (by omega))

/-- For every $r \ge 1$, the Generalized Bicycle code $GB(1 + X, 1 + X^{2r - 1}, 2r^2)$ has exact
minimum distance $2r$. -/
theorem lemma_borne_inf_d_min_paire {r : ℕ} (hr : 1 ≤ r) :
    (gbCSSCode (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))).dist = 2 * r := by
  refine le_antisymm (paire_dist_le hr) ?_
  by_cases hr1 : r = 1
  · subst hr1
    have : NeZero (2 * 1 ^ 2) := ⟨by decide⟩
    exact le_dist_gbOnePlusX_of_zNormalizerCode
      (fun _ hc hc0 ↦ two_le_hammingNorm_of_mem_zNormalizerCode_gbOnePlusX
        (by decide) (by decide) (by decide) hc hc0)
  · have hr2 : 2 ≤ r := by omega
    have hN : 6 ≤ 2 * r ^ 2 := by nlinarith
    have h2r : 2 * r ≤ 2 * r ^ 2 := by nlinarith
    exact (paire_minManhattanNorm_ge hr).trans
      (main_thm_minDist_ge (n := 2 * r ^ 2) (α := 2 * r - 1) hN (by omega) (by omega))

/-- For every $t \ge 1$, the Generalized Bicycle code
$GB(1 + X, 1 + X^{2t + 1}, t^2 + (t + 1)^2)$ has exact minimum distance $2t + 1$. -/
theorem lemma_borne_inf_d_impaire {t : ℕ} (ht : 1 ≤ t) :
    (gbCSSCode (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))).dist = 2 * t + 1 := by
  refine le_antisymm (impaire_dist_le ht) ?_
  by_cases ht1 : t = 1
  · subst ht1
    change 3 ≤ (gbCSSCode 5 (1 + X) (1 + X ^ 3)).dist
    exact le_dist_gbOnePlusX_of_zNormalizerCode
      (fun _ hc hc0 ↦ three_le_hammingNorm_of_mem_zNormalizerCode_gbFive hc hc0)
  · have ht2 : 2 ≤ t := by omega
    have hN : 6 ≤ t ^ 2 + (t + 1) ^ 2 := by nlinarith
    have hα : (2 * t + 1) + 1 ≤ t ^ 2 + (t + 1) ^ 2 := by nlinarith
    exact (impaire_minManhattanNorm_ge ht).trans
      (main_thm_minDist_ge (n := t ^ 2 + (t + 1) ^ 2) (α := 2 * t + 1) hN (by omega) (by omega))

/-- For $n \ge 2$, $r \ge 1$, and $t \ge 1$:
- $GB(1 + X, 1 + X^n, n^2)$ has parameters $[[2n^2, 2, n]]$;
- $GB(1 + X, 1 + X^{2r - 1}, 2r^2)$ has parameters $[[4r^2, 2, 2r]]$;
- $GB(1 + X, 1 + X^{2t + 1}, t^2 + (t + 1)^2)$ has parameters $[[(2t + 1)^2 + 1, 2, 2t + 1]]$. -/
theorem prop_GB_optimaux {n r t : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (Fintype.card (Fin (n ^ 2) ⊕ Fin (n ^ 2)) = 2 * n ^ 2 ∧
      (gbCSSCode (n ^ 2) (1 + X) (1 + X ^ n)).logicalDim = 2 ∧
      (gbCSSCode (n ^ 2) (1 + X) (1 + X ^ n)).dist = n) ∧
    (Fintype.card (Fin (2 * r ^ 2) ⊕ Fin (2 * r ^ 2)) = 4 * r ^ 2 ∧
      (gbCSSCode (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))).logicalDim = 2 ∧
      (gbCSSCode (2 * r ^ 2) (1 + X) (1 + X ^ (2 * r - 1))).dist = 2 * r) ∧
    (Fintype.card (Fin (t ^ 2 + (t + 1) ^ 2) ⊕ Fin (t ^ 2 + (t + 1) ^ 2)) =
        (2 * t + 1) ^ 2 + 1 ∧
      (gbCSSCode (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))).logicalDim = 2 ∧
      (gbCSSCode (t ^ 2 + (t + 1) ^ 2) (1 + X) (1 + X ^ (2 * t + 1))).dist = 2 * t + 1) := by
  have : NeZero (n ^ 2) := ⟨by nlinarith⟩
  have : NeZero (2 * r ^ 2) := ⟨by nlinarith⟩
  have : NeZero (t ^ 2 + (t + 1) ^ 2) := ⟨by nlinarith⟩
  refine ⟨⟨by simp; ring, logicalDim_gbOnePlusX_eq_two n, lemma_borne_inf_d_min_kitaev hn⟩,
    ⟨by simp; ring, logicalDim_gbOnePlusX_eq_two (2 * r - 1), lemma_borne_inf_d_min_paire hr⟩,
    ⟨by simp; ring, logicalDim_gbOnePlusX_eq_two (2 * t + 1), lemma_borne_inf_d_impaire ht⟩⟩

end

end Papers.arxiv_2507_21237
