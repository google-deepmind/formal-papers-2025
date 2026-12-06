module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some New
   Congruences and Partition-Theoretic Interpretations for the Coefficients of Some
   Rogers-Ramanujan Type Identities", arXiv:2507.10020v1, https://arxiv.org/abs/2507.10020v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10020.DissectionsHT

/-!
# Dissections and Modular Reductions for $R(q)$ (`arXiv:2507.10020`)

Theta-product identity for $\psi(q) \psi(-q^3)$ and exact and modular $2$-, $4$-, $8$-, and
$16$-dissections of $R(q) = \ell_3 \ell_{12} / (\ell_1 \ell_6)$ for Sabi Biswas and Nipen
Saikia, *Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of Some
Rogers-Ramanujan Type Identities* (`arXiv:2507.10020`), Section 4, proved under standard Lean
axioms:

* Product identity (`signedTriangularSeries_eq_ell_quot`) and theta-product $2$-dissection
  `ramanujanPsi_mul_expand_three_signedTriangular`:
  $\psi(q)\psi(-q^3) = \varphi(-q^{24})\psi(-q^4) + q \varphi(-q^8)\psi(-q^{12})$.
* Exact $2$-dissections `dissect_two_zero_rSeries`, `dissect_two_one_rSeries` and exact
  $4$-dissection `\eqref{23}` (`dissect_four_two_rSeries`) of $R(q)$.
* Modulo-$8$ $8$-dissections `\eqref{24}` (`dissect_eight_three_rSeries_congr_eight`) and
  `\eqref{25}` (`dissect_eight_seven_rSeries_congr_eight`), together with their modulo-$4$
  $8$- and $16$-dissections for Theorem 4.5 (`dissect_eight_two_rSeries_congr_four`,
  `dissect_sixteen_three_rSeries_congr_four`, `dissect_sixteen_seven_rSeries_congr_four`).

## Source correspondence

Section 4 (`\eqref{23}`, `\eqref{24}`, `\eqref{25}`) of
`Rogers-Ramanujan-identities.tex` (`arXiv:2507.10020`).

-/

public section

open PowerSeries QAnalogue
open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

/-! ### Part 1: Theta Product Identity for $\psi(q) \psi(-q^3)$ -/

section PsiMulSignedPsiThree

private lemma hasSum_mul_prod_int {ι κ : Type*}
    {f : ι → ℤ⟦X⟧} {g : κ → ℤ⟦X⟧}
    {A B : ℤ⟦X⟧} (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (A * B) := by
  classical
  rw [HasSum, WithPiTopology.tendsto_iff_coeff_tendsto] at hf hg ⊢
  intro d
  have hsum_coeff : (fun s : Finset (ι × κ) ↦ (∑ p ∈ s, f p.1 * g p.2).coeff d) =
      fun s : Finset (ι × κ) ↦ ∑ p ∈ s, ∑ k ∈ Finset.antidiagonal d,
        (f p.1).coeff k.1 * (g p.2).coeff k.2 := by
    funext s
    rw [map_sum (coeff d) _ s]
    refine Finset.sum_congr rfl fun p _ ↦ coeff_mul d (f p.1) (g p.2)
  rw [hsum_coeff, coeff_mul]
  change HasSum
    (fun p : ι × κ ↦ ∑ k ∈ Finset.antidiagonal d, (f p.1).coeff k.1 * (g p.2).coeff k.2)
    (∑ k ∈ Finset.antidiagonal d, A.coeff k.1 * B.coeff k.2)
  refine hasSum_sum fun k _ ↦ ?_
  have hfk : HasSum (fun i ↦ (f i).coeff k.1) (A.coeff k.1) := by
    rw [HasSum]; convert hf k.1 using 1; funext s; exact (map_sum (coeff k.1) f s).symm
  have hgk : HasSum (fun j ↦ (g j).coeff k.2) (B.coeff k.2) := by
    rw [HasSum]; convert hg k.2 using 1; funext s; exact (map_sum (coeff k.2) g s).symm
  have hsupp1 : (fun i ↦ (f i).coeff k.1).support.Finite := by
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
      (hfk ((isOpen_discrete _).mem_nhds (Set.mem_singleton _)))
    refine S.finite_toSet.subset fun i hi ↦ ?_
    by_contra hiS
    have h1 : ∑ j ∈ S, (f j).coeff k.1 = A.coeff k.1 := hS S Finset.Subset.rfl
    have h2 : ∑ j ∈ insert i S, (f j).coeff k.1 = A.coeff k.1 :=
      hS (insert i S) (Finset.subset_insert i S)
    rw [Finset.sum_insert hiS] at h2; exact hi (by linarith)
  have hsupp2 : (fun j ↦ (g j).coeff k.2).support.Finite := by
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
      (hgk ((isOpen_discrete _).mem_nhds (Set.mem_singleton _)))
    refine S.finite_toSet.subset fun j hj ↦ ?_
    by_contra hjS
    have h1 : ∑ l ∈ S, (g l).coeff k.2 = B.coeff k.2 := hS S Finset.Subset.rfl
    have h2 : ∑ l ∈ insert j S, (g l).coeff k.2 = B.coeff k.2 :=
      hS (insert j S) (Finset.subset_insert j S)
    rw [Finset.sum_insert hjS] at h2; exact hj (by linarith)
  have hsum_prod : Summable fun p : ι × κ ↦ (f p.1).coeff k.1 * (g p.2).coeff k.2 := by
    refine summable_of_ne_finset_zero (s := hsupp1.toFinset ×ˢ hsupp2.toFinset) fun p hp ↦ ?_
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with hp1 | hp2
    · have h0 : (f p.1).coeff k.1 = 0 := by
        by_contra hne; exact hp1 (hsupp1.mem_toFinset.mpr hne)
      rw [h0, zero_mul]
    · have h0 : (g p.2).coeff k.2 = 0 := by
        by_contra hne; exact hp2 (hsupp2.mem_toFinset.mpr hne)
      rw [h0, mul_zero]
  exact hfk.mul hgk hsum_prod

private def intNatSumEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => Int.ofNat k
    | Sum.inr k => Int.negSucc k
  invFun
    | Int.ofNat k => Sum.inl k
    | Int.negSucc k => Sum.inr k
  left_inv x := by rcases x with k | k <;> rfl
  right_inv m := by cases m <;> rfl

private lemma int_tri_nonneg (m : ℤ) : 0 ≤ m * (m + 1) / 2 := by
  have hmul : 0 ≤ m * (m + 1) := by
    rcases le_or_gt 0 m with hm | hm
    · exact mul_nonneg hm (by omega)
    · have h1 : m + 1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hm) h1
  omega

private lemma two_mul_int_tri (m : ℤ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Int.mul_ediv_cancel' ⟨k * (2 * k + 1), by ring⟩
  · exact Int.mul_ediv_cancel' ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma hasSum_two_smul_ramanujanPsi_int :
    HasSum (fun m : ℤ ↦ (X : ℤ⟦X⟧) ^ (m * (m + 1) / 2).toNat) (2 • ramanujanPsi ℤ) := by
  have hN := hasSum_ramanujanPsi (R := ℤ)
  have hsum : HasSum (Sum.elim (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2))
      (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2))) (2 • ramanujanPsi ℤ) := by
    rw [two_nsmul]; exact HasSum.sum hN hN
  have htr := intNatSumEquiv.symm.hasSum_iff.mpr hsum
  refine htr.congr_fun fun m ↦ ?_
  cases m with
  | ofNat k =>
    simp only [Function.comp_def, intNatSumEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl,
      Int.ofNat_eq_natCast]
    congr 1
  | negSucc k =>
    simp only [Function.comp_def, intNatSumEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inr]
    congr 1; zify; rw [Int.toNat_of_nonneg (int_tri_nonneg (Int.negSucc k))]
    rw [Int.negSucc_eq]
    have hsq : (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) = (k : ℤ) * ((k : ℤ) + 1) := by ring
    rw [hsq]

private lemma hasSum_two_smul_signedTriangular_int :
    HasSum (fun m : ℤ ↦ (Int.ceilHalf m).negOnePow • (X : ℤ⟦X⟧) ^ (m * (m + 1) / 2).toNat)
      (2 • signedTriangularSeries ℤ) := by
  have hN := hasSum_signedTriangularSeries (R := ℤ)
  have hsum : HasSum
      (Sum.elim (fun k : ℕ ↦ (Int.ceilHalf (k : ℤ)).negOnePow • (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2))
        (fun k : ℕ ↦ (Int.ceilHalf (k : ℤ)).negOnePow • (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2)))
      (2 • signedTriangularSeries ℤ) := by
    rw [two_nsmul]; exact HasSum.sum hN hN
  have htr := intNatSumEquiv.symm.hasSum_iff.mpr hsum
  refine htr.congr_fun fun m ↦ ?_
  cases m with
  | ofNat k =>
    simp only [Function.comp_def, intNatSumEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl,
      Int.ofNat_eq_natCast]
    congr 1
  | negSucc k =>
    simp only [Function.comp_def, intNatSumEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inr]
    rw [Int.negSucc_eq, show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega,
      Int.negOnePow_ceilHalf_neg_sub_one (k : ℤ)]
    congr 2; zify; rw [Int.toNat_of_nonneg (int_tri_nonneg (-(k : ℤ) - 1))]
    have hsq : (-(k : ℤ) - 1) * (-(k : ℤ) - 1 + 1) = (k : ℤ) * ((k : ℤ) + 1) := by ring
    rw [hsq]

private lemma ceilHalf_add_two_mul (x k : ℤ) :
    Int.ceilHalf (x + 2 * k) = Int.ceilHalf x + k := by
  simp only [Int.ceilHalf_def]; omega

private lemma negOnePow_ceilHalf_add_two_mul (x k : ℤ) :
    (Int.ceilHalf (x + 2 * k)).negOnePow = (Int.ceilHalf x).negOnePow * k.negOnePow := by
  rw [ceilHalf_add_two_mul, Int.negOnePow_add]

private lemma negOnePow_ceilHalf_sub_two_mul (x k : ℤ) :
    (Int.ceilHalf (x - 2 * k)).negOnePow = (Int.ceilHalf x).negOnePow * k.negOnePow := by
  rw [sub_eq_add_neg, show -(2 * k) = 2 * (-k) by ring, negOnePow_ceilHalf_add_two_mul,
    Int.negOnePow_neg]

private def psiNegProdEquiv :
    ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (Sum.inl (u, v)) => (u + 3 * v, v - u - 1)
    | Sum.inr (Sum.inl (u, v)) => (u - 3 * v, u + v)
    | Sum.inl (Sum.inr (u, v)) => (3 * u + v + 1, u - v)
    | Sum.inr (Sum.inr (u, v)) => (v - 3 * u - 2, u + v)
  invFun p :=
    if (p.1 + p.2) % 2 ≠ 0 then
      if (p.1 + p.2) % 4 = 3 then
        Sum.inl (Sum.inl (p.1 - 3 * ((p.1 + p.2 + 1) / 4), (p.1 + p.2 + 1) / 4))
      else
        Sum.inl (Sum.inr ((p.1 + p.2 - 1) / 4, (p.1 + p.2 - 1) / 4 - p.2))
    else
      if (p.1 + 3 * p.2) % 4 = 0 then
        Sum.inr (Sum.inl ((p.1 + 3 * p.2) / 4, p.2 - (p.1 + 3 * p.2) / 4))
      else
        Sum.inr (Sum.inr (p.2 - (p.1 + 3 * p.2 + 2) / 4, (p.1 + 3 * p.2 + 2) / 4))
  left_inv x := by
    rcases x with (⟨u, v⟩ | ⟨u, v⟩) | (⟨u, v⟩ | ⟨u, v⟩) <;> dsimp only
    · have h1 : ((u + 3 * v) + (v - u - 1)) % 2 ≠ 0 := by omega
      have h2 : ((u + 3 * v) + (v - u - 1)) % 4 = 3 := by omega
      split_ifs
      congr 2; ext <;> omega
    · have h1 : ((3 * u + v + 1) + (u - v)) % 2 ≠ 0 := by omega
      have h2 : ((3 * u + v + 1) + (u - v)) % 4 ≠ 3 := by omega
      split_ifs
      congr 2; ext <;> omega
    · have h1 : ¬ (((u - 3 * v) + (u + v)) % 2 ≠ 0) := by omega
      have h2 : ((u - 3 * v) + 3 * (u + v)) % 4 = 0 := by omega
      split_ifs
      congr 2; ext <;> omega
    · have h1 : ¬ (((v - 3 * u - 2) + (u + v)) % 2 ≠ 0) := by omega
      have h2 : ((v - 3 * u - 2) + 3 * (u + v)) % 4 ≠ 0 := by omega
      split_ifs
      congr 2; ext <;> omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    dsimp only
    split_ifs <;> dsimp only <;> ext <;> omega


private lemma exp_inl_a (u v : ℤ) :
    ((u + 3 * v) * ((u + 3 * v) + 1) / 2).toNat +
        3 * ((v - u - 1) * ((v - u - 1) + 1) / 2).toNat =
      4 * (u * (u + 1) / 2).toNat + 6 * v.natAbs ^ 2 := by
  have h1 := two_mul_int_tri (u + 3 * v)
  have h2 := two_mul_int_tri (v - u - 1)
  have h3 := two_mul_int_tri u
  zify
  rw [Int.toNat_of_nonneg (int_tri_nonneg _), Int.toNat_of_nonneg (int_tri_nonneg _),
    Int.toNat_of_nonneg (int_tri_nonneg _), sq_abs]
  have htot : 2 * ((u + 3 * v) * (u + 3 * v + 1) / 2 +
      3 * ((v - u - 1) * (v - u - 1 + 1) / 2)) =
      2 * (4 * (u * (u + 1) / 2) + 6 * v ^ 2) := by
    linear_combination h1 + 3 * h2 - 4 * h3
  omega

private lemma exp_inl_b (u v : ℤ) :
    ((u - 3 * v) * ((u - 3 * v) + 1) / 2).toNat +
        3 * ((u + v) * ((u + v) + 1) / 2).toNat =
      4 * (u * (u + 1) / 2).toNat + 6 * v.natAbs ^ 2 := by
  have h1 := two_mul_int_tri (u - 3 * v)
  have h2 := two_mul_int_tri (u + v)
  have h3 := two_mul_int_tri u
  zify
  rw [Int.toNat_of_nonneg (int_tri_nonneg _), Int.toNat_of_nonneg (int_tri_nonneg _),
    Int.toNat_of_nonneg (int_tri_nonneg _), sq_abs]
  have htot : 2 * ((u - 3 * v) * (u - 3 * v + 1) / 2 +
      3 * ((u + v) * (u + v + 1) / 2)) =
      2 * (4 * (u * (u + 1) / 2) + 6 * v ^ 2) := by
    linear_combination h1 + 3 * h2 - 4 * h3
  omega

private lemma exp_inr_a (u v : ℤ) :
    ((3 * u + v + 1) * ((3 * u + v + 1) + 1) / 2).toNat +
        3 * ((u - v) * ((u - v) + 1) / 2).toNat =
      1 + 2 * v.natAbs ^ 2 + 12 * (u * (u + 1) / 2).toNat := by
  have h1 := two_mul_int_tri (3 * u + v + 1)
  have h2 := two_mul_int_tri (u - v)
  have h3 := two_mul_int_tri u
  zify
  rw [Int.toNat_of_nonneg (int_tri_nonneg _), Int.toNat_of_nonneg (int_tri_nonneg _),
    Int.toNat_of_nonneg (int_tri_nonneg _), sq_abs]
  have htot : 2 * ((3 * u + v + 1) * (3 * u + v + 1 + 1) / 2 +
      3 * ((u - v) * (u - v + 1) / 2)) =
      2 * (1 + 2 * v ^ 2 + 12 * (u * (u + 1) / 2)) := by
    linear_combination h1 + 3 * h2 - 12 * h3
  omega

private lemma exp_inr_b (u v : ℤ) :
    ((v - 3 * u - 2) * ((v - 3 * u - 2) + 1) / 2).toNat +
        3 * ((u + v) * ((u + v) + 1) / 2).toNat =
      1 + 2 * v.natAbs ^ 2 + 12 * (u * (u + 1) / 2).toNat := by
  have h1 := two_mul_int_tri (v - 3 * u - 2)
  have h2 := two_mul_int_tri (u + v)
  have h3 := two_mul_int_tri u
  zify
  rw [Int.toNat_of_nonneg (int_tri_nonneg _), Int.toNat_of_nonneg (int_tri_nonneg _),
    Int.toNat_of_nonneg (int_tri_nonneg _), sq_abs]
  have htot : 2 * ((v - 3 * u - 2) * (v - 3 * u - 2 + 1) / 2 +
      3 * ((u + v) * (u + v + 1) / 2)) =
      2 * (1 + 2 * v ^ 2 + 12 * (u * (u + 1) / 2)) := by
    linear_combination h1 + 3 * h2 - 12 * h3
  omega

private lemma units_smul_add_neg (u : ℤˣ) (x : ℤ⟦X⟧) : u • x + (-u) • x = 0 := by
  rw [units_smul_eq_C_mul, units_smul_eq_C_mul, Units.val_neg, map_neg, neg_mul, add_neg_cancel]

private lemma expand_units_smul_X_pow (k : ℕ) (hk : k ≠ 0) (u : ℤˣ) (e : ℕ) :
    expand k hk (u • (X : ℤ⟦X⟧) ^ e) = u • (X : ℤ⟦X⟧) ^ (k * e) := by
  rw [units_smul_eq_C_mul, units_smul_eq_C_mul, map_mul, expand_C, map_pow, expand_X, ← pow_mul]

/-- Theta product identity:
$\psi(q) \psi(-q^3) = \varphi(-q^{24}) \psi(-q^4) + q \varphi(-q^8) \psi(-q^{12})$. -/
theorem ramanujanPsi_mul_expand_three_signedTriangular :
    ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ) =
      expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) *
          expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ) +
        X * (expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ)) *
          expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ)) := by
  have hpsi := hasSum_two_smul_ramanujanPsi_int
  have hspsi3_raw := hasSum_expand hasSum_two_smul_signedTriangular_int 3 (NeZero.ne 3)
  rw [map_nsmul] at hspsi3_raw
  have hspsi3 : HasSum
      (fun n : ℤ ↦ (Int.ceilHalf n).negOnePow • (X : ℤ⟦X⟧) ^ (3 * (n * (n + 1) / 2).toNat))
      (2 • expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ)) :=
    hspsi3_raw.congr_fun fun n ↦ (expand_units_smul_X_pow 3 (NeZero.ne 3) _ _).symm
  let F : ℤ × ℤ → ℤ⟦X⟧ := fun p ↦ (Int.ceilHalf p.2).negOnePow •
    (X : ℤ⟦X⟧) ^ ((p.1 * (p.1 + 1) / 2).toNat + 3 * (p.2 * (p.2 + 1) / 2).toNat)
  have hL :
      HasSum F (4 • (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ))) := by
    have hp := (hasSum_mul_prod_int hpsi hspsi3).congr_fun fun p : ℤ × ℤ ↦ by
      rw [mul_smul_comm, ← pow_add]
    have hsm : (2 • ramanujanPsi ℤ) * (2 • expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ)) =
        4 • (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ)) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rwa [hsm] at hp
  have hL_trans := psiNegProdEquiv.hasSum_iff.mpr hL
  let Fa : ℤ × ℤ → ℤ⟦X⟧ := fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inl (Sum.inl x))
  let Fb : ℤ × ℤ → ℤ⟦X⟧ := fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inr (Sum.inl x))
  let Fa' : ℤ × ℤ → ℤ⟦X⟧ := fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inl (Sum.inr x))
  let Fb' : ℤ × ℤ → ℤ⟦X⟧ := fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inr (Sum.inr x))
  have hsall := hL_trans.summable
  have hsa : Summable Fa := hsall.comp_injective (Sum.inl_injective.comp Sum.inl_injective)
  have hsb : Summable Fb := hsall.comp_injective (Sum.inr_injective.comp Sum.inl_injective)
  have hsa' : Summable Fa' := hsall.comp_injective (Sum.inl_injective.comp Sum.inr_injective)
  have hsb' : Summable Fb' := hsall.comp_injective (Sum.inr_injective.comp Sum.inr_injective)
  have hsl : Summable fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inl x) :=
    hsall.comp_injective Sum.inl_injective
  have hsr : Summable fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inr x) :=
    hsall.comp_injective Sum.inr_injective
  have htsum_eq : 4 • (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ)) =
      (∑' x, (Fa x + Fb x)) + (∑' x, (Fa' x + Fb' x)) := by
    have htop : (∑' x, (F ∘ psiNegProdEquiv) x) =
        (∑' x, (F ∘ psiNegProdEquiv) (Sum.inl x)) +
          (∑' x, (F ∘ psiNegProdEquiv) (Sum.inr x)) := by
      have h1 : (F ∘ psiNegProdEquiv) = Sum.elim (fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inl x))
          (fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inr x)) := funext fun x ↦ by cases x <;> rfl
      rw [h1]
      exact hsl.tsum_sum hsr
    have hl_split : (∑' x, (F ∘ psiNegProdEquiv) (Sum.inl x)) =
        (∑' x, Fa x) + (∑' x, Fa' x) := by
      have h1 : (fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inl x)) = Sum.elim Fa Fa' :=
        funext fun x ↦ by cases x <;> rfl
      rw [h1]
      exact hsa.tsum_sum hsa'
    have hr_split : (∑' x, (F ∘ psiNegProdEquiv) (Sum.inr x)) =
        (∑' x, Fb x) + (∑' x, Fb' x) := by
      have h1 : (fun x ↦ (F ∘ psiNegProdEquiv) (Sum.inr x)) = Sum.elim Fb Fb' :=
        funext fun x ↦ by cases x <;> rfl
      rw [h1]
      exact hsb.tsum_sum hsb'
    rw [← hL_trans.tsum_eq, htop, hl_split, hr_split, add_add_add_comm,
      ← hsa.tsum_add hsb, ← hsa'.tsum_add hsb']
  have hphi24 : HasSum
      (fun w : ℤ ↦ w.negOnePow • (X : ℤ⟦X⟧) ^ (24 * w.natAbs ^ 2))
      (expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ))) :=
    (hasSum_expand (hasSum_rescale_neg_one_ramanujanPhi (R := ℤ)) 24 (NeZero.ne 24)).congr_fun
      fun w ↦ (expand_units_smul_X_pow 24 (NeZero.ne 24) _ _).symm
  have hspsi4_raw := hasSum_expand hasSum_two_smul_signedTriangular_int 4 (NeZero.ne 4)
  rw [map_nsmul] at hspsi4_raw
  have hspsi4 : HasSum
      (fun u : ℤ ↦ (Int.ceilHalf u).negOnePow • (X : ℤ⟦X⟧) ^ (4 * (u * (u + 1) / 2).toNat))
      (2 • expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ)) :=
    hspsi4_raw.congr_fun fun u ↦ (expand_units_smul_X_pow 4 (NeZero.ne 4) _ _).symm
  have hR1 : HasSum
      (fun p : ℤ × ℤ ↦ 2 • (((Int.ceilHalf p.1).negOnePow * p.2.negOnePow) •
        (X : ℤ⟦X⟧) ^ (4 * (p.1 * (p.1 + 1) / 2).toNat + 24 * p.2.natAbs ^ 2)))
      (4 • (expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) *
        expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ))) := by
    have hp := (hasSum_mul_prod_int hspsi4 hphi24).congr_fun fun p : ℤ × ℤ ↦ by
      rw [smul_mul_smul_comm, ← pow_add]
    have hp2 := hp.add hp
    have hsm : (2 • expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ)) *
          expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) +
        (2 • expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ)) *
          expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) =
        4 • (expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) *
          expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ)) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hsm] at hp2
    exact hp2.congr_fun fun p ↦ by rw [← two_nsmul]
  have hphi8 : HasSum
      (fun w : ℤ ↦ w.negOnePow • (X : ℤ⟦X⟧) ^ (8 * w.natAbs ^ 2))
      (expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ))) :=
    (hasSum_expand (hasSum_rescale_neg_one_ramanujanPhi (R := ℤ)) 8 (NeZero.ne 8)).congr_fun
      fun w ↦ (expand_units_smul_X_pow 8 (NeZero.ne 8) _ _).symm
  have hspsi12_raw := hasSum_expand hasSum_two_smul_signedTriangular_int 12 (NeZero.ne 12)
  rw [map_nsmul] at hspsi12_raw
  have hspsi12 : HasSum
      (fun u : ℤ ↦ (Int.ceilHalf u).negOnePow • (X : ℤ⟦X⟧) ^ (12 * (u * (u + 1) / 2).toNat))
      (2 • expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ)) :=
    hspsi12_raw.congr_fun fun u ↦ (expand_units_smul_X_pow 12 (NeZero.ne 12) _ _).symm
  have hR2 : HasSum
      (fun p : ℤ × ℤ ↦ 2 • (((Int.ceilHalf p.1).negOnePow * p.2.negOnePow) •
        (X : ℤ⟦X⟧) ^ (1 + 8 * p.2.natAbs ^ 2 + 12 * (p.1 * (p.1 + 1) / 2).toNat)))
      (4 • (X * (expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ)) *
        expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ)))) := by
    have hp := ((hasSum_mul_prod_int hspsi12 hphi8).mul_left (X : ℤ⟦X⟧)).congr_fun
      fun p : ℤ × ℤ ↦ by
        rw [smul_mul_smul_comm, mul_smul_comm, ← pow_add, ← pow_succ']
    have hp2 := hp.add hp
    have hsm : (X : ℤ⟦X⟧) * ((2 • expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ)) *
          expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ))) +
        (X : ℤ⟦X⟧) * ((2 • expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ)) *
          expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ))) =
        4 • (X * (expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ)) *
          expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ))) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hsm] at hp2
    exact hp2.congr_fun fun p ↦ by
      rw [← two_nsmul,
        show 1 + 8 * p.2.natAbs ^ 2 + 12 * (p.1 * (p.1 + 1) / 2).toNat =
          12 * (p.1 * (p.1 + 1) / 2).toNat + 8 * p.2.natAbs ^ 2 + 1 by omega]
  let splitEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun
        | Sum.inl (u, w) => (u, 2 * w)
        | Sum.inr (u, w) => (u, 2 * w + 1)
      invFun := fun (u, v) =>
        if v % 2 = 0 then Sum.inl (u, v / 2) else Sum.inr (u, (v - 1) / 2)
      left_inv := fun x => by
        rcases x with ⟨u, w⟩ | ⟨u, w⟩ <;> dsimp only
        · have h : (2 * w) % 2 = 0 := by omega
          simp only [h, ↓reduceIte]; congr 1; ext <;> omega
        · have h : (2 * w + 1) % 2 ≠ 0 := by omega
          simp only [h, ↓reduceIte]; congr 1; ext <;> omega
      right_inv := fun (u, v) => by
        dsimp only; split_ifs <;> dsimp only <;> ext <;> omega }
  have hsumG1 : (∑' x, (Fa x + Fb x)) =
      4 • (expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) *
        expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ)) := by
    have hadd := (hsa.hasSum.add hsb.hasSum)
    rw [← hsa.tsum_add hsb] at hadd
    have h1 := splitEquiv.hasSum_iff.mpr hadd
    have h2 : HasSum (Sum.elim
        (fun p : ℤ × ℤ ↦ 2 • (((Int.ceilHalf p.1).negOnePow * p.2.negOnePow) •
          (X : ℤ⟦X⟧) ^ (4 * (p.1 * (p.1 + 1) / 2).toNat + 24 * p.2.natAbs ^ 2)))
        (fun _ : ℤ × ℤ ↦ (0 : ℤ⟦X⟧)))
        (4 • (expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) *
          expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ)) + 0) :=
      HasSum.sum hR1 hasSum_zero
    have heq : (fun x ↦ Fa x + Fb x) ∘ splitEquiv = Sum.elim
        (fun p : ℤ × ℤ ↦ 2 • (((Int.ceilHalf p.1).negOnePow * p.2.negOnePow) •
          (X : ℤ⟦X⟧) ^ (4 * (p.1 * (p.1 + 1) / 2).toNat + 24 * p.2.natAbs ^ 2)))
        (fun _ : ℤ × ℤ ↦ (0 : ℤ⟦X⟧)) := by
      funext s
      rcases s with ⟨u, w⟩ | ⟨u, w⟩ <;> dsimp only [Function.comp_def, splitEquiv, Fa, Fb, F,
        psiNegProdEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      · have hs1 : (Int.ceilHalf (2 * w - u - 1)).negOnePow =
            (Int.ceilHalf u).negOnePow * w.negOnePow := by
          rw [show 2 * w - u - 1 = (-u - 1) + 2 * w by ring,
            negOnePow_ceilHalf_add_two_mul, Int.negOnePow_ceilHalf_neg_sub_one]
        have hs2 : (Int.ceilHalf (u + 2 * w)).negOnePow =
            (Int.ceilHalf u).negOnePow * w.negOnePow :=
          negOnePow_ceilHalf_add_two_mul u w
        have hex : (2 * w).natAbs ^ 2 = 4 * w.natAbs ^ 2 := by
          zify; rw [sq_abs, sq_abs]; ring
        rw [exp_inl_a, exp_inl_b, hex, hs1, hs2, ← two_nsmul]; congr 2; ring
      · rw [exp_inl_a, exp_inl_b]
        have hs1 : (Int.ceilHalf ((2 * w + 1) - u - 1)).negOnePow =
            -((Int.ceilHalf (u + (2 * w + 1))).negOnePow) := by
          rw [show (2 * w + 1) - u - 1 = (-1 - (u + (2 * w + 1))) + 2 * (2 * w + 1) by ring,
            negOnePow_ceilHalf_add_two_mul,
            show (-1 - (u + (2 * w + 1))) = -(u + (2 * w + 1)) - 1 by ring,
            Int.negOnePow_ceilHalf_neg_sub_one,
            Int.negOnePow_odd (2 * w + 1) ⟨w, by ring⟩, mul_neg, mul_one]
        rw [hs1, add_comm]
        exact units_smul_add_neg _ _
    rw [heq] at h1
    rw [h1.unique h2, add_zero]
  have hsumG2 : (∑' x, (Fa' x + Fb' x)) =
      4 • (X * (expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ)) *
        expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ))) := by
    have hadd := hsa'.hasSum.add hsb'.hasSum
    rw [← hsa'.tsum_add hsb'] at hadd
    have h1 := splitEquiv.hasSum_iff.mpr hadd
    have h2 : HasSum (Sum.elim
        (fun p : ℤ × ℤ ↦ 2 • (((Int.ceilHalf p.1).negOnePow * p.2.negOnePow) •
          (X : ℤ⟦X⟧) ^ (1 + 8 * p.2.natAbs ^ 2 + 12 * (p.1 * (p.1 + 1) / 2).toNat)))
        (fun _ : ℤ × ℤ ↦ (0 : ℤ⟦X⟧)))
        (4 • (X * (expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ)) *
          expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ))) + 0) :=
      HasSum.sum hR2 hasSum_zero
    have heq : (fun x ↦ Fa' x + Fb' x) ∘ splitEquiv = Sum.elim
        (fun p : ℤ × ℤ ↦ 2 • (((Int.ceilHalf p.1).negOnePow * p.2.negOnePow) •
          (X : ℤ⟦X⟧) ^ (1 + 8 * p.2.natAbs ^ 2 + 12 * (p.1 * (p.1 + 1) / 2).toNat)))
        (fun _ : ℤ × ℤ ↦ (0 : ℤ⟦X⟧)) := by
      funext s
      rcases s with ⟨u, w⟩ | ⟨u, w⟩ <;> dsimp only [Function.comp_def, splitEquiv, Fa', Fb', F,
        psiNegProdEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      · have hs1 : (Int.ceilHalf (u - 2 * w)).negOnePow =
            (Int.ceilHalf u).negOnePow * w.negOnePow :=
          negOnePow_ceilHalf_sub_two_mul u w
        have hs2 : (Int.ceilHalf (u + 2 * w)).negOnePow =
            (Int.ceilHalf u).negOnePow * w.negOnePow :=
          negOnePow_ceilHalf_add_two_mul u w
        have hex : (2 * w).natAbs ^ 2 = 4 * w.natAbs ^ 2 := by
          zify; rw [sq_abs, sq_abs]; ring
        rw [exp_inr_a, exp_inr_b, hex, hs1, hs2, ← two_nsmul]; congr 2; ring
      · rw [exp_inr_a, exp_inr_b]
        have hs2 : (Int.ceilHalf (u + (2 * w + 1))).negOnePow =
            -((Int.ceilHalf (u - (2 * w + 1))).negOnePow) := by
          rw [show u + (2 * w + 1) = (u - (2 * w + 1)) + 2 * (2 * w + 1) by ring,
            negOnePow_ceilHalf_add_two_mul,
            Int.negOnePow_odd (2 * w + 1) ⟨w, by ring⟩, mul_neg, mul_one]
        rw [hs2]
        exact units_smul_add_neg _ _
    rw [heq] at h1
    rw [h1.unique h2, add_zero]
  rw [hsumG1, hsumG2, ← smul_add] at htsum_eq
  set S : ℤ⟦X⟧ :=
    expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) *
        expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ) +
      X * (expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ)) *
        expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ))
  have h4 : (4 : ℤ⟦X⟧) * (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ)) =
      4 * S := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using htsum_eq
  ext n
  have hn := congrArg (coeff n) h4
  rw [show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul, coeff_C_mul] at hn
  omega

end PsiMulSignedPsiThree

/-! ### Part 2: Exact and Modular Dissections of $R(q)$ -/

section DissectionsR

private lemma dissect_comp (a r b s : ℕ) (f : ℤ⟦X⟧) :
    dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f := by
  ext n; simp only [coeff_dissect]; congr 1; ring

/-- Quotient representation of Ramanujan's alternating triangular series:
$\psi(-q) = \frac{\ell_1 \ell_4}{\ell_2}$. -/
theorem signedTriangularSeries_eq_ell_quot :
    signedTriangularSeries ℤ =
      ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
  rw [signedTriangularSeries_eq_tprod_odd_mul_expand_four, tprod_one_sub_odd_eq_ell_quot,
    ← ell_def 4]
  ring

private lemma rSeries_eq_two_dissect_expand :
    rSeries =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ *
          ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 24 (NeZero.ne 24) ℤ)) +
        X * expand 2 (NeZero.ne 2) (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ *
          ell 24 (NeZero.ne 24) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
          Ring.inverse (ell 8 (NeZero.ne 8) ℤ) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hr_prod : ell 2 (NeZero.ne 2) ℤ ^ 2 * rSeries =
      ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ) := by
    rw [rSeries_eq_ell, ramanujanPsi_eq_ell_quot, signedTriangularSeries_eq_ell_quot,
      map_mul, map_mul,
      expand_ell_to (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl ℤ,
      expand_ell_to (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 3) hu2,
      expand_ell_to (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl ℤ]
    ring
  have hr_inv : rSeries =
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
        (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (signedTriangularSeries ℤ)) := by
    calc rSeries = (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * ell 2 (NeZero.ne 2) ℤ ^ 2) *
          rSeries := by rw [Ring.inverse_mul_cancel _ (hu2.pow 2), one_mul]
      _ = Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * (ell 2 (NeZero.ne 2) ℤ ^ 2 * rSeries) := by
          ring
      _ = _ := by rw [hr_prod]
  rw [hr_inv, ramanujanPsi_mul_expand_three_signedTriangular, mul_add]
  have hinv2 : Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
      expand 2 (NeZero.ne 2) (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) := by
    rw [expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2]
  have hphi24 : expand 24 (NeZero.ne 24) (rescale (-1) (ramanujanPhi ℤ)) =
      expand 2 (NeZero.ne 2)
        (ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 24 (NeZero.ne 24) ℤ)) := by
    rw [rescale_neg_one_ramanujanPhi_eq_ell_quot, map_mul,
      expand_ell_pow (NeZero.ne 24) one_ne_zero (NeZero.ne 24) rfl 2,
      expand_ringInverse_unit (NeZero.ne 24) hu2,
      expand_ell_to (NeZero.ne 24) (NeZero.ne 2) (NeZero.ne 48) rfl ℤ,
      map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl 2,
      expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 24 (NeZero.ne 24) ℤ),
      expand_ell_to (NeZero.ne 2) (NeZero.ne 24) (NeZero.ne 48) rfl ℤ]
  have hspsi4 : expand 4 (NeZero.ne 4) (signedTriangularSeries ℤ) =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) := by
    rw [signedTriangularSeries_eq_ell_quot, map_mul, map_mul,
      expand_ell_to (NeZero.ne 4) one_ne_zero (NeZero.ne 4) rfl ℤ,
      expand_ell_to (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 4) hu2,
      expand_ell_to (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl ℤ,
      map_mul, map_mul,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 4 (NeZero.ne 4) ℤ),
      expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ]
  have hphi8 : expand 8 (NeZero.ne 8) (rescale (-1) (ramanujanPhi ℤ)) =
      expand 2 (NeZero.ne 2)
        (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ)) := by
    rw [rescale_neg_one_ramanujanPhi_eq_ell_quot, map_mul,
      expand_ell_pow (NeZero.ne 8) one_ne_zero (NeZero.ne 8) rfl 2,
      expand_ringInverse_unit (NeZero.ne 8) hu2,
      expand_ell_to (NeZero.ne 8) (NeZero.ne 2) (NeZero.ne 16) rfl ℤ,
      map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
      expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 8 (NeZero.ne 8) ℤ),
      expand_ell_to (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl ℤ]
  have hspsi12 : expand 12 (NeZero.ne 12) (signedTriangularSeries ℤ) =
      expand 2 (NeZero.ne 2) (ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) := by
    rw [signedTriangularSeries_eq_ell_quot, map_mul, map_mul,
      expand_ell_to (NeZero.ne 12) one_ne_zero (NeZero.ne 12) rfl ℤ,
      expand_ell_to (NeZero.ne 12) (NeZero.ne 4) (NeZero.ne 48) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 12) hu2,
      expand_ell_to (NeZero.ne 12) (NeZero.ne 2) (NeZero.ne 24) rfl ℤ,
      map_mul, map_mul,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl ℤ,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 24) (NeZero.ne 48) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 12 (NeZero.ne 12) ℤ),
      expand_ell_to (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl ℤ]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [hinv2, hphi24, hspsi4, ← map_mul, ← map_mul]; congr 1; ring
  · rw [mul_left_comm, hinv2, hphi8, hspsi12, ← map_mul, ← map_mul]; congr 2; ring

/-- Exact even $2$-dissection of $R(q)$:
$\sum_{n=0}^{\infty} r(2n) q^n = \frac{\ell_2 \ell_8 \ell_{12}^2}{\ell_1^2 \ell_4 \ell_{24}}$. -/
theorem dissect_two_zero_rSeries :
    dissect 2 0 rSeries =
      ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
        Ring.inverse (ell 24 (NeZero.ne 24) ℤ) :=
  dissect_two_zero_of_eq rSeries_eq_two_dissect_expand

/-- Exact odd $2$-dissection of $R(q)$:
$\sum_{n=0}^{\infty} r(2n+1) q^n = \frac{\ell_4^2 \ell_6 \ell_{24}}{\ell_1^2 \ell_8 \ell_{12}}$. -/
theorem dissect_two_one_rSeries :
    dissect 2 1 rSeries =
      ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ) :=
  dissect_two_one_of_eq rSeries_eq_two_dissect_expand

/-- Exact $4$-dissection `\eqref{23}` of $R(q)$:
$\sum_{n=0}^{\infty} r(4n+2) q^n = 2 \frac{\ell_2 \ell_6^2 \ell_8^2}{\ell_1^4 \ell_{12}}$. -/
theorem dissect_four_two_rSeries :
    dissect 4 2 rSeries =
      2 • (ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hd : dissect 4 2 rSeries = dissect 2 1 (dissect 2 0 rSeries) := by rw [dissect_comp]
  have hfac : dissect 2 0 rSeries =
      expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ *
          ell 6 (NeZero.ne 6) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) := by
    rw [dissect_two_zero_rSeries, map_mul, map_mul, map_mul, map_mul,
      expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 2,
      expand_ringInverse_unit (NeZero.ne 2) hu2,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 12 (NeZero.ne 12) ℤ),
      expand_ell_to (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl ℤ]
    ring
  rw [hd, hfac, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_one_ringInverse_ell_one_sq, mul_smul_comm]
  refine congrArg (2 • ·) ?_
  have h1 : ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) := by
    simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu1 (by decide : 1 ≤ 5)
  have h2 : Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * ell 2 (NeZero.ne 2) ℤ ^ 2 =
      ell 2 (NeZero.ne 2) ℤ := by
    rw [mul_comm]; simpa only [Nat.reduceSubDiff, pow_one] using
      unit_pow_mul_inv_one hu2 (by decide : 1 ≤ 2)
  have h4 : ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) = 1 :=
    Ring.mul_inverse_cancel _ hu4
  calc (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ))
      = (Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * ell 2 (NeZero.ne 2) ℤ ^ 2) *
          ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          (ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5)) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ) *
          (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) := by ring
    _ = _ := by rw [h1, h2, h4, mul_one]

private lemma dissect_four_three_rSeries_congr_eight :
    SeriesCongMod 8 (dissect 4 3 rSeries)
      (2 • (expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) * rSeries)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hd : dissect 4 3 rSeries = dissect 2 1 (dissect 2 1 rSeries) := by rw [dissect_comp]
  have hfac : dissect 2 1 rSeries =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ *
          ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) := by
    rw [dissect_two_one_rSeries, map_mul, map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl ℤ,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 2) hu4,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 6 (NeZero.ne 6) ℤ),
      expand_ell_to (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl ℤ]
    ring
  have h43 : dissect 4 3 rSeries =
      2 • ((ell 2 (NeZero.ne 2) ℤ ^ 4 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) *
        (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) * rSeries) := by
    rw [hd, hfac, dissect_expand_mul (NeZero.ne 2) (by decide),
      dissect_two_one_ringInverse_ell_one_sq, mul_smul_comm]
    refine congrArg (2 • ·) ?_
    rw [rSeries_eq_ell]
    have h1 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 1 one_ne_zero ℤ) =
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) := unit_inv_mul_inv_one hu1 4
    have h4 : Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) =
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by
      rw [ringInverse_pow_unit hu4 2, sq]
    rw [← h1, h4]; ring
  have h21 : SeriesCongMod 4
      (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) 1 := by
    have h := (ell_two_mul_pow_congr_four 1 one_ne_zero 1).mul
      (SeriesCongMod.refl 4 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)))
    simpa only [mul_one, Ring.mul_inverse_cancel _ (hu1.pow 4)] using h
  have hexp : expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) * rSeries =
      ell 2 (NeZero.ne 2) ℤ ^ 2 *
        (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) * rSeries := by
    rw [map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
      expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2]
    ring
  rw [h43, hexp]
  have hprod4 := ((h21.mul (SeriesCongMod.refl 4 (ell 2 (NeZero.ne 2) ℤ ^ 2))).mul
    (SeriesCongMod.refl 4 (ell 8 (NeZero.ne 8) ℤ ^ 2 *
      Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)))).mul (SeriesCongMod.refl 4 rSeries)
  have hL : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) *
        ell 2 (NeZero.ne 2) ℤ ^ 2 *
        (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) * rSeries =
      (ell 2 (NeZero.ne 2) ℤ ^ 4 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) *
        (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) * rSeries := by
    ring
  rw [hL, one_mul] at hprod4
  exact (hprod4.nsmul_left 2).of_dvd_mod (by decide : (8 : ℤ) ∣ 2 * 4)

/-- Modulo-$8$ $8$-dissection `\eqref{24}` of $R(q)$:
$\sum_{n=0}^{\infty} r(8n+3) q^n \equiv
2 \frac{\ell_4 \ell_8 \ell_{12}^2}{\ell_2 \ell_{24}} \pmod{8}$. -/
theorem dissect_eight_three_rSeries_congr_eight :
    SeriesCongMod 8 (dissect 8 3 rSeries)
      (2 • (ell 4 (NeZero.ne 4) ℤ * ell 8 (NeZero.ne 8) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 24 (NeZero.ne 24) ℤ))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have h83 : dissect 8 3 rSeries = dissect 2 0 (dissect 4 3 rSeries) := by rw [dissect_comp]
  have hd := dissect_four_three_rSeries_congr_eight.dissect 2 0
  rw [← h83, dissect_nsmul, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_zero_rSeries] at hd
  have h1 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * ell 1 one_ne_zero ℤ ^ 2 = 1 :=
    Ring.inverse_mul_cancel _ (hu1.pow 2)
  have h2 : ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
    simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu2 (by decide : 1 ≤ 2)
  have h4 : ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
      ell 4 (NeZero.ne 4) ℤ := by
    simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_one hu4 (by decide : 1 ≤ 2)
  have hR : (ell 1 one_ne_zero ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) *
      (ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
        Ring.inverse (ell 24 (NeZero.ne 24) ℤ)) =
      ell 4 (NeZero.ne 4) ℤ * ell 8 (NeZero.ne 8) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 24 (NeZero.ne 24) ℤ) := by
    calc _ = (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
          ell 8 (NeZero.ne 8) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 2 *
          (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) *
          Ring.inverse (ell 24 (NeZero.ne 24) ℤ) *
          (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * ell 1 one_ne_zero ℤ ^ 2) := by ring
      _ = _ := by rw [h1, h2, h4, mul_one]
  rwa [hR] at hd

/-- Modulo-$8$ $8$-dissection `\eqref{25}` of $R(q)$:
$\sum_{n=0}^{\infty} r(8n+7) q^n \equiv
2 \frac{\ell_4^4 \ell_6 \ell_{24}}{\ell_2^2 \ell_8 \ell_{12}} \pmod{8}$. -/
theorem dissect_eight_seven_rSeries_congr_eight :
    SeriesCongMod 8 (dissect 8 7 rSeries)
      (2 • (ell 4 (NeZero.ne 4) ℤ ^ 4 * ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have h87 : dissect 8 7 rSeries = dissect 2 1 (dissect 4 3 rSeries) := by rw [dissect_comp]
  have hd := dissect_four_three_rSeries_congr_eight.dissect 2 1
  rw [← h87, dissect_nsmul, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_one_rSeries] at hd
  have h1 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * ell 1 one_ne_zero ℤ ^ 2 = 1 :=
    Ring.inverse_mul_cancel _ (hu1.pow 2)
  have hR : (ell 1 one_ne_zero ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) *
      (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) =
      ell 4 (NeZero.ne 4) ℤ ^ 4 * ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ) *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ) := by
    calc _ = ell 4 (NeZero.ne 4) ℤ ^ 4 * ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ) *
          (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * ell 1 one_ne_zero ℤ ^ 2) := by ring
      _ = _ := by rw [h1, mul_one]
  rwa [hR] at hd

/-- Modulo-$4$ $8$-dissection of $R(q)$ at residue $2$:
$\sum_{n=0}^{\infty} r(8n+2) q^n \equiv 2 \ell_1 \psi(q^2) \pmod{4}$. -/
theorem dissect_eight_two_rSeries_congr_four :
    SeriesCongMod 4 (dissect 8 2 rSeries)
      (2 • (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have h2_14 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4))
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
    have hinv : SeriesCongMod 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4))
        (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) :=
      (ell_inv_pow_congr_two 1 one_ne_zero 2).symm
    have hmul := (SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ)).mul hinv
    have hs : ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu2 (by decide : 1 ≤ 2)
    rwa [hs] at hmul
  have h612 : SeriesCongMod 2
      (ell 6 (NeZero.ne 6) ℤ ^ 2 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) 1 := by
    have h6 : SeriesCongMod 2 (ell 6 (NeZero.ne 6) ℤ ^ 2) (ell 12 (NeZero.ne 12) ℤ) := by
      simpa using (ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 1).symm
    have hmul := h6.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 12 (NeZero.ne 12) ℤ)))
    rwa [Ring.mul_inverse_cancel _ hu12] at hmul
  have h42 : SeriesCongMod 4 (dissect 4 2 rSeries)
      (2 • expand 2 (NeZero.ne 2)
        (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ))) := by
    rw [dissect_four_two_rSeries]
    have hfac : ell 2 (NeZero.ne 2) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) =
        (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) *
          (ell 6 (NeZero.ne 6) ℤ ^ 2 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) *
          ell 8 (NeZero.ne 8) ℤ ^ 2 := by ring
    rw [hfac]
    have hmul := (h2_14.mul h612).mul (SeriesCongMod.refl 2 (ell 8 (NeZero.ne 8) ℤ ^ 2))
    rw [mul_one] at hmul
    have hexp : expand 2 (NeZero.ne 2)
          (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ)) =
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * ell 8 (NeZero.ne 8) ℤ ^ 2 := by
      rw [map_mul, expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
        expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 1 one_ne_zero ℤ),
        expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
      ring
    rw [hexp]
    exact (hmul.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)
  have h82 : dissect 8 2 rSeries = dissect 2 0 (dissect 4 2 rSeries) := by rw [dissect_comp]
  have hd := h42.dissect 2 0
  rw [← h82, dissect_nsmul, dissect_expand_zero] at hd
  refine hd.trans ?_
  have h41 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ))
      (ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) := by
    have hpsi : expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) =
        ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
      rw [ramanujanPsi_eq_ell_quot, map_mul,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
        expand_ringInverse_unit (NeZero.ne 2) hu1,
        expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
    have hinv : SeriesCongMod 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2))
        (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
      simpa using (ell_inv_pow_congr_two 1 one_ne_zero 1).symm
    have h11 : ell 1 one_ne_zero ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
        Ring.inverse (ell 1 one_ne_zero ℤ) := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu1 (by decide : 1 ≤ 2)
    have hm := (SeriesCongMod.refl 2 (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2)).mul hinv
    have hL : ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
        ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ) := by
      rw [← h11]; ring
    have hR : ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
        ell 1 one_ne_zero ℤ * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) := by
      rw [hpsi]; ring
    rwa [hL, hR] at hm
  exact (h41.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2)

/-- Modulo-$4$ $16$-dissection of $R(q)$ at residue $3$:
$\sum_{n=0}^{\infty} r(16n+3) q^n \equiv 2 \ell_1 \ell_4 \pmod{4}$. -/
theorem dissect_sixteen_three_rSeries_congr_four :
    SeriesCongMod 4 (dissect 16 3 rSeries)
      (2 • (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu24 := isUnit_ell 24 (NeZero.ne 24) ℤ
  have h83_4 : SeriesCongMod 4 (dissect 8 3 rSeries)
      (2 • expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ)) := by
    have h42 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ))
        (ell 2 (NeZero.ne 2) ℤ) := by
      have ha : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
        simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
      have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)))
      have hs : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
          ell 2 (NeZero.ne 2) ℤ := by
        simpa only [Nat.reduceSubDiff, pow_one] using
          unit_pow_mul_inv_one hu2 (by decide : 1 ≤ 2)
      rwa [hs] at hm
    have h1224 : SeriesCongMod 2
        (ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 24 (NeZero.ne 24) ℤ)) 1 := by
      have ha : SeriesCongMod 2 (ell 12 (NeZero.ne 12) ℤ ^ 2) (ell 24 (NeZero.ne 24) ℤ) := by
        simpa using (ell_two_mul_pow_congr_two 12 (NeZero.ne 12) 1).symm
      have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 24 (NeZero.ne 24) ℤ)))
      rwa [Ring.mul_inverse_cancel _ hu24] at hm
    have hfac : ell 4 (NeZero.ne 4) ℤ * ell 8 (NeZero.ne 8) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 24 (NeZero.ne 24) ℤ) =
        (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
          ell 8 (NeZero.ne 8) ℤ *
          (ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 24 (NeZero.ne 24) ℤ)) := by ring
    have hexp : expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ * ell 4 (NeZero.ne 4) ℤ) =
        ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ := by
      rw [map_mul,
        expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ,
        expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ]
    have hm := (h42.mul (SeriesCongMod.refl 2 (ell 8 (NeZero.ne 8) ℤ))).mul h1224
    rw [mul_one, ← hfac, ← hexp] at hm
    have h8_4 := dissect_eight_three_rSeries_congr_eight.of_dvd_mod (by decide : (4 : ℤ) ∣ 8)
    exact h8_4.trans ((hm.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2))
  have h16_3 : dissect 16 3 rSeries = dissect 2 0 (dissect 8 3 rSeries) := by rw [dissect_comp]
  have hd := h83_4.dissect 2 0
  rwa [← h16_3, dissect_nsmul, dissect_expand_zero] at hd

/-- Modulo-$4$ $16$-dissection of $R(q)$ at residue $7$:
$\sum_{n=0}^{\infty} r(16n+7) q^n \equiv 2 \ell_2 \psi(q^3) \pmod{4}$. -/
theorem dissect_sixteen_seven_rSeries_congr_four :
    SeriesCongMod 4 (dissect 16 7 rSeries)
      (2 • (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu8 := isUnit_ell 8 (NeZero.ne 8) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have h87_4 : SeriesCongMod 4 (dissect 8 7 rSeries)
      (2 • expand 2 (NeZero.ne 2)
        (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
    have h48 : SeriesCongMod 2
        (ell 4 (NeZero.ne 4) ℤ ^ 4 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
          Ring.inverse (ell 8 (NeZero.ne 8) ℤ))
        (ell 4 (NeZero.ne 4) ℤ) := by
      have ha : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 2) (ell 8 (NeZero.ne 8) ℤ) := by
        simpa using (ell_two_mul_pow_congr_two 4 (NeZero.ne 4) 1).symm
      have hb : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
        simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
      have h1 : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ))
          1 := by
        have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 8 (NeZero.ne 8) ℤ)))
        rwa [Ring.mul_inverse_cancel _ hu8] at hm
      have h2 : SeriesCongMod 2
          (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2))
          (ell 4 (NeZero.ne 4) ℤ) := by
        have h4eq : ell 4 (NeZero.ne 4) ℤ ^ 2 =
            ell 4 (NeZero.ne 4) ℤ * ell 4 (NeZero.ne 4) ℤ := sq _
        rw [h4eq, mul_assoc]
        have hm := (SeriesCongMod.refl 2 (ell 4 (NeZero.ne 4) ℤ)).mul
          (hb.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2))))
        rwa [Ring.mul_inverse_cancel _ (hu2.pow 2), mul_one] at hm
      have hm := h1.mul h2
      rw [one_mul] at hm
      have heq : (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ)) *
            (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) =
          ell 4 (NeZero.ne 4) ℤ ^ 4 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
            Ring.inverse (ell 8 (NeZero.ne 8) ℤ) := by ring
      rwa [heq] at hm
    have h624 : SeriesCongMod 2
        (ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ * Ring.inverse (ell 12 (NeZero.ne 12) ℤ))
        (ell 6 (NeZero.ne 6) ℤ ^ 3) := by
      have ha : SeriesCongMod 2 (ell 24 (NeZero.ne 24) ℤ) (ell 12 (NeZero.ne 12) ℤ ^ 2) := by
        simpa using ell_two_mul_pow_congr_two 12 (NeZero.ne 12) 1
      have hb : SeriesCongMod 2 (ell 12 (NeZero.ne 12) ℤ) (ell 6 (NeZero.ne 6) ℤ ^ 2) := by
        simpa using ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 1
      have h24_12 : SeriesCongMod 2
          (ell 24 (NeZero.ne 24) ℤ * Ring.inverse (ell 12 (NeZero.ne 12) ℤ))
          (ell 6 (NeZero.ne 6) ℤ ^ 2) := by
        have hm := ha.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 12 (NeZero.ne 12) ℤ)))
        have hs : ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) =
            ell 12 (NeZero.ne 12) ℤ := by
          simpa only [Nat.reduceSubDiff, pow_one] using
            unit_pow_mul_inv_one hu12 (by decide : 1 ≤ 2)
        rw [hs] at hm
        exact hm.trans hb
      have hm := (SeriesCongMod.refl 2 (ell 6 (NeZero.ne 6) ℤ)).mul h24_12
      rwa [← pow_succ', ← mul_assoc] at hm
    have hpsi6 : SeriesCongMod 2 (ell 6 (NeZero.ne 6) ℤ ^ 3)
        (expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) :=
      (ramanujanPsi_expand_congr_two 6 (NeZero.ne 6)).symm
    have hm := h48.mul (h624.trans hpsi6)
    have hfac : (ell 4 (NeZero.ne 4) ℤ ^ 4 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
          Ring.inverse (ell 8 (NeZero.ne 8) ℤ)) *
        (ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) =
        ell 4 (NeZero.ne 4) ℤ ^ 4 * ell 6 (NeZero.ne 6) ℤ * ell 24 (NeZero.ne 24) ℤ *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ) := by ring
    have hexp : expand 2 (NeZero.ne 2)
          (ell 2 (NeZero.ne 2) ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
        ell 4 (NeZero.ne 4) ℤ * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) := by
      rw [map_mul, expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
        ← expand_mul]
    rw [hfac, ← hexp] at hm
    have h8_4 := dissect_eight_seven_rSeries_congr_eight.of_dvd_mod (by decide : (4 : ℤ) ∣ 8)
    exact h8_4.trans ((hm.nsmul_left 2).of_dvd_mod (by decide : (4 : ℤ) ∣ 2 * 2))
  have h16_7 : dissect 16 7 rSeries = dissect 2 0 (dissect 8 7 rSeries) := by rw [dissect_comp]
  have hd := h87_4.dissect 2 0
  rwa [← h16_7, dissect_nsmul, dissect_expand_zero] at hd

end DissectionsR

end Papers.arxiv_2507_10020
