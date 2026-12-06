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

public import Papers.arxiv_2507_10020.LemmaTwoThree

/-!
# Dissections and Modular Reductions for $M(q)$ (`arXiv:2507.10020`)

Theta-product identity for $\psi(q)\psi(q^3)$ and exact and modular dissections of the generating
series $M(q) = \ell_6^2 / (\ell_1 \ell_3)$ for Sabi Biswas and Nipen Saikia, *Some New
Congruences and Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan
Type Identities* (`arXiv:2507.10020`), Section 4, proved under standard Lean axioms:

* Theta-product identity (`ramanujanPsi_mul_expand_three_ramanujanPsi`):
  $\psi(q)\psi(q^3) = \varphi(q^6)\psi(q^4) + q\varphi(q^2)\psi(q^{12})$.
* General iterated dissection (`dissect_dissect`) and exact $2$-dissections
  `dissect_two_zero_mSeries` and `dissect_two_one_mSeries` of $M(q)$.
* Exact $4$-dissection `dissect_four_three_mSeries` and modulo-$8$ dissection `\eqref{16}`
  (`dissect_eight_three_mSeries_congr_eight`).
* Modulo-$2$ dissections `dissect_two_one_mSeries_congr_two`,
  `dissect_four_one_mSeries_congr_two`, `dissect_four_three_mSeries_congr_two`,
  `dissect_eight_one_mSeries_congr_two`, `dissect_eight_five_mSeries_congr_two`,
  `dissect_sixteen_nine_mSeries_congr_two`, and `dissect_thirtyTwo_one_mSeries_congr_two`.

## Source correspondence

Section 4 (`\eqref{15}`, `\eqref{m1}`, `\eqref{m2}`, `\eqref{16}`) of
`Rogers-Ramanujan-identities.tex` (`arXiv:2507.10020`).

## Formalization notes

* Equation `\eqref{15}` prints
  $\sum_{n=0}^{\infty} m(2n+1)q^n \equiv \ell_4^2\ell_6^4/(\ell_2^2\ell_{12}^2) \pmod{2}$ (which
  reduces to $\ell_4 \pmod{2}$), whereas the true modulo-$2$ generating series is
  $\ell_6^3/\ell_2 \pmod{2}$ (`dissect_two_one_mSeries_congr_two`).
* Equations `\eqref{m1}` and `\eqref{m2}` consequently miss a factor of $4$ in $q$:
  $\sum_{n=0}^{\infty} m(8n+1)q^n \equiv \ell_4 \pmod{2}$ (`dissect_eight_one_mSeries_congr_two`)
  rather than $\ell_1 \pmod{2}$, giving $m(16n+9) \equiv 0 \pmod{2}$
  (`dissect_sixteen_nine_mSeries_congr_two`) and
  $\sum_{n=0}^{\infty} m(32n+1)q^n \equiv \ell_1 \pmod{2}$
  (`dissect_thirtyTwo_one_mSeries_congr_two`), while `\eqref{m2}` fails already at $p=5$, $n=0$.
* Equation `\eqref{16}` holds as stated (`dissect_eight_three_mSeries_congr_eight`).
-/

public section

open PowerSeries QAnalogue
open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

attribute [local irreducible] ell

/-! ### Part 1: Theta Product Identity for $\psi(q)\psi(q^3)$ -/

section PsiMulPsiThree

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

private def oddHalfEquivFn : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ
  | Sum.inl (u, v) => (u + 3 * v, v - u - 1)
  | Sum.inr (u, v) => (u + 3 * v + 1, v - u)

private def oddHalfInvFn (p : ℤ × ℤ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) :=
  if (p.1 + p.2) % 4 = 3 then
    Sum.inl ((p.1 + p.2 + 1) / 4 - p.2 - 1, (p.1 + p.2 + 1) / 4)
  else
    Sum.inr ((p.1 + p.2 - 1) / 4 - p.2, (p.1 + p.2 - 1) / 4)

private lemma oddHalfInv_left (x : (ℤ × ℤ) ⊕ (ℤ × ℤ)) : oddHalfInvFn (oddHalfEquivFn x) = x := by
  rcases x with ⟨u, v⟩ | ⟨u, v⟩
  · dsimp only [oddHalfEquivFn, oddHalfInvFn]
    have hm : ((u + 3 * v) + (v - u - 1)) % 4 = 3 := by omega
    simp only [hm, ↓reduceIte]; congr 1; ext <;> omega
  · dsimp only [oddHalfEquivFn, oddHalfInvFn]
    have hm : ((u + 3 * v + 1) + (v - u)) % 4 ≠ 3 := by omega
    simp only [hm, ↓reduceIte]; congr 1; ext <;> omega

private lemma oddHalf_right {m n : ℤ} (hodd : (m + n) % 2 ≠ 0) :
    oddHalfEquivFn (oddHalfInvFn (m, n)) = (m, n) := by
  dsimp only [oddHalfInvFn]
  split_ifs with h4
  · dsimp only [oddHalfEquivFn]; ext <;> omega
  · dsimp only [oddHalfEquivFn]; ext <;> omega

private def psiProdParityEquiv :
    ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ ℤ × ℤ where
  toFun
    | Sum.inl x => oddHalfEquivFn x
    | Sum.inr x => let p := oddHalfEquivFn x; (-1 - p.1, p.2)
  invFun p :=
    if (p.1 + p.2) % 2 ≠ 0 then
      Sum.inl (oddHalfInvFn p)
    else
      Sum.inr (oddHalfInvFn (-1 - p.1, p.2))
  left_inv x := by
    rcases x with x | x
    · dsimp only
      have hodd : ((oddHalfEquivFn x).1 + (oddHalfEquivFn x).2) % 2 ≠ 0 := by
        rcases x with ⟨u, v⟩ | ⟨u, v⟩ <;> dsimp only [oddHalfEquivFn] <;> omega
      split_ifs
      rw [oddHalfInv_left]
    · dsimp only
      have hev : ¬ ((-1 - (oddHalfEquivFn x).1 + (oddHalfEquivFn x).2) % 2 ≠ 0) := by
        rcases x with ⟨u, v⟩ | ⟨u, v⟩ <;> dsimp only [oddHalfEquivFn] <;> omega
      split_ifs
      rw [show -1 - (-1 - (oddHalfEquivFn x).1) = (oddHalfEquivFn x).1 by ring,
        Prod.mk.eta, oddHalfInv_left]
  right_inv p := by
    rcases p with ⟨m, n⟩
    dsimp only
    split_ifs with hodd
    · exact oddHalf_right hodd
    · have hodd' : ((-1 - m) + n) % 2 ≠ 0 := by omega
      have h := oddHalf_right hodd'
      simp only [h]; ext <;> omega

private lemma tri_add_three_tri_inl (u v : ℤ) :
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

private lemma tri_add_three_tri_inr (u v : ℤ) :
    ((u + 3 * v + 1) * ((u + 3 * v + 1) + 1) / 2).toNat +
        3 * ((v - u) * ((v - u) + 1) / 2).toNat =
      1 + 2 * u.natAbs ^ 2 + 12 * (v * (v + 1) / 2).toNat := by
  have h1 := two_mul_int_tri (u + 3 * v + 1)
  have h2 := two_mul_int_tri (v - u)
  have h3 := two_mul_int_tri v
  zify
  rw [Int.toNat_of_nonneg (int_tri_nonneg _), Int.toNat_of_nonneg (int_tri_nonneg _),
    Int.toNat_of_nonneg (int_tri_nonneg _), sq_abs]
  have htot : 2 * ((u + 3 * v + 1) * (u + 3 * v + 1 + 1) / 2 +
      3 * ((v - u) * (v - u + 1) / 2)) =
      2 * (1 + 2 * u ^ 2 + 12 * (v * (v + 1) / 2)) := by
    linear_combination h1 + 3 * h2 - 12 * h3
  omega

private lemma exp_neg_one_sub (m : ℤ) :
    ((-1 - m) * ((-1 - m) + 1) / 2).toNat = (m * (m + 1) / 2).toNat := by
  have h : (-1 - m) * ((-1 - m) + 1) = m * (m + 1) := by ring
  rw [h]

/-- Theta product identity:
$\psi(q) \psi(q^3) = \varphi(q^6) \psi(q^4) + q \varphi(q^2) \psi(q^{12})$. -/
theorem ramanujanPsi_mul_expand_three_ramanujanPsi :
    ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) =
      expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) +
        X * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
          expand 12 (NeZero.ne 12) (ramanujanPsi ℤ)) := by
  have hpsi1 := hasSum_two_smul_ramanujanPsi_int
  have hpsi3_raw := hasSum_expand hpsi1 3 (NeZero.ne 3)
  rw [map_nsmul] at hpsi3_raw
  have hpsi3 : HasSum (fun n : ℤ ↦ (X : ℤ⟦X⟧) ^ (3 * (n * (n + 1) / 2).toNat))
      (2 • expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
    refine hpsi3_raw.congr_fun fun n ↦ ?_
    rw [map_pow, expand_X, ← pow_mul]
  have hL : HasSum
      (fun p : ℤ × ℤ ↦ (X : ℤ⟦X⟧) ^ ((p.1 * (p.1 + 1) / 2).toNat + 3 * (p.2 * (p.2 + 1) / 2).toNat))
      (4 • (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
    have hp := (hasSum_mul_prod_int hpsi1 hpsi3).congr_fun fun p : ℤ × ℤ ↦ by rw [← pow_add]
    have hsm : (2 • ramanujanPsi ℤ) * (2 • expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
        4 • (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rwa [hsm] at hp
  have hpsi4_raw := hasSum_expand hpsi1 4 (NeZero.ne 4)
  rw [map_nsmul] at hpsi4_raw
  have hpsi4 : HasSum (fun u : ℤ ↦ (X : ℤ⟦X⟧) ^ (4 * (u * (u + 1) / 2).toNat))
      (2 • expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) :=
    hpsi4_raw.congr_fun fun u ↦ by rw [map_pow, expand_X, ← pow_mul]
  have hphi6_raw := hasSum_expand (hasSum_ramanujanPhi (R := ℤ)) 6 (NeZero.ne 6)
  have hphi6 : HasSum (fun v : ℤ ↦ (X : ℤ⟦X⟧) ^ (6 * v.natAbs ^ 2))
      (expand 6 (NeZero.ne 6) (ramanujanPhi ℤ)) :=
    hphi6_raw.congr_fun fun v ↦ by rw [map_pow, expand_X, ← pow_mul]
  have hR1 : HasSum
      (fun p : ℤ × ℤ ↦ (X : ℤ⟦X⟧) ^ (4 * (p.1 * (p.1 + 1) / 2).toNat + 6 * p.2.natAbs ^ 2))
      (2 • (expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) *
        expand 4 (NeZero.ne 4) (ramanujanPsi ℤ))) := by
    have hp := (hasSum_mul_prod_int hpsi4 hphi6).congr_fun fun p : ℤ × ℤ ↦ by rw [← pow_add]
    have hsm : (2 • expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) *
          expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) =
        2 • (expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) *
          expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rwa [hsm] at hp
  have hphi2_raw := hasSum_expand (hasSum_ramanujanPhi (R := ℤ)) 2 (NeZero.ne 2)
  have hphi2 : HasSum (fun u : ℤ ↦ (X : ℤ⟦X⟧) ^ (2 * u.natAbs ^ 2))
      (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ)) :=
    hphi2_raw.congr_fun fun u ↦ by rw [map_pow, expand_X, ← pow_mul]
  have hpsi12_raw := hasSum_expand hpsi1 12 (NeZero.ne 12)
  rw [map_nsmul] at hpsi12_raw
  have hpsi12 : HasSum (fun v : ℤ ↦ (X : ℤ⟦X⟧) ^ (12 * (v * (v + 1) / 2).toNat))
      (2 • expand 12 (NeZero.ne 12) (ramanujanPsi ℤ)) :=
    hpsi12_raw.congr_fun fun v ↦ by rw [map_pow, expand_X, ← pow_mul]
  have hR2 : HasSum
      (fun p : ℤ × ℤ ↦ (X : ℤ⟦X⟧) ^ (1 + 2 * p.1.natAbs ^ 2 + 12 * (p.2 * (p.2 + 1) / 2).toNat))
      (2 • (X * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
        expand 12 (NeZero.ne 12) (ramanujanPsi ℤ)))) := by
    have hp := (hasSum_mul_prod_int hphi2 hpsi12).mul_left (X : ℤ⟦X⟧)
    have hp' : HasSum
        (fun p : ℤ × ℤ ↦
          (X : ℤ⟦X⟧) ^ (1 + 2 * p.1.natAbs ^ 2 + 12 * (p.2 * (p.2 + 1) / 2).toNat))
        ((X : ℤ⟦X⟧) * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
          (2 • expand 12 (NeZero.ne 12) (ramanujanPsi ℤ)))) :=
      hp.congr_fun fun p : ℤ × ℤ ↦ by
        rw [← pow_add, ← pow_succ']
        congr 1; omega
    have hsm : (X : ℤ⟦X⟧) * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
          (2 • expand 12 (NeZero.ne 12) (ramanujanPsi ℤ))) =
        2 • (X * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
          expand 12 (NeZero.ne 12) (ramanujanPsi ℤ))) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rwa [hsm] at hp'
  set S : ℤ⟦X⟧ :=
    expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) +
      X * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) * expand 12 (NeZero.ne 12) (ramanujanPsi ℤ))
  let gHalf : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ⟦X⟧ := Sum.elim
    (fun p : ℤ × ℤ ↦ (X : ℤ⟦X⟧) ^ (4 * (p.1 * (p.1 + 1) / 2).toNat + 6 * p.2.natAbs ^ 2))
    (fun p : ℤ × ℤ ↦
      (X : ℤ⟦X⟧) ^ (1 + 2 * p.1.natAbs ^ 2 + 12 * (p.2 * (p.2 + 1) / 2).toNat))
  have hHalf : HasSum gHalf (2 • S) := by
    rw [show (2 • S) =
        2 • (expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) +
          2 • (X * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
            expand 12 (NeZero.ne 12) (ramanujanPsi ℤ))) from smul_add 2 _ _]
    exact HasSum.sum hR1 hR2
  have hBoth : HasSum (Sum.elim gHalf gHalf) (2 • S + 2 • S) := HasSum.sum hHalf hHalf
  have hL_trans := psiProdParityEquiv.hasSum_iff.mpr hL
  have heq_f : (fun p : ℤ × ℤ ↦
        (X : ℤ⟦X⟧) ^ ((p.1 * (p.1 + 1) / 2).toNat + 3 * (p.2 * (p.2 + 1) / 2).toNat)) ∘
      psiProdParityEquiv = Sum.elim gHalf gHalf := by
    funext x
    rcases x with (⟨u, v⟩ | ⟨u, v⟩) | (⟨u, v⟩ | ⟨u, v⟩)
    · simp only [Function.comp_def, psiProdParityEquiv, Equiv.coe_fn_mk, oddHalfEquivFn,
        Sum.elim_inl, gHalf]
      congr 1; exact tri_add_three_tri_inl u v
    · simp only [Function.comp_def, psiProdParityEquiv, Equiv.coe_fn_mk, oddHalfEquivFn,
        Sum.elim_inl, Sum.elim_inr, gHalf]
      congr 1; exact tri_add_three_tri_inr u v
    · simp only [Function.comp_def, psiProdParityEquiv, Equiv.coe_fn_mk, oddHalfEquivFn,
        Sum.elim_inr, Sum.elim_inl, gHalf]
      congr 1; rw [exp_neg_one_sub]; exact tri_add_three_tri_inl u v
    · simp only [Function.comp_def, psiProdParityEquiv, Equiv.coe_fn_mk, oddHalfEquivFn,
        Sum.elim_inr, gHalf]
      congr 1; rw [exp_neg_one_sub]; exact tri_add_three_tri_inr u v
  rw [heq_f] at hL_trans
  have h4 : (4 : ℤ⟦X⟧) * (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) = 4 * S := by
    have hs := hL_trans.unique hBoth
    have h4sm : 4 • (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) = 4 • S := by
      rwa [show 2 • S + 2 • S = 4 • S by simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring] at hs
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h4sm
  ext n
  have hn := congrArg (coeff n) h4
  rw [show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul, coeff_C_mul] at hn
  omega

end PsiMulPsiThree

/-! ### Part 2: Exact and Modular Dissections of $M(q)$ -/

section DissectionsM

/-- Iterated dissection identity:
$\mathrm{dissect}_{a, r}(\mathrm{dissect}_{b, s}(f)) = \mathrm{dissect}_{ba, br + s}(f)$. -/
theorem dissect_dissect (a r b s : ℕ) (f : ℤ⟦X⟧) :
    dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f := by
  ext n; simp only [coeff_dissect]; congr 1; ring

private lemma mSeries_eq_two_dissect_expand :
    mSeries =
      expand 2 (NeZero.ne 2)
        (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 5 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) +
      X * expand 2 (NeZero.ne 2)
        (ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hm_prod : ell 2 (NeZero.ne 2) ℤ ^ 2 * mSeries =
      ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) := by
    rw [mSeries_eq_ell, ramanujanPsi_eq_ell_quot, map_mul,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 2,
      expand_ringInverse_unit (NeZero.ne 3) hu1,
      expand_ell_to (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl ℤ]
    ring
  have hm_inv : mSeries =
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
        (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
    calc mSeries = (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * ell 2 (NeZero.ne 2) ℤ ^ 2) *
          mSeries := by rw [Ring.inverse_mul_cancel _ (hu2.pow 2), one_mul]
      _ = Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * (ell 2 (NeZero.ne 2) ℤ ^ 2 * mSeries) := by
          ring
      _ = _ := by rw [hm_prod]
  rw [hm_inv, ramanujanPsi_mul_expand_three_ramanujanPsi, mul_add]
  have hinv2 : Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) =
      expand 2 (NeZero.ne 2) (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2)) := by
    rw [expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2]
  have hterm0 : Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
      (expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) =
      expand 2 (NeZero.ne 2)
        (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 5 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) := by
    have hphi6 : expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) =
        expand 2 (NeZero.ne 2) (ell 6 (NeZero.ne 6) ℤ ^ 5 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) := by
      rw [ramanujanPhi_eq_ell_quot, map_mul, map_mul,
        expand_ell_pow (NeZero.ne 6) (NeZero.ne 2) (NeZero.ne 12) rfl 5,
        expand_inv_ell_pow (NeZero.ne 6) one_ne_zero (NeZero.ne 6) rfl 2,
        expand_inv_ell_pow (NeZero.ne 6) (NeZero.ne 4) (NeZero.ne 24) rfl 2,
        map_mul, map_mul,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 5,
        expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 2,
        expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl 2]
    have hpsi4 : expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) =
        expand 2 (NeZero.ne 2)
          (ell 4 (NeZero.ne 4) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
      rw [ramanujanPsi_eq_ell_quot, map_mul,
        expand_ell_pow (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl 2,
        expand_ringInverse_unit (NeZero.ne 4) hu1,
        expand_ell_to (NeZero.ne 4) one_ne_zero (NeZero.ne 4) rfl ℤ,
        map_mul,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 2,
        expand_ringInverse_unit (NeZero.ne 2) hu2,
        expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ]
    rw [hinv2, hphi6, hpsi4, ← map_mul, ← map_mul]
    congr 1; ring
  have hterm1 : Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
      (X * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
        expand 12 (NeZero.ne 12) (ramanujanPsi ℤ))) =
      X * expand 2 (NeZero.ne 2)
        (ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
    have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) =
        expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 5 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2)) := by
      rw [ramanujanPhi_eq_ell_quot]
    have hpsi12 : expand 12 (NeZero.ne 12) (ramanujanPsi ℤ) =
        expand 2 (NeZero.ne 2)
          (ell 12 (NeZero.ne 12) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
      rw [ramanujanPsi_eq_ell_quot, map_mul,
        expand_ell_pow (NeZero.ne 12) (NeZero.ne 2) (NeZero.ne 24) rfl 2,
        expand_ringInverse_unit (NeZero.ne 12) hu1,
        expand_ell_to (NeZero.ne 12) one_ne_zero (NeZero.ne 12) rfl ℤ,
        map_mul,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl 2,
        expand_ringInverse_unit (NeZero.ne 2) (isUnit_ell 6 (NeZero.ne 6) ℤ),
        expand_ell_to (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl ℤ]
    rw [mul_left_comm, hinv2, hphi2, hpsi12, ← map_mul, ← map_mul]
    congr 2
    have h14 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) := unit_inv_mul_inv hu1 2 2
    rw [← h14]; ring
  rw [hterm0, hterm1]

/-- Exact even $2$-dissection of $M(q)$:
$\sum_{n=0}^{\infty} m(2n) q^n = \frac{\ell_4^2 \ell_6^5}{\ell_1^2 \ell_2 \ell_3^2 \ell_{12}^2}$. -/
theorem dissect_two_zero_mSeries :
    dissect 2 0 mSeries =
      ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 5 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) :=
  dissect_two_zero_of_eq mSeries_eq_two_dissect_expand

/-- Exact odd $2$-dissection of $M(q)$:
$\sum_{n=0}^{\infty} m(2n+1) q^n = \frac{\ell_2^5 \ell_{12}^2}{\ell_1^4 \ell_4^2 \ell_6}$. -/
theorem dissect_two_one_mSeries :
    dissect 2 1 mSeries =
      ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ) :=
  dissect_two_one_of_eq mSeries_eq_two_dissect_expand

private lemma ell_inv_pow_congr_two (k : ℕ) (hk : k ≠ 0) (m : ℕ) :
    SeriesCongMod 2 (Ring.inverse (ell (2 * k) (mul_ne_zero (NeZero.ne 2) hk) ℤ ^ m))
      (Ring.inverse (ell k hk ℤ ^ (2 * m))) :=
  SeriesCongMod.ringInverse ((isUnit_ell _ _ ℤ).pow m) ((isUnit_ell _ _ ℤ).pow (2 * m))
    (ell_two_mul_pow_congr_two k hk m)

/-- Modulo-$2$ odd $2$-dissection of $M(q)$ (corrected `\eqref{15}`):
$\sum_{n=0}^{\infty} m(2n+1) q^n \equiv \frac{\ell_6^3}{\ell_2} \pmod{2}$. -/
theorem dissect_two_one_mSeries_congr_two :
    SeriesCongMod 2 (dissect 2 1 mSeries)
      (ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  rw [dissect_two_one_mSeries]
  have h12 : SeriesCongMod 2 (ell 12 (NeZero.ne 12) ℤ ^ 2) (ell 6 (NeZero.ne 6) ℤ ^ 4) := by
    simpa using ell_two_mul_pow_congr_two 6 (NeZero.ne 6) 2
  have h1 : SeriesCongMod 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4))
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) :=
    (ell_inv_pow_congr_two 1 one_ne_zero 2).symm
  have h4 : SeriesCongMod 2 (Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2))
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 4)) := by
    simpa using ell_inv_pow_congr_two 2 (NeZero.ne 2) 2
  have hmul := (((SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ ^ 5)).mul h12).mul h1).mul h4
  have hmul' := hmul.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 6 (NeZero.ne 6) ℤ)))
  have hs2 : ell 2 (NeZero.ne 2) ℤ ^ 5 *
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 4)) =
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
    rw [unit_inv_mul_inv hu2 2 4]
    simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_ge hu2 (by decide : 5 ≤ 6)
  have hs6 : ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
      ell 6 (NeZero.ne 6) ℤ ^ 3 := by
    simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu6 (by decide : 1 ≤ 4)
  have hL : ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
      ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 12 (NeZero.ne 12) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := rfl
  have hR : ell 2 (NeZero.ne 2) ℤ ^ 5 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 4) *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ) =
      ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
    calc _ = (ell 6 (NeZero.ne 6) ℤ ^ 4 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
          (ell 2 (NeZero.ne 2) ℤ ^ 5 *
            (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
              Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 4))) := by
          ring
      _ = _ := by rw [hs2, hs6]
  rwa [hR] at hmul'

/-- Modulo-$2$ congruence for $m(4n+1)$:
$\sum_{n=0}^{\infty} m(4n+1) q^n \equiv \frac{\ell_3^3}{\ell_1} \pmod{2}$. -/
theorem dissect_four_one_mSeries_congr_two :
    SeriesCongMod 2 (dissect 4 1 mSeries)
      (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hd : dissect 4 1 mSeries = dissect 2 0 (dissect 2 1 mSeries) := by
    simpa using (dissect_dissect 2 0 2 1 mSeries).symm
  have h := dissect_two_one_mSeries_congr_two.dissect 2 0
  rw [← hd] at h
  have hexp : ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      expand 2 (NeZero.ne 2) (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ)) := by
    rw [map_mul, expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 3,
      expand_ringInverse_unit (NeZero.ne 2) hu1,
      expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
  rwa [hexp, dissect_expand_zero] at h

/-- Modulo-$2$ vanishing of $m(4n+3)$:
$\sum_{n=0}^{\infty} m(4n+3) q^n \equiv 0 \pmod{2}$. -/
theorem dissect_four_three_mSeries_congr_two :
    SeriesCongMod 2 (dissect 4 3 mSeries) 0 := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hd : dissect 4 3 mSeries = dissect 2 1 (dissect 2 1 mSeries) := by
    simpa using (dissect_dissect 2 1 2 1 mSeries).symm
  have h := dissect_two_one_mSeries_congr_two.dissect 2 1
  rw [← hd] at h
  have hexp : ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      expand 2 (NeZero.ne 2) (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ)) := by
    rw [map_mul, expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 3,
      expand_ringInverse_unit (NeZero.ne 2) hu1,
      expand_ell_to (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl ℤ]
  rwa [hexp, dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide)] at h

private lemma ell_three_cube_inv_ell_one_expand_two :
    ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ) =
      expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 3 * ell 3 (NeZero.ne 3) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) +
        X * expand 2 (NeZero.ne 2)
          (ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  rw [ell_three_cube_mul_inv_ell_one_eq_dissect]
  congr 1
  · rw [map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 3,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl 2,
      expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 2,
      expand_ringInverse_unit (NeZero.ne 2) hu6,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl ℤ]
  · congr 1
    rw [map_mul,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 3,
      expand_ringInverse_unit (NeZero.ne 2) hu2,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ]

/-- Modulo-$2$ congruence for $m(8n+1)$ (corrected `\eqref{m1}`):
$\sum_{n=0}^{\infty} m(8n+1) q^n \equiv \ell_4 \pmod{2}$. -/
theorem dissect_eight_one_mSeries_congr_two :
    SeriesCongMod 2 (dissect 8 1 mSeries) (ell 4 (NeZero.ne 4) ℤ) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hd : dissect 8 1 mSeries = dissect 2 0 (dissect 4 1 mSeries) := by
    simpa using (dissect_dissect 2 0 4 1 mSeries).symm
  have h := dissect_four_one_mSeries_congr_two.dissect 2 0
  rw [← hd, dissect_two_zero_of_eq ell_three_cube_inv_ell_one_expand_two] at h
  have h1 : SeriesCongMod 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2))
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
    simpa using (ell_inv_pow_congr_two 1 one_ne_zero 1).symm
  have h6 : SeriesCongMod 2 (Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
      (Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2)) := by
    simpa using ell_inv_pow_congr_two 3 (NeZero.ne 3) 1
  have h24 : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2) (ell 4 (NeZero.ne 4) ℤ) := by
    simpa using (ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1).symm
  have hprod := (((SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ ^ 3)).mul
    (SeriesCongMod.refl 2 (ell 3 (NeZero.ne 3) ℤ ^ 2))).mul h1).mul h6
  have hs2 : ell 2 (NeZero.ne 2) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      ell 2 (NeZero.ne 2) ℤ ^ 2 := by
    simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu2 (by decide : 1 ≤ 3)
  have hs3 : ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (hu3.pow 2)
  have hR : ell 2 (NeZero.ne 2) ℤ ^ 3 * ell 3 (NeZero.ne 3) ℤ ^ 2 *
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) =
      ell 2 (NeZero.ne 2) ℤ ^ 2 := by
    calc _ = (ell 2 (NeZero.ne 2) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
          (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2)) := by ring
      _ = _ := by rw [hs2, hs3, mul_one]
  rw [hR] at hprod
  exact (h.trans hprod).trans h24

/-- Modulo-$2$ congruence for $m(8n+5)$:
$\sum_{n=0}^{\infty} m(8n+5) q^n \equiv \frac{\ell_6^3}{\ell_2} \pmod{2}$. -/
theorem dissect_eight_five_mSeries_congr_two :
    SeriesCongMod 2 (dissect 8 5 mSeries)
      (ell 6 (NeZero.ne 6) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
  have hd : dissect 8 5 mSeries = dissect 2 1 (dissect 4 1 mSeries) := by
    simpa using (dissect_dissect 2 1 4 1 mSeries).symm
  have h := dissect_four_one_mSeries_congr_two.dissect 2 1
  rwa [← hd, dissect_two_one_of_eq ell_three_cube_inv_ell_one_expand_two] at h

/-- Modulo-$2$ vanishing of $m(16n+9)$:
$\sum_{n=0}^{\infty} m(16n+9) q^n \equiv 0 \pmod{2}$. -/
theorem dissect_sixteen_nine_mSeries_congr_two :
    SeriesCongMod 2 (dissect 16 9 mSeries) 0 := by
  have hd : dissect 16 9 mSeries = dissect 2 1 (dissect 8 1 mSeries) := by
    simpa using (dissect_dissect 2 1 8 1 mSeries).symm
  have h := dissect_eight_one_mSeries_congr_two.dissect 2 1
  rw [← hd, ← expand_ell_to (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl ℤ,
    dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide)] at h
  exact h

/-- Modulo-$2$ congruence for $m(32n+1)$ (corrected scale of `\eqref{m1}`):
$\sum_{n=0}^{\infty} m(32n+1) q^n \equiv \ell_1 \pmod{2}$. -/
theorem dissect_thirtyTwo_one_mSeries_congr_two :
    SeriesCongMod 2 (dissect 32 1 mSeries) (ell 1 one_ne_zero ℤ) := by
  have hd : dissect 32 1 mSeries = dissect 4 0 (dissect 8 1 mSeries) := by
    simpa using (dissect_dissect 4 0 8 1 mSeries).symm
  have h := dissect_eight_one_mSeries_congr_two.dissect 4 0
  rwa [← hd, ← expand_ell_to (NeZero.ne 4) one_ne_zero (NeZero.ne 4) rfl ℤ,
    dissect_expand_zero] at h

private lemma dissect_two_one_ringInverse_ell_one_pow_four :
    dissect 2 1 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) =
      4 • (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 4 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 10)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hu8 := isUnit_ell 8 (NeZero.ne 8) ℤ
  set A : ℤ⟦X⟧ := ell 4 (NeZero.ne 4) ℤ ^ 5 *
    Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)
  set B : ℤ⟦X⟧ := ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
    Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)
  have hinv2 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
      expand 2 (NeZero.ne 2) A + X * expand 2 (NeZero.ne 2) (2 • B) := by
    rw [ringInverse_ell_one_sq_eq_dissect]
    congr 1
    · dsimp only [A]
      rw [map_mul, map_mul,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl 5,
        expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 5,
        expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl 2]
    · dsimp only [B]
      rw [map_nsmul, map_mul, map_mul, map_mul,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
        expand_ell_pow (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl 2,
        expand_inv_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 5,
        expand_ringInverse_unit (NeZero.ne 2) hu4,
        expand_ell_to (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl ℤ,
        mul_smul_comm]
  have hinv4 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) =
      expand 2 (NeZero.ne 2) (A ^ 2 + 4 • (X * B ^ 2)) +
        X * expand 2 (NeZero.ne 2) (4 • (A * B)) := by
    have hpow : Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) =
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ringInverse_pow_unit (hu1.pow 2) 2]
    have hX : expand 2 (NeZero.ne 2) (X : ℤ⟦X⟧) = X ^ 2 := expand_X (p := 2) (NeZero.ne 2)
    have hR : expand 2 (NeZero.ne 2) (A ^ 2 + 4 • (X * B ^ 2)) +
        X * expand 2 (NeZero.ne 2) (4 • (A * B)) =
        expand 2 (NeZero.ne 2) A ^ 2 + 4 • (X ^ 2 * expand 2 (NeZero.ne 2) B ^ 2) +
          X * (4 • (expand 2 (NeZero.ne 2) A * expand 2 (NeZero.ne 2) B)) := by
      simp only [map_add, map_mul, map_pow, map_nsmul, hX]
    rw [hpow, hinv2, hR]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]; ring
  rw [dissect_two_one_of_eq hinv4]
  refine congrArg (4 • ·) ?_
  dsimp only [A, B]
  have h4 : ell 4 (NeZero.ne 4) ℤ ^ 5 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
      ell 4 (NeZero.ne 4) ℤ ^ 4 := by
    simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu4 (by decide : 1 ≤ 5)
  have h8 : Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) * ell 8 (NeZero.ne 8) ℤ ^ 2 = 1 :=
    Ring.inverse_mul_cancel _ (hu8.pow 2)
  have h1 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 10) := unit_inv_mul_inv hu1 5 5
  calc (ell 4 (NeZero.ne 4) ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) *
          Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ))
      = ell 2 (NeZero.ne 2) ℤ ^ 2 *
          (ell 4 (NeZero.ne 4) ℤ ^ 5 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
          (Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) * ell 8 (NeZero.ne 8) ℤ ^ 2) *
          (Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 1 one_ne_zero ℤ ^ 5)) := by
        ring
    _ = _ := by rw [h4, h8, mul_one, h1]

/-- Exact $4$-dissection of $m(4n+3)$:
$\sum_{n=0}^{\infty} m(4n+3) q^n = 4 \frac{\ell_4^4 \ell_6^2}{\ell_1^5 \ell_3}$. -/
theorem dissect_four_three_mSeries :
    dissect 4 3 mSeries =
      4 • (ell 4 (NeZero.ne 4) ℤ ^ 4 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ)) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hd : dissect 4 3 mSeries = dissect 2 1 (dissect 2 1 mSeries) := by
    simpa using (dissect_dissect 2 1 2 1 mSeries).symm
  have hfact : dissect 2 1 mSeries =
      expand 2 (NeZero.ne 2) (ell 1 one_ne_zero ℤ ^ 5 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ)) *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) := by
    rw [dissect_two_one_mSeries, map_mul, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 2) one_ne_zero (NeZero.ne 2) rfl 5,
      expand_ell_pow (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl 2,
      expand_inv_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 2,
      expand_ringInverse_unit (NeZero.ne 2) hu3,
      expand_ell_to (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl ℤ]
    ring
  rw [hd, hfact, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_one_ringInverse_ell_one_pow_four, mul_smul_comm]
  refine congrArg (4 • ·) ?_
  have h1 : ell 1 one_ne_zero ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 10) =
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) := by
    simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_ge hu1 (by decide : 5 ≤ 10)
  have h2 : Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * ell 2 (NeZero.ne 2) ℤ ^ 2 = 1 :=
    Ring.inverse_mul_cancel _ (hu2.pow 2)
  calc (ell 1 one_ne_zero ℤ ^ 5 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ)) *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 4 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 10))
      = ell 4 (NeZero.ne 4) ℤ ^ 4 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          (ell 1 one_ne_zero ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 10)) *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ) *
          (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * ell 2 (NeZero.ne 2) ℤ ^ 2) := by ring
    _ = _ := by rw [h1, h2, mul_one]

/-- Modulo-$8$ congruence for $m(8n+3)$ (`\eqref{16}`):
$\sum_{n=0}^{\infty} m(8n+3) q^n \equiv
4 \frac{\ell_2 \ell_4^2 \ell_6^4}{\ell_{12}^2} \pmod{8}$. -/
theorem dissect_eight_three_mSeries_congr_eight :
    SeriesCongMod 8 (dissect 8 3 mSeries)
      (4 • (ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))) := by
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have h41 :
      SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) 1 := by
    have ha : SeriesCongMod 2 (ell 4 (NeZero.ne 4) ℤ) (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
      simpa using ell_two_mul_pow_congr_two 2 (NeZero.ne 2) 1
    have hb : SeriesCongMod 2 (ell 2 (NeZero.ne 2) ℤ ^ 2) (ell 1 one_ne_zero ℤ ^ 4) := by
      simpa using ell_two_mul_pow_congr_two 1 one_ne_zero 2
    have h := (ha.trans hb).mul (SeriesCongMod.refl 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)))
    rwa [Ring.mul_inverse_cancel _ (hu1.pow 4)] at h
  have hstep1 : SeriesCongMod 8 (dissect 4 3 mSeries)
      (4 • (expand 2 (NeZero.ne 2) (ell 2 (NeZero.ne 2) ℤ ^ 3) * mSeries)) := by
    have hbase : SeriesCongMod 2
        (ell 4 (NeZero.ne 4) ℤ ^ 4 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ))
        (ell 4 (NeZero.ne 4) ℤ ^ 3 * mSeries) := by
      rw [mSeries_eq_ell]
      have hL : ell 4 (NeZero.ne 4) ℤ ^ 4 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ) =
          (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 4)) *
          (ell 4 (NeZero.ne 4) ℤ ^ 3 * (ell 6 (NeZero.ne 6) ℤ ^ 2 *
            Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ))) := by
        have hi : Ring.inverse (ell 1 one_ne_zero ℤ ^ 4) * Ring.inverse (ell 1 one_ne_zero ℤ) =
            Ring.inverse (ell 1 one_ne_zero ℤ ^ 5) := unit_inv_mul_inv_one hu1 4
        rw [← hi]; ring
      rw [hL]
      have hm := h41.mul (SeriesCongMod.refl 2 (ell 4 (NeZero.ne 4) ℤ ^ 3 *
        (ell 6 (NeZero.ne 6) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ) *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ))))
      rwa [one_mul] at hm
    rw [dissect_four_three_mSeries, expand_ell_pow (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl 3]
    exact (hbase.nsmul_left 4).of_dvd_mod (by decide : (8 : ℤ) ∣ 4 * 2)
  have hd : dissect 8 3 mSeries = dissect 2 0 (dissect 4 3 mSeries) := by
    simpa using (dissect_dissect 2 0 4 3 mSeries).symm
  have hstep2 := hstep1.dissect 2 0
  rw [← hd, dissect_nsmul, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_zero_mSeries] at hstep2
  have h1 : SeriesCongMod 2 (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2))
      (Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) := by
    simpa using (ell_inv_pow_congr_two 1 one_ne_zero 1).symm
  have h36 : SeriesCongMod 2
      (ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2)) 1 := by
    have h6 : SeriesCongMod 2 (ell 6 (NeZero.ne 6) ℤ) (ell 3 (NeZero.ne 3) ℤ ^ 2) := by
      simpa using ell_two_mul_pow_congr_two 3 (NeZero.ne 3) 1
    have h := h6.mul (SeriesCongMod.refl 2 (Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2)))
    rwa [Ring.mul_inverse_cancel _ (hu3.pow 2)] at h
  have hfinal2 : SeriesCongMod 2
      (ell 2 (NeZero.ne 2) ℤ ^ 3 *
        (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 5 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)))
      (ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) := by
    have heq : ell 2 (NeZero.ne 2) ℤ ^ 3 *
        (ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 5 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) =
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
          Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) *
        Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
        (ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2)) := by
      have hs : ell 2 (NeZero.ne 2) ℤ ^ 3 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
          ell 2 (NeZero.ne 2) ℤ ^ 2 := by
        simpa only [Nat.reduceSubDiff] using unit_pow_mul_inv_one hu2 (by decide : 1 ≤ 3)
      rw [← hs]; ring
    rw [heq]
    have hmul := ((SeriesCongMod.refl 2 (ell 2 (NeZero.ne 2) ℤ ^ 2 *
      ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
      Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2))).mul h1).mul h36
    have hs : ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
        ell 2 (NeZero.ne 2) ℤ := by
      simpa only [Nat.reduceSubDiff, pow_one] using unit_pow_mul_inv_one hu2 (by decide : 1 ≤ 2)
    have hR : (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2)) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * 1 =
        ell 2 (NeZero.ne 2) ℤ * ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
        Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) := by
      calc _ = (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
            ell 4 (NeZero.ne 4) ℤ ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 4 *
            Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) := by ring
        _ = _ := by rw [hs]
    rwa [hR] at hmul
  exact hstep2.trans ((hfinal2.nsmul_left 4).of_dvd_mod (by decide : (8 : ℤ) ∣ 4 * 2))

end DissectionsM

end Papers.arxiv_2507_10020
