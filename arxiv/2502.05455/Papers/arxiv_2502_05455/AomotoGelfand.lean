module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable
   multicomponent spinless fermions", arXiv:2502.05455 (v2), https://arxiv.org/abs/2502.05455v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05455.SiteLattice
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Aomoto–Gelfand Generating Polynomials, Orthogonality, Completeness, and Action Lemmas

Establishes the master finite generating polynomial `finiteGenPoly N u x`, coefficient extraction
to `aomotoPolyFinite N u x.val m.val`, orthogonality `finiteGenPoly_orthogonality` with respect to
`multinomialDist`, orthonormal eigenvectors `finiteOrthonormalPhi`, completeness, the
nearest-neighbor Krawtchouk eigenvalue action `aomotoPolyFinite_krawtchouk_eig`, and the
generating-function kernel action `aomotoPolyFinite_mul_genAction`.
-/

namespace Papers.arxiv_2502_05455

open scoped Matrix

public section

noncomputable section

/-- Master generating polynomial
`G_x(z) = (1 + ∑ z_j)^{N - |x|} ∏_i (1 + ∑ (1 - u_{ij}) z_j)^{x_i}`. -/
def finiteGenPoly {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) (x : Site n N) :
    MvPolynomial (Fin n) ℝ :=
  (1 + ∑ j, MvPolynomial.X j) ^ (N - ∑ i, x.val i) *
    ∏ i, (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) ^ x.val i

theorem finiteGenPoly_def {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) (x : Site n N) :
    finiteGenPoly N u x =
      (1 + ∑ j, MvPolynomial.X j) ^ (N - ∑ i, x.val i) *
        ∏ i, (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) ^ x.val i := by rfl

private lemma natCast_eq_C_mv {σ R : Type*} [CommSemiring R] (k : ℕ) :
    (k : MvPolynomial σ R) = MvPolynomial.C (k : R) :=
  (map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R) k).symm

private lemma finset_sum_finsupp_single_apply {σ : Type*} [DecidableEq σ]
    (s : Finset σ) (f : σ → ℕ) (t : σ) :
    (∑ j ∈ s, Finsupp.single j (f j)) t = if t ∈ s then f t else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
    by_cases htj : t = j
    · subst htj; simp [hj]
    · simp [htj, eq_comm]

private lemma prod_X_pow_eq_monomial_finset {σ : Type*}
    {R : Type*} [CommSemiring R] (s : Finset σ) (f : σ → ℕ) :
    (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial σ R) ^ f j) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j (f j)) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, MvPolynomial.X_pow_eq_monomial, ih,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma prod_X_pow_eq_monomial {σ : Type*} [Fintype σ]
    {R : Type*} [CommSemiring R] (f : σ → ℕ) :
    (∏ j : σ, (MvPolynomial.X j : MvPolynomial σ R) ^ f j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) 1 := by
  classical
  have hsm : (Finsupp.equivFunOnFinite.symm f) = ∑ j : σ, Finsupp.single j (f j) := by
    ext j
    simp [finset_sum_finsupp_single_apply]
  rw [hsm]
  exact prod_X_pow_eq_monomial_finset Finset.univ f

private lemma prod_X_comp_pow_eq_monomial {σ τ : Type*} [Fintype σ]
    {R : Type*} [CommSemiring R] (ι : σ → τ) (f : σ → ℕ) :
    (∏ j : σ, (MvPolynomial.X (ι j) : MvPolynomial τ R) ^ f j) =
      MvPolynomial.monomial ((Finsupp.equivFunOnFinite.symm f).mapDomain ι) 1 := by
  classical
  have h : (∏ j : σ, (MvPolynomial.X (ι j) : MvPolynomial τ R) ^ f j) =
      MvPolynomial.rename ι (∏ j : σ, (MvPolynomial.X j : MvPolynomial σ R) ^ f j) := by
    simp [map_prod, map_pow]
  rw [h, prod_X_pow_eq_monomial, MvPolynomial.rename_monomial]

private lemma prod_sum_piFinset {ι α R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (s : ι → Finset α) (f : ι → α → R) :
    (∏ i : ι, ∑ a ∈ s i, f i a) = ∑ g ∈ Fintype.piFinset s, ∏ i : ι, f i (g i) := by
  have hcoe : ∀ i : ι, (∑ a ∈ s i, f i a) = ∑ a : ↥(s i), f i a.1 :=
    fun i ↦ (Finset.sum_coe_sort (s i) (f i)).symm
  simp_rw [hcoe]
  rw [Fintype.prod_sum]
  let e : ((i : ι) → ↥(s i)) ≃ ↥(Fintype.piFinset s) :=
    { toFun := fun g ↦ ⟨fun i ↦ (g i).1, Fintype.mem_piFinset.2 fun i ↦ (g i).2⟩
      invFun := fun g i ↦ ⟨g.1 i, (Fintype.mem_piFinset.1 g.2) i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv e (fun g ↦ ∏ i : ι, f i (g i).1)
    (fun g ↦ ∏ i : ι, f i (g.1 i)) (fun _ ↦ rfl)).trans
    (Finset.sum_attach (Fintype.piFinset s) (fun g ↦ ∏ i : ι, f i (g i)))

private lemma coeff_one_add_sum_X_pow {n : ℕ} (M : ℕ) (k : Fin n →₀ ℕ) :
    ((1 + ∑ j : Fin n, MvPolynomial.X j) ^ M).coeff k =
      if ∑ j, k j ≤ M then
        (M.factorial : ℝ) /
          ((∏ j, ((k j).factorial : ℝ)) * ((M - ∑ j, k j).factorial : ℝ))
      else 0 := by
  have h1 : (1 + ∑ j : Fin n, MvPolynomial.X j) ^ M =
      (∑ i : Fin (n + 1),
        Fin.snoc (fun j ↦ MvPolynomial.X j) (1 : MvPolynomial (Fin n) ℝ) i) ^ M := by
    rw [Fin.sum_univ_castSucc]
    simp [add_comm]
  rw [h1, Finset.sum_pow_eq_sum_piAntidiag]
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
  have hprodX : ∀ a : Fin (n + 1) → ℕ,
      (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ a (Fin.castSucc j)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ a (Fin.castSucc j)) 1 :=
    fun a ↦ prod_X_pow_eq_monomial fun j ↦ a (Fin.castSucc j)
  rw [MvPolynomial.coeff_sum]
  simp only [natCast_eq_C_mv, MvPolynomial.coeff_C_mul, hprodX, MvPolynomial.coeff_monomial,
    mul_ite, mul_one, mul_zero]
  by_cases hk : ∑ j, k j ≤ M
  · simp only [hk, ↓reduceIte]
    let target : Fin (n + 1) → ℕ := Fin.snoc (fun j ↦ k j) (M - ∑ j, k j)
    have hmem : target ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) M := by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      rw [Fin.sum_univ_castSucc]
      simp
      omega
    rw [Finset.sum_eq_single target]
    · have heq : (Finsupp.equivFunOnFinite.symm fun j ↦ target (Fin.castSucc j)) = k := by
        ext j; simp [target]
      simp only [heq, ↓reduceIte]
      have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (n + 1))) target
      have hsumt : ∑ i, target i = M := by
        rw [Fin.sum_univ_castSucc]
        simp [target]; omega
      rw [hsumt, Fin.prod_univ_castSucc] at hspec
      have hspecR : ((∏ j, ((k j).factorial : ℝ)) * ((M - ∑ j, k j).factorial : ℝ)) *
          (Nat.multinomial Finset.univ target : ℝ) = (M.factorial : ℝ) := by
        simpa [target] using (by exact_mod_cast hspec :
          ((∏ j, ((target (Fin.castSucc j)).factorial : ℝ)) *
              ((target (Fin.last n)).factorial : ℝ)) *
            (Nat.multinomial Finset.univ target : ℝ) = (M.factorial : ℝ))
      have hden : (∏ j, ((k j).factorial : ℝ)) * ((M - ∑ j, k j).factorial : ℝ) ≠ 0 := by
        refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_) ?_ <;>
          exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      exact (eq_div_iff_mul_eq hden).2 (by linarith)
    · intro a ha hne
      have hne_kf : ¬ (Finsupp.equivFunOnFinite.symm fun j ↦ a (Fin.castSucc j)) = k := by
        intro hkf
        apply hne
        ext i
        refine Fin.lastCases ?_ ?_ i
        · have haM := (Finset.mem_piAntidiag.1 ha).1
          rw [Fin.sum_univ_castSucc] at haM
          have hka : ∀ j, a (Fin.castSucc j) = k j := fun j ↦ by
            simpa using DFunLike.congr_fun hkf j
          simp only [target, Fin.snoc_last]
          have hsum : ∑ j, a (Fin.castSucc j) = ∑ j, k j :=
            Finset.sum_congr rfl fun j _ ↦ hka j
          omega
        · intro j
          have hka : a (Fin.castSucc j) = k j := by simpa using DFunLike.congr_fun hkf j
          simp [target, hka]
      simp only [hne_kf, ↓reduceIte]
    · intro h
      exact absurd hmem h
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hne_kf : ¬ (Finsupp.equivFunOnFinite.symm fun j ↦ a (Fin.castSucc j)) = k := by
      intro hkf
      apply hk
      have haM := (Finset.mem_piAntidiag.1 ha).1
      rw [Fin.sum_univ_castSucc] at haM
      have hka : ∑ j, k j = ∑ j, a (Fin.castSucc j) :=
        Finset.sum_congr rfl fun j _ ↦ by simpa using (DFunLike.congr_fun hkf j).symm
      omega
    simp only [hne_kf, ↓reduceIte]

private lemma coeff_monomial_mul_gen {n : ℕ} (μ d : Fin n →₀ ℕ) (a : ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.monomial μ a * P).coeff d =
      if ∀ j, μ j ≤ d j then a * P.coeff (d - μ) else 0 := by
  rw [← mul_one a, ← MvPolynomial.C_mul_monomial, mul_assoc, MvPolynomial.coeff_C_mul]
  suffices h : (MvPolynomial.monomial μ (1 : ℝ) * P).coeff d =
      if ∀ j, μ j ≤ d j then P.coeff (d - μ) else 0 by
    rw [h]
    split_ifs <;> ring
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> ring
  | monomial ν b =>
    rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    by_cases h1 : μ + ν = d <;> by_cases h2 : ∀ j, μ j ≤ d j
    · simp only [h1, ↓reduceIte, h2]
      have h3 : d - μ = ν := by
        ext j
        have := DFunLike.congr_fun h1 j
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply] at this ⊢
        omega
      simp [h3]
    · exfalso; apply h2; intro j
      have := DFunLike.congr_fun h1 j
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      omega
    · simp only [h1, ↓reduceIte, h2]
      have h3 : d - μ ≠ ν := by
        intro h3; apply h1; ext j
        have := h2 j
        have := DFunLike.congr_fun h3 j
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply] at this ⊢
        omega
      simp [h3.symm]
    · simp [h1, h2]

theorem coeff_finiteGenPoly {n N : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (x m : Site n N) :
    (finiteGenPoly N u x).coeff (Finsupp.equivFunOnFinite.symm m.val) =
      (siteMultiChoose m : ℝ) * aomotoPolyFinite N u x.val m.val := by
  let T : MvPolynomial (Fin n) ℝ := ∑ j, MvPolynomial.X j
  have hfactor : ∀ i : Fin n,
      (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) =
        -(∑ j, MvPolynomial.C (u i j) * MvPolynomial.X j) + (1 + T) := by
    intro i
    simp only [T, map_sub, map_one, sub_mul, one_mul, Finset.sum_sub_distrib]
    ring
  have hbin : ∀ i : Fin n,
      (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) ^ x.val i =
        ∑ r ∈ Finset.range (x.val i + 1),
          (MvPolynomial.C (((x.val i).choose r : ℝ) * (-1 : ℝ) ^ r) *
            (∑ j, MvPolynomial.C (u i j) * MvPolynomial.X j) ^ r) *
          (1 + T) ^ (x.val i - r) := by
    intro i
    rw [hfactor i, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [neg_pow (∑ j, MvPolynomial.C (u i j) * MvPolynomial.X j) r]
    simp only [map_mul, map_pow, map_neg, map_one, natCast_eq_C_mv]
    ring
  simp_rw [finiteGenPoly_def, hbin]
  rw [prod_sum_piFinset, Finset.mul_sum]
  let Rset : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.range (x.val i + 1)
  let Cset : (Fin n → ℕ) → Finset (Fin n → Fin n → ℕ) := fun r ↦
    Fintype.piFinset fun i : Fin n ↦ Finset.piAntidiag (Finset.univ : Finset (Fin n)) (r i)
  have hS_expand : ∀ (i : Fin n) (r : ℕ),
      (∑ j, MvPolynomial.C (u i j) * MvPolynomial.X j) ^ r =
        ∑ row ∈ Finset.piAntidiag Finset.univ r,
          MvPolynomial.C ((Nat.multinomial Finset.univ row : ℝ) * ∏ j, u i j ^ row j) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm row) 1 := by
    intro i r
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, prod_X_pow_eq_monomial,
      natCast_eq_C_mv, ← mul_assoc, ← map_mul]
  have hterm : ∀ r ∈ Rset,
      (1 + T) ^ (N - ∑ i, x.val i) *
        ∏ i : Fin n, (MvPolynomial.C (((x.val i).choose (r i) : ℝ) * (-1 : ℝ) ^ (r i)) *
          (∑ j, MvPolynomial.C (u i j) * MvPolynomial.X j) ^ (r i)) *
          (1 + T) ^ (x.val i - r i) =
      ∑ c ∈ Cset r,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j)
          ((∏ i, ((x.val i).choose (r i) : ℝ)) * (-1 : ℝ) ^ (∑ i, r i) *
            ((∏ i, (Nat.multinomial Finset.univ (c i) : ℝ)) * ∏ i, ∏ j, u i j ^ c i j)) *
          (1 + T) ^ (N - ∑ i, r i) := by
    intro r hr
    have hrle : ∀ i, r i ≤ x.val i := fun i ↦
      Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hr) i))
    have hexp : (N - ∑ i, x.val i) + ∑ i, (x.val i - r i) = N - ∑ i, r i := by
      have hsub : ∑ i, (x.val i - r i) = ∑ i, x.val i - ∑ i, r i :=
        Finset.sum_tsub_distrib _ fun i _ ↦ hrle i
      have hsumx := x.sum_le
      have hsumr : ∑ i, r i ≤ ∑ i, x.val i := Finset.sum_le_sum fun i _ ↦ hrle i
      omega
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hc :
        (∏ i, (MvPolynomial.C (((x.val i).choose (r i) : ℝ) * (-1 : ℝ) ^ (r i)) :
          MvPolynomial (Fin n) ℝ)) =
        MvPolynomial.C ((∏ i, ((x.val i).choose (r i) : ℝ)) * (-1 : ℝ) ^ (∑ i, r i)) := by
      simp only [Finset.prod_mul_distrib, map_mul, map_prod, map_pow, map_neg, map_one,
        Finset.prod_pow_eq_pow_sum]
    have hpow_sum :
        (∏ i, (∑ j, MvPolynomial.C (u i j) * MvPolynomial.X j) ^ (r i)) =
          ∑ c ∈ Cset r,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j)
              ((∏ i, (Nat.multinomial Finset.univ (c i) : ℝ)) * ∏ i, ∏ j, u i j ^ c i j) := by
      simp_rw [hS_expand]
      rw [prod_sum_piFinset]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      have hC :
          (∏ i, (MvPolynomial.C ((Nat.multinomial Finset.univ (c i) : ℝ) *
            ∏ j, u i j ^ c i j) : MvPolynomial (Fin n) ℝ)) =
          MvPolynomial.C ((∏ i, (Nat.multinomial Finset.univ (c i) : ℝ)) *
            ∏ i, ∏ j, u i j ^ c i j) := by
        simp only [Finset.prod_mul_distrib, map_mul, map_prod]
      have hM : (∏ i, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (c i)) (1 : ℝ)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j) 1 := by
        have hsub : (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j) =
            ∑ i, Finsupp.equivFunOnFinite.symm (c i) := by
          ext j
          have hsum_apply : ∀ (s : Finset (Fin n)),
              (∑ i ∈ s, Finsupp.equivFunOnFinite.symm (c i)) j = ∑ i ∈ s, c i j := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | insert i s hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.coe_add, Pi.add_apply, ih]
              rfl
          rw [hsum_apply]
          rfl
        rw [hsub]
        clear hsub
        induction (Finset.univ : Finset (Fin n)) using Finset.induction with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.monomial_mul_monomial,
            mul_one]
      rw [hC, hM, MvPolynomial.C_mul_monomial, mul_one]
    rw [hc, hpow_sum, mul_left_comm, ← pow_add, hexp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_assoc, MvPolynomial.C_mul_monomial]
    simp only [mul_assoc]
  have hsig :
      (∑ r ∈ Rset, ∑ c ∈ Cset r,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j)
          ((∏ i, ((x.val i).choose (r i) : ℝ)) * (-1 : ℝ) ^ (∑ i, r i) *
            ((∏ i, (Nat.multinomial Finset.univ (c i) : ℝ)) * ∏ i, ∏ j, u i j ^ c i j)) *
          (1 + T) ^ (N - ∑ i, r i)) =
      ∑ rc ∈ Rset.sigma Cset,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, rc.2 i j)
          ((∏ i, ((x.val i).choose (rc.1 i) : ℝ)) * (-1 : ℝ) ^ (∑ i, rc.1 i) *
            ((∏ i, (Nat.multinomial Finset.univ (rc.2 i) : ℝ)) *
              ∏ i, ∏ j, u i j ^ rc.2 i j)) *
          (1 + T) ^ (N - ∑ i, rc.1 i) :=
    Finset.sum_sigma' Rset Cset _
  rw [Finset.sum_congr rfl hterm, hsig, MvPolynomial.coeff_sum]
  let Fset := (cMatFinset n N).filter
    fun c ↦ (∀ i, ∑ j, c i j ≤ x.val i) ∧ (∀ j, ∑ i, c i j ≤ m.val j)
  have hbij :
      (∑ rc ∈ Rset.sigma Cset,
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, rc.2 i j)
            ((∏ i, ((x.val i).choose (rc.1 i) : ℝ)) * (-1 : ℝ) ^ (∑ i, rc.1 i) *
              ((∏ i, (Nat.multinomial Finset.univ (rc.2 i) : ℝ)) *
                ∏ i, ∏ j, u i j ^ rc.2 i j)) *
            (1 + T) ^ (N - ∑ i, rc.1 i)).coeff (Finsupp.equivFunOnFinite.symm m.val)) =
      ∑ c ∈ Fset,
        ((siteMultiChoose m : ℝ) *
          aomotoTerm u x.val m.val (fun k ↦ (ascPochhammer ℝ k).eval (-(N : ℝ))) c) := by
    have hcoeff_rc : ∀ rc : Sigma fun _ : Fin n → ℕ ↦ Fin n → Fin n → ℕ,
        rc ∈ Rset.sigma Cset →
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, rc.2 i j)
            ((∏ i, ((x.val i).choose (rc.1 i) : ℝ)) * (-1 : ℝ) ^ (∑ i, rc.1 i) *
              ((∏ i, (Nat.multinomial Finset.univ (rc.2 i) : ℝ)) *
                ∏ i, ∏ j, u i j ^ rc.2 i j)) *
            (1 + T) ^ (N - ∑ i, rc.1 i)).coeff (Finsupp.equivFunOnFinite.symm m.val) =
        if ∀ j, ∑ i, rc.2 i j ≤ m.val j then
          (siteMultiChoose m : ℝ) *
            aomotoTerm u x.val m.val (fun k ↦ (ascPochhammer ℝ k).eval (-(N : ℝ))) rc.2
        else 0 := by
      rintro ⟨r, c⟩ hrc
      rw [Finset.mem_sigma] at hrc
      rcases hrc with ⟨hr, hc⟩
      have hrle : ∀ i, r i ≤ x.val i := fun i ↦
        Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hr) i))
      have hrow : ∀ i, ∑ j, c i j = r i := fun i ↦
        (Finset.mem_piAntidiag.1 ((Fintype.mem_piFinset.1 hc) i)).1
      rw [coeff_monomial_mul_gen]
      have hcond : (∀ j, (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j) j ≤
          (Finsupp.equivFunOnFinite.symm m.val) j) ↔ ∀ j, ∑ i, c i j ≤ m.val j := by
        simp
      simp only [hcond]
      by_cases hm : ∀ j, ∑ i, c i j ≤ m.val j
      · simp only [hm]
        rw [coeff_one_add_sum_X_pow]
        have hsum_rem : ∑ j, ((Finsupp.equivFunOnFinite.symm m.val -
            Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j) j) ≤ N - ∑ i, r i := by
          have hs1 : ∑ j, (m.val j - ∑ i, c i j) = ∑ j, m.val j - ∑ j, ∑ i, c i j :=
            Finset.sum_tsub_distrib _ fun j _ ↦ hm j
          have hsum_rc : ∑ j, ∑ i, c i j = ∑ i, r i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ hrow i
          have hmN := m.sum_le
          have hr_le_m : ∑ i, r i ≤ ∑ j, m.val j := by
            rw [← hsum_rc]
            exact Finset.sum_le_sum fun j _ ↦ hm j
          simpa [hs1, hsum_rc] using (by omega : ∑ j, m.val j - ∑ i, r i ≤ N - ∑ i, r i)
        simp only [hsum_rem, ↓reduceIte]
        have hrem_prod :
            (∏ j, (((Finsupp.equivFunOnFinite.symm m.val -
              Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j) j).factorial : ℝ)) =
              ∏ j, ((m.val j - ∑ i, c i j).factorial : ℝ) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp
        have hrem_comp :
            (N - ∑ i, r i - ∑ j, ((Finsupp.equivFunOnFinite.symm m.val -
              Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, c i j) j)) =
              N - ∑ j, m.val j := by
          have hs1 : ∑ j, (m.val j - ∑ i, c i j) = ∑ j, m.val j - ∑ j, ∑ i, c i j :=
            Finset.sum_tsub_distrib _ fun j _ ↦ hm j
          have hsum_rc : ∑ j, ∑ i, c i j = ∑ i, r i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ hrow i
          have hmN := m.sum_le
          have hr_le_m : ∑ i, r i ≤ ∑ j, m.val j := by
            rw [← hsum_rc]
            exact Finset.sum_le_sum fun j _ ↦ hm j
          simpa using (by omega :
            N - ∑ i, r i - ∑ j, (m.val j - ∑ i, c i j) = N - ∑ j, m.val j)
        rw [hrem_prod, hrem_comp, siteMultiChoose_eq_div, aomotoTerm_def]
        have hsum_c : ∑ i, ∑ j, c i j = ∑ i, r i := Finset.sum_congr rfl fun i _ ↦ hrow i
        have hchoose : (∏ i, ((x.val i).choose (r i) : ℝ)) =
            (∏ i, ((x.val i).factorial : ℝ)) /
              ((∏ i, ((r i).factorial : ℝ)) * (∏ i, ((x.val i - r i).factorial : ℝ))) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hch := Nat.choose_mul_factorial_mul_factorial (hrle i)
          have hchR : ((x.val i).choose (r i) : ℝ) *
              (((r i).factorial : ℝ) * ((x.val i - r i).factorial : ℝ)) =
              ((x.val i).factorial : ℝ) := by
            exact_mod_cast (by linarith [hch] :
              (x.val i).choose (r i) * ((r i).factorial * (x.val i - r i).factorial) =
                (x.val i).factorial)
          have hd : (((r i).factorial : ℝ) * ((x.val i - r i).factorial : ℝ)) ≠ 0 := by
            positivity
          exact (eq_div_iff_mul_eq hd).2 hchR
        have hmult : (∏ i, (Nat.multinomial Finset.univ (c i) : ℝ)) =
            (∏ i, ((r i).factorial : ℝ)) / (∏ i, ∏ j, ((c i j).factorial : ℝ)) := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hsp := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) (c i)
          rw [hrow i] at hsp
          have hspR : (∏ j, ((c i j).factorial : ℝ)) *
              (Nat.multinomial Finset.univ (c i) : ℝ) = ((r i).factorial : ℝ) := by
            exact_mod_cast hsp
          have hd : (∏ j, ((c i j).factorial : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          exact (eq_div_iff_mul_eq hd).2 (by linarith)
        have hpoch_x : (∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x.val i : ℝ))) =
            (-1 : ℝ) ^ (∑ i, r i) *
              ((∏ i, ((x.val i).factorial : ℝ)) / (∏ i, ((x.val i - r i).factorial : ℝ))) := by
          simp_rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
            Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_c]
          congr 1
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hrow i]
          have hds := Nat.descFactorial_eq_factorial_mul_choose (x.val i) (r i)
          have hch := Nat.choose_mul_factorial_mul_factorial (hrle i)
          have hmul : (x.val i).descFactorial (r i) * (x.val i - r i).factorial =
              (x.val i).factorial := by
            rw [hds, mul_comm ((r i).factorial)]
            exact hch
          have hmulR : ((x.val i).descFactorial (r i) : ℝ) * ((x.val i - r i).factorial : ℝ) =
              ((x.val i).factorial : ℝ) := by exact_mod_cast hmul
          have hd : ((x.val i - r i).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          exact (eq_div_iff_mul_eq hd).2 hmulR
        have hpoch_m : (∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m.val j : ℝ))) =
            (-1 : ℝ) ^ (∑ i, r i) *
              ((∏ j, ((m.val j).factorial : ℝ)) /
                (∏ j, ((m.val j - ∑ i, c i j).factorial : ℝ))) := by
          simp_rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
            Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          have hsum_rc : ∑ j, ∑ i, c i j = ∑ i, r i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ hrow i
          rw [hsum_rc]
          congr 1
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hds := Nat.descFactorial_eq_factorial_mul_choose (m.val j) (∑ i, c i j)
          have hch := Nat.choose_mul_factorial_mul_factorial (hm j)
          have hmul : (m.val j).descFactorial (∑ i, c i j) * (m.val j - ∑ i, c i j).factorial =
              (m.val j).factorial := by
            rw [hds, mul_comm ((∑ i, c i j).factorial)]
            exact hch
          have hmulR : ((m.val j).descFactorial (∑ i, c i j) : ℝ) *
              ((m.val j - ∑ i, c i j).factorial : ℝ) = ((m.val j).factorial : ℝ) := by
            exact_mod_cast hmul
          have hd : ((m.val j - ∑ i, c i j).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          exact (eq_div_iff_mul_eq hd).2 hmulR
        have hS_le_N : ∑ i, r i ≤ N :=
          (Finset.sum_le_sum fun i _ ↦ hrle i).trans x.sum_le
        have hpoch_N : (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval (-(N : ℝ)) =
            (-1 : ℝ) ^ (∑ i, r i) * ((N.factorial : ℝ) / ((N - ∑ i, r i).factorial : ℝ)) := by
          rw [hsum_c, ascPochhammer_eval_neg_eq_descPochhammer,
            descPochhammer_eval_eq_descFactorial]
          congr 1
          have hds := Nat.descFactorial_eq_factorial_mul_choose N (∑ i, r i)
          have hch := Nat.choose_mul_factorial_mul_factorial hS_le_N
          have hmul : N.descFactorial (∑ i, r i) * (N - ∑ i, r i).factorial = N.factorial := by
            rw [hds, mul_comm ((∑ i, r i).factorial)]
            exact hch
          have hmulR : (N.descFactorial (∑ i, r i) : ℝ) * ((N - ∑ i, r i).factorial : ℝ) =
              (N.factorial : ℝ) := by
            exact_mod_cast hmul
          have hd : ((N - ∑ i, r i).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          exact (eq_div_iff_mul_eq hd).2 hmulR
        rw [hchoose, hmult, hpoch_x, hpoch_m, hpoch_N]
        have hneg_sq : (-1 : ℝ) ^ (∑ i, r i) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h1 : (∏ i, ((r i).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have h2 : (∏ i, ((x.val i - r i).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have h3 : (∏ i, ∏ j, ((c i j).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ ↦
            Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have h4 : (∏ j, ((m.val j - ∑ i, c i j).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have h5 : (∏ j, ((m.val j).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have h6 : ((N - ∑ j, m.val j).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have h7 : ((N - ∑ i, r i).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have h8 : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        field_simp
      · simp only [hm, ↓reduceIte]
    rw [Finset.sum_congr rfl hcoeff_rc]
    rw [← Finset.sum_filter (p := fun rc : Sigma (fun _ : Fin n → ℕ ↦ Fin n → Fin n → ℕ) ↦
      ∀ j, ∑ i, rc.2 i j ≤ m.val j) (s := Rset.sigma Cset)]
    refine Finset.sum_bij (fun rc _ ↦ rc.2) ?_ ?_ ?_ ?_
    · rintro ⟨r, c⟩ hrc
      simp only [Finset.mem_filter, Finset.mem_sigma, Rset, Cset, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_piAntidiag, Fset, mem_cMatFinset] at hrc ⊢
      rcases hrc with ⟨⟨hr, hc⟩, hm⟩
      have hrow : ∀ i, ∑ j, c i j ≤ x.val i := fun i ↦
        (hc i).1.le.trans (Nat.le_of_lt_succ (hr i))
      have htot : ∑ i, ∑ j, c i j ≤ N := (Finset.sum_le_sum fun i _ ↦ hrow i).trans x.sum_le
      exact ⟨htot, hrow, hm⟩
    · rintro ⟨r₁, c₁⟩ hrc₁ ⟨r₂, c₂⟩ hrc₂ hceq
      dsimp at hceq
      subst hceq
      simp only [Finset.mem_filter, Finset.mem_sigma, Cset, Fintype.mem_piFinset,
        Finset.mem_piAntidiag] at hrc₁ hrc₂
      have hr : r₁ = r₂ := funext fun i ↦ (hrc₁.1.2 i).1.symm.trans (hrc₂.1.2 i).1
      subst hr
      rfl
    · intro c hc
      simp only [Fset, Finset.mem_filter, mem_cMatFinset] at hc
      rcases hc with ⟨_, hrow, hcol⟩
      refine ⟨⟨fun i ↦ ∑ j, c i j, c⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Rset, Cset, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
      exact ⟨fun i ↦ Nat.lt_succ_of_le (hrow i), hcol⟩
    · rintro ⟨r, c⟩ _
      rfl
  rw [hbij, aomotoPolyFinite_def, Finset.mul_sum]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro c hc hnot
  simp only [Fset, Finset.mem_filter, mem_cMatFinset, not_and] at hnot
  by_cases hrow : ∀ i, ∑ j, c i j ≤ x.val i
  · have hcol := hnot ((mem_cMatFinset c).1 hc) hrow
    rw [aomotoTerm_eq_zero_of_not_le_col u x.val m.val _ c hcol, mul_zero]
  · rw [aomotoTerm_eq_zero_of_not_le_row u x.val m.val _ c hrow, mul_zero]

private lemma coeff_rename_inl_mul_inr {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (a b : Fin n →₀ ℕ) :
    (MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q).coeff
        (a.mapDomain Sum.inl + b.mapDomain Sum.inr) =
      P.coeff a * Q.coeff b := by
  induction P using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp₁, hp₂]
  | monomial a' c =>
    induction Q using MvPolynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq₁, hq₂]
    | monomial b' d =>
      simp only [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.coeff_monomial]
      have hinj : a'.mapDomain Sum.inl + b'.mapDomain Sum.inr =
          a.mapDomain Sum.inl + b.mapDomain Sum.inr ↔ a' = a ∧ b' = b := by
        constructor
        · intro h
          constructor
          · ext i
            have hi := DFunLike.congr_fun h (Sum.inl i)
            have hnr1 : (b'.mapDomain Sum.inr) (Sum.inl i) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by simp)
            have hnr2 : (b.mapDomain Sum.inr) (Sum.inl i) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by simp)
            simpa [Finsupp.coe_add, Pi.add_apply,
              Finsupp.mapDomain_apply_of_injective Sum.inl_injective, hnr1, hnr2] using hi
          · ext j
            have hj := DFunLike.congr_fun h (Sum.inr j)
            have hnr1 : (a'.mapDomain Sum.inl) (Sum.inr j) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by simp)
            have hnr2 : (a.mapDomain Sum.inl) (Sum.inr j) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by simp)
            simpa [Finsupp.coe_add, Pi.add_apply,
              Finsupp.mapDomain_apply_of_injective Sum.inr_injective, hnr1, hnr2] using hj
        · rintro ⟨rfl, rfl⟩; rfl
      simp only [hinj]
      split_ifs <;> simp_all

theorem finiteGenPoly_orthogonality {n N : ℕ} (η : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (pBar : Fin n → ℝ)
    (hRowSum : ∀ j, ∑ i, η i * u i j = 1)
    (hOrthCol : ∀ j k, ∑ i, η i * u i j * u i k = if j = k then 1 + (pBar j)⁻¹ else 1)
    (hpBar : ∀ j, pBar j ≠ 0) (m m' : Site n N) :
    ∑ x : Site n N,
      multinomialDist η x * aomotoPolyFinite N u x.val m.val * aomotoPolyFinite N u x.val m'.val =
      if m = m' then (multiChooseWeight pBar m)⁻¹ else 0 := by
  let z : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun j ↦ MvPolynomial.X (Sum.inl j)
  let w : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun k ↦ MvPolynomial.X (Sum.inr k)
  let A₀ : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
    MvPolynomial.C (1 - ∑ i, η i) * (1 + ∑ j, z j) * (1 + ∑ k, w k)
  let A : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun i ↦
    MvPolynomial.C (η i) *
      (1 + ∑ j, MvPolynomial.C (1 - u i j) * z j) *
      (1 + ∑ k, MvPolynomial.C (1 - u i k) * w k)
  have hLHS :
      (∑ x : Site n N,
        (siteMultiChoose x : MvPolynomial (Fin n ⊕ Fin n) ℝ) *
          A₀ ^ (N - ∑ i, x.val i) * ∏ i, A i ^ x.val i) =
        ∑ x : Site n N,
          MvPolynomial.C (multinomialDist η x) *
            (MvPolynomial.rename Sum.inl (finiteGenPoly N u x) *
              MvPolynomial.rename Sum.inr (finiteGenPoly N u x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [finiteGenPoly_def, map_mul, map_prod, map_add, map_sub, map_one, map_pow, map_sum,
      MvPolynomial.rename_X, MvPolynomial.rename_C, A₀, A, z, w, mul_pow,
      Finset.prod_mul_distrib, multinomialDist_def, natCast_eq_C_mv]
    ring
  have hkernel : A₀ + ∑ i, A i = 1 + ∑ j, MvPolynomial.C (pBar j)⁻¹ * z j * w j := by
    have hA₀ : A₀ =
        MvPolynomial.C (1 - ∑ i, η i) *
          (1 + ∑ j, z j + ∑ k, w k + ∑ j, ∑ k, z j * w k) := by
      simp only [A₀, mul_add, add_mul, mul_one, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_add_distrib]
      have hsw : (∑ k, ∑ j, MvPolynomial.C (1 - ∑ i, η i) * z j * w k) =
          ∑ j, ∑ k, MvPolynomial.C (1 - ∑ i, η i) * (z j * w k) := by
        rw [Finset.sum_comm]
        simp only [mul_assoc]
      rw [hsw]
      abel
    have hAi : ∀ i, A i =
        MvPolynomial.C (η i) *
          (1 + ∑ j, MvPolynomial.C (1 - u i j) * z j +
            ∑ k, MvPolynomial.C (1 - u i k) * w k +
            ∑ j, ∑ k, MvPolynomial.C ((1 - u i j) * (1 - u i k)) * (z j * w k)) := by
      intro i
      simp only [A, mul_add, add_mul, mul_one, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_add_distrib, map_mul]
      have hsw :
          (∑ k, ∑ j, MvPolynomial.C (η i) * (MvPolynomial.C (1 - u i j) * z j) *
              (MvPolynomial.C (1 - u i k) * w k)) =
            ∑ j, ∑ k, MvPolynomial.C (η i) * (MvPolynomial.C (1 - u i j) *
              MvPolynomial.C (1 - u i k) * (z j * w k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsw]
      abel
    have hconst : (MvPolynomial.C (1 - ∑ i, η i) + ∑ i, MvPolynomial.C (η i) :
        MvPolynomial (Fin n ⊕ Fin n) ℝ) = 1 := by
      rw [← map_sum, ← map_add, sub_add_cancel, map_one]
    have hlinZ :
        MvPolynomial.C (1 - ∑ i, η i) * ∑ j, z j +
          ∑ i, MvPolynomial.C (η i) * ∑ j, MvPolynomial.C (1 - u i j) * z j = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum .., Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hs : (1 - ∑ i, η i) + ∑ i, η i * (1 - u i j) = 0 := by
        have h1 : ∑ i, η i * (1 - u i j) = ∑ i, η i - ∑ i, η i * u i j := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [h1, hRowSum j]
        ring
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, ← add_mul, ← map_add, hs,
        map_zero, zero_mul]
    have hlinW :
        MvPolynomial.C (1 - ∑ i, η i) * ∑ k, w k +
          ∑ i, MvPolynomial.C (η i) * ∑ k, MvPolynomial.C (1 - u i k) * w k = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum .., Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hs : (1 - ∑ i, η i) + ∑ i, η i * (1 - u i k) = 0 := by
        have h1 : ∑ i, η i * (1 - u i k) = ∑ i, η i - ∑ i, η i * u i k := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [h1, hRowSum k]
        ring
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, ← add_mul, ← map_add, hs,
        map_zero, zero_mul]
    have hquad :
        MvPolynomial.C (1 - ∑ i, η i) * ∑ j, ∑ k, z j * w k +
          ∑ i, MvPolynomial.C (η i) *
            ∑ j, ∑ k, MvPolynomial.C ((1 - u i j) * (1 - u i k)) * (z j * w k) =
          ∑ j, MvPolynomial.C (pBar j)⁻¹ * z j * w j := by
      have h1 :
          MvPolynomial.C (1 - ∑ i, η i) * ∑ j, ∑ k, z j * w k =
            ∑ j, ∑ k, MvPolynomial.C (1 - ∑ i, η i) * (z j * w k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum ..
      have h2 :
          (∑ i, MvPolynomial.C (η i) *
            ∑ j, ∑ k, MvPolynomial.C ((1 - u i j) * (1 - u i k)) * (z j * w k)) =
            ∑ j, ∑ k, (∑ i, MvPolynomial.C (η i * ((1 - u i j) * (1 - u i k)))) *
              (z j * w k) := by
        calc
          (∑ i, MvPolynomial.C (η i) *
            ∑ j, ∑ k, MvPolynomial.C ((1 - u i j) * (1 - u i k)) * (z j * w k))
              = ∑ i, ∑ j, ∑ k, MvPolynomial.C (η i * ((1 - u i j) * (1 - u i k))) *
                  (z j * w k) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ by
                    rw [← mul_assoc, ← map_mul]
          _ = ∑ j, ∑ i, ∑ k, MvPolynomial.C (η i * ((1 - u i j) * (1 - u i k))) *
                  (z j * w k) := Finset.sum_comm
          _ = ∑ j, ∑ k, ∑ i, MvPolynomial.C (η i * ((1 - u i j) * (1 - u i k))) *
                  (z j * w k) := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          _ = ∑ j, ∑ k, (∑ i, MvPolynomial.C (η i * ((1 - u i j) * (1 - u i k)))) *
                  (z j * w k) := by
                  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [← Finset.sum_mul]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
      · have hs : (1 - ∑ i, η i) + ∑ i, η i * ((1 - u i j) * (1 - u i j)) = (pBar j)⁻¹ := by
          have hsum : ∑ i, η i * ((1 - u i j) * (1 - u i j)) =
              ∑ i, η i - 2 * ∑ i, η i * u i j + ∑ i, η i * u i j * u i j := by
            have heq : ∀ i, η i * ((1 - u i j) * (1 - u i j)) =
                η i - 2 * (η i * u i j) + η i * u i j * u i j := fun i ↦ by ring
            simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hsum, hRowSum j, hOrthCol j j]
          simp only [↓reduceIte]
          ring
        rw [← add_mul, ← map_sum, ← map_add, hs, mul_assoc]
      · intro k _ hkj
        have hs : (1 - ∑ i, η i) + ∑ i, η i * ((1 - u i j) * (1 - u i k)) = 0 := by
          have hsum : ∑ i, η i * ((1 - u i j) * (1 - u i k)) =
              ∑ i, η i - ∑ i, η i * u i j - ∑ i, η i * u i k + ∑ i, η i * u i j * u i k := by
            have heq : ∀ i, η i * ((1 - u i j) * (1 - u i k)) =
                η i - η i * u i j - η i * u i k + η i * u i j * u i k := fun i ↦ by ring
            simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hsum, hRowSum j, hRowSum k, hOrthCol j k]
          simp only [hkj.symm, ↓reduceIte]
          ring
        rw [← add_mul, ← map_sum, ← map_add, hs, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hA₀' : A₀ =
        MvPolynomial.C (1 - ∑ i, η i) +
          MvPolynomial.C (1 - ∑ i, η i) * ∑ j, z j +
          MvPolynomial.C (1 - ∑ i, η i) * ∑ k, w k +
          MvPolynomial.C (1 - ∑ i, η i) * ∑ j, ∑ k, z j * w k := by
      rw [hA₀]
      simp only [mul_add, mul_one]
    have hAi_sum :
        (∑ i, A i) =
          (∑ i, MvPolynomial.C (η i) +
            ∑ i, MvPolynomial.C (η i) * ∑ j, MvPolynomial.C (1 - u i j) * z j +
            ∑ i, MvPolynomial.C (η i) * ∑ k, MvPolynomial.C (1 - u i k) * w k +
            ∑ i, MvPolynomial.C (η i) *
              ∑ j, ∑ k, MvPolynomial.C ((1 - u i j) * (1 - u i k)) * (z j * w k)) := by
      simp_rw [hAi, mul_add, mul_one, Finset.sum_add_distrib]
    have hrearr :
        (MvPolynomial.C (1 - ∑ i, η i) +
            MvPolynomial.C (1 - ∑ i, η i) * ∑ j, z j +
            MvPolynomial.C (1 - ∑ i, η i) * ∑ k, w k +
            MvPolynomial.C (1 - ∑ i, η i) * ∑ j, ∑ k, z j * w k) +
          (∑ i, MvPolynomial.C (η i) +
            ∑ i, MvPolynomial.C (η i) * ∑ j, MvPolynomial.C (1 - u i j) * z j +
            ∑ i, MvPolynomial.C (η i) * ∑ k, MvPolynomial.C (1 - u i k) * w k +
            ∑ i, MvPolynomial.C (η i) *
              ∑ j, ∑ k, MvPolynomial.C ((1 - u i j) * (1 - u i k)) * (z j * w k)) =
        (MvPolynomial.C (1 - ∑ i, η i) + ∑ i, MvPolynomial.C (η i)) +
          (MvPolynomial.C (1 - ∑ i, η i) * ∑ j, z j +
            ∑ i, MvPolynomial.C (η i) * ∑ j, MvPolynomial.C (1 - u i j) * z j) +
          (MvPolynomial.C (1 - ∑ i, η i) * ∑ k, w k +
            ∑ i, MvPolynomial.C (η i) * ∑ k, MvPolynomial.C (1 - u i k) * w k) +
          (MvPolynomial.C (1 - ∑ i, η i) * ∑ j, ∑ k, z j * w k +
            ∑ i, MvPolynomial.C (η i) *
              ∑ j, ∑ k, MvPolynomial.C ((1 - u i j) * (1 - u i k)) * (z j * w k)) := by
      abel
    rw [hA₀', hAi_sum, hrearr, hconst, hlinZ, hlinW, hquad]
    ring
  have hRHS := sum_site_multinomial_mul_prod (R := MvPolynomial (Fin n ⊕ Fin n) ℝ) (N := N)
    (1 : MvPolynomial (Fin n ⊕ Fin n) ℝ) (fun j ↦ MvPolynomial.C (pBar j)⁻¹ * z j * w j)
  have hpoly :
      (∑ x : Site n N,
        MvPolynomial.C (multinomialDist η x) *
          (MvPolynomial.rename Sum.inl (finiteGenPoly N u x) *
            MvPolynomial.rename Sum.inr (finiteGenPoly N u x))) =
      ∑ k : Site n N,
        MvPolynomial.C ((siteMultiChoose k : ℝ) * ∏ j, (pBar j)⁻¹ ^ k.val j) *
          MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inl +
              (Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inr) 1 := by
    rw [← hLHS, sum_site_multinomial_mul_prod, hkernel, ← hRHS]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [one_pow, mul_one, natCast_eq_C_mv]
    have hprod_zw :
        (∏ j, (MvPolynomial.C (pBar j)⁻¹ * z j * w j) ^ k.val j) =
          MvPolynomial.C (∏ j, (pBar j)⁻¹ ^ k.val j) *
            MvPolynomial.monomial
              ((Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inl +
                (Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inr) 1 := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      have hz : (∏ j, z j ^ k.val j) =
          MvPolynomial.monomial ((Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inl) 1 :=
        prod_X_comp_pow_eq_monomial Sum.inl k.val
      have hw : (∏ j, w j ^ k.val j) =
          MvPolynomial.monomial ((Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inr) 1 :=
        prod_X_comp_pow_eq_monomial Sum.inr k.val
      rw [hz, hw, mul_assoc, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hprod_zw, ← mul_assoc, ← map_mul]
  let μ := (Finsupp.equivFunOnFinite.symm m.val).mapDomain Sum.inl +
    (Finsupp.equivFunOnFinite.symm m'.val).mapDomain Sum.inr
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n ⊕ Fin n) ℝ ↦ p.coeff μ) hpoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    μ, coeff_rename_inl_mul_inr, coeff_finiteGenPoly] at hcoeff
  have hinj_eq : ∀ k : Site n N,
      ((Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inl +
        (Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inr =
        (Finsupp.equivFunOnFinite.symm m.val).mapDomain Sum.inl +
        (Finsupp.equivFunOnFinite.symm m'.val).mapDomain Sum.inr) ↔ (k = m ∧ k = m') := by
    intro k
    constructor
    · intro h
      have hm1 : k = m := by
        ext i
        have hi := DFunLike.congr_fun h (Sum.inl i)
        have hnr1 : ((Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inr) (Sum.inl i) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        have hnr2 : ((Finsupp.equivFunOnFinite.symm m'.val).mapDomain Sum.inr) (Sum.inl i) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        simpa [Finsupp.coe_add, Pi.add_apply,
          Finsupp.mapDomain_apply_of_injective Sum.inl_injective, hnr1, hnr2] using hi
      have hm2 : k = m' := by
        ext j
        have hj := DFunLike.congr_fun h (Sum.inr j)
        have hnr1 : ((Finsupp.equivFunOnFinite.symm k.val).mapDomain Sum.inl) (Sum.inr j) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        have hnr2 : ((Finsupp.equivFunOnFinite.symm m.val).mapDomain Sum.inl) (Sum.inr j) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        simpa [Finsupp.coe_add, Pi.add_apply,
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective, hnr1, hnr2] using hj
      exact ⟨hm1, hm2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [hinj_eq] at hcoeff
  have hLHS_factor :
      (∑ x : Site n N,
        multinomialDist η x *
          (((siteMultiChoose m : ℝ) * aomotoPolyFinite N u x.val m.val) *
            ((siteMultiChoose m' : ℝ) * aomotoPolyFinite N u x.val m'.val))) =
      ((siteMultiChoose m : ℝ) * (siteMultiChoose m' : ℝ)) *
        ∑ x : Site n N,
          multinomialDist η x * aomotoPolyFinite N u x.val m.val *
            aomotoPolyFinite N u x.val m'.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hLHS_factor] at hcoeff
  have hden : (siteMultiChoose m : ℝ) * (siteMultiChoose m' : ℝ) ≠ 0 :=
    mul_ne_zero (siteMultiChoose_ne_zero m) (siteMultiChoose_ne_zero m')
  by_cases hmm' : m = m'
  · subst hmm'
    simp only [↓reduceIte]
    have hR : (∑ k : Site n N, ((siteMultiChoose k : ℝ) * ∏ j, (pBar j)⁻¹ ^ k.val j) *
        if k = m ∧ k = m then (1 : ℝ) else 0) =
        (siteMultiChoose m : ℝ) * ∏ j, (pBar j)⁻¹ ^ m.val j := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hR] at hcoeff
    have hprod_inv : (∏ j, (pBar j)⁻¹ ^ m.val j) = (∏ j, pBar j ^ m.val j)⁻¹ := by
      simp [inv_pow, Finset.prod_inv_distrib]
    rw [hprod_inv] at hcoeff
    rw [multiChooseWeight_def, mul_inv]
    have hm0 : (siteMultiChoose m : ℝ) ≠ 0 := siteMultiChoose_ne_zero m
    have hp0 : (∏ j, pBar j ^ m.val j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (hpBar j)
    apply mul_left_cancel₀ hden
    rw [hcoeff]
    field_simp
  · simp only [hmm', ↓reduceIte]
    have hR : (∑ k : Site n N, ((siteMultiChoose k : ℝ) * ∏ j, (pBar j)⁻¹ ^ k.val j) *
        if k = m ∧ k = m' then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ¬ (k = m ∧ k = m') := fun ⟨h1, h2⟩ ↦ hmm' (h1.symm.trans h2)
      simp [hne]
    rw [hR] at hcoeff
    exact (mul_eq_zero.1 hcoeff).resolve_left hden

/-- Normalized orthonormal eigenfunction
`Φ_m(x) = √W(x) P_m(x) √W̄(m)` (`(2.12)`, `(4.17)`). -/
def finiteOrthonormalPhi {n N : ℕ} (η pBar : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Site n N) : ℝ :=
  Real.sqrt (multinomialDist η x) * aomotoPolyFinite N u x.val m.val *
    Real.sqrt (multiChooseWeight pBar m)

theorem finiteOrthonormalPhi_def {n N : ℕ} (η pBar : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Site n N) :
    finiteOrthonormalPhi η pBar u x m =
      Real.sqrt (multinomialDist η x) * aomotoPolyFinite N u x.val m.val *
        Real.sqrt (multiChooseWeight pBar m) := (rfl)

theorem finiteOrthonormalPhi_orthonormal {n N : ℕ} {η pBar : Fin n → ℝ}
    {u : Matrix (Fin n) (Fin n) ℝ} (hη : ∀ i, 0 < η i) (hηsum : ∑ i, η i < 1)
    (hpBar : ∀ j, 0 < pBar j)
    (hRowSum : ∀ j, ∑ i, η i * u i j = 1)
    (hOrthCol : ∀ j k, ∑ i, η i * u i j * u i k = if j = k then 1 + (pBar j)⁻¹ else 1)
    (m m' : Site n N) :
    ∑ x : Site n N, finiteOrthonormalPhi η pBar u x m * finiteOrthonormalPhi η pBar u x m' =
      if m = m' then 1 else 0 := by
  have horth := finiteGenPoly_orthogonality η u pBar hRowSum hOrthCol
    (fun j ↦ (hpBar j).ne') m m'
  have hsum :
      (∑ x : Site n N, finiteOrthonormalPhi η pBar u x m * finiteOrthonormalPhi η pBar u x m') =
      Real.sqrt (multiChooseWeight pBar m) * Real.sqrt (multiChooseWeight pBar m') *
        ∑ x : Site n N,
          multinomialDist η x * aomotoPolyFinite N u x.val m.val *
            aomotoPolyFinite N u x.val m'.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [finiteOrthonormalPhi_def]
    have hx := (multinomialDist_pos hη hηsum x).le
    calc
      (Real.sqrt (multinomialDist η x) * aomotoPolyFinite N u x.val m.val *
          Real.sqrt (multiChooseWeight pBar m)) *
        (Real.sqrt (multinomialDist η x) * aomotoPolyFinite N u x.val m'.val *
          Real.sqrt (multiChooseWeight pBar m'))
        = (Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η x)) *
            (aomotoPolyFinite N u x.val m.val * aomotoPolyFinite N u x.val m'.val *
              Real.sqrt (multiChooseWeight pBar m) * Real.sqrt (multiChooseWeight pBar m')) := by
          ring
      _ = multinomialDist η x *
            (aomotoPolyFinite N u x.val m.val * aomotoPolyFinite N u x.val m'.val *
              Real.sqrt (multiChooseWeight pBar m) * Real.sqrt (multiChooseWeight pBar m')) := by
          rw [Real.mul_self_sqrt hx]
      _ = Real.sqrt (multiChooseWeight pBar m) * Real.sqrt (multiChooseWeight pBar m') *
            (multinomialDist η x * aomotoPolyFinite N u x.val m.val *
              aomotoPolyFinite N u x.val m'.val) := by
          ring
  rw [hsum, horth]
  by_cases hmm' : m = m'
  · subst hmm'
    simp only [↓reduceIte, Real.mul_self_sqrt (multiChooseWeight_pos hpBar m).le]
    exact mul_inv_cancel₀ (multiChooseWeight_pos hpBar m).ne'
  · simp [hmm']

theorem finiteOrthonormalPhi_complete {n N : ℕ} {η pBar : Fin n → ℝ}
    {u : Matrix (Fin n) (Fin n) ℝ} (hη : ∀ i, 0 < η i) (hηsum : ∑ i, η i < 1)
    (hpBar : ∀ j, 0 < pBar j)
    (hRowSum : ∀ j, ∑ i, η i * u i j = 1)
    (hOrthCol : ∀ j k, ∑ i, η i * u i j * u i k = if j = k then 1 + (pBar j)⁻¹ else 1)
    (x y : Site n N) :
    ∑ m : Site n N, finiteOrthonormalPhi η pBar u x m * finiteOrthonormalPhi η pBar u y m =
      if x = y then 1 else 0 := by
  let M : Matrix (Site n N) (Site n N) ℝ :=
    Matrix.of fun a b ↦ finiteOrthonormalPhi η pBar u a b
  have hMTM : Mᵀ * M = 1 := by
    ext m m'
    simpa [M, Matrix.mul_apply, Matrix.one_apply] using
      finiteOrthonormalPhi_orthonormal hη hηsum hpBar hRowSum hOrthCol m m'
  have hMMT : M * Mᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hMTM
  have hentry := congrArg (fun A : Matrix (Site n N) (Site n N) ℝ ↦ A x y) hMMT
  simpa [M, Matrix.mul_apply, Matrix.one_apply] using hentry

private lemma pderiv_prod {σ ι : Type*} {R : Type*} [CommRing R] [DecidableEq ι]
    (k : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv k (∏ i ∈ s, f i) =
      ∑ j ∈ s, MvPolynomial.pderiv k (f j) * ∏ i ∈ s.erase j, f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
    congr 1
    · exact mul_comm _ _
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
    have her : (insert a s).erase j = insert a (s.erase j) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_insert]
      aesop
    rw [her, Finset.prod_insert (by simp [ha])]
    ring

private lemma coeff_X_mul_pderiv {n : ℕ} (k : Fin n) (μ : Fin n →₀ ℕ)
    (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.X k * MvPolynomial.pderiv k P).coeff μ = (μ k : ℝ) * P.coeff μ := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [mul_add, hp, hq]
  | monomial d a =>
    rw [MvPolynomial.X_mul_pderiv_monomial, nsmul_eq_mul, natCast_eq_C_mv, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial]
    by_cases h : d = μ
    · subst h; simp [mul_comm]
    · simp [h]

theorem aomotoPolyFinite_krawtchouk_eig {n N : ℕ} (lam pInv : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ)
    (hColSum : ∀ k, ∑ j, u j k = lam k)
    (hEigEq : ∀ j k, pInv j * u j k = -(lam k * (1 - u j k)))
    (x m : Site n N) :
    (∑ j : Fin n,
      ((if h : ∑ i, x.val i < N then
          ((N : ℝ) - ∑ i, x.val i) *
            (aomotoPolyFinite N u x.val m.val -
              aomotoPolyFinite N u (siteStepUp x j h).val m.val)
        else 0) +
       (if h : 0 < x.val j then
          pInv j * (x.val j : ℝ) *
            (aomotoPolyFinite N u x.val m.val -
              aomotoPolyFinite N u (siteStepDown x j h).val m.val)
        else 0))) =
      (∑ j, (m.val j : ℝ) * lam j) * aomotoPolyFinite N u x.val m.val := by
  classical
  let F₀ : MvPolynomial (Fin n) ℝ := 1 + ∑ k, MvPolynomial.X k
  let F : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ 1 + ∑ k, MvPolynomial.C (1 - u i k) * MvPolynomial.X k
  have hgen_F : ∀ y : Site n N,
      finiteGenPoly N u y = F₀ ^ (N - ∑ i, y.val i) * ∏ i, F i ^ y.val i :=
    fun _ ↦ rfl
  have hF₀_sub : ∀ j, F₀ - F j = ∑ k, MvPolynomial.C (u j k) * MvPolynomial.X k := by
    intro j
    simp only [F₀, F, map_sub, map_one, sub_mul, one_mul, Finset.sum_sub_distrib]
    ring
  have hpF₀ : ∀ k, MvPolynomial.pderiv k F₀ = 1 := by
    intro k
    simp only [F₀, map_add, MvPolynomial.pderiv_one, zero_add, map_sum, MvPolynomial.pderiv_X,
      Pi.single_apply]
    simp
  have hpF : ∀ j k, MvPolynomial.pderiv k (F j) = MvPolynomial.C (1 - u j k) := by
    intro j k
    simp only [F, map_add, MvPolynomial.pderiv_one, zero_add, map_sum, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  have hgen_diff :
      (∑ j : Fin n,
        ((if h : ∑ i, x.val i < N then
            MvPolynomial.C ((N : ℝ) - ∑ i, x.val i) *
              (finiteGenPoly N u x - finiteGenPoly N u (siteStepUp x j h))
          else 0) +
         (if h : 0 < x.val j then
            MvPolynomial.C (pInv j * (x.val j : ℝ)) *
              (finiteGenPoly N u x - finiteGenPoly N u (siteStepDown x j h))
          else 0))) =
      ∑ k : Fin n,
        MvPolynomial.C (lam k) *
          (MvPolynomial.X k * MvPolynomial.pderiv k (finiteGenPoly N u x)) := by
    have hterm_up : ∀ j : Fin n,
        (if h : ∑ i, x.val i < N then
            MvPolynomial.C ((N : ℝ) - ∑ i, x.val i) *
              (finiteGenPoly N u x - finiteGenPoly N u (siteStepUp x j h))
          else 0) =
        ∑ k : Fin n, MvPolynomial.C (u j k) *
          (MvPolynomial.X k *
            (MvPolynomial.C ((N - ∑ i, x.val i : ℕ) : ℝ) *
              F₀ ^ ((N - ∑ i, x.val i) - 1) * ∏ i, F i ^ x.val i)) := by
      intro j
      by_cases hx : ∑ i, x.val i < N
      · rw [dite_eq_left hx]
        have hstep_sum : N - ∑ i, (siteStepUp x j hx).val i = (N - ∑ i, x.val i) - 1 := by
          rw [siteSum_siteStepUp]; omega
        have hstep_prod :
            (∏ i, F i ^ (siteStepUp x j hx).val i) = F j * ∏ i, F i ^ x.val i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ (fun i ↦ F i ^ x.val i) (Finset.mem_univ j),
            siteStepUp_val]
          simp only [↓reduceIte, pow_succ']
          have her : (∏ i ∈ Finset.univ.erase j, F i ^ (siteStepUp x j hx).val i) =
              ∏ i ∈ Finset.univ.erase j, F i ^ x.val i :=
            Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
          rw [her, mul_assoc]
        have hpow_F₀ : F₀ ^ (N - ∑ i, x.val i) = F₀ * F₀ ^ ((N - ∑ i, x.val i) - 1) := by
          have hpos : N - ∑ i, x.val i = ((N - ∑ i, x.val i) - 1) + 1 := by omega
          nth_rw 1 [hpos]
          rw [pow_succ']
        have hsub : finiteGenPoly N u x - finiteGenPoly N u (siteStepUp x j hx) =
            (F₀ - F j) * (F₀ ^ ((N - ∑ i, x.val i) - 1) * ∏ i, F i ^ x.val i) := by
          rw [hgen_F x, hgen_F (siteStepUp x j hx), hstep_sum, hstep_prod, hpow_F₀]
          ring
        have hnat : ((N : ℝ) - ((∑ i, x.val i : ℕ) : ℝ)) = ((N - ∑ i, x.val i : ℕ) : ℝ) := by
          rw [← Nat.cast_sub x.sum_le]
        rw [hsub, hF₀_sub j, hnat, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      · rw [dite_eq_right hx]
        have hzero : N - ∑ i, x.val i = 0 := by
          have := x.sum_le
          omega
        simp [hzero]
    have hterm_dn : ∀ j : Fin n,
        (if h : 0 < x.val j then
            MvPolynomial.C (pInv j * (x.val j : ℝ)) *
              (finiteGenPoly N u x - finiteGenPoly N u (siteStepDown x j h))
          else 0) =
        ∑ k : Fin n, MvPolynomial.C (lam k * (1 - u j k)) *
          (MvPolynomial.X k *
            (F₀ ^ (N - ∑ i, x.val i) *
              (MvPolynomial.C (x.val j : ℝ) * F j ^ (x.val j - 1) *
                ∏ i ∈ Finset.univ.erase j, F i ^ x.val i))) := by
      intro j
      by_cases hx : 0 < x.val j
      · rw [dite_eq_left hx]
        have hstep_sum : N - ∑ i, (siteStepDown x j hx).val i = (N - ∑ i, x.val i) + 1 := by
          have := siteSum_siteStepDown x j hx
          have := x.sum_le
          omega
        have hprod_x : (∏ i, F i ^ x.val i) =
            F j * (F j ^ (x.val j - 1) * ∏ i ∈ Finset.univ.erase j, F i ^ x.val i) := by
          rw [← Finset.mul_prod_erase _ (fun i ↦ F i ^ x.val i) (Finset.mem_univ j)]
          have hexp : x.val j = (x.val j - 1) + 1 := by omega
          nth_rw 1 [hexp]
          rw [pow_succ', mul_assoc]
        have hprod_dn : (∏ i, F i ^ (siteStepDown x j hx).val i) =
            F j ^ (x.val j - 1) * ∏ i ∈ Finset.univ.erase j, F i ^ x.val i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), siteStepDown_val]
          simp only [↓reduceIte]
          congr 1
          exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
        have hsub : finiteGenPoly N u x - finiteGenPoly N u (siteStepDown x j hx) =
            -(F₀ - F j) * (F₀ ^ (N - ∑ i, x.val i) *
              (F j ^ (x.val j - 1) * ∏ i ∈ Finset.univ.erase j, F i ^ x.val i)) := by
          rw [hgen_F x, hgen_F (siteStepDown x j hx), hstep_sum, hprod_dn, hprod_x, pow_succ']
          ring
        rw [hsub, hF₀_sub j, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have heq : pInv j * (-u j k) = lam k * (1 - u j k) := by
          have := hEigEq j k
          linarith
        have hC : (MvPolynomial.C (pInv j * (x.val j : ℝ)) * MvPolynomial.C (-u j k) :
            MvPolynomial (Fin n) ℝ) =
            MvPolynomial.C (lam k * (1 - u j k)) * MvPolynomial.C (x.val j : ℝ) := by
          rw [← map_mul, ← map_mul]
          congr 1
          rw [mul_right_comm (pInv j), heq]
        calc
          MvPolynomial.C (pInv j * (x.val j : ℝ)) *
              (-(MvPolynomial.C (u j k) * MvPolynomial.X k *
                (F₀ ^ (N - ∑ i, x.val i) *
                  (F j ^ (x.val j - 1) * ∏ i ∈ Finset.univ.erase j, F i ^ x.val i))))
            = (MvPolynomial.C (pInv j * (x.val j : ℝ)) * MvPolynomial.C (-u j k)) *
                (MvPolynomial.X k * (F₀ ^ (N - ∑ i, x.val i) *
                  (F j ^ (x.val j - 1) * ∏ i ∈ Finset.univ.erase j, F i ^ x.val i))) := by
              rw [map_neg]
              ring
          _ = MvPolynomial.C (lam k * (1 - u j k)) *
                (MvPolynomial.X k * (F₀ ^ (N - ∑ i, x.val i) *
                  (MvPolynomial.C (x.val j : ℝ) * F j ^ (x.val j - 1) *
                    ∏ i ∈ Finset.univ.erase j, F i ^ x.val i))) := by
              rw [hC]
              ring
      · rw [dite_eq_right hx]
        have hx0 : x.val j = 0 := by omega
        simp [hx0]
    simp_rw [Finset.sum_add_distrib, hterm_up, hterm_dn]
    have hsw1 :
        (∑ j : Fin n, ∑ k : Fin n, MvPolynomial.C (u j k) *
          (MvPolynomial.X k *
            (MvPolynomial.C ((N - ∑ i, x.val i : ℕ) : ℝ) *
              F₀ ^ ((N - ∑ i, x.val i) - 1) * ∏ i, F i ^ x.val i))) =
        ∑ k : Fin n, ∑ j : Fin n, MvPolynomial.C (u j k) *
          (MvPolynomial.X k *
            (MvPolynomial.C ((N - ∑ i, x.val i : ℕ) : ℝ) *
              F₀ ^ ((N - ∑ i, x.val i) - 1) * ∏ i, F i ^ x.val i)) :=
      Finset.sum_comm
    have hsw2 :
        (∑ j : Fin n, ∑ k : Fin n, MvPolynomial.C (lam k * (1 - u j k)) *
          (MvPolynomial.X k *
            (F₀ ^ (N - ∑ i, x.val i) *
              (MvPolynomial.C (x.val j : ℝ) * F j ^ (x.val j - 1) *
                ∏ i ∈ Finset.univ.erase j, F i ^ x.val i)))) =
        ∑ k : Fin n, ∑ j : Fin n, MvPolynomial.C (lam k * (1 - u j k)) *
          (MvPolynomial.X k *
            (F₀ ^ (N - ∑ i, x.val i) *
              (MvPolynomial.C (x.val j : ℝ) * F j ^ (x.val j - 1) *
                ∏ i ∈ Finset.univ.erase j, F i ^ x.val i))) :=
      Finset.sum_comm
    rw [hsw1, hsw2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp_gen :
        MvPolynomial.pderiv k (finiteGenPoly N u x) =
          (MvPolynomial.C ((N - ∑ i, x.val i : ℕ) : ℝ) *
              F₀ ^ ((N - ∑ i, x.val i) - 1) * ∏ i, F i ^ x.val i) +
            ∑ j : Fin n, MvPolynomial.C (1 - u j k) *
              (F₀ ^ (N - ∑ i, x.val i) *
                (MvPolynomial.C (x.val j : ℝ) * F j ^ (x.val j - 1) *
                  ∏ i ∈ Finset.univ.erase j, F i ^ x.val i)) := by
      rw [hgen_F x, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, hpF₀, mul_one,
        pderiv_prod k Finset.univ (fun i ↦ F i ^ x.val i), Finset.mul_sum, natCast_eq_C_mv]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.pderiv_pow, hpF j k, natCast_eq_C_mv]
      ring
    rw [hp_gen, mul_add, Finset.mul_sum]
    have hpart1 :
        (∑ j : Fin n, MvPolynomial.C (u j k) *
          (MvPolynomial.X k *
            (MvPolynomial.C ((N - ∑ i, x.val i : ℕ) : ℝ) *
              F₀ ^ ((N - ∑ i, x.val i) - 1) * ∏ i, F i ^ x.val i))) =
        MvPolynomial.C (lam k) *
          (MvPolynomial.X k *
            (MvPolynomial.C ((N - ∑ i, x.val i : ℕ) : ℝ) *
              F₀ ^ ((N - ∑ i, x.val i) - 1) * ∏ i, F i ^ x.val i)) := by
      rw [← Finset.sum_mul, ← map_sum, hColSum k]
    have hpart2 :
        (∑ j : Fin n, MvPolynomial.C (lam k * (1 - u j k)) *
          (MvPolynomial.X k *
            (F₀ ^ (N - ∑ i, x.val i) *
              (MvPolynomial.C (x.val j : ℝ) * F j ^ (x.val j - 1) *
                ∏ i ∈ Finset.univ.erase j, F i ^ x.val i)))) =
        ∑ j : Fin n, MvPolynomial.C (lam k) *
          (MvPolynomial.X k *
            (MvPolynomial.C (1 - u j k) *
              (F₀ ^ (N - ∑ i, x.val i) *
                (MvPolynomial.C (x.val j : ℝ) * F j ^ (x.val j - 1) *
                  ∏ i ∈ Finset.univ.erase j, F i ^ x.val i)))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      ring
    rw [hpart1, hpart2, ← Finset.mul_sum, ← mul_add]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦
    p.coeff (Finsupp.equivFunOnFinite.symm m.val)) hgen_diff
  simp only [MvPolynomial.coeff_sum, coeff_X_mul_pderiv, MvPolynomial.coeff_C_mul] at hcoeff
  have hL0 :
      (∑ j : Fin n,
        ((if h : ∑ i, x.val i < N then
            MvPolynomial.C ((N : ℝ) - ∑ i, x.val i) *
              (finiteGenPoly N u x - finiteGenPoly N u (siteStepUp x j h))
          else 0) +
         (if h : 0 < x.val j then
            MvPolynomial.C (pInv j * (x.val j : ℝ)) *
              (finiteGenPoly N u x - finiteGenPoly N u (siteStepDown x j h))
          else 0)).coeff (Finsupp.equivFunOnFinite.symm m.val)) =
      (siteMultiChoose m : ℝ) *
        ∑ j : Fin n,
          ((if h : ∑ i, x.val i < N then
              ((N : ℝ) - ∑ i, x.val i) *
                (aomotoPolyFinite N u x.val m.val -
                  aomotoPolyFinite N u (siteStepUp x j h).val m.val)
            else 0) +
           (if h : 0 < x.val j then
              pInv j * (x.val j : ℝ) *
                (aomotoPolyFinite N u x.val m.val -
                  aomotoPolyFinite N u (siteStepDown x j h).val m.val)
            else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
    congr 1
    · by_cases h : ∑ i, x.val i < N
      · rw [dite_eq_left h, dite_eq_left h]
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, coeff_finiteGenPoly]
        ring
      · simp [h]
    · by_cases h : 0 < x.val j
      · rw [dite_eq_left h, dite_eq_left h]
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, coeff_finiteGenPoly]
        ring
      · simp [h]
  rw [hL0] at hcoeff
  have hR :
      (∑ k : Fin n,
        lam k * (↑((Finsupp.equivFunOnFinite.symm m.val) k) *
          (finiteGenPoly N u x).coeff (Finsupp.equivFunOnFinite.symm m.val))) =
      (siteMultiChoose m : ℝ) *
        ((∑ j, (m.val j : ℝ) * lam j) * aomotoPolyFinite N u x.val m.val) := by
    simp only [coeff_finiteGenPoly]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm_k : (Finsupp.equivFunOnFinite.symm m.val) k = m.val k := rfl
    rw [hm_k]
    ring
  rw [hR] at hcoeff
  exact mul_left_cancel₀ (siteMultiChoose_ne_zero m) hcoeff

private lemma coeff_aeval_C_mul_X {n : ℕ} (lam : Fin n → ℝ) (μ : Fin n →₀ ℕ)
    (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.aeval (fun j ↦ MvPolynomial.C (lam j) * MvPolynomial.X j) P).coeff μ =
      (∏ j, lam j ^ μ j) * P.coeff μ := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, AddMonoidAlgebra.coeff_add, hp, hq, mul_add]
  | monomial d a =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hprod :
        (d.prod fun j e ↦ (MvPolynomial.C (lam j) * MvPolynomial.X j) ^ e) =
          ∏ j : Fin n, (MvPolynomial.C (lam j) * MvPolynomial.X j) ^ d j := by
      rw [Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp [Finsupp.notMem_support_iff.1 hj]
    rw [hprod]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
    rw [prod_X_pow_eq_monomial]
    have hd : Finsupp.equivFunOnFinite.symm (⇑d) = d := by ext j; simp
    rw [hd, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = μ
    · subst h; simp [mul_comm]
    · simp [h]

theorem aomotoPolyFinite_mul_genAction {n N : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (K : Site n N → Site n N → ℝ) (y : Site n N)
    (hgen : ∑ x : Site n N, K x y • finiteGenPoly N u x =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.C (lam j) * MvPolynomial.X j)
        (finiteGenPoly N u y))
    (m : Site n N) :
    ∑ x : Site n N, K x y * aomotoPolyFinite N u x.val m.val =
      (∏ j, lam j ^ m.val j) * aomotoPolyFinite N u y.val m.val := by
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦
    p.coeff (Finsupp.equivFunOnFinite.symm m.val)) hgen
  rw [MvPolynomial.coeff_sum, coeff_aeval_C_mul_X] at hcoeff
  have hLHS :
      (∑ x : Site n N, (K x y • finiteGenPoly N u x).coeff
        (Finsupp.equivFunOnFinite.symm m.val)) =
      (siteMultiChoose m : ℝ) * ∑ x : Site n N, K x y * aomotoPolyFinite N u x.val m.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, coeff_finiteGenPoly]
    ring
  have hRHS :
      (∏ j, lam j ^ (Finsupp.equivFunOnFinite.symm m.val) j) *
          (finiteGenPoly N u y).coeff (Finsupp.equivFunOnFinite.symm m.val) =
      (siteMultiChoose m : ℝ) *
        ((∏ j, lam j ^ m.val j) * aomotoPolyFinite N u y.val m.val) := by
    simp only [coeff_finiteGenPoly]
    have hm_val : (fun j ↦ lam j ^ (Finsupp.equivFunOnFinite.symm m.val) j) =
        fun j ↦ lam j ^ m.val j := rfl
    rw [hm_val]
    ring
  rw [hLHS, hRHS] at hcoeff
  exact mul_left_cancel₀ (siteMultiChoose_ne_zero m) hcoeff

end

end

end Papers.arxiv_2502_05455
