module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuya Aokage, Eriko Shinkawa, Hiro-Fumi
   Yamada, "Skew Plücker Relations", arXiv:2504.08293 (v2), https://arxiv.org/abs/2504.08293,
   DOI: https://doi.org/10.3842/SIGMA.2025.080. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2504_08293.HookBlockDet
public import Papers.arxiv_2504_08293.HookRelations
public import Papers.arxiv_2504_08293.SkewPlucker

/-!
# Generating-Function Schur Polynomials and Differential Plücker Relations

This module formalizes Section 2 (`lines 127–207`) of K. Aokage, E. Shinkawa, and H.-F. Yamada,
*"Skew Plücker Relations"*, SIGMA 21 (2025), 080 (`arXiv:2504.08293v2`):

- Complete homogeneous polynomials $h_k(u) \in R[u_1, u_2, \dots]$ defined via the generating
  series $\exp(\sum_{j \ge 1} u_j x^j) = \sum_{k \ge 0} h_k(u) x^k$ (`uHomPoly`), together
  with $\partial_{u_n} h_k(u) = h_{k - n}(u)$ for all $n \ge 1$ and $k \in \mathbb{Z}$
  (`pderiv_uHomPoly`).
- Schur polynomials $S_L(u)$ (`schurPolyU`), skew Schur polynomials $S_{L/R}(u)$
  (`skewSchurPolyU`), hook skew Schur polynomials $S_{L / H^{a-1}_b}(u)$ (`skewSchurHookU`),
  the $m$-relative Plücker relation (`\eqref{modi-plu}`, `relativePlucker_schurU`), and the
  concrete example $K = (0, 1)$, $L = (1, 2, 3, 4, 5, 6)$ (`lines 153–157`).
- Hook-derivative formula $\partial_{u_n} S_L(u) = \sum_{a + b = n,\, a \ge 1} (-1)^b
  S_{L / H^{a-1}_b}(u)$ (`line 198`, `pderiv_schurPolyU`).
- **Theorem 2.1** (`lines 202–207`, `differentialPlucker`): for every $N \ge 0$,
  $$\sum_{i = 0}^{n} (-1)^i \sum_{\alpha + \beta = N}
    \partial_{u_\alpha} S_{k_0 \dots k_{n-2} \ell_i}(u) \cdot
    \partial_{u_\beta} S_{\ell_0 \dots \widehat{\ell_i} \dots \ell_n}(u) = 0.$$
-/

@[expose] public section

namespace Papers.arxiv_2504_08293

open scoped BigOperators
open MvPolynomial

section CompleteHomogeneous

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Single-variable exponential series $\exp(u_j x^j)$ for $j \ge 1$ (and $1$ for $j = 0$)
in `PowerSeries (MvPolynomial ℕ R)`. -/
noncomputable def expSingleU (j : ℕ) : PowerSeries (MvPolynomial ℕ R) :=
  if j = 0 then 1
  else
    PowerSeries.mk fun d ↦
      if j ∣ d then
        algebraMap ℚ (MvPolynomial ℕ R) (((d / j).factorial : ℚ)⁻¹) * (X j) ^ (d / j)
      else 0

/-- Defining equation for `expSingleU`. -/
theorem expSingleU_def (j : ℕ) :
    expSingleU R j =
      if j = 0 then 1
      else
        PowerSeries.mk fun d ↦
          if j ∣ d then
            algebraMap ℚ (MvPolynomial ℕ R) (((d / j).factorial : ℚ)⁻¹) * (X j) ^ (d / j)
          else 0 := rfl

/-- Truncated exponential product $\prod_{j = 1}^{M} \exp(u_j x^j)$ in
`PowerSeries (MvPolynomial ℕ R)`. -/
noncomputable def expProdU (M : ℕ) : PowerSeries (MvPolynomial ℕ R) :=
  ∏ j ∈ Finset.Icc 1 M, expSingleU R j

/-- Defining equation for `expProdU`. -/
theorem expProdU_def (M : ℕ) :
    expProdU R M = ∏ j ∈ Finset.Icc 1 M, expSingleU R j := rfl

/-- Complete homogeneous polynomial $h_k(u) \in R[u_1, u_2, \dots]$ defined for $k \in \mathbb{Z}$
as the coefficient of $x^k$ in $\exp(\sum_{j \ge 1} u_j x^j)$ for $k \ge 0$, and $0$ for $k < 0$. -/
noncomputable def uHomPoly : ℤ → MvPolynomial ℕ R
  | (k : ℕ) => PowerSeries.coeff k (expProdU R k)
  | Int.negSucc _ => 0

theorem uHomPoly_neg {k : ℤ} (hk : k < 0) : uHomPoly R k = 0 := by
  cases k with
  | ofNat n => exact absurd hk (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc n => rfl

@[simp]
theorem uHomPoly_ofNat (k : ℕ) :
    uHomPoly R (k : ℤ) = PowerSeries.coeff k (expProdU R k) := rfl

@[simp]
theorem uHomPoly_zero : uHomPoly R 0 = 1 := by
  change PowerSeries.coeff 0 (expProdU R 0) = 1
  simp [expProdU]

theorem coeff_expSingleU_zero (j : ℕ) :
    PowerSeries.coeff 0 (expSingleU R j) = 1 := by
  by_cases hj : j = 0 <;> simp [expSingleU, hj]

theorem coeff_expSingleU_eq_zero_of_lt {j d : ℕ} (hj : j ≠ 0) (hd0 : 0 < d) (hdj : d < j) :
    PowerSeries.coeff d (expSingleU R j) = 0 := by
  simp only [expSingleU, hj, ↓reduceIte, PowerSeries.coeff_mk]
  rw [ite_eq_right]
  intro hdvd
  exact absurd (Nat.le_of_dvd hd0 hdvd) (not_le_of_gt hdj)

theorem coeff_expProdU_stabilize {M₁ M₂ d : ℕ} (hM₁ : d ≤ M₁) (hM₁₂ : M₁ ≤ M₂) :
    PowerSeries.coeff d (expProdU R M₂) = PowerSeries.coeff d (expProdU R M₁) := by
  induction M₂, hM₁₂ using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [expProdU, hsub, Finset.prod_insert hnotmem, ← expProdU,
      PowerSeries.coeff_mul, Finset.sum_eq_single (0, d)]
    · rw [coeff_expSingleU_zero, one_mul, ih]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      change a + b = d at hab
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab
        exact absurd (Prod.ext (rfl : (0 : ℕ) = 0) (hab : b = d)) hne
      · have ham : a < m + 1 := by omega
        rw [coeff_expSingleU_eq_zero_of_lt R (by omega) (by omega) ham, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hnot

theorem uHomPoly_ofNat_eq_coeff_expProdU {k M : ℕ} (hkM : k ≤ M) :
    uHomPoly R (k : ℤ) = PowerSeries.coeff k (expProdU R M) := by
  rw [uHomPoly_ofNat, coeff_expProdU_stabilize R le_rfl hkM]

theorem pderiv_coeff_expSingleU_of_ne {n j d : ℕ} (hnj : n ≠ j) :
    pderiv n (PowerSeries.coeff d (expSingleU R j)) = 0 := by
  by_cases hj : j = 0
  · by_cases hd0 : d = 0 <;> simp [expSingleU, hj, hd0]
  · simp only [expSingleU, hj, ↓reduceIte, PowerSeries.coeff_mk]
    split_ifs with hdvd
    · rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ℕ R), ← C_eq_algebraMap,
        pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hnj.symm, mul_zero, mul_zero]
    · exact Derivation.map_zero (pderiv n)

theorem pderiv_coeff_expSingleU_self {n d : ℕ} (hn : 1 ≤ n) :
    pderiv n (PowerSeries.coeff d (expSingleU R n)) =
      if n ≤ d then PowerSeries.coeff (d - n) (expSingleU R n) else 0 := by
  have hn0 : n ≠ 0 := by omega
  simp only [expSingleU, hn0, ↓reduceIte, PowerSeries.coeff_mk]
  by_cases hnd : n ≤ d
  · simp only [hnd, ↓reduceIte]
    by_cases hdvd : n ∣ d
    · have hdvd' : n ∣ d - n := Nat.dvd_sub hdvd dvd_rfl
      simp only [hdvd, hdvd', ↓reduceIte]
      obtain ⟨r, rfl⟩ := hdvd
      rcases r with _ | r'
      · omega
      · have hq1 : n * (r' + 1) / n = r' + 1 := Nat.mul_div_right _ (by omega)
        have hsub_n : n * (r' + 1) - n = n * r' := by
          have hm : n * (r' + 1) = n * r' + n := by ring
          rw [hm, Nat.add_sub_cancel]
        have hq2 : (n * (r' + 1) - n) / n = r' := by
          rw [hsub_n, Nat.mul_div_right _ (by omega)]
        rw [hq1, hq2, IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ℕ R),
          ← C_eq_algebraMap, pderiv_C_mul, pderiv_pow, pderiv_X_self,
          mul_one, Nat.add_sub_cancel]
        have hfac : ((r' + 1).factorial : ℚ)⁻¹ * ((r' + 1 : ℕ) : ℚ) = (r'.factorial : ℚ)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((r' + 1 : ℕ) : ℚ)⁻¹, mul_assoc,
            inv_mul_cancel₀ (by positivity : ((r' + 1 : ℕ) : ℚ) ≠ 0), mul_one]
        calc
          C (algebraMap ℚ R (((r' + 1).factorial : ℚ)⁻¹)) *
              (((r' + 1 : ℕ) : MvPolynomial ℕ R) * X n ^ r') =
            (C (algebraMap ℚ R (((r' + 1).factorial : ℚ)⁻¹)) *
              C (algebraMap ℚ R ((r' + 1 : ℕ) : ℚ))) * X n ^ r' := by
              rw [map_natCast, C_eq_algebraMap, map_natCast, mul_assoc]
          _ = algebraMap ℚ (MvPolynomial ℕ R) ((r'.factorial : ℚ)⁻¹) * X n ^ r' := by
              rw [← C_mul, ← map_mul, hfac, C_eq_algebraMap,
                ← IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ℕ R)]
    · have hdvd' : ¬ n ∣ d - n := fun h ↦ hdvd ((Nat.dvd_sub_iff_left hnd dvd_rfl).mp h)
      simp only [hdvd, hdvd', ↓reduceIte, Derivation.map_zero (pderiv n)]
  · simp only [hnd, ↓reduceIte]
    split_ifs with hdvd
    · obtain ⟨r, rfl⟩ := hdvd
      rcases r with _ | r'
      · simp
      · have hle : n ≤ n * (r' + 1) := Nat.le_mul_of_pos_right n (by omega)
        omega
    · exact Derivation.map_zero (pderiv n)

omit [Algebra ℚ R] in
theorem pderiv_coeff_prod_powerSeries {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries (MvPolynomial ℕ R)) (n d : ℕ) :
    pderiv n (PowerSeries.coeff d (∏ i ∈ s, f i)) =
      ∑ i ∈ s, PowerSeries.coeff d
        ((PowerSeries.mk fun k ↦ pderiv n (PowerSeries.coeff k (f i))) *
          ∏ j ∈ s.erase i, f j) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    by_cases hd0 : d = 0 <;> simp [hd0]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul, map_sum, Finset.sum_insert ha,
      Finset.erase_insert ha]
    conv_rhs =>
      arg 1
      rw [PowerSeries.coeff_mul]
    have hsplit : ∑ x ∈ Finset.antidiagonal d,
        pderiv n (PowerSeries.coeff x.1 (f a) * PowerSeries.coeff x.2 (∏ j ∈ s, f j)) =
      (∑ x ∈ Finset.antidiagonal d,
        pderiv n (PowerSeries.coeff x.1 (f a)) * PowerSeries.coeff x.2 (∏ j ∈ s, f j)) +
      (∑ x ∈ Finset.antidiagonal d,
        PowerSeries.coeff x.1 (f a) * pderiv n (PowerSeries.coeff x.2 (∏ j ∈ s, f j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ pderiv_mul
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ by simp
    · simp_rw [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have herase : (insert a s).erase i = insert a (s.erase i) :=
        Finset.erase_insert_of_ne hne
      rw [herase, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)),
        ← mul_assoc, mul_comm _ (f a), mul_assoc, PowerSeries.coeff_mul]

theorem pderiv_coeff_expProdU {n M d : ℕ} (hn : 1 ≤ n) (hnM : n ≤ M) :
    pderiv n (PowerSeries.coeff d (expProdU R M)) =
      if n ≤ d then PowerSeries.coeff (d - n) (expProdU R M) else 0 := by
  rw [expProdU, pderiv_coeff_prod_powerSeries,
    Finset.sum_eq_single n]
  · have hder : (PowerSeries.mk fun k ↦ pderiv n (PowerSeries.coeff k (expSingleU R n))) =
        PowerSeries.X ^ n * expSingleU R n := by
      ext k
      simp only [PowerSeries.coeff_mk]
      rw [pderiv_coeff_expSingleU_self R hn, PowerSeries.coeff_X_pow_mul']
    have hmul : (PowerSeries.X ^ n * expSingleU R n) *
        ∏ j ∈ (Finset.Icc 1 M).erase n, expSingleU R j =
        PowerSeries.X ^ n * expProdU R M := by
      rw [mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨hn, hnM⟩), expProdU]
    rw [hder, hmul, PowerSeries.coeff_X_pow_mul', expProdU]
  · intro i _ hne
    have h0 : (PowerSeries.mk fun k ↦ pderiv n (PowerSeries.coeff k (expSingleU R i))) = 0 := by
      ext k
      simp only [PowerSeries.coeff_mk, map_zero]
      rw [pderiv_coeff_expSingleU_of_ne R hne.symm]
    rw [h0, zero_mul, map_zero]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hn, hnM⟩) hnot

/-- Fundamental differentiation formula for complete homogeneous polynomials $h_k(u)$:
for every $n \ge 1$ and $k \in \mathbb{Z}$, $\partial_{u_n} h_k(u) = h_{k - n}(u)$. -/
theorem pderiv_uHomPoly {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    pderiv n (uHomPoly R k) = uHomPoly R (k - n) := by
  cases k with
  | negSucc m =>
    rw [uHomPoly_neg R (Int.negSucc_lt_zero m), Derivation.map_zero (pderiv n),
      uHomPoly_neg R (by omega)]
  | ofNat m =>
    change pderiv n (PowerSeries.coeff m (expProdU R m)) = uHomPoly R ((m : ℤ) - (n : ℤ))
    have hmM : m ≤ m + n := Nat.le_add_right m n
    rw [← coeff_expProdU_stabilize R (le_refl m) hmM,
      pderiv_coeff_expProdU R hn (by omega)]
    by_cases hnm : n ≤ m
    · simp only [hnm, ↓reduceIte]
      have hsub : ((m : ℤ) - (n : ℤ)) = ((m - n : ℕ) : ℤ) := by omega
      rw [hsub, uHomPoly_ofNat_eq_coeff_expProdU R (by omega : m - n ≤ m + n)]
    · simp only [hnm, ↓reduceIte]
      have hlt : (m : ℤ) - (n : ℤ) < 0 := by omega
      exact (uHomPoly_neg R hlt).symm

end CompleteHomogeneous

section SchurPolyU

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Schur polynomial $S_L(u)$ labeled by $L = (\ell_0, \dots, \ell_{N-1})$ (`Section 2`). -/
noncomputable def schurPolyU {N : ℕ} (L : Fin N → ℕ) : MvPolynomial ℕ R :=
  seqSkewDet (uHomPoly R) L Fin.elim0

/-- Defining equation for `schurPolyU`. -/
theorem schurPolyU_def {N : ℕ} (L : Fin N → ℕ) :
    schurPolyU R L = seqSkewDet (uHomPoly R) L Fin.elim0 := rfl

/-- Skew Schur polynomial $S_{L/R}(u) = \det(h_{\ell_i - r_j}(u))_{0 \le i, j < N}$
(`Section 2`, `line 161`). -/
noncomputable def skewSchurPolyU {N : ℕ} (L Rseq : Fin N → ℕ) : MvPolynomial ℕ R :=
  seqSkewDet (uHomPoly R) L Rseq

/-- Defining equation for `skewSchurPolyU`. -/
theorem skewSchurPolyU_def {N : ℕ} (L Rseq : Fin N → ℕ) :
    skewSchurPolyU R L Rseq = seqSkewDet (uHomPoly R) L Rseq := rfl

/-- Hook skew Schur polynomial $S_{L / H^{a-1}_b}(u)$ (`Section 3`, `line 213`). -/
noncomputable def skewSchurHookU {N : ℕ} (L : Fin N → ℕ) (a b : ℕ) : MvPolynomial ℕ R :=
  seqSkewHook (uHomPoly R) L a b

/-- Defining equation for `skewSchurHookU`. -/
theorem skewSchurHookU_def {N : ℕ} (L : Fin N → ℕ) (a b : ℕ) :
    skewSchurHookU R L a b = seqSkewHook (uHomPoly R) L a b := rfl

@[simp]
theorem skewSchurHookU_zero_left {N : ℕ} (L : Fin N → ℕ) (b : ℕ) :
    skewSchurHookU R L 0 b = schurPolyU R L := by
  simp [skewSchurHookU, seqSkewHook_def, schurPolyU]

theorem skewSchurPolyU_eq_det {N : ℕ} (L c : Fin N → ℕ) :
    skewSchurPolyU R L c =
      (Matrix.of fun i j : Fin N ↦ uHomPoly R ((L i : ℤ) - (c j : ℤ))).det :=
  seqSkewDet_eq_det (uHomPoly R) L c

theorem schurPolyU_eq_skewSchurPolyU_hookColSeq {N : ℕ} (L : Fin N → ℕ) :
    schurPolyU R L = skewSchurPolyU R L (hookColSeq N 0 0) := by
  rw [schurPolyU, skewSchurPolyU, seqSkewDet_elim0_right, seqSkewDet_eq_det]
  simp

/-- The $m$-relative Plücker relation (`\eqref{modi-plu}`, `lines 135–136`) for Schur
polynomials $S_L(u)$. -/
theorem relativePlucker_schurU {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) :
    ∑ i : Fin (n + m + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
      schurPolyU R (Fin.snoc K (L i)) * schurPolyU R (L ∘ i.succAbove) = 0 := by
  have h0 := xiHookSum_zero_zero (uHomPoly R) hn K L
  simpa only [xiHookSum_def, seqSkewHook_def, ↓reduceIte, schurPolyU, Units.smul_def,
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc] using h0

/-- Concrete $2$-relative Plücker relation for $K = (0, 1)$, $L = (1, 2, 3, 4, 5, 6)$
(`Section 2`, `lines 153–157`). -/
theorem relativePlucker_schurU_example :
    schurPolyU R ![0, 1, 1] * schurPolyU R ![2, 3, 4, 5, 6] -
      schurPolyU R ![0, 1, 2] * schurPolyU R ![1, 3, 4, 5, 6] +
      schurPolyU R ![0, 1, 3] * schurPolyU R ![1, 2, 4, 5, 6] -
      schurPolyU R ![0, 1, 4] * schurPolyU R ![1, 2, 3, 5, 6] +
      schurPolyU R ![0, 1, 5] * schurPolyU R ![1, 2, 3, 4, 6] -
      schurPolyU R ![0, 1, 6] * schurPolyU R ![1, 2, 3, 4, 5] = 0 := by
  have h := relativePlucker_schurU R (n := 3) (m := 2) (by omega)
    (![0, 1] : Fin 2 → ℕ) (![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ)
  rw [Fin.sum_univ_six] at h
  have hs0 : Fin.snoc (![0, 1] : Fin 2 → ℕ) ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) 0) = ![0, 1, 1] := by
    ext i; fin_cases i <;> rfl
  have hs1 : Fin.snoc (![0, 1] : Fin 2 → ℕ) ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) 1) = ![0, 1, 2] := by
    ext i; fin_cases i <;> rfl
  have hs2 : Fin.snoc (![0, 1] : Fin 2 → ℕ) ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) 2) = ![0, 1, 3] := by
    ext i; fin_cases i <;> rfl
  have hs3 : Fin.snoc (![0, 1] : Fin 2 → ℕ) ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) 3) = ![0, 1, 4] := by
    ext i; fin_cases i <;> rfl
  have hs4 : Fin.snoc (![0, 1] : Fin 2 → ℕ) ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) 4) = ![0, 1, 5] := by
    ext i; fin_cases i <;> rfl
  have hs5 : Fin.snoc (![0, 1] : Fin 2 → ℕ) ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) 5) = ![0, 1, 6] := by
    ext i; fin_cases i <;> rfl
  have hd0 : ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) ∘ (0 : Fin 6).succAbove) = ![2, 3, 4, 5, 6] := by
    ext i; fin_cases i <;> rfl
  have hd1 : ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) ∘ (1 : Fin 6).succAbove) = ![1, 3, 4, 5, 6] := by
    ext i; fin_cases i <;> rfl
  have hd2 : ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) ∘ (2 : Fin 6).succAbove) = ![1, 2, 4, 5, 6] := by
    ext i; fin_cases i <;> rfl
  have hd3 : ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) ∘ (3 : Fin 6).succAbove) = ![1, 2, 3, 5, 6] := by
    ext i; fin_cases i <;> rfl
  have hd4 : ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) ∘ (4 : Fin 6).succAbove) = ![1, 2, 3, 4, 6] := by
    ext i; fin_cases i <;> rfl
  have hd5 : ((![1, 2, 3, 4, 5, 6] : Fin 6 → ℕ) ∘ (5 : Fin 6).succAbove) = ![1, 2, 3, 4, 5] := by
    ext i; fin_cases i <;> rfl
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hd0, hd1, hd2, hd3, hd4, hd5] at h
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ] at h
  norm_num at h
  linear_combination h

end SchurPolyU

section FinProd

variable (R : Type*) [CommRing R]

/-- Partial derivative of a product over `Fin N`. -/
theorem pderiv_fin_prod {N : ℕ} (n : ℕ) (f : Fin N → MvPolynomial ℕ R) :
    pderiv n (∏ i : Fin N, f i) =
      ∑ q : Fin N, (pderiv n (f q) * ∏ i ∈ Finset.univ.erase q, f i) := by
  have hgen : ∀ (s : Finset (Fin N)),
      pderiv n (∏ i ∈ s, f i) = ∑ q ∈ s, (pderiv n (f q) * ∏ i ∈ s.erase q, f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha,
        Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : a ≠ q := fun h ↦ ha (h ▸ hq)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
      ring
  exact hgen Finset.univ

end FinProd

section HookDeriv

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Column-wise Leibniz rule for differentiating `skewSchurPolyU R L c` with respect to $u_n$
($n \ge 1$): differentiating shifts each column index $c(q)$ to $c(q) + n$. -/
theorem pderiv_skewSchurPolyU {N n : ℕ} (hn : 1 ≤ n) (L c : Fin N → ℕ) :
    pderiv n (skewSchurPolyU R L c) =
      ∑ q : Fin N, skewSchurPolyU R L (Function.update c q (c q + n)) := by
  rw [skewSchurPolyU_eq_det, Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial ℕ R),
    pderiv_C_mul, pderiv_fin_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [skewSchurPolyU_eq_det, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial ℕ R)]
  congr 1
  simp only [Matrix.of_apply]
  have hcol : pderiv n (uHomPoly R ((L (σ q) : ℤ) - (c q : ℤ))) =
      uHomPoly R ((L (σ q) : ℤ) - ((Function.update c q (c q + n) q : ℕ) : ℤ)) := by
    rw [pderiv_uHomPoly R hn, Function.update_self]
    congr 1; omega
  have hrest :
      (∏ i ∈ Finset.univ.erase q, uHomPoly R ((L (σ i) : ℤ) - (c i : ℤ))) =
      ∏ i ∈ Finset.univ.erase q,
        uHomPoly R ((L (σ i) : ℤ) - ((Function.update c q (c q + n) i : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hcol, hrest, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]

/-- Hook-derivative formula (`Section 2`, `line 198`): for every $n \ge 1$ and sequence
$L : \mathrm{Fin} N \to \mathbb{N}$,
$$\partial_{u_n} S_L(u) = \sum_{\substack{a + b = n \\ a \ge 1}} (-1)^b S_{L / H^{a-1}_b}(u).$$ -/
theorem pderiv_schurPolyU {N n : ℕ} (hn : 1 ≤ n) (L : Fin N → ℕ) :
    pderiv n (schurPolyU R L) =
      ∑ ab ∈ (Finset.Icc 1 n).image (fun a ↦ (a, n - a)),
        (-1 : MvPolynomial ℕ R) ^ ab.2 * skewSchurHookU R L ab.1 ab.2 := by
  rw [schurPolyU_eq_skewSchurPolyU_hookColSeq, pderiv_skewSchurPolyU R hn]
  have hbij : ∑ ab ∈ (Finset.Icc 1 n).image (fun a ↦ (a, n - a)),
        (-1 : MvPolynomial ℕ R) ^ ab.2 * skewSchurHookU R L ab.1 ab.2 =
      ∑ q : Fin N,
        skewSchurPolyU R L (Function.update (hookColSeq N 0 0) q (hookColSeq N 0 0 q + n)) := by
    refine Finset.sum_bij_ne_zero
      (fun ab hab hne ↦
        have h : ab.2 < N := by
          obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hab
          rw [Finset.mem_Icc] at ha
          have ha1 : 1 ≤ ab.1 := by
            have haeq : ab.1 = a := (Prod.mk.inj heq).1.symm
            omega
          by_contra hle
          push Not at hle
          rw [skewSchurHookU,
            seqSkewHook_eq_zero_of_le (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) L ha1 hle,
            mul_zero] at hne
          exact hne rfl
        (⟨N - 1 - ab.2, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro ab _ _; exact Finset.mem_univ _
    · intro ab₁ hab₁ hne₁ ab₂ hab₂ hne₂ heq
      rw [Finset.mem_image] at hab₁ hab₂
      rcases hab₁ with ⟨a₁, ha₁, rfl⟩
      rcases hab₂ with ⟨a₂, ha₂, rfl⟩
      rw [Finset.mem_Icc] at ha₁ ha₂
      have hb₁ : n - a₁ < N := by
        by_contra hle; push Not at hle
        rw [skewSchurHookU,
          seqSkewHook_eq_zero_of_le (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) L ha₁.1 hle,
          mul_zero] at hne₁
        exact hne₁ rfl
      have hb₂ : n - a₂ < N := by
        by_contra hle; push Not at hle
        rw [skewSchurHookU,
          seqSkewHook_eq_zero_of_le (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) L ha₂.1 hle,
          mul_zero] at hne₂
        exact hne₂ rfl
      have hv := congrArg Fin.val heq
      simp only at hv
      have hb : n - a₁ = n - a₂ := by omega
      ext <;> dsimp <;> omega
    · intro q _ hnz
      rcases N with _ | N'
      · exact Fin.elim0 q
      rw [hookColSeq_zero_left] at hnz
      have hgeN : N' + 1 ≤ (q : ℕ) + n := by
        by_contra hlt
        push Not at hlt
        have heq_col :
            Function.update (Fin.val : Fin (N' + 1) → ℕ) q ((q : ℕ) + n)
              ⟨(q : ℕ) + n, hlt⟩ =
            Function.update (Fin.val : Fin (N' + 1) → ℕ) q ((q : ℕ) + n) q := by
          rw [Function.update_self, Function.update_of_ne]
          intro hval; have := congrArg Fin.val hval; dsimp at this; omega
        have hdet0 :
            skewSchurPolyU R L
              (Function.update (Fin.val : Fin (N' + 1) → ℕ) q ((q : ℕ) + n)) = 0 := by
          rw [skewSchurPolyU_eq_det]
          exact Matrix.det_zero_of_column_eq (i := ⟨(q : ℕ) + n, hlt⟩) (j := q)
            (fun hval ↦ by have := congrArg Fin.val hval; dsimp at this; omega)
            (fun i ↦ by simp [Matrix.of_apply, heq_col])
        exact hnz hdet0
      let b : ℕ := N' - (q : ℕ)
      let a : ℕ := n - b
      refine ⟨(a, b),
        Finset.mem_image.mpr
          ⟨a, Finset.mem_Icc.mpr ⟨by dsimp [a, b]; omega, by dsimp [a, b]; omega⟩,
            Prod.ext rfl (by dsimp [a, b]; omega)⟩,
        ?_, ?_⟩
      · intro h0
        have hbN : b ≤ N' := by dsimp [b]; omega
        have ha1 : 1 ≤ a := by dsimp [a, b]; omega
        have hval_eq : (-1 : MvPolynomial ℕ R) ^ b * skewSchurHookU R L a b =
            skewSchurPolyU R L
              (Function.update (Fin.val : Fin (N' + 1) → ℕ) q ((q : ℕ) + n)) := by
          have hseq : hookColSeq (N' + 1) a b =
              (Function.update (Fin.val : Fin (N' + 1) → ℕ) q ((q : ℕ) + n)) ∘
                Fin.cycleIcc q (Fin.last N') := by
            ext j
            have hj_le : (j : ℕ) ≤ N' := Nat.lt_succ_iff.mp j.isLt
            simp only [Function.comp_apply]
            rcases lt_trichotomy j q with hlt | rfl | hgt
            · rw [Fin.cycleIcc_of_lt hlt, Function.update_of_ne (Fin.ne_of_lt hlt),
                hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
              simp only [Fin.lt_def] at hlt
              rw [ite_eq_left (by dsimp [b]; omega)]
            · by_cases hlast : j = Fin.last N'
              · rw [hlast, Fin.cycleIcc_of_last (Fin.le_last (Fin.last N')),
                  Function.update_self, hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
                have hv : (j : ℕ) = N' := congrArg Fin.val hlast
                simp only [Fin.val_last]
                rw [ite_eq_right (by dsimp [b]; omega), ite_eq_right (by omega)]
                dsimp [a, b]; omega
              · have hlt_last : j < Fin.last N' := lt_of_le_of_ne (Fin.le_last j) hlast
                have hj1 : ((j + 1 : Fin (N' + 1)) : ℕ) = (j : ℕ) + 1 :=
                  Fin.val_add_one_of_lt hlt_last
                rw [Fin.cycleIcc_of_ge_of_lt le_rfl hlt_last,
                  Function.update_of_ne
                    (by intro h; have := congrArg Fin.val h; rw [hj1] at this; simp at this),
                  hookColSeq_apply, ite_eq_right (by omega : a ≠ 0),
                  ite_eq_right (by dsimp [b]; omega),
                  ite_eq_left (by simp only [Fin.lt_def, Fin.val_last] at hlt_last; omega)]
                rw [hj1]
            · rcases lt_trichotomy j (Fin.last N') with hlt_last | rfl | hgt_last
              · have hj1 : ((j + 1 : Fin (N' + 1)) : ℕ) = (j : ℕ) + 1 :=
                  Fin.val_add_one_of_lt hlt_last
                rw [Fin.cycleIcc_of_ge_of_lt (le_of_lt hgt) hlt_last,
                  Function.update_of_ne
                    (by intro h; have := congrArg Fin.val h; rw [hj1] at this; omega),
                  hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
                simp only [Fin.lt_def, Fin.val_last] at hgt hlt_last
                rw [ite_eq_right (by dsimp [b]; omega), ite_eq_left (by omega), hj1]
              · rw [Fin.cycleIcc_of_last (Fin.le_last q), Function.update_self,
                  hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
                simp only [Fin.lt_def, Fin.val_last] at hgt ⊢
                rw [ite_eq_right (by dsimp [b]; omega), ite_eq_right (by omega)]
                dsimp [a, b]; omega
              · exact absurd hgt_last (not_lt.mpr (Fin.le_last j))
          rw [skewSchurHookU,
            seqSkewHook_eq_seqSkewDet_hookColSeq (uHomPoly R) L (Or.inr (by omega)),
            skewSchurPolyU, hseq]
          have hperm := seqSkewDet_comp_perm_both (uHomPoly R) L
            (Function.update (Fin.val : Fin (N' + 1) → ℕ) q ((q : ℕ) + n))
            (Equiv.refl _) (Fin.cycleIcc q (Fin.last N'))
          simp only [Equiv.coe_refl, Function.comp_id, Equiv.Perm.sign_refl,
            Fin.sign_cycleIcc_of_le (Fin.le_last q), Units.val_one,
            Units.val_pow_eq_pow_val, Units.val_neg, Int.cast_one, Int.cast_pow,
            Int.cast_neg, one_mul] at hperm
          rw [hperm]
          simp only [Fin.val_last]
          dsimp [b]
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
          norm_num
        rw [hval_eq] at h0
        exact hnz h0
      · ext; dsimp [b]; omega
    · intro ab hab hnz
      rw [Finset.mem_image] at hab
      rcases hab with ⟨a, ha, rfl⟩
      simp only at hnz ⊢
      rw [Finset.mem_Icc] at ha
      have hbN : n - a < N := by
        by_contra hle
        push Not at hle
        rw [skewSchurHookU,
          seqSkewHook_eq_zero_of_le (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) L ha.1 hle,
          mul_zero] at hnz
        exact hnz rfl
      rcases N with _ | N'
      · omega
      let q : Fin (N' + 1) := ⟨N' - (n - a), by omega⟩
      have hseq : hookColSeq (N' + 1) a (n - a) =
          (Function.update (hookColSeq (N' + 1) 0 0) q
            (hookColSeq (N' + 1) 0 0 q + n)) ∘ Fin.cycleIcc q (Fin.last N') := by
        ext j
        have hj_le : (j : ℕ) ≤ N' := Nat.lt_succ_iff.mp j.isLt
        rw [hookColSeq_zero_left]
        simp only [Function.comp_apply]
        rcases lt_trichotomy j q with hlt | rfl | hgt
        · rw [Fin.cycleIcc_of_lt hlt, Function.update_of_ne (Fin.ne_of_lt hlt),
            hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
          simp only [Fin.lt_def, q] at hlt
          rw [ite_eq_left (by omega)]
        · by_cases hlast : q = Fin.last N'
          · rw [hlast, Fin.cycleIcc_of_last (Fin.le_last (Fin.last N')),
              Function.update_self, hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
            have hv : (q : ℕ) = N' := congrArg Fin.val hlast
            simp only [Fin.val_last, q] at hv ⊢
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            dsimp [q]; omega
          · have hlt_last : q < Fin.last N' := lt_of_le_of_ne (Fin.le_last q) hlast
            have hq1 : ((q + 1 : Fin (N' + 1)) : ℕ) = (q : ℕ) + 1 :=
              Fin.val_add_one_of_lt hlt_last
            rw [Fin.cycleIcc_of_ge_of_lt le_rfl hlt_last,
              Function.update_of_ne
                (by intro h; have := congrArg Fin.val h; rw [hq1] at this; omega),
              hookColSeq_apply, ite_eq_right (by omega : a ≠ 0),
              ite_eq_right (by dsimp [q]; omega),
              ite_eq_left (by simp only [Fin.lt_def, Fin.val_last] at hlt_last; omega)]
            rw [hq1]
        · rcases lt_trichotomy j (Fin.last N') with hlt_last | rfl | hgt_last
          · have hj1 : ((j + 1 : Fin (N' + 1)) : ℕ) = (j : ℕ) + 1 :=
              Fin.val_add_one_of_lt hlt_last
            rw [Fin.cycleIcc_of_ge_of_lt (le_of_lt hgt) hlt_last,
              Function.update_of_ne
                (by intro h; have := congrArg Fin.val h; rw [hj1] at this; omega),
              hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
            simp only [Fin.lt_def, Fin.val_last, q] at hgt hlt_last
            rw [ite_eq_right (by omega), ite_eq_left (by omega), hj1]
          · rw [Fin.cycleIcc_of_last (Fin.le_last q), Function.update_self,
              hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]
            simp only [Fin.lt_def, Fin.val_last, q] at hgt ⊢
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            dsimp [q]; omega
          · exact absurd hgt_last (not_lt.mpr (Fin.le_last j))
      have hval_eq : (-1 : MvPolynomial ℕ R) ^ (n - a) * skewSchurHookU R L a (n - a) =
          skewSchurPolyU R L
            (Function.update (hookColSeq (N' + 1) 0 0) q (hookColSeq (N' + 1) 0 0 q + n)) := by
        unfold skewSchurHookU
        rw [seqSkewHook_eq_seqSkewDet_hookColSeq (uHomPoly R) L (Or.inr (by omega)),
          skewSchurPolyU, hseq]
        have hperm := seqSkewDet_comp_perm_both (uHomPoly R) L
          (Function.update (hookColSeq (N' + 1) 0 0) q (hookColSeq (N' + 1) 0 0 q + n))
          (Equiv.refl _) (Fin.cycleIcc q (Fin.last N'))
        simp only [Equiv.coe_refl, Function.comp_id, Equiv.Perm.sign_refl,
          Fin.sign_cycleIcc_of_le (Fin.le_last q), Units.val_one,
          Units.val_pow_eq_pow_val, Units.val_neg, Int.cast_one, Int.cast_pow,
          Int.cast_neg, one_mul] at hperm
        rw [hperm]
        simp only [Fin.val_last]
        dsimp [q]
        rw [← mul_assoc, ← pow_add,
          show n - a + (N' - (N' - (n - a))) = 2 * (n - a) by omega, pow_mul]
        norm_num
      exact hval_eq
  exact hbij.symm

end HookDeriv

section Theorem21

variable (R : Type*) [CommRing R]

/-- Differential operator $\partial_{u_\alpha}$ for $\alpha \ge 0$, with
$\partial_{u_0} = \mathrm{id}$ (`Section 2`, `lines 204–206`). -/
noncomputable def uDeriv (α : ℕ) : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  if α = 0 then LinearMap.id else (pderiv α).toLinearMap

@[simp]
theorem uDeriv_zero : uDeriv R 0 = LinearMap.id := by
  simp [uDeriv]

theorem uDeriv_of_pos {α : ℕ} (hα : 1 ≤ α) : uDeriv R α = (pderiv α).toLinearMap := by
  simp [uDeriv, show α ≠ 0 by omega]

theorem hookPairsOfSize_succ (n : ℕ) :
    hookPairsOfSize (n + 1) = (Finset.Icc 1 (n + 1)).image (fun a ↦ (a, n + 1 - a)) := by
  ext ⟨a, b⟩
  simp only [mem_hookPairsOfSize, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨hsum, hhp⟩
    rcases hhp with ⟨h1, h2⟩ | ha
    · omega
    · exact ⟨a, ⟨ha, by omega⟩, rfl, by omega⟩
  · rintro ⟨a', ⟨ha1, ha2⟩, rfl, rfl⟩
    exact ⟨by omega, Or.inr ha1⟩

theorem uDeriv_schurPolyU_eq_sum_hook [Algebra ℚ R] {N : ℕ} (L : Fin N → ℕ) (α : ℕ) :
    uDeriv R α (schurPolyU R L) =
      ∑ ab ∈ hookPairsOfSize α,
        (-1 : MvPolynomial ℕ R) ^ ab.2 * skewSchurHookU R L ab.1 ab.2 := by
  rcases α with _ | α'
  · have h0 : hookPairsOfSize 0 = {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [mem_hookPairsOfSize, isHookPair_def, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [h0, Finset.sum_singleton, uDeriv_zero, LinearMap.id_apply]
    simp
  · rw [uDeriv_of_pos R (by omega), Derivation.coeFn_coe, pderiv_schurPolyU R (by omega),
      hookPairsOfSize_succ]

/-- Signed `m = 0` hook-pair bilinear identity:
$4 \sum_{x \in X} (-1)^{b + d} \xi(H^{a-1}_b, H^{c-1}_d) = 0$. -/
theorem skewPlucker_four_mul_signed_m_zero {S : Type*} [CommRing S] (h : ℤ → S)
    (hneg : ∀ k : ℤ, k < 0 → h k = 0) {n : ℕ} (hn : 1 ≤ n)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + 1) → ℕ) (N : ℕ) :
    (4 : S) * ∑ x ∈ hookPairsBiSum N,
      (-1 : S) ^ (x.1.2 + x.2.2) *
        xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
  let S0 := (hookPairsBiSum N).filter (fun x ↦ x.1.1 = 0 ∨ x.2.1 = 0)
  let S1 := (hookPairsBiSum N).filter (fun x ↦ ¬ (x.1.1 = 0 ∨ x.2.1 = 0))
  have hsplit : ∑ x ∈ hookPairsBiSum N,
      (-1 : S) ^ (x.1.2 + x.2.2) *
        xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 =
      (∑ x ∈ S0, (-1 : S) ^ (x.1.2 + x.2.2) *
        xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2) +
      (∑ x ∈ S1, (-1 : S) ^ (x.1.2 + x.2.2) *
        xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS0 : (2 : S) * ∑ x ∈ S0,
      (-1 : S) ^ (x.1.2 + x.2.2) *
        xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
    let inv0 : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x ↦ (x.2, x.1)
    have hmem0 : ∀ x ∈ S0, inv0 x ∈ S0 := fun x hx ↦ by
      simp only [S0, Finset.mem_filter, mem_hookPairsBiSum] at hx ⊢
      rcases hx with ⟨⟨hsum, h1, h2⟩, h0⟩
      dsimp [inv0]; exact ⟨⟨by omega, h2, h1⟩, h0.symm⟩
    have hinv0 : ∀ x ∈ S0, inv0 (inv0 x) = x := fun x _ ↦ by rcases x with ⟨p, q⟩; rfl
    have hpair0 : ∀ x ∈ S0,
        (-1 : S) ^ (x.1.2 + x.2.2) *
            xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 +
          (-1 : S) ^ ((inv0 x).1.2 + (inv0 x).2.2) *
            xiHookSum (n := n) (m := 0) h K L
              (inv0 x).1.1 (inv0 x).1.2 (inv0 x).2.1 (inv0 x).2.2 = 0 := by
      intro x hx
      simp only [S0, Finset.mem_filter, mem_hookPairsBiSum] at hx
      rcases hx with ⟨⟨_, h1, h2⟩, h0⟩
      dsimp [inv0]
      have hexp : x.2.2 + x.1.2 = x.1.2 + x.2.2 := Nat.add_comm _ _
      rw [hexp, ← mul_add]
      rcases h0 with ha0 | hc0
      · rcases h1 with ⟨_, hb0⟩ | ha1
        · rcases h2 with ⟨hc0', hd0⟩ | hc1
          · rw [ha0, hb0, hc0', hd0, xiHookSum_zero_zero (m := 0) h hn K L]; ring
          · have hsw := xiHookSum_m_zero_swap h hneg hn K L (b := x.2.2) hc1
            rw [ha0, hb0, hsw]; ring
        · omega
      · rcases h2 with ⟨_, hd0⟩ | hc1
        · rcases h1 with ⟨ha0', hb0⟩ | ha1
          · rw [ha0', hb0, hc0, hd0, xiHookSum_zero_zero (m := 0) h hn K L]; ring
          · have hsw := xiHookSum_m_zero_swap h hneg hn K L (b := x.1.2) ha1
            rw [hc0, hd0, hsw]; ring
        · omega
    have hsum0 : ∑ x ∈ S0,
        (-1 : S) ^ ((inv0 x).1.2 + (inv0 x).2.2) *
          xiHookSum (n := n) (m := 0) h K L
            (inv0 x).1.1 (inv0 x).1.2 (inv0 x).2.1 (inv0 x).2.2 =
        ∑ x ∈ S0, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 :=
      Finset.sum_bij (fun x _ ↦ inv0 x) hmem0
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [← hinv0 x₁ hx₁, ← hinv0 x₂ hx₂, heq])
        (fun y hy ↦ ⟨inv0 y, hmem0 y hy, hinv0 y hy⟩)
        (fun _ _ ↦ rfl)
    have hsum0' :
        (∑ x ∈ S0, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2) +
        (∑ x ∈ S0, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2) =
        (∑ x ∈ S0, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2) +
        (∑ x ∈ S0, (-1 : S) ^ ((inv0 x).1.2 + (inv0 x).2.2) *
          xiHookSum (n := n) (m := 0) h K L
            (inv0 x).1.1 (inv0 x).1.2 (inv0 x).2.1 (inv0 x).2.2) := by
      rw [hsum0]
    rw [two_mul, hsum0', ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hpair0
  have hS1 : (4 : S) * ∑ x ∈ S1,
      (-1 : S) ^ (x.1.2 + x.2.2) *
        xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
    let sw1 : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun x ↦ ((x.2.1, x.1.2), (x.1.1, x.2.2))
    let sw2 : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun x ↦ ((x.1.1, x.2.2), (x.2.1, x.1.2))
    let sw3 : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun x ↦ ((x.2.1, x.2.2), (x.1.1, x.1.2))
    have hmem1 : ∀ x ∈ S1, sw1 x ∈ S1 := fun x hx ↦ by
      simp only [S1, Finset.mem_filter, mem_hookPairsBiSum] at hx ⊢
      rcases hx with ⟨⟨hsum, h1, h2⟩, h0⟩
      push Not at h0
      rcases h1 with ⟨ha0, _⟩ | ha1; · exact absurd ha0 h0.1
      rcases h2 with ⟨hc0, _⟩ | hc1; · exact absurd hc0 h0.2
      dsimp [sw1]; refine ⟨⟨by omega, Or.inr hc1, Or.inr ha1⟩, by omega⟩
    have hmem2 : ∀ x ∈ S1, sw2 x ∈ S1 := fun x hx ↦ by
      simp only [S1, Finset.mem_filter, mem_hookPairsBiSum] at hx ⊢
      rcases hx with ⟨⟨hsum, h1, h2⟩, h0⟩
      push Not at h0
      rcases h1 with ⟨ha0, _⟩ | ha1; · exact absurd ha0 h0.1
      rcases h2 with ⟨hc0, _⟩ | hc1; · exact absurd hc0 h0.2
      dsimp [sw2]; refine ⟨⟨by omega, Or.inr ha1, Or.inr hc1⟩, by omega⟩
    have hmem3 : ∀ x ∈ S1, sw3 x ∈ S1 := fun x hx ↦ by
      simp only [S1, Finset.mem_filter, mem_hookPairsBiSum] at hx ⊢
      rcases hx with ⟨⟨hsum, h1, h2⟩, h0⟩
      push Not at h0
      rcases h1 with ⟨ha0, _⟩ | ha1; · exact absurd ha0 h0.1
      rcases h2 with ⟨hc0, _⟩ | hc1; · exact absurd hc0 h0.2
      dsimp [sw3]; refine ⟨⟨by omega, Or.inr hc1, Or.inr ha1⟩, by omega⟩
    have hsum1 : ∑ x ∈ S1,
        (-1 : S) ^ ((sw1 x).1.2 + (sw1 x).2.2) *
          xiHookSum (n := n) (m := 0) h K L
            (sw1 x).1.1 (sw1 x).1.2 (sw1 x).2.1 (sw1 x).2.2 =
        ∑ x ∈ S1, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 :=
      Finset.sum_bij (fun x _ ↦ sw1 x) hmem1
        (fun x₁ _ x₂ _ heq ↦ by
          rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩; rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
          simp only [sw1, Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl)
        (fun y hy ↦ ⟨sw1 y, hmem1 y hy, by rcases y with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum2 : ∑ x ∈ S1,
        (-1 : S) ^ ((sw2 x).1.2 + (sw2 x).2.2) *
          xiHookSum (n := n) (m := 0) h K L
            (sw2 x).1.1 (sw2 x).1.2 (sw2 x).2.1 (sw2 x).2.2 =
        ∑ x ∈ S1, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 :=
      Finset.sum_bij (fun x _ ↦ sw2 x) hmem2
        (fun x₁ _ x₂ _ heq ↦ by
          rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩; rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
          simp only [sw2, Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl)
        (fun y hy ↦ ⟨sw2 y, hmem2 y hy, by rcases y with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum3 : ∑ x ∈ S1,
        (-1 : S) ^ ((sw3 x).1.2 + (sw3 x).2.2) *
          xiHookSum (n := n) (m := 0) h K L
            (sw3 x).1.1 (sw3 x).1.2 (sw3 x).2.1 (sw3 x).2.2 =
        ∑ x ∈ S1, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 :=
      Finset.sum_bij (fun x _ ↦ sw3 x) hmem3
        (fun x₁ _ x₂ _ heq ↦ by
          rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩; rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
          simp only [sw3, Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl)
        (fun y hy ↦ ⟨sw3 y, hmem3 y hy, by rcases y with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl⟩)
        (fun _ _ ↦ rfl)
    have hquad : ∀ x ∈ S1,
        (-1 : S) ^ (x.1.2 + x.2.2) *
          (xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 +
            xiHookSum (n := n) (m := 0) h K L x.2.1 x.1.2 x.1.1 x.2.2 +
            xiHookSum (n := n) (m := 0) h K L x.1.1 x.2.2 x.2.1 x.1.2 +
            xiHookSum (n := n) (m := 0) h K L x.2.1 x.2.2 x.1.1 x.1.2) = 0 := by
      intro x hx
      simp only [S1, Finset.mem_filter, mem_hookPairsBiSum] at hx
      rcases hx with ⟨⟨_, h1, h2⟩, h0⟩
      push Not at h0
      rcases h1 with ⟨ha0, _⟩ | ha1; · exact absurd ha0 h0.1
      rcases h2 with ⟨hc0, _⟩ | hc1; · exact absurd hc0 h0.2
      have hp := xiHookSum_prop33_1 (m := 0) h hneg hn K L ha1 (Nat.zero_le x.2.2) hc1 x.1.2
      simp only [Nat.add_zero, Nat.sub_zero] at hp
      rw [hp, mul_zero]
    calc
      (4 : S) * ∑ x ∈ S1, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 =
        (∑ x ∈ S1, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2) +
        (∑ x ∈ S1, (-1 : S) ^ ((sw1 x).1.2 + (sw1 x).2.2) *
          xiHookSum (n := n) (m := 0) h K L
            (sw1 x).1.1 (sw1 x).1.2 (sw1 x).2.1 (sw1 x).2.2) +
        (∑ x ∈ S1, (-1 : S) ^ ((sw2 x).1.2 + (sw2 x).2.2) *
          xiHookSum (n := n) (m := 0) h K L
            (sw2 x).1.1 (sw2 x).1.2 (sw2 x).2.1 (sw2 x).2.2) +
        (∑ x ∈ S1, (-1 : S) ^ ((sw3 x).1.2 + (sw3 x).2.2) *
          xiHookSum (n := n) (m := 0) h K L
            (sw3 x).1.1 (sw3 x).1.2 (sw3 x).2.1 (sw3 x).2.2) := by
        rw [hsum1, hsum2, hsum3]; ring
      _ = ∑ x ∈ S1, (-1 : S) ^ (x.1.2 + x.2.2) *
          (xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 +
            xiHookSum (n := n) (m := 0) h K L x.2.1 x.1.2 x.1.1 x.2.2 +
            xiHookSum (n := n) (m := 0) h K L x.1.1 x.2.2 x.2.1 x.1.2 +
            xiHookSum (n := n) (m := 0) h K L x.2.1 x.2.2 x.1.1 x.1.2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [sw1, sw2, sw3]
        have hexp2 : x.2.2 + x.1.2 = x.1.2 + x.2.2 := Nat.add_comm _ _
        rw [hexp2]; ring
      _ = 0 := Finset.sum_eq_zero hquad
  rw [hsplit, mul_add]
  have hS0' : (4 : S) * ∑ x ∈ S0, (-1 : S) ^ (x.1.2 + x.2.2) *
      xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
    calc
      (4 : S) * ∑ x ∈ S0, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2 =
        (2 : S) * ((2 : S) * ∑ x ∈ S0, (-1 : S) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) h K L x.1.1 x.1.2 x.2.1 x.2.2) := by ring
      _ = 0 := by rw [hS0, mul_zero]
  rw [hS0', hS1, add_zero]

/-- **Theorem 2.1** (`Section 2`, `lines 202–207`, Differential Plücker Relations):
for every $N \ge 0$ and all sequences $K = (k_0, \dots, k_{n-2})$ and $L = (\ell_0, \dots, \ell_n)$,
$$\sum_{i = 0}^{n} (-1)^i \sum_{\substack{\alpha + \beta = N \\ \alpha \ge 0,\, \beta \ge 0}}
  \partial_{u_\alpha} S_{k_0 \dots k_{n-2} \ell_i}(u) \cdot
  \partial_{u_\beta} S_{\ell_0 \dots \widehat{\ell_i} \dots \ell_n}(u) = 0.$$ -/
theorem differentialPlucker [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + 1) → ℕ) (N : ℕ) :
    ∑ i : Fin (n + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
      (∑ αβ ∈ (Finset.range (N + 1)).image (fun α ↦ (α, N - α)),
        uDeriv R αβ.1 (schurPolyU R (Fin.snoc K (L i))) *
          uDeriv R αβ.2 (schurPolyU R (L ∘ i.succAbove))) = 0 := by
  have hmain := skewPlucker_four_mul_signed_m_zero (uHomPoly R)
    (fun k hk ↦ uHomPoly_neg R hk) hn K L N
  have hexpand :
      (∑ i : Fin (n + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
        (∑ αβ ∈ (Finset.range (N + 1)).image (fun α ↦ (α, N - α)),
          uDeriv R αβ.1 (schurPolyU R (Fin.snoc K (L i))) *
            uDeriv R αβ.2 (schurPolyU R (L ∘ i.succAbove)))) =
      ∑ x ∈ hookPairsBiSum N,
        (-1 : MvPolynomial ℕ R) ^ (x.1.2 + x.2.2) *
          xiHookSum (n := n) (m := 0) (uHomPoly R) K L x.1.1 x.1.2 x.2.1 x.2.2 := by
    calc
      (∑ i : Fin (n + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
          (∑ αβ ∈ (Finset.range (N + 1)).image (fun α ↦ (α, N - α)),
            uDeriv R αβ.1 (schurPolyU R (Fin.snoc K (L i))) *
              uDeriv R αβ.2 (schurPolyU R (L ∘ i.succAbove)))) =
        ∑ i : Fin (n + 1),
          ∑ x ∈ hookPairsBiSum N,
            (-1 : MvPolynomial ℕ R) ^ (x.1.2 + x.2.2) *
              ((-1 : ℤˣ) ^ (i : ℕ) •
                (seqSkewHook (uHomPoly R) (Fin.snoc K (L i)) x.1.1 x.1.2 *
                  seqSkewHook (uHomPoly R) (L ∘ i.succAbove) x.2.1 x.2.2)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_image (fun α₁ _ α₂ _ h ↦ (Prod.mk.inj h).1)]
        have hrew : ∀ α ∈ Finset.range (N + 1),
            uDeriv R α (schurPolyU R (Fin.snoc K (L i))) *
              uDeriv R (N - α) (schurPolyU R (L ∘ i.succAbove)) =
            (∑ p ∈ hookPairsOfSize α,
              (-1 : MvPolynomial ℕ R) ^ p.2 *
                skewSchurHookU R (Fin.snoc K (L i)) p.1 p.2) *
            (∑ q ∈ hookPairsOfSize (N - α),
              (-1 : MvPolynomial ℕ R) ^ q.2 *
                skewSchurHookU R (L ∘ i.succAbove) q.1 q.2) := by
          intro α _
          rw [uDeriv_schurPolyU_eq_sum_hook R, uDeriv_schurPolyU_eq_sum_hook R]
        rw [Finset.sum_congr rfl hrew, Finset.mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_product']
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun s _ ↦ (s.2.1, s.2.2)) ?_ ?_ ?_ ?_
        · rintro ⟨α, ⟨p, q⟩⟩ hs
          simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hs
          dsimp only
          rw [mem_hookPairsBiSum]
          change p.1 + p.2 + q.1 + q.2 = N ∧ isHookPair p ∧ isHookPair q
          have h1 := mem_hookPairsOfSize.mp hs.2.1
          have h2 := mem_hookPairsOfSize.mp hs.2.2
          refine ⟨by omega, ?_, ?_⟩
          · rcases h1.2 with ⟨hp1, hp2⟩ | hp1
            · exact Or.inl ⟨hp1, hp2⟩
            · exact Or.inr hp1
          · rcases h2.2 with ⟨hq1, hq2⟩ | hq1
            · exact Or.inl ⟨hq1, hq2⟩
            · exact Or.inr hq1
        · rintro ⟨α₁, ⟨p₁, q₁⟩⟩ hs₁ ⟨α₂, ⟨p₂, q₂⟩⟩ hs₂ heq
          simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hs₁ hs₂
          dsimp only at heq
          have h1 := (mem_hookPairsOfSize.mp hs₁.2.1).1
          have h2 := (mem_hookPairsOfSize.mp hs₂.2.1).1
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hα : α₁ = α₂ := by omega
          subst hα; rfl
        · intro x hx
          rw [mem_hookPairsBiSum] at hx
          rcases hx with ⟨hsum, h1, h2⟩
          let α := x.1.1 + x.1.2
          refine ⟨(⟨α, x⟩ : Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)), ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
            mem_hookPairsOfSize, α]
          refine ⟨by omega, ⟨trivial, ?_⟩, ⟨by omega, ?_⟩⟩
          · rcases h1 with ⟨h1a, h1b⟩ | ha
            · exact Or.inl ⟨h1a, h1b⟩
            · exact Or.inr ha
          · rcases h2 with ⟨h2a, h2b⟩ | hc
            · exact Or.inl ⟨h2a, h2b⟩
            · exact Or.inr hc
        · rintro ⟨α, ⟨p, q⟩⟩ _
          simp only [skewSchurHookU, pow_add, Units.smul_def, zsmul_eq_mul,
            Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
            Int.cast_pow, Int.cast_neg, Int.cast_one]
          ring
      _ = ∑ x ∈ hookPairsBiSum N,
            (-1 : MvPolynomial ℕ R) ^ (x.1.2 + x.2.2) *
              xiHookSum (n := n) (m := 0) (uHomPoly R) K L x.1.1 x.1.2 x.2.1 x.2.2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [xiHookSum_def, Finset.mul_sum, Units.smul_def, zsmul_eq_mul,
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          Int.cast_pow, Int.cast_neg, Int.cast_one]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  rw [hexpand]
  have hinv := congrArg (algebraMap ℚ (MvPolynomial ℕ R) (4⁻¹ : ℚ) * ·) hmain
  rw [mul_zero, ← mul_assoc,
    show algebraMap ℚ (MvPolynomial ℕ R) (4⁻¹ : ℚ) * (4 : MvPolynomial ℕ R) = 1 by
      rw [← map_ofNat (algebraMap ℚ (MvPolynomial ℕ R)) 4, ← map_mul,
        inv_mul_cancel₀ (by norm_num : (4 : ℚ) ≠ 0), map_one],
    one_mul] at hinv
  exact hinv

end Theorem21

end Papers.arxiv_2504_08293
