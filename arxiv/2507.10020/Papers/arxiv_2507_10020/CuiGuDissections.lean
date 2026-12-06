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

public import Papers.arxiv_2507_10020.Defs

/-!
# Cui–Gu Prime Dissections of $\psi(q)$ and $\ell_1$ (`arXiv:2507.10020`)

Prime-dissection identities for Ramanujan's theta series $\psi(q)$ and $\ell_1 = (q; q)_\infty$
(Cui and Gu 2013, Theorems 2.1 and 2.2) for Sabi Biswas and Nipen Saikia, *Some New Congruences
and Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type
Identities* (`arXiv:2507.10020`), Section 2 (`\label{eq7}` and `\label{eq8}`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_10020.ramanujanPsi_eq_sum_thetaF_add`,
  `Papers.arxiv_2507_10020.tri_not_modEq_p`,
  `Papers.arxiv_2507_10020.dissect_prime_ramanujanPsi_diag`,
  `Papers.arxiv_2507_10020.dissect_prime_ramanujanPsi_off`.
* `Papers.arxiv_2507_10020.cuiGuPivot`,
  `Papers.arxiv_2507_10020.ell_one_eq_sum_thetaF_add`,
  `Papers.arxiv_2507_10020.pentagonal_not_modEq_p`,
  `Papers.arxiv_2507_10020.dissect_prime_ell_one_diag`,
  `Papers.arxiv_2507_10020.dissect_prime_ell_one_off`.
* Reusable arithmetic and power-series helpers (`two_mul_nat_tri`, `units_smul_eq_C_mul`,
  `dissect_X_pow_mul_expand_self`, `dissect_units_smul`,
  `X_pow_mul_expand_mul_X_pow_mul_expand`).
-/

@[expose] public section

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

/-! ### Arithmetic Helpers, Pivot Definition, and Dissection Projections -/

section Helpers

lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le; omega

lemma eight_dvd_prime_sq_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 8 ∣ p ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
  refine ⟨k * (k + 1) / 2, ?_⟩
  have hk := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  zify [show 1 ≤ (2 * k + 1) ^ 2 by nlinarith] at hk ⊢; linarith

lemma twentyFour_dvd_prime_sq_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    24 ∣ p ^ 2 - 1 := by
  have h8 := eight_dvd_prime_sq_sub_one hp (by omega)
  have h3 : 3 ∣ p ^ 2 - 1 := by
    have hnd : ¬ (3 ∣ p) := fun hd ↦ by rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · refine ⟨(p / 3) * (p + 1), ?_⟩
      zify [show 1 ≤ p ^ 2 by nlinarith]; nlinarith [Nat.div_add_mod p 3]
    · refine ⟨(p / 3 + 1) * (p - 1), ?_⟩
      zify [show 1 ≤ p ^ 2 by nlinarith, show 1 ≤ p by omega]; nlinarith [Nat.div_add_mod p 3]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h8 h3

lemma prime_sq_sub_one_dvd_pow_sub_one {p d : ℕ} (hp : p.Prime)
    (hd : d ∣ p ^ 2 - 1) (α : ℕ) : d ∣ p ^ (2 * α) - 1 := by
  induction α with
  | zero => simp
  | succ α ih =>
    have h1 : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    have h3 : 1 ≤ p ^ (2 * (α + 1)) := Nat.one_le_pow _ _ hp.pos
    have hid : p ^ (2 * (α + 1)) - 1 = p ^ 2 * (p ^ (2 * α) - 1) + (p ^ 2 - 1) := by
      zify [h1, h2, h3]; rw [show 2 * (α + 1) = 2 + 2 * α by omega, pow_add]; ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right ih _) hd

lemma index_step_of_dvd {p d : ℕ} (hp : p.Prime) (hd : d ∣ p ^ 2 - 1)
    (c A B α n j : ℕ) :
    A * p ^ (2 * α) * (p ^ 2 * n + p * j + c * (p ^ 2 - 1) / d) + B +
        c * A * (p ^ (2 * α) - 1) / d =
      A * p ^ (2 * α + 2) * n + A * p ^ (2 * α + 1) * j + B +
        c * A * (p ^ (2 * α + 2) - 1) / d := by
  have hda := prime_sq_sub_one_dvd_pow_sub_one hp hd α
  have hdc : d ∣ p ^ (2 * α + 2) - 1 := by
    simpa [show 2 * (α + 1) = 2 * α + 2 by omega] using
      prime_sq_sub_one_dvd_pow_sub_one hp hd (α + 1)
  rw [Nat.mul_div_assoc c hd, Nat.mul_div_assoc (c * A) hda, Nat.mul_div_assoc (c * A) hdc]
  have h1 : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ hp.pos
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have h3 : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ hp.pos
  have hc1 := Nat.mul_div_cancel' hda
  have hc2 := Nat.mul_div_cancel' hd
  have hc3 := Nat.mul_div_cancel' hdc
  have hp2_eq : p ^ (2 * α + 2) = p ^ (2 * α) * p ^ 2 := by rw [pow_add]
  have hp1_eq : p ^ (2 * α + 1) = p ^ (2 * α) * p := by rw [pow_add, pow_one]
  rw [hp2_eq] at hc3; rw [hp2_eq, hp1_eq]
  have h4 : 1 ≤ p ^ (2 * α) * p ^ 2 := Nat.mul_pos h1 h2
  have hd0 : (d : ℤ) ≠ 0 := by
    intro h; have hd' : d = 0 := Nat.cast_eq_zero.mp h; subst hd'
    simp only [zero_dvd_iff] at hd; have := hp.two_le; have h4p : 4 ≤ p ^ 2 := by nlinarith
    omega
  zify [h1, h2, h3] at hc1 hc2 hc3 ⊢
  rw [Nat.cast_sub h4, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hc3 ⊢
  apply mul_left_cancel₀ hd0
  linear_combination (c : ℤ) * (A : ℤ) * (p : ℤ) ^ (2 * α) * hc2 +
    (c : ℤ) * (A : ℤ) * hc1 - (c : ℤ) * (A : ℤ) * hc3

lemma two_mul_nat_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

lemma two_mul_pent (t : ℤ) : (2 : ℤ) * ((3 * t ^ 2 + t) / 2) = 3 * t ^ 2 + t := by
  rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Int.mul_ediv_cancel' ⟨6 * k ^ 2 + k, by ring⟩
  · exact Int.mul_ediv_cancel' ⟨6 * k ^ 2 + 7 * k + 2, by ring⟩

lemma pent_nonneg (t : ℤ) : 0 ≤ (3 * t ^ 2 + t) / 2 := by
  have h1 : 0 ≤ 3 * t ^ 2 + t := by nlinarith [sq_nonneg t, sq_nonneg (2 * t + 1)]
  omega

/-- Non-congruence of triangular exponents $t(t+1)/2 \not\equiv (p^2 - 1)/8 \pmod{p}$ for
$0 \le t \le (p - 3)/2$. -/
theorem tri_not_modEq_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {t : ℕ} (ht : t ≤ (p - 3) / 2) :
    ¬ ((t * (t + 1) / 2 : ℤ) ≡ ((p ^ 2 - 1) / 8 : ℤ) [ZMOD p]) := by
  intro hmod
  have hp3 := odd_prime_ge_three hp hp2
  have h8z : (8 : ℤ) * (((p : ℤ) ^ 2 - 1) / 8) = (p : ℤ) ^ 2 - 1 := by
    have h := Nat.mul_div_cancel' (eight_dvd_prime_sq_sub_one hp hp2)
    zify [Nat.one_le_pow 2 p hp.pos] at h; exact h
  have h2t : (2 : ℤ) * ((t : ℤ) * ((t : ℤ) + 1) / 2) = (t : ℤ) * ((t : ℤ) + 1) := by
    have h := two_mul_nat_tri t; zify at h; exact h
  rw [Int.modEq_iff_dvd] at hmod; obtain ⟨k, hk⟩ := hmod
  have hdvd : (p : ℤ) ∣ ((2 * (t : ℤ) + 1) ^ 2 - (p : ℤ) ^ 2) :=
    ⟨-8 * k, by linear_combination -8 * hk + h8z - 4 * h2t⟩
  have hdvd_sq : (p : ℤ) ∣ (2 * (t : ℤ) + 1) ^ 2 := by
    simpa using dvd_add hdvd (dvd_pow_self (p : ℤ) two_ne_zero)
  obtain ⟨q, hq⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd_sq
  have hpos : (0 : ℤ) < 2 * (t : ℤ) + 1 := by omega
  have hlt : 2 * (t : ℤ) + 1 < (p : ℤ) := by omega
  have : 0 < q := by nlinarith
  have : q < 1 := by nlinarith
  omega

/-- The Cui–Gu pivot $(\pm p - 1)/6$ for a prime $p \ge 5$, equal to $(p - 1)/6$ when
$p \equiv 1 \pmod 6$ and $(-p - 1)/6$ when $p \equiv -1 \pmod 6$. -/
def cuiGuPivot (p : ℕ) : ℤ :=
  if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6

lemma cuiGuPivot_def (p : ℕ) :
    cuiGuPivot p = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6 := rfl

lemma six_mul_cuiGuPivot_add_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    6 * cuiGuPivot p + 1 = if p % 6 = 1 then (p : ℤ) else -(p : ℤ) := by
  have hnd2 : ¬ (2 ∣ p) := fun hd ↦ by rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have hnd3 : ¬ (3 ∣ p) := fun hd ↦ by rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  rw [cuiGuPivot_def]
  rcases (by omega : p % 6 = 1 ∨ p % 6 = 5) with h1 | h5
  · simp only [h1, ↓reduceIte]; omega
  · simp only [show p % 6 ≠ 1 by omega, ↓reduceIte]; omega

lemma cuiGuPivot_mem_Icc {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    cuiGuPivot p ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2) := by
  have h6 := six_mul_cuiGuPivot_add_one hp hp5
  rw [Finset.mem_Icc]; split_ifs at h6 <;> constructor <;> omega

lemma pentagonal_cuiGuPivot {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (3 * (cuiGuPivot p) ^ 2 + cuiGuPivot p) / 2 = ((p ^ 2 - 1) / 24 : ℤ) := by
  have h6 := six_mul_cuiGuPivot_add_one hp hp5
  have hsq : (6 * cuiGuPivot p + 1) ^ 2 = (p : ℤ) ^ 2 := by
    split_ifs at h6
    · rw [h6]
    · rw [h6]; ring
  have h24z : (24 : ℤ) * (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
    have h := Nat.mul_div_cancel' (twentyFour_dvd_prime_sq_sub_one hp hp5)
    have hz : (24 : ℤ) * (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by
      exact_mod_cast h
    rwa [Nat.cast_sub (Nat.one_le_pow 2 p hp.pos), Nat.cast_pow, Nat.cast_one] at hz
  have hmul : 12 * (3 * (cuiGuPivot p) ^ 2 + cuiGuPivot p) = (p : ℤ) ^ 2 - 1 := by
    linear_combination hsq
  omega

/-- Non-congruence of pentagonal exponents $(3t^2 + t)/2 \not\equiv (p^2 - 1)/24 \pmod{p}$ for
$-(p - 1)/2 \le t \le (p - 1)/2$ with $t \ne (\pm p - 1)/6$. -/
theorem pentagonal_not_modEq_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {t : ℤ}
    (ht : t ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2))
    (ht0 : t ≠ cuiGuPivot p) :
    ¬ ((3 * t ^ 2 + t) / 2 ≡ ((p ^ 2 - 1) / 24 : ℤ) [ZMOD p]) := by
  intro hmod
  obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two (by omega)
  have hkpz : (p : ℤ) = 2 * (kp : ℤ) + 1 := by exact_mod_cast hkp
  rw [Finset.mem_Icc] at ht
  have hlo : -3 * (p : ℤ) < 6 * t + 1 := by omega
  have hhi : 6 * t + 1 < 3 * (p : ℤ) := by omega
  have h24z : (24 : ℤ) * (((p : ℤ) ^ 2 - 1) / 24) = (p : ℤ) ^ 2 - 1 := by
    have h := Nat.mul_div_cancel' (twentyFour_dvd_prime_sq_sub_one hp hp5)
    zify [Nat.one_le_pow 2 p hp.pos] at h; exact h
  rw [Int.modEq_iff_dvd] at hmod; obtain ⟨k, hk⟩ := hmod
  have h2 := two_mul_pent t
  have hdvd : (p : ℤ) ∣ ((6 * t + 1) ^ 2 - (p : ℤ) ^ 2) :=
    ⟨-24 * k, by linear_combination -24 * hk + h24z - 12 * h2⟩
  have hdvd_sq : (p : ℤ) ∣ (6 * t + 1) ^ 2 := by
    simpa using dvd_add hdvd (dvd_pow_self (p : ℤ) two_ne_zero)
  obtain ⟨q, hq⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd_sq
  have h6p := six_mul_cuiGuPivot_add_one hp hp5
  have hq1 : -2 ≤ q := by nlinarith
  have hq2 : q ≤ 2 := by nlinarith
  interval_cases q <;> (try simp at hq) <;> split_ifs at h6p <;> omega

private lemma hasSum_mul_left {ι : Type*} (c : ℤ⟦X⟧) {f : ι → ℤ⟦X⟧} {a : ℤ⟦X⟧}
    (hf : HasSum f a) : HasSum (fun i ↦ c * f i) (c * a) :=
  hf.map (AddMonoidHom.mulLeft c) (continuous_const.mul continuous_id)

private lemma hasSum_units_smul_mul_left {ι : Type*} (u : ℤˣ) (c : ℤ⟦X⟧) {f : ι → ℤ⟦X⟧}
    {a : ℤ⟦X⟧} (hf : HasSum f a) : HasSum (fun i ↦ u • (c * f i)) (u • (c * a)) := by
  simpa only [HasSum, Finset.smul_sum] using Filter.Tendsto.const_smul (hasSum_mul_left c hf) u

private lemma hasSum_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℤ → ℤ⟦X⟧) (g : ι → ℤ⟦X⟧) (hf : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun q : s × ℤ ↦ f q.1.1 q.2) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasSum_zero.congr_fun fun q ↦ absurd q.1.2 (Finset.notMem_empty _)
  | insert a s ha ih =>
    let e : (↑(insert a s) : Set ι) × ℤ ≃ ℤ ⊕ (s × ℤ) :=
      { toFun := fun ⟨⟨i, hi⟩, m⟩ ↦ if h : i = a then Sum.inl m
          else Sum.inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩, m⟩
        invFun := Sum.elim (fun m ↦ ⟨⟨a, Finset.mem_insert_self a s⟩, m⟩)
          (fun q ↦ ⟨⟨q.1.1, Finset.mem_insert_of_mem q.1.2⟩, q.2⟩)
        left_inv := fun ⟨⟨i, hi⟩, m⟩ ↦ by by_cases h : i = a <;> simp [h]
        right_inv := fun x ↦ by
          rcases x with m | ⟨⟨i, hi⟩, m⟩
          · simp
          · have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hne] }
    have hsum : HasSum (Sum.elim (f a) fun q : s × ℤ ↦ f q.1.1 q.2) (g a + ∑ i ∈ s, g i) :=
      HasSum.sum (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    refine (e.hasSum_iff.mpr hsum).congr_fun fun ⟨⟨i, hi⟩, m⟩ ↦ ?_
    dsimp only [Function.comp_def, e]
    by_cases hia : i = a <;> simp [hia]

lemma dissect_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧) (p r : ℕ) :
    dissect p r (∑ i ∈ s, f i) = ∑ i ∈ s, dissect p r (f i) :=
  map_sum (AddMonoidHom.mk ⟨dissect p r, dissect_zero p r⟩ (dissect_add p r)) f s

lemma dissect_X_pow_mul_expand_of_not_modEq {p E S : ℕ} (hp : p ≠ 0)
    (hne : ¬ ((E : ℤ) ≡ (S : ℤ) [ZMOD p])) (G : ℤ⟦X⟧) :
    dissect p S ((X : ℤ⟦X⟧) ^ E * expand p hp G) = 0 := by
  ext n; rw [coeff_dissect, map_zero, coeff_X_pow_mul']; split_ifs with hle
  · refine coeff_expand_of_not_dvd p hp G fun ⟨q, hq⟩ ↦ hne ?_
    rw [Int.modEq_iff_dvd]; zify [hle] at hq
    exact ⟨(q : ℤ) - n, by linear_combination hq⟩
  · rfl

/-- Dissection projection $\mathrm{dissect}_{p, S}(X^S \cdot \mathrm{expand}_p(G)) = G$. -/
lemma dissect_X_pow_mul_expand_self {p S : ℕ} (hp : p ≠ 0) (G : ℤ⟦X⟧) :
    dissect p S ((X : ℤ⟦X⟧) ^ S * expand p hp G) = G := by
  rw [dissect_X_pow_mul, dissect_expand_zero]

private lemma thetaF_X_pow_mul_p {p : ℕ} (hp : p ≠ 0) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    thetaF ((X : ℤ⟦X⟧) ^ (p * A)) ((X : ℤ⟦X⟧) ^ (p * B)) =
      expand p hp (thetaF ((X : ℤ⟦X⟧) ^ A) ((X : ℤ⟦X⟧) ^ B)) := by
  rw [thetaF_def, thetaF_def,
    expand_tsum (summable_jacobiTerm (by simp [hA.ne']) (by simp [hB.ne'])) p hp]
  congr 1; funext m; cases m <;> simp [← pow_mul, mul_assoc]

private lemma thetaF_neg_X_pow_mul_p {p : ℕ} (hp : p ≠ 0) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    thetaF (-(X : ℤ⟦X⟧) ^ (p * A)) (-(X : ℤ⟦X⟧) ^ (p * B)) =
      expand p hp (thetaF (-(X : ℤ⟦X⟧) ^ A) (-(X : ℤ⟦X⟧) ^ B)) := by
  rw [thetaF_def, thetaF_def,
    expand_tsum (summable_jacobiTerm (by simp [hA.ne']) (by simp [hB.ne'])) p hp]
  congr 1; funext m; cases m <;> simp [← pow_mul]

private lemma expand_expand_self {p : ℕ} (hp : p ≠ 0) (F : ℤ⟦X⟧) :
    expand (p ^ 2) (pow_ne_zero 2 hp) F = expand p hp (expand p hp F) := by
  ext n; by_cases h : p ^ 2 ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_expand_mul, show p ^ 2 * k = p * (p * k) by ring, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h]
    by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact (coeff_expand_of_not_dvd p hp F fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk]; ring⟩).symm
    · exact (coeff_expand_of_not_dvd p hp (expand p hp F) hp').symm

private lemma expand_comm_prime {p m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0) (F : ℤ⟦X⟧) :
    expand m hm (expand p hp F) = expand p hp (expand m hm F) := by
  ext n; by_cases hpm : p * m ∣ n
  · obtain ⟨k, rfl⟩ := hpm
    rw [show p * m * k = m * (p * k) by ring, coeff_expand_mul, coeff_expand_mul,
      show m * (p * k) = p * (m * k) by ring, coeff_expand_mul, coeff_expand_mul]
  · have hl : coeff n (expand m hm (expand p hp F)) = 0 := by
      by_cases hm' : m ∣ n
      · obtain ⟨r, rfl⟩ := hm'; rw [coeff_expand_mul]
        exact coeff_expand_of_not_dvd p hp F fun ⟨k, hk⟩ ↦ hpm ⟨k, by rw [hk]; ring⟩
      · exact coeff_expand_of_not_dvd m hm (expand p hp F) hm'
    have hr : coeff n (expand p hp (expand m hm F)) = 0 := by
      by_cases hp' : p ∣ n
      · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
        exact coeff_expand_of_not_dvd m hm F fun ⟨k, hk⟩ ↦ hpm ⟨k, by rw [hk]; ring⟩
      · exact coeff_expand_of_not_dvd p hp (expand m hm F) hp'
    rw [hl, hr]

lemma seriesCongMod_step_of_dissect {M c σ : ℤ} {p S : ℕ} (hp : p ≠ 0)
    {g : ℕ → ℤ} {F : ℤ⟦X⟧} (hstep : SeriesCongMod M (mk g) (C c * F))
    (hdis : dissect p S F = C σ * expand p hp F) :
    SeriesCongMod M (mk fun n ↦ g (p ^ 2 * n + S)) (C (c * σ) * F) ∧
      ∀ {j : ℕ}, 1 ≤ j → j ≤ p - 1 → ∀ n : ℕ, g (p ^ 2 * n + p * j + S) ≡ 0 [ZMOD M] := by
  have h1 : SeriesCongMod M (mk fun n ↦ g (p * n + S)) (C (c * σ) * expand p hp F) := by
    have hd := hstep.dissect p S
    rw [dissect_C_mul, hdis, ← mul_assoc, ← map_mul] at hd
    intro n; simpa [coeff_dissect] using hd n
  refine ⟨?_, ?_⟩
  · have hd0 := h1.dissect p 0
    rw [dissect_C_mul, dissect_expand_zero] at hd0
    intro n; simpa [coeff_dissect, add_zero, sq, mul_assoc] using hd0 n
  · intro j hj1 hjp n
    have hdj := h1.dissect p j
    rw [dissect_C_mul, dissect_expand_of_pos_of_lt hp (by omega) (by omega), mul_zero] at hdj
    have hcoeff := hdj n; simp only [coeff_dissect, coeff_mk, map_zero] at hcoeff
    convert hcoeff using 2; ring

lemma dissect_sum_add_mul_sum_add {ι₁ ι₂ : Type*} (S : Finset ι₁) (R : Finset ι₂)
    (A : ι₁ → ℤ⟦X⟧) (B : ι₂ → ℤ⟦X⟧) (Da Db : ℤ⟦X⟧) (p r : ℕ)
    (hAB : ∀ t ∈ S, ∀ m ∈ R, dissect p r (A t * B m) = 0)
    (hAD : ∀ t ∈ S, dissect p r (A t * Db) = 0)
    (hDB : ∀ m ∈ R, dissect p r (Da * B m) = 0) :
    dissect p r (((∑ t ∈ S, A t) + Da) * ((∑ m ∈ R, B m) + Db)) = dissect p r (Da * Db) := by
  have hprod : ((∑ t ∈ S, A t) + Da) * ((∑ m ∈ R, B m) + Db) =
      (∑ t ∈ S, ∑ m ∈ R, A t * B m) + (∑ t ∈ S, A t * Db) + (∑ m ∈ R, Da * B m) + Da * Db := by
    rw [add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]; ac_rfl
  simp only [hprod, dissect_add, dissect_sum]
  rw [Finset.sum_eq_zero (fun t ht ↦ Finset.sum_eq_zero (hAB t ht)),
    Finset.sum_eq_zero hAD, Finset.sum_eq_zero hDB, zero_add, zero_add, zero_add]

lemma units_smul_eq_C_mul (u : ℤˣ) (F : ℤ⟦X⟧) : u • F = C (u : ℤ) * F := by
  simp [Units.smul_def, zsmul_eq_mul]

/-- Linearity of `dissect` under scalar multiplication by `ℤˣ`. -/
lemma dissect_units_smul (p r : ℕ) (u : ℤˣ) (F : ℤ⟦X⟧) :
    dissect p r (u • F) = u • dissect p r F := by
  rw [units_smul_eq_C_mul, units_smul_eq_C_mul, dissect_C_mul]

lemma X_pow_mul_expand_mul_X_pow_mul_expand {p e₁ e₂ : ℕ} (hp : p ≠ 0) (G₁ G₂ : ℤ⟦X⟧) :
    ((X : ℤ⟦X⟧) ^ e₁ * expand p hp G₁) * ((X : ℤ⟦X⟧) ^ e₂ * expand p hp G₂) =
      (X : ℤ⟦X⟧) ^ (e₁ + e₂) * expand p hp (G₁ * G₂) := by
  rw [pow_add, map_mul]; ring

end Helpers

/-! ### Lemma 2.1 (`\eqref{eq7}`) and Lemma 2.2 (`\eqref{eq8}`) -/

section CuiGuLemmas

private lemma psi_inv_lt {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : ¬ k % p < (p - 1) / 2) (hr' : ¬ k % p = (p - 1) / 2) :
    p - 1 - k % p < (p - 1) / 2 := by
  obtain ⟨s, rfl⟩ := hp.odd_of_ne_two hp2
  have hmod := Nat.mod_lt k (by omega : 0 < 2 * s + 1)
  omega

private def psiSplitEquiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (↑(Finset.range ((p - 1) / 2)) × ℤ) ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl ⟨t, Int.ofNat r⟩ => p * r + t.1
    | Sum.inl ⟨t, Int.negSucc r⟩ => p * (r + 1) - t.1 - 1
    | Sum.inr m => p * m + (p - 1) / 2
  invFun k :=
    if hr : k % p < (p - 1) / 2 then
      Sum.inl ⟨⟨k % p, Finset.mem_range.mpr hr⟩, Int.ofNat (k / p)⟩
    else if hr' : k % p = (p - 1) / 2 then
      Sum.inr (k / p)
    else
      Sum.inl ⟨⟨p - 1 - k % p, Finset.mem_range.mpr (psi_inv_lt hp hp2 hr hr')⟩,
        Int.negSucc (k / p)⟩
  left_inv x := by
    have hp3 := odd_prime_ge_three hp hp2
    rcases x with ⟨⟨t, ht⟩, (r | r)⟩ | m
    · rw [Finset.mem_range] at ht; dsimp only
      have hmod : (p * r + t) % p = t := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (p * r + t) / p = r := by
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
      simp only [hmod, hdiv, ht, ↓reduceDIte]
    · rw [Finset.mem_range] at ht; dsimp only
      have heq : p * (r + 1) - t - 1 = p * r + (p - 1 - t) := by
        have : p * (r + 1) = p * r + p := by ring
        omega
      rw [heq]
      have hmod : (p * r + (p - 1 - t)) % p = p - 1 - t := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (p * r + (p - 1 - t)) / p = r := by
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hnot1 : ¬ (p - 1 - t < (p - 1) / 2) := by omega
      have hnot2 : ¬ (p - 1 - t = (p - 1) / 2) := by omega
      simp only [hmod, hdiv, hnot1, hnot2, ↓reduceDIte]
      congr 1; ext <;> simp; omega
    · dsimp only
      have hmod : (p * m + (p - 1) / 2) % p = (p - 1) / 2 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (p * m + (p - 1) / 2) / p = m := by
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hnot : ¬ ((p - 1) / 2 < (p - 1) / 2) := lt_irrefl _
      simp only [hmod, hdiv, hnot, ↓reduceDIte]
  right_inv k := by
    have hp3 := odd_prime_ge_three hp hp2
    dsimp only
    split_ifs with hr hr'
    · exact Nat.div_add_mod k p
    · simp only [← hr', Nat.div_add_mod]
    · dsimp only
      have hmod := Nat.mod_lt k hp.pos; have hdm := Nat.div_add_mod k p
      have hp1 : p * (k / p + 1) = p * (k / p) + p := by ring
      omega

private lemma two_mul_nat_tri_sub_one (r : ℕ) : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
  cases r with
  | zero => rfl
  | succ m => rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_nat_tri m

private lemma two_mul_psi_AB {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (t : ℕ) :
    2 * ((p ^ 2 + (2 * t + 1) * p) / 2) = p ^ 2 + (2 * t + 1) * p ∧
      2 * ((p ^ 2 - (2 * t + 1) * p) / 2) = p ^ 2 - (2 * t + 1) * p := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
  constructor <;> (ring_nf; omega)

private lemma psi_term_ofNat {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {t : ℕ} (ht : t < (p - 1) / 2)
    (r : ℕ) :
    (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) *
        jacobiTerm ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * t + 1) * p) / 2))
          ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * t + 1) * p) / 2)) (Int.ofNat r) =
      (X : ℤ⟦X⟧) ^ ((p * r + t) * (p * r + t + 1) / 2) := by
  have hp3 := odd_prime_ge_three hp hp2
  rw [jacobiTerm_ofNat, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1
  have hleB : (2 * t + 1) * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
  have ⟨hA, hB⟩ := two_mul_psi_AB hp hp2 t
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
  have hmul : 4 * (t * (t + 1) / 2 +
      ((p ^ 2 + (2 * t + 1) * p) / 2 * (r * (r + 1) / 2) +
        (p ^ 2 - (2 * t + 1) * p) / 2 * (r * (r - 1) / 2))) =
      2 * (2 * (t * (t + 1) / 2)) +
        (2 * ((p ^ 2 + (2 * t + 1) * p) / 2)) * (2 * (r * (r + 1) / 2)) +
        (2 * ((p ^ 2 - (2 * t + 1) * p) / 2)) * (2 * (r * (r - 1) / 2)) := by ring
  rw [hmul, show 4 * ((p * r + t) * (p * r + t + 1) / 2) =
      2 * (2 * ((p * r + t) * (p * r + t + 1) / 2)) by ring,
    two_mul_nat_tri, two_mul_nat_tri, two_mul_nat_tri_sub_one, two_mul_nat_tri, hA, hB]
  zify [hleB]
  cases r with
  | zero => simp
  | succ m => simp; ring

private lemma psi_term_negSucc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {t : ℕ} (ht : t < (p - 1) / 2)
    (r : ℕ) :
    (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) *
        jacobiTerm ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * t + 1) * p) / 2))
          ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * t + 1) * p) / 2)) (Int.negSucc r) =
      (X : ℤ⟦X⟧) ^ ((p * (r + 1) - t - 1) * (p * (r + 1) - t - 1 + 1) / 2) := by
  have hp3 := odd_prime_ge_three hp hp2
  rw [jacobiTerm_negSucc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1
  have htp : t + 1 ≤ p := by omega
  have hposr : 1 ≤ r + 1 := Nat.succ_pos r
  have hlet : t + 1 ≤ p * (r + 1) := by nlinarith
  have hleB : (2 * t + 1) * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
  have ⟨hA, hB⟩ := two_mul_psi_AB hp hp2 t
  have h3 : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := by
    have h := two_mul_nat_tri (r + 1); rwa [show r + 1 + 1 = r + 2 by omega] at h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
  have hmul : 4 * (t * (t + 1) / 2 +
      ((p ^ 2 + (2 * t + 1) * p) / 2 * (r * (r + 1) / 2) +
        (p ^ 2 - (2 * t + 1) * p) / 2 * ((r + 1) * (r + 2) / 2))) =
      2 * (2 * (t * (t + 1) / 2)) +
        (2 * ((p ^ 2 + (2 * t + 1) * p) / 2)) * (2 * (r * (r + 1) / 2)) +
        (2 * ((p ^ 2 - (2 * t + 1) * p) / 2)) * (2 * ((r + 1) * (r + 2) / 2)) := by ring
  rw [hmul, show 4 * ((p * (r + 1) - t - 1) * (p * (r + 1) - t - 1 + 1) / 2) =
      2 * (2 * ((p * (r + 1) - t - 1) * (p * (r + 1) - t - 1 + 1) / 2)) by ring,
    two_mul_nat_tri, two_mul_nat_tri, h3, two_mul_nat_tri, hA, hB]
  zify [hleB, show t ≤ p * (r + 1) by omega, show 1 ≤ p * (r + 1) - t by omega]; ring

private lemma psi_term_diag {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    (X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
        expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ((X : ℤ⟦X⟧) ^ (m * (m + 1) / 2)) =
      (X : ℤ⟦X⟧) ^ ((p * m + (p - 1) / 2) * (p * m + (p - 1) / 2 + 1) / 2) := by
  rw [map_pow, expand_X, ← pow_mul, ← pow_add]; congr 1
  obtain ⟨s, rfl⟩ := hp.odd_of_ne_two hp2
  have hs1 : ((2 * s + 1) ^ 2 - 1) / 8 = s * (s + 1) / 2 := by
    have hs_pos : 1 ≤ 2 * s + 1 := by omega
    have h1 : 1 ≤ (2 * s + 1) ^ 2 := by nlinarith
    have hnum : (2 * s + 1) ^ 2 - 1 = 4 * (s * (s + 1)) := by
      zify [h1]; ring
    rw [hnum, show 8 = 4 * 2 by decide, Nat.mul_div_mul_left _ _ (by decide)]
  have hs2 : (2 * s + 1 - 1) / 2 = s := by omega
  rw [hs1, hs2]
  have h1 := two_mul_nat_tri s; have h2 := two_mul_nat_tri m
  have h3 := two_mul_nat_tri ((2 * s + 1) * m + s)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  linear_combination h1 + (2 * s + 1) ^ 2 * h2 - h3

/-- Cui–Gu $p$-dissection (`\eqref{eq7}`) of $\psi(q)$ for an odd prime $p$. -/
theorem ramanujanPsi_eq_sum_thetaF_add {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ramanujanPsi ℤ =
      (∑ t ∈ Finset.range ((p - 1) / 2), (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) *
        thetaF ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * t + 1) * p) / 2))
          ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * t + 1) * p) / 2))) +
        (X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi ℤ) := by
  have hp3 := odd_prime_ge_three hp hp2
  let S := Finset.range ((p - 1) / 2)
  let f : ℕ → ℤ → ℤ⟦X⟧ := fun t m ↦ (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) *
    jacobiTerm ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * t + 1) * p) / 2))
      ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * t + 1) * p) / 2)) m
  let g : ℕ → ℤ⟦X⟧ := fun t ↦ (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) *
    thetaF ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * t + 1) * p) / 2))
      ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * t + 1) * p) / 2))
  let d : ℕ → ℤ⟦X⟧ := fun m ↦ (X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
    expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ((X : ℤ⟦X⟧) ^ (m * (m + 1) / 2))
  let D : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
    expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi ℤ)
  have hterm : ∀ t ∈ S, HasSum (f t) (g t) := by
    intro t ht; rw [Finset.mem_range] at ht
    have hp9 : 9 ≤ p ^ 2 := by nlinarith
    have ht2 : 2 * t + 1 < p := by omega
    have hA : (p ^ 2 + (2 * t + 1) * p) / 2 ≠ 0 := by omega
    have hB : (p ^ 2 - (2 * t + 1) * p) / 2 ≠ 0 := by
      have : (2 * t + 1) * p + 2 ≤ p ^ 2 := by nlinarith
      omega
    have hjac := hasSum_jacobiTerm
      (by rw [map_pow (PowerSeries.constantCoeff : ℤ⟦X⟧ →+* ℤ),
        PowerSeries.constantCoeff_X, zero_pow hA])
      (by rw [map_pow (PowerSeries.constantCoeff : ℤ⟦X⟧ →+* ℤ),
        PowerSeries.constantCoeff_X, zero_pow hB])
    dsimp only [f, g]; rw [thetaF_def, hjac.tsum_eq]
    exact hasSum_mul_left _ hjac
  have hfin := hasSum_finset_prod S f g hterm
  have hdiag : HasSum d D := hasSum_mul_left _
    (hasSum_expand (hasSum_ramanujanPsi (R := ℤ)) (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
  have hboth : HasSum (Sum.elim (fun q : S × ℤ ↦ f q.1.1 q.2) d) ((∑ t ∈ S, g t) + D) :=
    HasSum.sum hfin hdiag
  have hsum_nat : HasSum (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2)) ((∑ t ∈ S, g t) + D) := by
    refine (psiSplitEquiv hp hp2).hasSum_iff.mp (hboth.congr_fun fun x ↦ ?_)
    rcases x with ⟨⟨t, ht⟩, (r | r)⟩ | m
    · change (X : ℤ⟦X⟧) ^ ((p * r + t) * (p * r + t + 1) / 2) =
        (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) *
          jacobiTerm ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * t + 1) * p) / 2))
            ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * t + 1) * p) / 2)) (Int.ofNat r)
      exact (psi_term_ofNat hp hp2 (Finset.mem_range.mp ht) r).symm
    · change (X : ℤ⟦X⟧) ^ ((p * (r + 1) - t - 1) * (p * (r + 1) - t - 1 + 1) / 2) =
        (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) *
          jacobiTerm ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * t + 1) * p) / 2))
            ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * t + 1) * p) / 2)) (Int.negSucc r)
      exact (psi_term_negSucc hp hp2 (Finset.mem_range.mp ht) r).symm
    · change (X : ℤ⟦X⟧) ^ ((p * m + (p - 1) / 2) * (p * m + (p - 1) / 2 + 1) / 2) =
        (X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ((X : ℤ⟦X⟧) ^ (m * (m + 1) / 2))
      exact (psi_term_diag hp hp2 m).symm
  conv_lhs => rw [ramanujanPsi_eq_tsum, hsum_nat.tsum_eq]

lemma ramanujanPsi_eq_sum_expand_add {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ramanujanPsi ℤ =
      (∑ t ∈ Finset.range ((p - 1) / 2), (X : ℤ⟦X⟧) ^ (t * (t + 1) / 2) *
        expand p hp.ne_zero (thetaF ((X : ℤ⟦X⟧) ^ ((p + (2 * t + 1)) / 2))
          ((X : ℤ⟦X⟧) ^ ((p - (2 * t + 1)) / 2)))) +
        (X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
          expand p hp.ne_zero (expand p hp.ne_zero (ramanujanPsi ℤ)) := by
  have hp3 := odd_prime_ge_three hp hp2
  conv_lhs => rw [ramanujanPsi_eq_sum_thetaF_add hp hp2, expand_expand_self hp.ne_zero]
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mem_range] at ht
  have hA : 0 < (p + (2 * t + 1)) / 2 := by omega
  have hB : 0 < (p - (2 * t + 1)) / 2 := by omega
  have hAp : p * ((p + (2 * t + 1)) / 2) = (p ^ 2 + (2 * t + 1) * p) / 2 := by
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
    rw [show (2 * k + 1 + (2 * t + 1)) / 2 = k + t + 1 by omega]
    rw [show (2 * k + 1) ^ 2 + (2 * t + 1) * (2 * k + 1) =
        2 * ((2 * k + 1) * (k + t + 1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hBp : p * ((p - (2 * t + 1)) / 2) = (p ^ 2 - (2 * t + 1) * p) / 2 := by
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
    rw [show 2 * k + 1 - (2 * t + 1) = 2 * (k - t) by omega,
      Nat.mul_div_cancel_left _ (by decide)]
    have ht2 : 2 * t + 1 ≤ 2 * k + 1 := by omega
    have hle : (2 * t + 1) * (2 * k + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
    rw [show (2 * k + 1) ^ 2 - (2 * t + 1) * (2 * k + 1) =
        2 * ((2 * k + 1) * (k - t)) by zify [hle, show t ≤ k by omega]; ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [← hAp, ← hBp, thetaF_X_pow_mul_p hp.ne_zero hA hB]

/-- Diagonal $p$-dissection of $\psi(q)$:
$\mathrm{dissect}_{p, (p^2 - 1)/8}(\psi(q)) = \psi(q^p)$. -/
theorem dissect_prime_ramanujanPsi_diag {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    dissect p ((p ^ 2 - 1) / 8) (ramanujanPsi ℤ) = expand p hp.ne_zero (ramanujanPsi ℤ) := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
  conv_lhs => arg 3; rw [ramanujanPsi_eq_sum_expand_add hp hp2]
  rw [dissect_add, dissect_sum, Finset.sum_eq_zero (fun t ht ↦ by
      rw [Finset.mem_range] at ht
      have hle : t ≤ ((2 * k + 1) - 3) / 2 := by omega
      exact dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero
        (fun h ↦ tri_not_modEq_p hp hp2 hle (by
          zify [Nat.one_le_pow 2 (2 * k + 1) hp.pos] at h; exact h)) _),
    zero_add, dissect_X_pow_mul_expand_self hp.ne_zero]

/-- Off-diagonal $p$-dissection of $\psi(q)$ for any $r \in \mathbb{N}$ not congruent modulo $p$
to $(p^2 - 1)/8$ or any triangular number $t(t+1)/2$ ($0 \le t \le (p - 3)/2$). -/
theorem dissect_prime_ramanujanPsi_off {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr1 : ¬ ((r : ℤ) ≡ ((p ^ 2 - 1) / 8 : ℤ) [ZMOD p]))
    (hr2 : ∀ t ≤ (p - 3) / 2, ¬ ((r : ℤ) ≡ (t * (t + 1) / 2 : ℤ) [ZMOD p])) :
    dissect p r (ramanujanPsi ℤ) = 0 := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
  have hcast8 : ((((2 * k + 1) ^ 2 - 1) / 8 : ℕ) : ℤ) = (((2 * k + 1) ^ 2 - 1) / 8 : ℤ) := by
    zify [Nat.one_le_pow 2 (2 * k + 1) hp.pos]
  have hcast_t : ∀ t : ℕ, (((t * (t + 1) / 2 : ℕ) : ℤ)) = (t * (t + 1) / 2 : ℤ) := fun t ↦ by
    push_cast; rfl
  rw [ramanujanPsi_eq_sum_expand_add hp hp2, dissect_add, dissect_sum,
    Finset.sum_eq_zero (fun t ht ↦ by
      rw [Finset.mem_range] at ht; have hr2t := hr2 t (by omega)
      exact dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero
        (fun h ↦ hr2t (hcast_t t ▸ h.symm)) _),
    zero_add,
    dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero (fun h ↦ hr1 (hcast8 ▸ h.symm)) _]

lemma expand_ramanujanPsi_eq_sum_expand_add {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : m ≠ 0) :
    expand m hm (ramanujanPsi ℤ) =
      (∑ t ∈ Finset.range ((p - 1) / 2),
        (X : ℤ⟦X⟧) ^ (m * (t * (t + 1) / 2)) *
          expand p hp.ne_zero
            (expand m hm
              (thetaF ((X : ℤ⟦X⟧) ^ ((p + (2 * t + 1)) / 2))
                ((X : ℤ⟦X⟧) ^ ((p - (2 * t + 1)) / 2))))) +
        (X : ℤ⟦X⟧) ^ (m * ((p ^ 2 - 1) / 8)) *
          expand p hp.ne_zero (expand p hp.ne_zero (expand m hm (ramanujanPsi ℤ))) := by
  have h := congrArg (expand m hm) (ramanujanPsi_eq_sum_expand_add hp hp2)
  rw [map_add, map_sum, map_mul, map_pow, expand_X, ← pow_mul] at h
  conv_lhs => rw [h]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_mul, map_pow, expand_X, ← pow_mul, expand_comm_prime hp.ne_zero hm]
  · rw [expand_comm_prime hp.ne_zero hm, expand_comm_prime hp.ne_zero hm]

private lemma natCast_negOnePow (n : ℕ) : ((n : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, ih, pow_succ']; ring

private lemma pentagonalSeries_eq_tsum_int :
    pentagonalSeries ℤ = ∑' k : ℤ, k.negOnePow • (X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat := by
  have h1 := hasSum_signedPentagonalSeries (R := ℤ)
  have h2 : HasSum (fun k : ℤ ↦ k.negOnePow • (X : ℤ⟦X⟧) ^ pentagonal (-k))
      (rescale (-1) (signedPentagonalSeries ℤ)) := by
    refine (hasSum_rescale h1 (-1)).congr_fun fun k ↦ ?_
    have hnp := natCast_negOnePow (pentagonal (-k))
    have hprod : C ((k.negOnePow * (pentagonal (-k) : ℤ).negOnePow : ℤˣ) : ℤ) =
        C (k.negOnePow : ℤ) * C ((-1 : ℤ) ^ pentagonal (-k)) := by
      rw [Units.val_mul, map_mul, hnp]
    rw [units_smul_eq_C_mul, units_smul_eq_C_mul, map_mul,
      show rescale (-1) (C ↑k.ceilHalf.negOnePow) = C ↑k.ceilHalf.negOnePow by
        ext n; cases n <;> simp,
      map_pow, rescale_X, map_neg, map_one, neg_one_mul, neg_pow,
      Int.negOnePow_ceilHalf_eq_negOnePow_mul_pentagonal_neg, hprod,
      mul_assoc (C (k.negOnePow : ℤ))]
    congr 1
    rw [map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  have h3 : rescale (-1) (signedPentagonalSeries ℤ) = pentagonalSeries ℤ := by
    rw [signedPentagonalSeries_def]; ext n
    simp only [coeff_rescale, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [h3] at h2
  rw [h2.tsum_eq.symm]; congr 1; funext k
  have hp := two_mul_natCast_pentagonal_neg k
  have hquad : 3 * k ^ 2 + k = k * (3 * k + 1) := by ring
  have heq : ((3 * k ^ 2 + k) / 2).toNat = pentagonal (-k) := by
    zify; rw [Int.toNat_of_nonneg (pent_nonneg k)]; omega
  rw [heq]

private def ellSplitEquiv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2) × ℤ ≃ ℤ where
  toFun q := (p : ℤ) * q.2 + q.1.1
  invFun k :=
    have hp0 : (0 : ℤ) < p := by omega
    have hr0 := Int.emod_nonneg (k + ((p : ℤ) - 1) / 2) hp0.ne'
    have hrp := Int.emod_lt_of_pos (k + ((p : ℤ) - 1) / 2) hp0
    have h2s : 2 * (((p : ℤ) - 1) / 2) = (p : ℤ) - 1 := by
      obtain ⟨s, rfl⟩ := hp.odd_of_ne_two (by omega); push_cast; omega
    ⟨⟨(k + ((p : ℤ) - 1) / 2) % (p : ℤ) - ((p : ℤ) - 1) / 2,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, (k + ((p : ℤ) - 1) / 2) / (p : ℤ)⟩
  left_inv q := by
    rcases q with ⟨⟨t, ht⟩, m⟩; rw [Finset.mem_Icc] at ht
    have hppos : 0 < (p : ℤ) := by omega
    have hsum : (p : ℤ) * m + t + ((p : ℤ) - 1) / 2 =
        (p : ℤ) * m + (t + ((p : ℤ) - 1) / 2) := by ring
    have hrem_nn : 0 ≤ t + ((p : ℤ) - 1) / 2 := by omega
    have hrem_lt : t + ((p : ℤ) - 1) / 2 < (p : ℤ) := by omega
    have hediv : ((p : ℤ) * m + t + ((p : ℤ) - 1) / 2) / (p : ℤ) = m := by
      rw [hsum, Int.mul_add_ediv_left _ _ hppos.ne',
        Int.ediv_eq_zero_of_lt hrem_nn hrem_lt, add_zero]
    have hemod : ((p : ℤ) * m + t + ((p : ℤ) - 1) / 2) % (p : ℤ) =
        t + ((p : ℤ) - 1) / 2 := by
      rw [hsum, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrem_nn hrem_lt]
    ext <;> simp [hediv, hemod]
  right_inv k := by
    change (p : ℤ) * ((k + ((p : ℤ) - 1) / 2) / (p : ℤ)) +
      ((k + ((p : ℤ) - 1) / 2) % (p : ℤ) - ((p : ℤ) - 1) / 2) = k
    have hdm := Int.mul_ediv_add_emod (k + ((p : ℤ) - 1) / 2) (p : ℤ); linarith

private lemma ell_term_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {t : ℤ} (ht : t ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)) (m : ℤ) :
    t.negOnePow •
        ((X : ℤ⟦X⟧) ^ ((3 * t ^ 2 + t) / 2).toNat *
          jacobiTerm (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat)
            (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat) m) =
      ((p : ℤ) * m + t).negOnePow •
        (X : ℤ⟦X⟧) ^ ((3 * ((p : ℤ) * m + t) ^ 2 + ((p : ℤ) * m + t)) / 2).toNat := by
  rw [Finset.mem_Icc] at ht
  have hm_sign : (-1 : ℤ) ^ m.natAbs = (m.negOnePow : ℤ) := by
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, natCast_negOnePow]
    | negSucc n =>
      rw [Int.negSucc_eq, Int.natAbs_neg, ← Nat.cast_succ, Int.natAbs_natCast, Int.negOnePow_neg,
        natCast_negOnePow]
  have hm_sign' : (-1 : ℤ⟦X⟧) ^ m.natAbs = C (m.negOnePow : ℤ) := by
    rw [← hm_sign, map_pow, map_neg, map_one]
  have hsign : t.negOnePow * m.negOnePow = ((p : ℤ) * m + t).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega); exact ⟨-k * m, by push_cast; ring⟩
  have hprod : C (t.negOnePow : ℤ) * ((X : ℤ⟦X⟧) ^ ((3 * t ^ 2 + t) / 2).toNat *
      (C (m.negOnePow : ℤ) *
        jacobiTerm ((X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat)
          ((X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat) m)) =
      C (((p : ℤ) * m + t).negOnePow : ℤ) * ((X : ℤ⟦X⟧) ^ ((3 * t ^ 2 + t) / 2).toNat *
        jacobiTerm ((X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat)
          ((X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat) m) := by
    rw [← hsign, Units.val_mul, map_mul]; ring
  rw [jacobiTerm_neg_neg, hm_sign', units_smul_eq_C_mul, units_smul_eq_C_mul, hprod]; congr 1
  have hA : 2 * ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2) = 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p := by
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
    exact Int.mul_ediv_cancel' ⟨(2 * k + 1) * (3 * k + 3 * t + 2), by push_cast; ring⟩
  have hB : 2 * ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2) = 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p := by
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
    exact Int.mul_ediv_cancel' ⟨(2 * k + 1) * (3 * k - 3 * t + 1), by push_cast; ring⟩
  have hp5z : (5 : ℤ) ≤ p := by omega
  have hlo2 : -((p : ℤ) - 1) ≤ 2 * t := by omega
  have hhi2 : 2 * t ≤ (p : ℤ) - 1 := by omega
  have hAn : 0 ≤ (3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2 := by
    have : 0 ≤ 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p := by nlinarith
    omega
  have hBn : 0 ≤ (3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2 := by
    have : 0 ≤ 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p := by nlinarith
    omega
  have ht2 := two_mul_pent t; have htn := pent_nonneg t
  have hk2 := two_mul_pent ((p : ℤ) * m + t); have hkn := pent_nonneg ((p : ℤ) * m + t)
  cases m with
  | ofNat r =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add] at hk2 hkn ⊢
    congr 1
    cases r with
    | zero => simp
    | succ s =>
      have hr1 : (2 : ℤ) * (((s + 1) * (s + 2) / 2 : ℕ) : ℤ) = ((s : ℤ) + 1) * ((s : ℤ) + 2) := by
        exact_mod_cast two_mul_nat_tri (s + 1)
      have hr2 : (2 : ℤ) * (((s + 1) * s / 2 : ℕ) : ℤ) = ((s : ℤ) + 1) * (s : ℤ) := by
        have h := two_mul_nat_tri_sub_one (s + 1)
        simp only [Nat.add_sub_cancel] at h; exact_mod_cast h
      simp only [Nat.add_sub_cancel]
      zify at hr1 hr2 ⊢
      push_cast at hk2 hkn
      rw [Int.toNat_of_nonneg htn, Int.toNat_of_nonneg hAn, Int.toNat_of_nonneg hBn,
        Int.toNat_of_nonneg hkn, show (s : ℤ) + 1 + 1 = (s : ℤ) + 2 by ring]
      apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
      linear_combination 2 * ht2 + 2 * ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2) * hr1 +
        ((s : ℤ) + 1) * ((s : ℤ) + 2) * hA + 2 * ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2) * hr2 +
        ((s : ℤ) + 1) * (s : ℤ) * hB - 2 * hk2
  | negSucc r =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    rw [Int.negSucc_eq] at hk2 hkn
    have hr1 : (2 : ℤ) * ((r * (r + 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) + 1) := by
      exact_mod_cast two_mul_nat_tri r
    have hr2 : (2 : ℤ) * (((r + 1) * (r + 2) / 2 : ℕ) : ℤ) = ((r : ℤ) + 1) * ((r : ℤ) + 2) := by
      have h := two_mul_nat_tri (r + 1); rw [show r + 1 + 1 = r + 2 by omega] at h; exact_mod_cast h
    zify at hr1 hr2 ⊢
    rw [Int.negSucc_eq, Int.toNat_of_nonneg htn, Int.toNat_of_nonneg hAn, Int.toNat_of_nonneg hBn,
      Int.toNat_of_nonneg hkn]
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination 2 * ht2 + 2 * ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2) * hr1 +
      (r : ℤ) * ((r : ℤ) + 1) * hA + 2 * ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2) * hr2 +
      ((r : ℤ) + 1) * ((r : ℤ) + 2) * hB - 2 * hk2

private lemma ell_one_eq_sum_Icc_thetaF {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ell 1 one_ne_zero ℤ =
      ∑ t ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2),
        t.negOnePow • ((X : ℤ⟦X⟧) ^ ((3 * t ^ 2 + t) / 2).toNat *
          thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat)
            (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat)) := by
  let S := Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)
  let f : ℤ → ℤ → ℤ⟦X⟧ := fun t m ↦ t.negOnePow • ((X : ℤ⟦X⟧) ^ ((3 * t ^ 2 + t) / 2).toNat *
    jacobiTerm (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat)
      (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat) m)
  let g : ℤ → ℤ⟦X⟧ := fun t ↦ t.negOnePow • ((X : ℤ⟦X⟧) ^ ((3 * t ^ 2 + t) / 2).toNat *
    thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat)
      (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat))
  have hterm : ∀ t ∈ S, HasSum (f t) (g t) := by
    intro t ht; rw [Finset.mem_Icc] at ht
    have hp5z : (5 : ℤ) ≤ p := by omega
    have hlo2 : -((p : ℤ) - 1) ≤ 2 * t := by omega
    have hhi2 : 2 * t ≤ (p : ℤ) - 1 := by omega
    have hA : ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat ≠ 0 := by
      have : 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p ≥ 2 := by nlinarith
      omega
    have hB : ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat ≠ 0 := by
      have : 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p ≥ 2 := by nlinarith
      omega
    have hjac := hasSum_jacobiTerm
      (by rw [map_neg (PowerSeries.constantCoeff : ℤ⟦X⟧ →+* ℤ),
        map_pow (PowerSeries.constantCoeff : ℤ⟦X⟧ →+* ℤ),
        PowerSeries.constantCoeff_X, zero_pow hA, neg_zero])
      (by rw [map_neg (PowerSeries.constantCoeff : ℤ⟦X⟧ →+* ℤ),
        map_pow (PowerSeries.constantCoeff : ℤ⟦X⟧ →+* ℤ),
        PowerSeries.constantCoeff_X, zero_pow hB, neg_zero])
    dsimp only [f, g]; rw [thetaF_def, hjac.tsum_eq]
    exact hasSum_units_smul_mul_left t.negOnePow _ hjac
  have hprod := hasSum_finset_prod S f g hterm
  have hsum_int :
      HasSum (fun k : ℤ ↦ k.negOnePow • (X : ℤ⟦X⟧) ^ ((3 * k ^ 2 + k) / 2).toNat)
        (∑ t ∈ S, g t) := by
    refine (ellSplitEquiv hp hp5).hasSum_iff.mp (hprod.congr_fun fun q ↦ ?_)
    change ((p : ℤ) * q.2 + q.1.1).negOnePow •
        (X : ℤ⟦X⟧) ^ ((3 * ((p : ℤ) * q.2 + q.1.1) ^ 2 + ((p : ℤ) * q.2 + q.1.1)) / 2).toNat =
      (q.1.1).negOnePow • ((X : ℤ⟦X⟧) ^ ((3 * q.1.1 ^ 2 + q.1.1) / 2).toNat *
        jacobiTerm (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * q.1.1 + 1) * p) / 2).toNat)
          (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * q.1.1 + 1) * p) / 2).toNat) q.2)
    exact (ell_term_eq hp hp5 q.1.2 q.2).symm
  rw [ell_one, pentagonalSeries_eq_tsum_int, hsum_int.tsum_eq]

private lemma thetaF_ell_one_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    thetaF (-(X : R⟦X⟧)) (-(X : R⟦X⟧) ^ 2) = ell 1 one_ne_zero R := by
  rw [thetaF_eq_tprod (by simp) (by simp), ell_one, ← WithPiTopology.tprod_one_sub_X_pow R,
    tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) (g := fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (i + 1))
      (fun d ↦ ⟨d + 1, fun i _ ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  have h1 : -(X : R⟦X⟧) * -(X : R⟦X⟧) ^ 2 = (X : R⟦X⟧) ^ 3 := by ring
  rw [h1]
  have ha : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 3) ^ (n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + 2 + 1)) := by
    congr 1; funext n; rw [← pow_mul]; congr 2
  have hb : (∏' n : ℕ, (1 + -(X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + 0 + 1)) := by
    congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
  have hc : (∏' n : ℕ, (1 + -(X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 3) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (3 * n + 1 + 1)) := by
    congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_add, add_comm 2, ← sub_eq_add_neg]
  rw [ha, hb, hc]; ring

private lemma pivot_term_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (cuiGuPivot p).negOnePow •
        ((X : ℤ⟦X⟧) ^ ((3 * (cuiGuPivot p) ^ 2 + cuiGuPivot p) / 2).toNat *
          thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * cuiGuPivot p + 1) * p) / 2).toNat)
            (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * cuiGuPivot p + 1) * p) / 2).toNat)) =
      (cuiGuPivot p).negOnePow •
        ((X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 24) * ell (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ℤ) := by
  congr 2
  · rw [pentagonal_cuiGuPivot hp hp5]
    have hcast : ((p ^ 2 - 1) / 24 : ℤ) = (((p ^ 2 - 1) / 24 : ℕ) : ℤ) := by
      zify [Nat.one_le_pow 2 p hp.pos]
    rw [hcast, Int.toNat_natCast]
  · have h6 := six_mul_cuiGuPivot_add_one hp hp5
    have hswap : thetaF (-(X : ℤ⟦X⟧) ^ (p ^ 2)) (-(X : ℤ⟦X⟧) ^ (2 * p ^ 2)) =
        ell (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ℤ := by
      have h := thetaF_neg_X_pow_mul_p (pow_ne_zero 2 hp.ne_zero)
        (by omega : 0 < 1) (by omega : 0 < 2)
      rw [mul_comm (p ^ 2) 2, pow_one, thetaF_ell_one_eq, expand_ell,
        ell_congr _ (pow_ne_zero 2 hp.ne_zero) (mul_one _), mul_one] at h
      exact h
    split_ifs at h6 with h1
    · rw [h6]
      have hA : ((3 * (p : ℤ) ^ 2 + (p : ℤ) * p) / 2).toNat = 2 * p ^ 2 := by
        rw [show 3 * (p : ℤ) ^ 2 + (p : ℤ) * p = ((2 * p ^ 2 : ℕ) : ℤ) * 2 by push_cast; ring,
          Int.mul_ediv_cancel _ (by decide), Int.toNat_natCast]
      have hB : ((3 * (p : ℤ) ^ 2 - (p : ℤ) * p) / 2).toNat = p ^ 2 := by
        rw [show 3 * (p : ℤ) ^ 2 - (p : ℤ) * p = ((p ^ 2 : ℕ) : ℤ) * 2 by push_cast; ring,
          Int.mul_ediv_cancel _ (by decide), Int.toNat_natCast]
      rw [hA, hB, thetaF_def]
      conv_lhs => arg 1; ext m; rw [← jacobiTerm_neg]
      rw [show (∑' m : ℤ, jacobiTerm (-(X : ℤ⟦X⟧) ^ (p ^ 2)) (-(X : ℤ⟦X⟧) ^ (2 * p ^ 2)) (-m)) =
          ∑' m : ℤ, jacobiTerm (-(X : ℤ⟦X⟧) ^ (p ^ 2)) (-(X : ℤ⟦X⟧) ^ (2 * p ^ 2)) m from
        (Equiv.neg ℤ).tsum_eq _, ← thetaF_def]
      exact hswap
    · rw [h6]
      have hA : ((3 * (p : ℤ) ^ 2 + -(p : ℤ) * p) / 2).toNat = p ^ 2 := by
        rw [show 3 * (p : ℤ) ^ 2 + -(p : ℤ) * p = ((p ^ 2 : ℕ) : ℤ) * 2 by push_cast; ring,
          Int.mul_ediv_cancel _ (by decide), Int.toNat_natCast]
      have hB : ((3 * (p : ℤ) ^ 2 - -(p : ℤ) * p) / 2).toNat = 2 * p ^ 2 := by
        rw [show 3 * (p : ℤ) ^ 2 - -(p : ℤ) * p = ((2 * p ^ 2 : ℕ) : ℤ) * 2 by push_cast; ring,
          Int.mul_ediv_cancel _ (by decide), Int.toNat_natCast]
      rw [hA, hB]; exact hswap

/-- Cui–Gu $p$-dissection (`\eqref{eq8}`) of $\ell_1 = (q; q)_\infty$ for a prime $p \ge 5$. -/
theorem ell_one_eq_sum_thetaF_add {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ell 1 one_ne_zero ℤ =
      (∑ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase (cuiGuPivot p),
        t.negOnePow •
          ((X : ℤ⟦X⟧) ^ ((3 * t ^ 2 + t) / 2).toNat *
            thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat)
              (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat))) +
        (cuiGuPivot p).negOnePow •
          ((X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 24) *
            ell (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ℤ) := by
  rw [ell_one_eq_sum_Icc_thetaF hp hp5, ← Finset.add_sum_erase _ _ (cuiGuPivot_mem_Icc hp hp5),
    pivot_term_eq hp hp5, add_comm]

private lemma ell_sq_eq_expand_expand {p : ℕ} (hp : p ≠ 0) :
    ell (p ^ 2) (pow_ne_zero 2 hp) ℤ = expand p hp (expand p hp (ell 1 one_ne_zero ℤ)) := by
  rw [ell_def, ell_one, expand_expand_self hp]

lemma ell_one_eq_sum_expand_add {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ell 1 one_ne_zero ℤ =
      (∑ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase (cuiGuPivot p),
        t.negOnePow • ((X : ℤ⟦X⟧) ^ ((3 * t ^ 2 + t) / 2).toNat * expand p hp.ne_zero
          (thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) + (6 * t + 1)) / 2).toNat)
            (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) - (6 * t + 1)) / 2).toNat)))) +
        (cuiGuPivot p).negOnePow • ((X : ℤ⟦X⟧) ^ ((p ^ 2 - 1) / 24) *
          expand p hp.ne_zero (expand p hp.ne_zero (ell 1 one_ne_zero ℤ))) := by
  conv_lhs => rw [ell_one_eq_sum_thetaF_add hp hp5, ell_sq_eq_expand_expand hp.ne_zero]
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_erase, Finset.mem_Icc] at ht; obtain ⟨_, ht1, ht2⟩ := ht
  have hA0 : 0 < ((3 * (p : ℤ) + (6 * t + 1)) / 2).toNat := by omega
  have hB0 : 0 < ((3 * (p : ℤ) - (6 * t + 1)) / 2).toNat := by omega
  have hAp : p * ((3 * (p : ℤ) + (6 * t + 1)) / 2).toNat =
      ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat := by
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at ht1 ht2
    have h1 : (3 * (2 * (k : ℤ) + 1) + (6 * t + 1)) / 2 = 3 * (k : ℤ) + 3 * t + 2 := by omega
    have h2 : (3 * (2 * (k : ℤ) + 1) ^ 2 + (6 * t + 1) * (2 * (k : ℤ) + 1)) / 2 =
        (2 * (k : ℤ) + 1) * (3 * (k : ℤ) + 3 * t + 2) :=
      Int.ediv_eq_of_eq_mul_left (by decide) (by ring)
    have hp1 : 0 ≤ 3 * (2 * (k : ℤ) + 1) + (6 * t + 1) := by omega
    have hp2 : (0 : ℤ) ≤ 2 * (k : ℤ) + 1 := by omega
    have hnn : 0 ≤ 3 * (2 * (k : ℤ) + 1) ^ 2 + (6 * t + 1) * (2 * (k : ℤ) + 1) := by nlinarith
    zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), h1, h2]
  have hBp : p * ((3 * (p : ℤ) - (6 * t + 1)) / 2).toNat =
      ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat := by
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at ht1 ht2
    have h1 : (3 * (2 * (k : ℤ) + 1) - (6 * t + 1)) / 2 = 3 * (k : ℤ) - 3 * t + 1 := by omega
    have h2 : (3 * (2 * (k : ℤ) + 1) ^ 2 - (6 * t + 1) * (2 * (k : ℤ) + 1)) / 2 =
        (2 * (k : ℤ) + 1) * (3 * (k : ℤ) - 3 * t + 1) :=
      Int.ediv_eq_of_eq_mul_left (by decide) (by ring)
    have hp1 : 0 ≤ 3 * (2 * (k : ℤ) + 1) - (6 * t + 1) := by omega
    have hp2 : (0 : ℤ) ≤ 2 * (k : ℤ) + 1 := by omega
    have hnn : 0 ≤ 3 * (2 * (k : ℤ) + 1) ^ 2 - (6 * t + 1) * (2 * (k : ℤ) + 1) := by nlinarith
    zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), h1, h2]
  rw [← hAp, ← hBp, thetaF_neg_X_pow_mul_p hp.ne_zero hA0 hB0]

/-- Diagonal $p$-dissection of $\ell_1$:
$\mathrm{dissect}_{p, (p^2 - 1)/24}(\ell_1) = (-1)^{(\pm p - 1)/6} \ell_p$. -/
theorem dissect_prime_ell_one_diag {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    dissect p ((p ^ 2 - 1) / 24) (ell 1 one_ne_zero ℤ) =
      (cuiGuPivot p).negOnePow • expand p hp.ne_zero (ell 1 one_ne_zero ℤ) := by
  have hcast24 : (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = (((p : ℤ) ^ 2 - 1) / 24 : ℤ) := by
    zify [Nat.one_le_pow 2 p hp.pos]
  conv_lhs => arg 3; rw [ell_one_eq_sum_expand_add hp hp5]
  rw [dissect_add, dissect_sum, Finset.sum_eq_zero (fun t ht ↦ by
      rw [Finset.mem_erase] at ht
      rw [dissect_units_smul, dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
      rw [Int.toNat_of_nonneg (pent_nonneg t), hcast24]
      exact pentagonal_not_modEq_p hp hp5 ht.2 ht.1),
    zero_add, dissect_units_smul, dissect_X_pow_mul_expand_self hp.ne_zero]

/-- Off-diagonal $p$-dissection of $\ell_1$ for any $r \in \mathbb{N}$ not congruent modulo $p$
to any pentagonal exponent $(3t^2 + t)/2$ ($-(p - 1)/2 \le t \le (p - 1)/2$). -/
theorem dissect_prime_ell_one_off {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : ∀ t ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2),
      ¬ ((r : ℤ) ≡ (3 * t ^ 2 + t) / 2 [ZMOD p])) :
    dissect p r (ell 1 one_ne_zero ℤ) = 0 := by
  have hcast24 : (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = ((p ^ 2 - 1) / 24 : ℤ) := by
    zify [Nat.one_le_pow 2 p hp.pos]
  rw [ell_one_eq_sum_expand_add hp hp5, dissect_add, dissect_sum,
    Finset.sum_eq_zero (fun t ht ↦ by
      rw [Finset.mem_erase] at ht
      rw [dissect_units_smul, dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
      rw [Int.toNat_of_nonneg (pent_nonneg t)]; exact fun h ↦ hr t ht.2 h.symm),
    zero_add, dissect_units_smul, dissect_X_pow_mul_expand_of_not_modEq hp.ne_zero ?_ _, smul_zero]
  intro h
  exact hr (cuiGuPivot p) (cuiGuPivot_mem_Icc hp hp5)
    (pentagonal_cuiGuPivot hp hp5 ▸ hcast24 ▸ h.symm)

lemma ell_eq_sum_expand_add {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : m ≠ 0) :
    ell m hm ℤ =
      (∑ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase (cuiGuPivot p),
        t.negOnePow • ((X : ℤ⟦X⟧) ^ (m * ((3 * t ^ 2 + t) / 2).toNat) * expand p hp.ne_zero
          (expand m hm (thetaF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) + (6 * t + 1)) / 2).toNat)
            (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) - (6 * t + 1)) / 2).toNat))))) +
        (cuiGuPivot p).negOnePow • ((X : ℤ⟦X⟧) ^ (m * ((p ^ 2 - 1) / 24)) *
          expand p hp.ne_zero (expand p hp.ne_zero (ell m hm ℤ))) := by
  have h1 : expand m hm (ell 1 one_ne_zero ℤ) = ell m hm ℤ := by
    rw [expand_ell, ell_congr _ hm (mul_one m)]
  have h := congrArg (expand m hm) (ell_one_eq_sum_expand_add hp hp5)
  simp only [units_smul_eq_C_mul, map_add, map_sum, map_mul, expand_C, map_pow,
    expand_X, ← pow_mul] at h
  conv_lhs => rw [← h1, h]
  simp only [units_smul_eq_C_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [expand_comm_prime hp.ne_zero hm]
  · rw [expand_comm_prime hp.ne_zero hm, expand_comm_prime hp.ne_zero hm, h1]

end CuiGuLemmas

end Papers.arxiv_2507_10020
