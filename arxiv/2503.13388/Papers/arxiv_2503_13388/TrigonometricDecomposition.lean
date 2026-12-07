module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Binary Bijection and Trigonometric Integral Decomposition

Formalization of the little-endian binary bijection $b_n : \mathbb{Z}_{2^n} \to \mathbb{Z}_2^n$
and the trigonometric decomposition of probability density integrals on dyadic subintervals of
$[0, 1]$ from Section 3 and Section 4.1 of Falcó, Falcó--Pomares, and Matthies
(`arXiv:2503.13388v5`).

## Main declarations

- `binaryEquiv`: little-endian equivalence `Fin (2 ^ n) ≃ (Fin n → Fin 2)`
  mapping $k = \sum_{i=0}^{n-1} z_i 2^i$ to $(z_0, \dots, z_{n-1})$, together with
  evaluation and inversion lemmas (`binaryEquiv_apply`, `binaryEquiv_symm_apply`,
  `binaryEquiv_zero`, `binaryEquiv_symm_zero`, `binaryEquiv_symm_cons`).
- `bitSuffix`: suffix extraction $(z_{j+1}, \dots, z_{n-1})$ of a bit vector.
- `trigAmp`: trigonometric amplitude function
  $\mathsf{T}_z(x) = (\cos x)^{1-z} (\sin x)^z$, with evaluation, Pythagorean
  identity, nonnegativity, and `arccos ∘ sqrt` squared-amplitude lemmas.
- `dyadicPoint`, `dyadicInterval`: dyadic grid points $k / 2^\ell$
  and closed subintervals $[k / 2^\ell, (k + 1) / 2^\ell]$.
- `binaryEquiv_two_mul`, `binaryEquiv_two_mul_add_one`,
  `binaryEquiv_two_mul_add_two`: binary shift identities.
- `dyadicInterval_union`, `integral_dyadicInterval_split`,
  `sum_integral_dyadicPoint_eq`: dyadic interval splitting and partition additivity
  (`\label{corolario1}` and `\eqref{interval:decomposition}`).
- `binaryEquiv_drop`: truncation of the $s$ least significant bits via
  $\lfloor k / 2^s \rfloor$.
- `groverAngle`, `sum_prod_trigAmp_sq_eq_one`,
  `rudolph_grover_proposition`, `exists_grover_rudolph_angles`:
  Grover--Rudolph angle parameters in $[0, \pi / 2]$ and the recursive trigonometric product
  decomposition (`\label{Rudolph-Grover-Proposition}`, `\eqref{eq:proposition}`,
  `\eqref{eq:proposition2}`).

All results are proved under standard Lean axioms.

## Source correspondence

- `article_v5.tex` (`arXiv:2503.13388v5`), Section 3
  (lines 745--752): binary bijection $b_n$.
- `article_v5.tex` (`arXiv:2503.13388v5`), Section 4.1
  (lines 1085--1280): trigonometric amplitude $\mathsf{T}_z(x)$, Lemma,
  Corollary, integral splitting (`\eqref{interval:decomposition}`),
  decomposition lemma, and Theorem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_13388

/-! ### Little-Endian Binary Bijection -/

/-- Upper bound $\sum_{i=0}^{n-1} z_i 2^i < 2^n$ for any $n$-bit vector $z \in \mathbb{Z}_2^n$. -/
theorem sum_bit_mul_two_pow_lt :
    ∀ (n : ℕ) (z : Fin n → Fin 2), ∑ i : Fin n, (z i).val * 2 ^ i.val < 2 ^ n
  | 0, _ => by simp
  | n + 1, z => by
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin n, (z i.succ).val * 2 ^ (i.succ).val =
        2 * ∑ i : Fin n, (z i.succ).val * 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.pow_succ]
      ring
    rw [htail, Fin.val_zero, pow_zero, mul_one, Nat.pow_succ]
    have h0 : (z 0).val < 2 := (z 0).isLt
    have hrec : ∑ i : Fin n, (z i.succ).val * 2 ^ i.val < 2 ^ n :=
      sum_bit_mul_two_pow_lt n (fun i => z i.succ)
    omega

private lemma sum_mod_two_mul_two_pow :
    ∀ (n m : ℕ), ∑ i : Fin n, ((m / 2 ^ i.val) % 2) * 2 ^ i.val = m % 2 ^ n
  | 0, m => by simp [Nat.mod_one]
  | n + 1, m => by
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin n, ((m / 2 ^ (i.succ).val) % 2) * 2 ^ (i.succ).val =
        2 * ∑ i : Fin n, (((m / 2) / 2 ^ i.val) % 2) * 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiv : m / 2 ^ (i.succ).val = (m / 2) / 2 ^ i.val := by
        rw [Fin.val_succ, Nat.pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hdiv, Fin.val_succ, Nat.pow_succ]
      ring
    rw [htail, sum_mod_two_mul_two_pow n (m / 2)]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Nat.pow_succ]
    have hlt : m % 2 + 2 * ((m / 2) % 2 ^ n) < 2 ^ n * 2 := by
      have h1 : m % 2 < 2 := Nat.mod_lt m (by omega)
      have h2 : (m / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt (m / 2) (Nat.two_pow_pos n)
      omega
    have heq : m = 2 ^ n * 2 * ((m / 2) / 2 ^ n) + (m % 2 + 2 * ((m / 2) % 2 ^ n)) := by
      have h1 : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      have h2 : m / 2 = 2 ^ n * ((m / 2) / 2 ^ n) + (m / 2) % 2 ^ n :=
        (Nat.div_add_mod (m / 2) (2 ^ n)).symm
      calc m = 2 * (2 ^ n * ((m / 2) / 2 ^ n) + (m / 2) % 2 ^ n) + m % 2 := by rw [← h2, ← h1]
        _ = 2 ^ n * 2 * ((m / 2) / 2 ^ n) + (m % 2 + 2 * ((m / 2) % 2 ^ n)) := by ring
    conv_rhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma bit_sum_bit_mul_two_pow :
    ∀ (n : ℕ) (z : Fin n → Fin 2) (j : Fin n),
      ((∑ i : Fin n, (z i).val * 2 ^ i.val) / 2 ^ j.val) % 2 = (z j).val
  | 0, _, j => Fin.elim0 j
  | n + 1, z, j => by
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin n, (z i.succ).val * 2 ^ (i.succ).val =
        2 * ∑ i : Fin n, (z i.succ).val * 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.pow_succ]
      ring
    rw [htail, Fin.val_zero, pow_zero, mul_one]
    have h0 : (z 0).val < 2 := (z 0).isLt
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      omega
    · intro k
      rw [Fin.val_succ, Nat.pow_succ, mul_comm (2 ^ k.val) 2, ← Nat.div_div_eq_div_mul]
      have hdiv2 : ((z 0).val + 2 * ∑ i : Fin n, (z i.succ).val * 2 ^ i.val) / 2 =
          ∑ i : Fin n, (z i.succ).val * 2 ^ i.val := by
        omega
      rw [hdiv2]
      exact bit_sum_bit_mul_two_pow n (fun i => z i.succ) k

/-- Little-endian binary representation equivalence `b_n : Fin (2 ^ n) ≃ (Fin n → Fin 2)`
mapping $k = \sum_{i=0}^{n-1} z_i 2^i$ to $z = (z_0, \dots, z_{n-1})$. -/
def binaryEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Fin 2) where
  toFun k i := ⟨(k.val / 2 ^ i.val) % 2, Nat.mod_lt _ (by omega)⟩
  invFun z := ⟨∑ i : Fin n, (z i).val * 2 ^ i.val, sum_bit_mul_two_pow_lt n z⟩
  left_inv k := by
    ext
    exact (sum_mod_two_mul_two_pow n k.val).trans (Nat.mod_eq_of_lt k.isLt)
  right_inv z := by
    ext j
    exact bit_sum_bit_mul_two_pow n z j

@[simp]
theorem binaryEquiv_apply (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    binaryEquiv n k i = ⟨(k.val / 2 ^ i.val) % 2, Nat.mod_lt _ (by omega)⟩ := by
  rw [binaryEquiv]
  rfl

@[simp]
theorem binaryEquiv_zero (n : ℕ) : binaryEquiv n 0 = 0 := by
  ext i
  simp

/-- The inverse binary bijection maps the all-zero bit vector to `0`. -/
theorem binaryEquiv_symm_zero (n : ℕ) : (binaryEquiv n).symm 0 = 0 := by
  apply (binaryEquiv n).injective
  simp

/-- Prepending a least significant bit `b` to `w` corresponds to
`b + 2 * (binaryEquiv n).symm w`. -/
theorem binaryEquiv_symm_cons {n : ℕ} (b : Fin 2) (w : Fin n → Fin 2) :
    (binaryEquiv (n + 1)).symm (Fin.cons b w) =
      ⟨b.val + 2 * ((binaryEquiv n).symm w).val, by
        have hb : b.val < 2 := b.isLt
        have hw : ((binaryEquiv n).symm w).val < 2 ^ n := ((binaryEquiv n).symm w).isLt
        rw [Nat.pow_succ]
        omega⟩ := by
  apply (binaryEquiv (n + 1)).injective
  rw [Equiv.apply_symm_apply]
  ext j
  refine Fin.cases ?_ ?_ j
  · simp only [Fin.cons_zero, binaryEquiv_apply, Fin.val_zero, pow_zero, Nat.div_one]
    have hb : b.val < 2 := b.isLt
    omega
  · intro i
    rw [Fin.cons_succ, binaryEquiv_apply]
    simp only [Fin.val_succ]
    rw [Nat.pow_succ, mul_comm (2 ^ i.val) 2, ← Nat.div_div_eq_div_mul]
    have hb : b.val < 2 := b.isLt
    have hdiv2 : (b.val + 2 * ((binaryEquiv n).symm w).val) / 2 =
        ((binaryEquiv n).symm w).val := by
      omega
    rw [hdiv2]
    have hi : binaryEquiv n ((binaryEquiv n).symm w) i = w i :=
      congrFun (Equiv.apply_symm_apply (binaryEquiv n) w) i
    rw [binaryEquiv_apply] at hi
    exact (congrArg Fin.val hi).symm

@[simp]
theorem binaryEquiv_symm_apply (n : ℕ) (z : Fin n → Fin 2) :
    (binaryEquiv n).symm z =
      ⟨∑ i : Fin n, (z i).val * 2 ^ i.val, sum_bit_mul_two_pow_lt n z⟩ := by
  rw [binaryEquiv]
  rfl

/-- Suffix $(z_{j+1}, \dots, z_{n-1})$ of a length-$n$ binary word $z$ strictly after index $j$. -/
def bitSuffix {n : ℕ} (z : Fin n → Fin 2) (j : Fin n) : Fin (n - 1 - j.val) → Fin 2 :=
  fun i => z ⟨j.val + 1 + i.val, by omega⟩

theorem bitSuffix_def {n : ℕ} (z : Fin n → Fin 2) (j : Fin n) :
    bitSuffix z j = fun i => z ⟨j.val + 1 + i.val, by omega⟩ := by
  rfl

@[simp]
theorem bitSuffix_apply {n : ℕ} (z : Fin n → Fin 2) (j : Fin n) (i : Fin (n - 1 - j.val)) :
    bitSuffix z j i = z ⟨j.val + 1 + i.val, by omega⟩ := by
  rw [bitSuffix_def]

/-! ### Trigonometric Amplitude Function -/

/-- Trigonometric amplitude function $\mathsf{T}_z(x) = (\cos x)^{1-z} (\sin x)^z$. -/
noncomputable def trigAmp (z : Fin 2) (x : ℝ) : ℝ :=
  (Real.cos x) ^ (1 - z.val) * (Real.sin x) ^ z.val

theorem trigAmp_def (z : Fin 2) (x : ℝ) :
    trigAmp z x = (Real.cos x) ^ (1 - z.val) * (Real.sin x) ^ z.val := by
  rfl

@[simp]
theorem trigAmp_zero (x : ℝ) : trigAmp 0 x = Real.cos x := by
  rw [trigAmp_def]
  simp

@[simp]
theorem trigAmp_one (x : ℝ) : trigAmp 1 x = Real.sin x := by
  rw [trigAmp_def]
  simp

/-- Pythagorean identity $\mathsf{T}_0(x)^2 + \mathsf{T}_1(x)^2 = 1$. -/
theorem trigAmp_sq_add (x : ℝ) : trigAmp 0 x ^ 2 + trigAmp 1 x ^ 2 = 1 := by
  simp [Real.cos_sq_add_sin_sq]

/-- Sum of squared trigonometric amplitudes over $z \in \mathbb{Z}_2$ equals $1$. -/
theorem sum_fin_two_trigAmp_sq (x : ℝ) : ∑ z : Fin 2, trigAmp z x ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  exact trigAmp_sq_add x

/-- Nonnegativity of $\mathsf{T}_z(x)$ on $[0, \pi / 2]$. -/
theorem trigAmp_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (z : Fin 2) : 0 ≤ trigAmp z x := by
  rw [trigAmp_def]
  have hcos : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hsin : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  exact mul_nonneg (pow_nonneg hcos _) (pow_nonneg hsin _)

/-- Squared amplitudes at $\theta = \arccos \sqrt{p}$ for $p \in [0, 1]$. -/
theorem trigAmp_arccos_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    trigAmp 0 (Real.arccos (Real.sqrt p)) ^ 2 = p ∧
      trigAmp 1 (Real.arccos (Real.sqrt p)) ^ 2 = 1 - p := by
  have hsqrt1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  have hcos : Real.cos (Real.arccos (Real.sqrt p)) = Real.sqrt p :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg p]) hsqrt1
  have hsin : Real.sin (Real.arccos (Real.sqrt p)) = Real.sqrt (1 - Real.sqrt p ^ 2) :=
    Real.sin_arccos (Real.sqrt p)
  simp only [trigAmp_zero, trigAmp_one, hcos, hsin, Real.sq_sqrt hp0]
  have h1p : 0 ≤ 1 - p := by linarith
  exact ⟨trivial, Real.sq_sqrt h1p⟩

/-! ### Dyadic Grid and Binary Decomposition -/

/-- Dyadic grid point $k / 2^\ell \in \mathbb{R}$. -/
noncomputable def dyadicPoint (ℓ k : ℕ) : ℝ :=
  (k : ℝ) / (2 : ℝ) ^ ℓ

theorem dyadicPoint_def (ℓ k : ℕ) : dyadicPoint ℓ k = (k : ℝ) / (2 : ℝ) ^ ℓ := by
  rfl

@[simp]
theorem dyadicPoint_zero (ℓ : ℕ) : dyadicPoint ℓ 0 = 0 := by
  rw [dyadicPoint_def]
  simp

@[simp]
theorem dyadicPoint_two_pow (ℓ : ℕ) : dyadicPoint ℓ (2 ^ ℓ) = 1 := by
  rw [dyadicPoint_def, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (pow_ne_zero ℓ two_ne_zero)

/-- Monotonicity of dyadic grid points at fixed level $\ell$. -/
theorem dyadicPoint_mono (ℓ : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dyadicPoint ℓ k₁ ≤ dyadicPoint ℓ k₂ := by
  rw [dyadicPoint_def, dyadicPoint_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)

/-- Refining level $\ell$ to $\ell + 1$ preserves $k / 2^\ell = (2k) / 2^{\ell + 1}$. -/
theorem dyadicPoint_succ_two_mul (ℓ k : ℕ) :
    dyadicPoint (ℓ + 1) (2 * k) = dyadicPoint ℓ k := by
  rw [dyadicPoint_def, dyadicPoint_def, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  field_simp

/-- Refining level $\ell$ to $\ell + 1$ preserves $(k + 1) / 2^\ell = (2k + 2) / 2^{\ell + 1}$. -/
theorem dyadicPoint_succ_two_mul_add_two (ℓ k : ℕ) :
    dyadicPoint (ℓ + 1) (2 * k + 2) = dyadicPoint ℓ (k + 1) := by
  have h : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [h, dyadicPoint_succ_two_mul]

/-- Closed dyadic subinterval $I_{b_\ell(k)}^{(\ell)} = [k / 2^\ell, (k + 1) / 2^\ell]$. -/
noncomputable def dyadicInterval (ℓ k : ℕ) : Set ℝ :=
  Set.Icc (dyadicPoint ℓ k) (dyadicPoint ℓ (k + 1))

theorem dyadicInterval_def (ℓ k : ℕ) :
    dyadicInterval ℓ k = Set.Icc (dyadicPoint ℓ k) (dyadicPoint ℓ (k + 1)) := by
  rfl

/-- Binary shift identity $b_{\ell + 1}(2k) = 0 b_\ell(k)$. -/
theorem binaryEquiv_two_mul (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    binaryEquiv (ℓ + 1) ⟨2 * k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ =
      Fin.cons 0 (binaryEquiv ℓ k) := by
  apply (binaryEquiv (ℓ + 1)).symm.injective
  rw [Equiv.symm_apply_apply, binaryEquiv_symm_cons]
  ext
  simp

/-- Binary shift identity $b_{\ell + 1}(2k + 1) = 1 b_\ell(k)$. -/
theorem binaryEquiv_two_mul_add_one (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    binaryEquiv (ℓ + 1) ⟨2 * k.val + 1, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ =
      Fin.cons 1 (binaryEquiv ℓ k) := by
  apply (binaryEquiv (ℓ + 1)).symm.injective
  rw [Equiv.symm_apply_apply, binaryEquiv_symm_cons]
  ext
  simp [Nat.add_comm]

/-- Binary shift identity $b_{\ell + 1}(2k + 2) = 0 b_\ell(k + 1)$. -/
theorem binaryEquiv_two_mul_add_two (ℓ : ℕ) (k : Fin (2 ^ ℓ)) (hk : k.val + 1 < 2 ^ ℓ) :
    binaryEquiv (ℓ + 1) ⟨2 * k.val + 2, by rw [Nat.pow_succ]; omega⟩ =
      Fin.cons 0 (binaryEquiv ℓ ⟨k.val + 1, hk⟩) := by
  apply (binaryEquiv (ℓ + 1)).symm.injective
  rw [Equiv.symm_apply_apply, binaryEquiv_symm_cons]
  ext
  simp [Nat.mul_add]

/-- Dyadic interval splitting $I^{(\ell)}_k = I^{(\ell+1)}_{2k} \cup I^{(\ell+1)}_{2k+1}$. -/
theorem dyadicInterval_union (ℓ k : ℕ) :
    dyadicInterval ℓ k = dyadicInterval (ℓ + 1) (2 * k) ∪ dyadicInterval (ℓ + 1) (2 * k + 1) := by
  rw [dyadicInterval_def, dyadicInterval_def, dyadicInterval_def,
    ← dyadicPoint_succ_two_mul ℓ k, ← dyadicPoint_succ_two_mul_add_two ℓ k]
  have h1 : dyadicPoint (ℓ + 1) (2 * k) ≤ dyadicPoint (ℓ + 1) (2 * k + 1) :=
    dyadicPoint_mono (ℓ + 1) (by omega)
  have h2 : dyadicPoint (ℓ + 1) (2 * k + 1) ≤ dyadicPoint (ℓ + 1) (2 * k + 2) :=
    dyadicPoint_mono (ℓ + 1) (by omega)
  exact (Set.Icc_union_Icc_eq_Icc h1 h2).symm

private lemma dyadicPoint_mem_Icc {ℓ k : ℕ} (hk : k ≤ 2 ^ ℓ) :
    dyadicPoint ℓ k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← dyadicPoint_zero ℓ]
    exact dyadicPoint_mono ℓ (Nat.zero_le k)
  · rw [← dyadicPoint_two_pow ℓ]
    exact dyadicPoint_mono ℓ hk

private lemma intervalIntegrable_dyadicPoint {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (ℓ : ℕ) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ 2 ^ ℓ) (hk₂ : k₂ ≤ 2 ^ ℓ) :
    IntervalIntegrable ϱ MeasureTheory.volume (dyadicPoint ℓ k₁) (dyadicPoint ℓ k₂) :=
  hint.mono_set (Set.uIcc_subset_uIcc
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ dyadicPoint_mem_Icc hk₁)
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ dyadicPoint_mem_Icc hk₂))

/-- Additivity of the integral across the two dyadic halves of $[k / 2^\ell, (k + 1) / 2^\ell]$. -/
theorem integral_dyadicInterval_split {ℓ k : ℕ} (hk : k < 2 ^ ℓ) {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1) :
    ∫ x in dyadicPoint ℓ k..dyadicPoint ℓ (k + 1), ϱ x =
      (∫ x in dyadicPoint (ℓ + 1) (2 * k)..dyadicPoint (ℓ + 1) (2 * k + 1), ϱ x) +
        (∫ x in dyadicPoint (ℓ + 1) (2 * k + 1)..dyadicPoint (ℓ + 1) (2 * k + 2), ϱ x) := by
  have hk0 : 2 * k ≤ 2 ^ (ℓ + 1) := by rw [Nat.pow_succ]; omega
  have hk1 : 2 * k + 1 ≤ 2 ^ (ℓ + 1) := by rw [Nat.pow_succ]; omega
  have hk2 : 2 * k + 2 ≤ 2 ^ (ℓ + 1) := by rw [Nat.pow_succ]; omega
  rw [← dyadicPoint_succ_two_mul ℓ k, ← dyadicPoint_succ_two_mul_add_two ℓ k]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_dyadicPoint hint (ℓ + 1) hk0 hk1)
    (intervalIntegrable_dyadicPoint hint (ℓ + 1) hk1 hk2)).symm

/-- Partition additivity $\sum_{k=0}^{2^n-1} \int_{k/2^n}^{(k+1)/2^n} \varrho(x)\,dx =
\int_0^1 \varrho(x)\,dx$. -/
theorem sum_integral_dyadicPoint_eq (n : ℕ) {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1) :
    (∑ k : Fin (2 ^ n), ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x) =
      ∫ x in (0 : ℝ)..1, ϱ x := by
  have hrange : ∀ m : ℕ, m ≤ 2 ^ n →
      (∑ k ∈ Finset.range m, ∫ x in dyadicPoint n k..dyadicPoint n (k + 1), ϱ x) =
        ∫ x in (0 : ℝ)..dyadicPoint n m, ϱ x := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega), ← dyadicPoint_zero n]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_dyadicPoint hint n (Nat.zero_le _) (by omega))
        (intervalIntegrable_dyadicPoint hint n (by omega) hm)
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ x in dyadicPoint n k..dyadicPoint n (k + 1), ϱ x)]
  exact (hrange (2 ^ n) le_rfl).trans (by rw [dyadicPoint_two_pow])

/-- Dropping the $s$ least significant bits corresponds to $\lfloor k / 2^s \rfloor$. -/
theorem binaryEquiv_drop {n s : ℕ} (hs : s ≤ n) (k : Fin (2 ^ n)) (j : Fin (n - s)) :
    binaryEquiv n k ⟨s + j.val, by omega⟩ =
      binaryEquiv (n - s)
        ⟨k.val / 2 ^ s, by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add, Nat.sub_add_cancel hs]
          exact k.isLt⟩ j := by
  ext
  simp only [binaryEquiv_apply]
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-! ### Grover--Rudolph Angles and Trigonometric Product Decomposition -/

/-- Grover--Rudolph angle $\theta_w \in [0, \pi / 2]$ associated with a binary suffix $w$ of
length $m$ and density $\varrho$. -/
noncomputable def groverAngle (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) : ℝ :=
  let k := ((binaryEquiv m).symm w).val
  let parent := ∫ x in dyadicPoint m k..dyadicPoint m (k + 1), ϱ x
  let left := ∫ x in dyadicPoint (m + 1) (2 * k)..dyadicPoint (m + 1) (2 * k + 1), ϱ x
  if parent = 0 then Real.pi / 2 else Real.arccos (Real.sqrt (left / parent))

theorem groverAngle_def (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) :
    groverAngle ϱ w =
      let k := ((binaryEquiv m).symm w).val
      let parent := ∫ x in dyadicPoint m k..dyadicPoint m (k + 1), ϱ x
      let left := ∫ x in dyadicPoint (m + 1) (2 * k)..dyadicPoint (m + 1) (2 * k + 1), ϱ x
      if parent = 0 then Real.pi / 2 else Real.arccos (Real.sqrt (left / parent)) := by
  rfl

/-- Every Grover--Rudolph angle lies in the closed interval $[0, \pi / 2]$. -/
theorem groverAngle_mem_Icc (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) :
    groverAngle ϱ w ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  rw [groverAngle_def]
  dsimp only
  split_ifs
  · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)⟩

private lemma integral_dyadicPoint_nonneg {ϱ : ℝ → ℝ}
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (ℓ : ℕ) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ 2 ^ ℓ) :
    0 ≤ ∫ x in dyadicPoint ℓ k₁..dyadicPoint ℓ k₂, ϱ x := by
  refine intervalIntegral.integral_nonneg (dyadicPoint_mono ℓ hk₁₂) fun x hx => ?_
  exact hnonneg x ⟨le_trans (dyadicPoint_mem_Icc (le_trans hk₁₂ hk₂)).1 hx.1,
    le_trans hx.2 (dyadicPoint_mem_Icc hk₂).2⟩

/-- When the parent subinterval integral is nonzero, the squared trigonometric amplitudes at
`groverAngle ϱ w` equal the left and right conditional subinterval ratios. -/
theorem trigAmp_groverAngle_sq {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    {m : ℕ} (w : Fin m → Fin 2)
    (hne :
      (∫ x in dyadicPoint m ((binaryEquiv m).symm w).val..dyadicPoint m
        (((binaryEquiv m).symm w).val + 1), ϱ x) ≠ 0) :
    let k := ((binaryEquiv m).symm w).val
    let parent := ∫ x in dyadicPoint m k..dyadicPoint m (k + 1), ϱ x
    let left := ∫ x in dyadicPoint (m + 1) (2 * k)..dyadicPoint (m + 1) (2 * k + 1), ϱ x
    let right :=
      ∫ x in dyadicPoint (m + 1) (2 * k + 1)..dyadicPoint (m + 1) (2 * k + 2), ϱ x
    trigAmp 0 (groverAngle ϱ w) ^ 2 = left / parent ∧
      trigAmp 1 (groverAngle ϱ w) ^ 2 = right / parent := by
  dsimp only
  set k := ((binaryEquiv m).symm w).val
  set parent := ∫ x in dyadicPoint m k..dyadicPoint m (k + 1), ϱ x
  set left := ∫ x in dyadicPoint (m + 1) (2 * k)..dyadicPoint (m + 1) (2 * k + 1), ϱ x
  set right := ∫ x in dyadicPoint (m + 1) (2 * k + 1)..dyadicPoint (m + 1) (2 * k + 2), ϱ x
  have hk : k < 2 ^ m := ((binaryEquiv m).symm w).isLt
  have hsplit : parent = left + right := integral_dyadicInterval_split hk hint
  have hleft0 : 0 ≤ left :=
    integral_dyadicPoint_nonneg hnonneg (m + 1) (by omega) (by rw [Nat.pow_succ]; omega)
  have hright0 : 0 ≤ right :=
    integral_dyadicPoint_nonneg hnonneg (m + 1) (by omega) (by rw [Nat.pow_succ]; omega)
  have hparent0 : 0 ≤ parent :=
    integral_dyadicPoint_nonneg hnonneg m (by omega) (by omega)
  have hparent_pos : 0 < parent := lt_of_le_of_ne hparent0 (Ne.symm hne)
  have hdiv0 : 0 ≤ left / parent := div_nonneg hleft0 (le_of_lt hparent_pos)
  have hdiv1 : left / parent ≤ 1 := (div_le_one hparent_pos).mpr (by linarith)
  have hang : groverAngle ϱ w = Real.arccos (Real.sqrt (left / parent)) := by
    rw [groverAngle_def]
    dsimp only
    split_ifs with h0
    · exact absurd h0 hne
    · rfl
  rw [hang]
  obtain ⟨hc, hs⟩ := trigAmp_arccos_sqrt hdiv0 hdiv1
  refine ⟨hc, ?_⟩
  rw [hs, ← div_self hne, ← sub_div, hsplit, add_sub_cancel_left]

private lemma dep_fun_congr (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (u₁ : Fin d₁ → Fin 2) (u₂ : Fin d₂ → Fin 2)
    (h : ∀ (l : ℕ) (hl₁ : l < d₁) (hl₂ : l < d₂), u₁ ⟨l, hl₁⟩ = u₂ ⟨l, hl₂⟩) :
    θ u₁ = θ u₂ := by
  subst hd
  congr 1
  funext ⟨l, hl⟩
  exact h l hl hl

private lemma bitSuffix_cons_zero (θ : ∀ {k : ℕ}, (Fin k → Fin 2) → ℝ)
    {m : ℕ} (b : Fin 2) (w : Fin m → Fin 2) :
    θ (bitSuffix (Fin.cons b w) 0) = θ w := by
  refine dep_fun_congr θ (by simp) _ _ fun l hl₁ hl₂ => ?_
  rw [bitSuffix_apply]
  have hidx : (⟨(0 : Fin (m + 1)).val + 1 + l, by omega⟩ : Fin (m + 1)) =
      (⟨l, hl₂⟩ : Fin m).succ := by
    ext
    simp [Nat.add_comm]
  rw [hidx, Fin.cons_succ]

private lemma bitSuffix_cons_succ (θ : ∀ {k : ℕ}, (Fin k → Fin 2) → ℝ)
    {m : ℕ} (b : Fin 2) (w : Fin m → Fin 2) (i : Fin m) :
    θ (bitSuffix (Fin.cons b w) i.succ) = θ (bitSuffix w i) := by
  have hsucc : i.succ.val = i.val + 1 := Fin.val_succ i
  refine dep_fun_congr θ (by omega) _ _ fun l hl₁ hl₂ => ?_
  rw [bitSuffix_apply, bitSuffix_apply]
  have hidx : (⟨i.succ.val + 1 + l, by omega⟩ : Fin (m + 1)) =
      (⟨i.val + 1 + l, by omega⟩ : Fin m).succ := by
    ext
    simp
    omega
  rw [hidx, Fin.cons_succ]

private def finSuccFunEquiv (n : ℕ) : (Fin 2 × (Fin n → Fin 2)) ≃ (Fin (n + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, fun i => z i.succ)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv z := by
    ext j
    refine Fin.cases rfl (fun _ => rfl) j

private lemma finSuccFunEquiv_apply (n : ℕ) (b : Fin 2) (w : Fin n → Fin 2) :
    finSuccFunEquiv n (b, w) = Fin.cons b w :=
  rfl

/-- For any family of angle parameters $\theta$, the squared trigonometric product amplitudes sum
to $1$ over all $n$-bit strings $z \in \mathbb{Z}_2^n$. -/
theorem sum_prod_trigAmp_sq_eq_one (n : ℕ) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    ∑ z : Fin n → Fin 2, ∏ j : Fin n, trigAmp (z j) (θ (bitSuffix z j)) ^ 2 = 1 := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i
      exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton]
    simp
  | succ m ih =>
    rw [← Equiv.sum_comp (finSuccFunEquiv m), Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (w : Fin m → Fin 2) (b : Fin 2),
        (∏ j : Fin (m + 1),
          trigAmp (finSuccFunEquiv m (b, w) j)
            (θ (bitSuffix (finSuccFunEquiv m (b, w)) j)) ^ 2) =
        trigAmp b (θ w) ^ 2 * ∏ i : Fin m, trigAmp (w i) (θ (bitSuffix w i)) ^ 2 := by
      intro w b
      rw [finSuccFunEquiv_apply, Fin.prod_univ_succ]
      congr 1
      · rw [Fin.cons_zero, bitSuffix_cons_zero θ b w]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.cons_succ, bitSuffix_cons_succ θ b w i]
    simp_rw [hterm, ← Finset.sum_mul, sum_fin_two_trigAmp_sq, one_mul]
    exact ih

private lemma integral_dyadicPoint_step {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (m : ℕ) (w : Fin m → Fin 2) (b : Fin 2) :
    let k := ((binaryEquiv m).symm w).val
    let k' := b.val + 2 * k
    (∫ x in dyadicPoint m k..dyadicPoint m (k + 1), ϱ x) *
      trigAmp b (groverAngle ϱ w) ^ 2 =
      ∫ x in dyadicPoint (m + 1) k'..dyadicPoint (m + 1) (k' + 1), ϱ x := by
  dsimp only
  set k := ((binaryEquiv m).symm w).val
  set parent := ∫ x in dyadicPoint m k..dyadicPoint m (k + 1), ϱ x
  set left := ∫ x in dyadicPoint (m + 1) (2 * k)..dyadicPoint (m + 1) (2 * k + 1), ϱ x
  set right := ∫ x in dyadicPoint (m + 1) (2 * k + 1)..dyadicPoint (m + 1) (2 * k + 2), ϱ x
  by_cases hparent : parent = 0
  · have hsplit : parent = left + right :=
      integral_dyadicInterval_split ((binaryEquiv m).symm w).isLt hint
    have hleft0 : 0 ≤ left :=
      integral_dyadicPoint_nonneg hnonneg (m + 1) (by omega) (by rw [Nat.pow_succ]; omega)
    have hright0 : 0 ≤ right :=
      integral_dyadicPoint_nonneg hnonneg (m + 1) (by omega) (by rw [Nat.pow_succ]; omega)
    have hleft_eq : left = 0 := by linarith
    have hright_eq : right = 0 := by linarith
    rw [hparent, zero_mul]
    rcases b with ⟨_ | _ | b, hb⟩
    · have hk0 : (⟨0, hb⟩ : Fin 2).val + 2 * k = 2 * k := by simp
      rw [hk0]
      exact hleft_eq.symm
    · have hk1 : (⟨1, hb⟩ : Fin 2).val + 2 * k = 2 * k + 1 := by simp [Nat.add_comm]
      have hk2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [hk1, hk2]
      exact hright_eq.symm
    · omega
  · obtain ⟨h0, h1⟩ := trigAmp_groverAngle_sq hint hnonneg w hparent
    have h0' : trigAmp 0 (groverAngle ϱ w) ^ 2 = left / parent := h0
    have h1' : trigAmp 1 (groverAngle ϱ w) ^ 2 = right / parent := h1
    rcases b with ⟨_ | _ | b, hb⟩
    · have hk0 : (⟨0, hb⟩ : Fin 2).val + 2 * k = 2 * k := by simp
      change parent * trigAmp 0 (groverAngle ϱ w) ^ 2 = _
      rw [hk0, h0']
      exact mul_div_cancel₀ left hparent
    · have hk1 : (⟨1, hb⟩ : Fin 2).val + 2 * k = 2 * k + 1 := by simp [Nat.add_comm]
      have hk2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      change parent * trigAmp 1 (groverAngle ϱ w) ^ 2 = _
      rw [hk1, hk2, h1']
      exact mul_div_cancel₀ right hparent
    · omega

private lemma integral_dyadicPoint_eq_prod {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hnorm : (∫ x in (0 : ℝ)..1, ϱ x) = 1) :
    ∀ (n : ℕ) (k : Fin (2 ^ n)),
      ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x =
        ∏ j : Fin n, trigAmp (binaryEquiv n k j)
          (groverAngle ϱ (bitSuffix (binaryEquiv n k) j)) ^ 2
  | 0, k => by
    have hk : k.val = 0 := by have := k.isLt; omega
    have h1 : dyadicPoint 0 (0 + 1) = 1 := by
      simpa using dyadicPoint_two_pow 0
    rw [hk, dyadicPoint_zero, h1, hnorm]
    simp
  | m + 1, k => by
    set z := binaryEquiv (m + 1) k
    set b := z 0
    set w : Fin m → Fin 2 := fun i => z i.succ
    have hz : z = Fin.cons b w := by
      ext j
      refine Fin.cases rfl (fun _ => rfl) j
    set k' : Fin (2 ^ m) := (binaryEquiv m).symm w
    have hk_eq : k.val = b.val + 2 * k'.val := by
      have hk_symm : (binaryEquiv (m + 1)).symm (Fin.cons b w) = k := by
        rw [← hz]
        exact Equiv.symm_apply_apply (binaryEquiv (m + 1)) k
      rw [← hk_symm, binaryEquiv_symm_cons]
    have hw_eq : binaryEquiv m k' = w := Equiv.apply_symm_apply (binaryEquiv m) w
    rw [Fin.prod_univ_succ]
    have hhead : groverAngle ϱ (bitSuffix z 0) = groverAngle ϱ w := by
      rw [hz]
      exact bitSuffix_cons_zero (groverAngle ϱ) b w
    have htail :
        (∏ i : Fin m, trigAmp (z i.succ) (groverAngle ϱ (bitSuffix z i.succ)) ^ 2) =
          ∏ i : Fin m, trigAmp (binaryEquiv m k' i)
            (groverAngle ϱ (bitSuffix (binaryEquiv m k') i)) ^ 2 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hzi : z i.succ = w i := by
        rw [hz, Fin.cons_succ]
      have hsuf : groverAngle ϱ (bitSuffix z i.succ) = groverAngle ϱ (bitSuffix w i) := by
        rw [hz]
        exact bitSuffix_cons_succ (groverAngle ϱ) b w i
      rw [hzi, hsuf, hw_eq]
    rw [hhead, htail, ← integral_dyadicPoint_eq_prod hint hnonneg hnorm m k', mul_comm]
    have hstep := integral_dyadicPoint_step hint hnonneg m w b
    dsimp only at hstep
    rw [hstep, ← hk_eq]

/-- Under the dyadic product decomposition `\eqref{eq:proposition}`, unit normalization
$\int_0^1 \varrho(x)\,dx = 1$ is equivalent to `\eqref{eq:proposition2}`. -/
theorem integral_eq_one_iff_sum_prod_trigAmp_sq_eq_one (n : ℕ) {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (hprod : ∀ k : Fin (2 ^ n),
      ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x =
        ∏ j : Fin n, trigAmp (binaryEquiv n k j) (θ (bitSuffix (binaryEquiv n k) j)) ^ 2) :
    (∫ x in (0 : ℝ)..1, ϱ x) = 1 ↔
      (∑ z : Fin n → Fin 2, ∏ j : Fin n, trigAmp (z j) (θ (bitSuffix z j)) ^ 2) = 1 := by
  have hsum : (∫ x in (0 : ℝ)..1, ϱ x) =
      ∑ z : Fin n → Fin 2, ∏ j : Fin n, trigAmp (z j) (θ (bitSuffix z j)) ^ 2 := by
    rw [← sum_integral_dyadicPoint_eq n hint]
    simp_rw [hprod]
    exact Equiv.sum_comp (binaryEquiv n)
      (fun z => ∏ j : Fin n, trigAmp (z j) (θ (bitSuffix z j)) ^ 2)
  rw [hsum]

/-- Trigonometric decomposition of dyadic subinterval integrals for a normalized nonnegative
density $\varrho$ on $[0, 1]$. -/
theorem rudolph_grover_proposition {n : ℕ} (hn : 1 ≤ n) {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hnorm : (∫ x in (0 : ℝ)..1, ϱ x) = 1) :
    (∀ {m : ℕ} (w : Fin m → Fin 2), groverAngle ϱ w ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) ∧
    (∀ k : Fin (2 ^ n),
      ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x =
        ∏ j : Fin n, trigAmp (binaryEquiv n k j)
          (groverAngle ϱ (bitSuffix (binaryEquiv n k) j)) ^ 2) ∧
    ((∑ z : Fin n → Fin 2, ∏ j : Fin n,
        trigAmp (z j) (groverAngle ϱ (bitSuffix z j)) ^ 2) = 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨fun w => groverAngle_mem_Icc ϱ w,
    integral_dyadicPoint_eq_prod hint hnonneg hnorm (m + 1),
    sum_prod_trigAmp_sq_eq_one (m + 1) (groverAngle ϱ)⟩

/-- Existential Grover--Rudolph angle decomposition: for any normalized nonnegative integrable
density $\varrho$ on $[0, 1]$, there exist suffix-indexed parameters $\theta_w \in [0, \pi / 2]$
satisfying `\eqref{eq:proposition}` and `\eqref{eq:proposition2}`. -/
theorem exists_grover_rudolph_angles {n : ℕ} (hn : 1 ≤ n) {ϱ : ℝ → ℝ}
    (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hnorm : (∫ x in (0 : ℝ)..1, ϱ x) = 1) :
    ∃ θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ,
      (∀ {m : ℕ} (w : Fin m → Fin 2), θ w ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) ∧
      (∀ k : Fin (2 ^ n),
        ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x =
          ∏ j : Fin n, trigAmp (binaryEquiv n k j) (θ (bitSuffix (binaryEquiv n k) j)) ^ 2) ∧
      ((∫ x in (0 : ℝ)..1, ϱ x) = 1 ↔
        (∑ z : Fin n → Fin 2, ∏ j : Fin n, trigAmp (z j) (θ (bitSuffix z j)) ^ 2) = 1) := by
  obtain ⟨hang, hprod, _⟩ := rudolph_grover_proposition hn hint hnonneg hnorm
  exact ⟨groverAngle ϱ, hang, hprod,
    integral_eq_one_iff_sum_prod_trigAmp_sq_eq_one n hint (groverAngle ϱ) hprod⟩

end Papers.arxiv_2503_13388
