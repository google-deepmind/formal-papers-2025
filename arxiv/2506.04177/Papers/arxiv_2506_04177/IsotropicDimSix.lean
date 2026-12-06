module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Debarre, Chen Jiang, "Numerical
   invariants of hyper-Kähler manifolds", arXiv:2506.04177v1, https://arxiv.org/abs/2506.04177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04177.IsotropicGeneral

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotropic Classes on Six-Dimensional Hyper-Kähler Manifolds

This module formalizes Section 1 (Propositions 1.2 and 1.4 and Conjecture 1.1 / 1.3 / Jiang
root-reality bridges) and Sections 4.1--4.2 (Propositions 4.3 and 4.5) of Debarre--Jiang
(`arXiv:2506.04177v1`):
- **Proposition 4.3 (`\label{prop43}`) & Proposition 1.2 (`.tex:508-518, 964-1034`)**: for a
  compact hyper-Kähler manifold of complex dimension $6$ ($n = 3$) with classes
  $\ell, \mathbf{m} \in H^2(X; \mathbb{Z})$ satisfying $\int_X \ell^6 = 0$ and
  $\int_X \ell^3 \smile \mathbf{m}^3 = 3!$ ($a(\mathbf{m}) = 1$), one has
  $q_X(\ell, \mathbf{m}) = 1$, $c_X = 15$, $n_X \in \{2, 6\}$, $q_X$ is even,
  $$P_{RR, X}(T) = \frac{1}{48}T^3 + \frac{n_X}{16}T^2 + \frac{13}{6}T + 4 =
    \binom{\frac{T}{2} + 4}{3} - \frac{6 - n_X}{16}T^2,$$
  and $\mathbb{Z}\ell \oplus \mathbb{Z}\mathbf{m}$ is isometric to a hyperbolic plane.
- **Proposition 4.5 (`\label{prop45}`) & Proposition 1.4 (`.tex:535-548, 1058-1132`)**: for
  $n = 3$ with $\int_X \ell^6 = 0$ and $\int_X \ell^3 \smile \mathbf{m}^3 = 2 \cdot 3!$
  ($a(\mathbf{m}) = 2$), one has $q_X(\ell, \mathbf{m}) = 1$, $c_X = 30$, $n_X \in \{1, 2, 3, 4\}$,
  $q_X$ is even,
  $$P_{RR, X}(T) = \frac{1}{24}T^3 + \frac{n_X}{8}T^2 +
    \Bigl(\frac{4}{n_X} + \frac{n_X^2}{12}\Bigr)T + 4,$$
  and $\mathbb{Z}\ell \oplus \mathbb{Z}\mathbf{m}$ is isometric to a hyperbolic plane.
- **Conjecture bridges & concrete non-vacuity witness**:
  equivalence with `DHMVConjecture` when $n_X = 6$, elimination of the $n_X = 2$ branch under the
  pointwise negative-integer-roots hypothesis `HasNegativeIntRoots P_RR`, exclusion of
  $a(\mathbf{m}) = 2$ under `SmallIsotropicIntersectionConjecture`, and an explicit algebraic
  $\mathrm{K3}^{[3]}$ witness on `hyperbolicPlane` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2506_04177

open ComplexManifold PaperLib PaperLib.ComplexManifold Module Polynomial TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold TensorProduct

/-! ### 1. Finite modular arithmetic and isotropic half-norm parity helpers -/

section ArithmeticHelpers

private theorem mod16_k1_even :
    ∀ r : Fin 16,
      (r.1 * (r.1 + 1) * (r.1 + 2)) % 16 = 0 →
      (4 * r.1 * (4 * r.1 + 1) * (4 * r.1 + 2)) % 16 = 0 →
      r.1 % 2 = 0 := by
  decide

private theorem mod16_k2_even :
    ∀ r : Fin 16, (r.1 * (r.1 + 2) * (r.1 + 4)) % 16 = 0 → r.1 % 2 = 0 := by
  decide

private theorem mod16_k3_even :
    ∀ r : Fin 16,
      (r.1 * (r.1 + 3) * (r.1 + 6)) % 16 = 0 →
      (4 * r.1 * (4 * r.1 + 3) * (4 * r.1 + 6)) % 16 = 0 →
      r.1 % 2 = 0 := by
  decide

private theorem mod16_k4_div4 :
    ∀ r : Fin 16, (r.1 * (r.1 + 4) * (r.1 + 8)) % 16 = 0 → r.1 % 4 = 0 := by
  decide

private theorem mod16_k6_even :
    ∀ r : Fin 16, (r.1 * (r.1 + 6) * (r.1 + 12)) % 16 = 0 → r.1 % 2 = 0 := by
  decide

private theorem mod8_k1_even_or_seven :
    ∀ r : Fin 8, (r.1 * (r.1 + 1) * (r.1 + 2)) % 8 = 0 → r.1 % 2 = 0 ∨ r.1 = 7 := by
  decide

private theorem mod8_k2_even :
    ∀ r : Fin 8, (r.1 * (r.1 + 2) * (r.1 + 4)) % 8 = 0 → r.1 % 2 = 0 := by
  decide

private theorem mod8_k3_even_or_five :
    ∀ r : Fin 8, (r.1 * (r.1 + 3) * (r.1 + 6)) % 8 = 0 → r.1 % 2 = 0 ∨ r.1 = 5 := by
  decide

private theorem mod8_k4_even :
    ∀ r : Fin 8, (r.1 * (r.1 + 4) * (r.1 + 8)) % 8 = 0 → r.1 % 2 = 0 := by
  decide

private theorem prod_cubic_mod_nat {m k : ℕ} (hm : 0 < m) {q : ℤ}
    (hdvd : (m : ℤ) ∣ q * (q + (k : ℤ)) * (q + 2 * (k : ℤ))) :
    let r := (q % (m : ℤ)).toNat
    (r * (r + k) * (r + 2 * k)) % m = 0 := by
  intro r
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hnonneg : 0 ≤ q % (m : ℤ) := Int.emod_nonneg q hmZ.ne'
  have hrZ : (r : ℤ) = q % (m : ℤ) := Int.toNat_of_nonneg hnonneg
  have hcong := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd
  push_cast at hcong
  have hq_eq : (q : ZMod m) = (r : ZMod m) := by
    rw [← ZMod.intCast_mod q m, ← hrZ, Int.cast_natCast]
  rw [hq_eq] at hcong
  have hr_cong : (((r * (r + k) * (r + 2 * k) : ℕ) : ZMod m)) = 0 := by
    push_cast
    exact hcong
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ m).mp hr_cong)

/-- Shared arithmetic elimination for `\eqref{eqdiv3b}` (`.tex:1008-1031`): if `1 ≤ k ≤ 7` and a
quadratic-scaling function `q : L → ℤ` satisfies `q (2 • x) = 4 * q x`, cannot have `4 ∣ q x`,
`5 ∣ q x`, or `7 ∣ q x` for all `x`, and satisfies
`48 * k ∣ k * (q x + k) ^ 3 + (192 - k ^ 3) * (q x + k)` for every `x : L`, then
`k ∈ ({1, 2, 3, 6} : Set ℤ)` and `2 ∣ q x` for all `x : L`. -/
private theorem prop43_cubic_divisibility_elim {α : Type*} (scaleTwo : α → α) (q : α → ℤ)
    (hscale : ∀ x : α, q (scaleTwo x) = 4 * q x)
    (hnot4 : ¬ ∀ x : α, (4 : ℤ) ∣ q x)
    (hnot5 : ¬ ∀ x : α, (5 : ℤ) ∣ q x)
    (hnot7 : ¬ ∀ x : α, (7 : ℤ) ∣ q x)
    {k : ℤ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (hdvd : ∀ x : α, (48 * k : ℤ) ∣ k * (q x + k) ^ 3 + (192 - k ^ 3) * (q x + k)) :
    (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧ (∀ x : α, (2 : ℤ) ∣ q x) := by
  have hk_192 : ∀ x : α, k ∣ 192 * q x := fun x ↦ by
    have h1 : k ∣ k * (q x + k) ^ 3 + (192 - k ^ 3) * (q x + k) :=
      (dvd_mul_left k 48).trans (hdvd x)
    have hid : k * (q x + k) ^ 3 + (192 - k ^ 3) * (q x + k) =
        k * (q x * (q x + k) * (q x + 2 * k) + 192) + 192 * q x := by ring
    rw [hid] at h1
    exact (dvd_add_right (dvd_mul_right k _)).mp h1
  have h16 : (16 * k : ℤ) ∣ 192 → ∀ x : α, (16 : ℤ) ∣ q x * (q x + k) * (q x + 2 * k) := by
    intro hk12 x
    have h1 : (16 * k : ℤ) ∣ k * (q x + k) ^ 3 + (192 - k ^ 3) * (q x + k) :=
      (show (16 * k : ℤ) ∣ 48 * k from ⟨3, by ring⟩).trans (hdvd x)
    have hid : k * (q x + k) ^ 3 + (192 - k ^ 3) * (q x + k) =
        k * (q x * (q x + k) * (q x + 2 * k)) + 192 * (q x + k) := by ring
    rw [hid] at h1
    have h2 : (16 * k : ℤ) ∣ k * (q x * (q x + k) * (q x + 2 * k)) :=
      (dvd_add_left (hk12.trans (dvd_mul_right 192 _))).mp h1
    rw [mul_comm 16 k] at h2
    exact (mul_dvd_mul_iff_left (by omega : k ≠ 0)).mp h2
  interval_cases k
  · refine ⟨Or.inl rfl, fun x ↦ ?_⟩
    have hx1 := h16 (by norm_num) x
    have hx2 := h16 (by norm_num) (scaleTwo x)
    rw [hscale x] at hx2
    let r : Fin 16 := ⟨(q x % 16).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 16)
      have := Int.emod_nonneg (q x) (by norm_num : (16 : ℤ) ≠ 0)
      omega⟩
    have hm1 := prod_cubic_mod_nat (m := 16) (k := 1) (by decide) hx1
    have hm2 : (4 * r.1 * (4 * r.1 + 1) * (4 * r.1 + 2)) % 16 = 0 := by
      have hcong := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hx2
      push_cast at hcong
      have hq_eq : (q x : ZMod 16) = (r.1 : ZMod 16) := by
        have hrZ : (r.1 : ℤ) = q x % (16 : ℕ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
        rw [← ZMod.intCast_mod (q x) 16, ← hrZ, Int.cast_natCast]
      rw [hq_eq] at hcong
      have hr_cong : (((4 * r.1 * (4 * r.1 + 1) * (4 * r.1 + 2) : ℕ) : ZMod 16)) = 0 := by
        push_cast
        simpa using hcong
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 16).mp hr_cong)
    have hev := mod16_k1_even r hm1 hm2
    have hrZ : (r.1 : ℤ) = q x % 16 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    omega
  · refine ⟨Or.inr (Or.inl rfl), fun x ↦ ?_⟩
    have hx1 := h16 (by norm_num) x
    let r : Fin 16 := ⟨(q x % 16).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 16)
      have := Int.emod_nonneg (q x) (by norm_num : (16 : ℤ) ≠ 0)
      omega⟩
    have hev := mod16_k2_even r (prod_cubic_mod_nat (m := 16) (k := 2) (by decide) hx1)
    have hrZ : (r.1 : ℤ) = q x % 16 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    omega
  · refine ⟨Or.inr (Or.inr (Or.inl rfl)), fun x ↦ ?_⟩
    have hx1 := h16 (by norm_num) x
    have hx2 := h16 (by norm_num) (scaleTwo x)
    rw [hscale x] at hx2
    let r : Fin 16 := ⟨(q x % 16).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 16)
      have := Int.emod_nonneg (q x) (by norm_num : (16 : ℤ) ≠ 0)
      omega⟩
    have hm1 := prod_cubic_mod_nat (m := 16) (k := 3) (by decide) hx1
    have hm2 : (4 * r.1 * (4 * r.1 + 3) * (4 * r.1 + 6)) % 16 = 0 := by
      have hcong := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr hx2
      push_cast at hcong
      have hq_eq : (q x : ZMod 16) = (r.1 : ZMod 16) := by
        have hrZ : (r.1 : ℤ) = q x % (16 : ℕ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
        rw [← ZMod.intCast_mod (q x) 16, ← hrZ, Int.cast_natCast]
      rw [hq_eq] at hcong
      have hr_cong : (((4 * r.1 * (4 * r.1 + 3) * (4 * r.1 + 6) : ℕ) : ZMod 16)) = 0 := by
        push_cast
        simpa using hcong
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 16).mp hr_cong)
    have hev := mod16_k3_even r hm1 hm2
    have hrZ : (r.1 : ℤ) = q x % 16 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    omega
  · exfalso
    apply hnot4
    intro x
    have hx1 := h16 (by norm_num) x
    let r : Fin 16 := ⟨(q x % 16).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 16)
      have := Int.emod_nonneg (q x) (by norm_num : (16 : ℤ) ≠ 0)
      omega⟩
    have hd4 := mod16_k4_div4 r (prod_cubic_mod_nat (m := 16) (k := 4) (by decide) hx1)
    have hrZ : (r.1 : ℤ) = q x % 16 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    omega
  · exfalso
    apply hnot5
    intro x
    have h5 := hk_192 x
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h5 (by decide)
  · refine ⟨Or.inr (Or.inr (Or.inr rfl)), fun x ↦ ?_⟩
    have hx1 := h16 (by norm_num) x
    let r : Fin 16 := ⟨(q x % 16).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 16)
      have := Int.emod_nonneg (q x) (by norm_num : (16 : ℤ) ≠ 0)
      omega⟩
    have hev := mod16_k6_even r (prod_cubic_mod_nat (m := 16) (k := 6) (by decide) hx1)
    have hrZ : (r.1 : ℤ) = q x % 16 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    omega
  · exfalso
    apply hnot7
    intro x
    have h7 := hk_192 x
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h7 (by decide)

/-- Shared arithmetic elimination for `\eqref{eqdiv3cc}` (`.tex:1108-1131`): if `1 ≤ k ≤ 5` and
`24 * k ∣ k * (q x + k) ^ 3 + (96 - k ^ 3) * (q x + k)` for all `x`, while not every `q x` is
divisible by `5`, then `k ∈ {1, 2, 3, 4}` and either `2 ∣ q x` for all `x`, or `k ∈ {1, 3}` and
every odd `q x` has a fixed residue in `ZMod 8`. -/
private theorem prop45_cubic_divisibility_step {α : Type*} (q : α → ℤ)
    (hnot5 : ¬ ∀ x : α, (5 : ℤ) ∣ q x)
    {k : ℤ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (hdvd : ∀ x : α, (24 * k : ℤ) ∣ k * (q x + k) ^ 3 + (96 - k ^ 3) * (q x + k)) :
    (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) ∧
      ((∀ x : α, (2 : ℤ) ∣ q x) ∨
        ∃ r₀ : ZMod 8, ∀ x : α, ¬ Even (q x) → (q x : ZMod 8) = r₀) := by
  have hk_96 : ∀ x : α, k ∣ 96 * q x := fun x ↦ by
    have h1 : k ∣ k * (q x + k) ^ 3 + (96 - k ^ 3) * (q x + k) :=
      (dvd_mul_left k 24).trans (hdvd x)
    have hid : k * (q x + k) ^ 3 + (96 - k ^ 3) * (q x + k) =
        k * (q x * (q x + k) * (q x + 2 * k) + 96) + 96 * q x := by ring
    rw [hid] at h1
    exact (dvd_add_right (dvd_mul_right k _)).mp h1
  have h8 : (8 * k : ℤ) ∣ 96 → ∀ x : α, (8 : ℤ) ∣ q x * (q x + k) * (q x + 2 * k) := by
    intro hk12 x
    have h1 : (8 * k : ℤ) ∣ k * (q x + k) ^ 3 + (96 - k ^ 3) * (q x + k) :=
      (show (8 * k : ℤ) ∣ 24 * k from ⟨3, by ring⟩).trans (hdvd x)
    have hid : k * (q x + k) ^ 3 + (96 - k ^ 3) * (q x + k) =
        k * (q x * (q x + k) * (q x + 2 * k)) + 96 * (q x + k) := by ring
    rw [hid] at h1
    have h2 : (8 * k : ℤ) ∣ k * (q x * (q x + k) * (q x + 2 * k)) :=
      (dvd_add_left (hk12.trans (dvd_mul_right 96 _))).mp h1
    rw [mul_comm 8 k] at h2
    exact (mul_dvd_mul_iff_left (by omega : k ≠ 0)).mp h2
  interval_cases k
  · refine ⟨Or.inl rfl, Or.inr ⟨7, fun x hodd ↦ ?_⟩⟩
    have hx := h8 (by norm_num) x
    let r : Fin 8 := ⟨(q x % 8).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 8)
      have := Int.emod_nonneg (q x) (by norm_num : (8 : ℤ) ≠ 0)
      omega⟩
    have hrZ : (r.1 : ℤ) = q x % (8 : ℕ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    rcases mod8_k1_even_or_seven r (prod_cubic_mod_nat (m := 8) (k := 1) (by decide) hx) with
      hev | hr7
    · exact absurd (even_iff_two_dvd.mpr (by omega)) hodd
    · rw [← ZMod.intCast_mod (q x) 8, ← hrZ, Int.cast_natCast, hr7]; rfl
  · refine ⟨Or.inr (Or.inl rfl), Or.inl fun x ↦ ?_⟩
    have hx := h8 (by norm_num) x
    let r : Fin 8 := ⟨(q x % 8).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 8)
      have := Int.emod_nonneg (q x) (by norm_num : (8 : ℤ) ≠ 0)
      omega⟩
    have hev := mod8_k2_even r (prod_cubic_mod_nat (m := 8) (k := 2) (by decide) hx)
    have hrZ : (r.1 : ℤ) = q x % 8 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    omega
  · refine ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr ⟨5, fun x hodd ↦ ?_⟩⟩
    have hx := h8 (by norm_num) x
    let r : Fin 8 := ⟨(q x % 8).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 8)
      have := Int.emod_nonneg (q x) (by norm_num : (8 : ℤ) ≠ 0)
      omega⟩
    have hrZ : (r.1 : ℤ) = q x % (8 : ℕ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    rcases mod8_k3_even_or_five r (prod_cubic_mod_nat (m := 8) (k := 3) (by decide) hx) with
      hev | hr5
    · exact absurd (even_iff_two_dvd.mpr (by omega)) hodd
    · rw [← ZMod.intCast_mod (q x) 8, ← hrZ, Int.cast_natCast, hr5]; rfl
  · refine ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl fun x ↦ ?_⟩
    have hx := h8 (by norm_num) x
    let r : Fin 8 := ⟨(q x % 8).toNat, by
      have := Int.emod_lt_of_pos (q x) (by norm_num : (0 : ℤ) < 8)
      have := Int.emod_nonneg (q x) (by norm_num : (8 : ℤ) ≠ 0)
      omega⟩
    have hev := mod8_k4_even r (prod_cubic_mod_nat (m := 8) (k := 4) (by decide) hx)
    have hrZ : (r.1 : ℤ) = q x % 8 :=
      Int.toNat_of_nonneg (Int.emod_nonneg (q x) (by norm_num))
    omega
  · exfalso
    apply hnot5
    intro x
    exact Int.dvd_of_dvd_mul_right_of_gcd_one (hk_96 x) (by decide)

/-- Congruence-modulo-8 obstruction for the half-norm `q(x) = q_X(x) / 2` on an even lattice `L`
when `L.integralNorm ℓL = 0` and `L.integralForm ℓL mL = 2` (`.tex:1129-1131`): if every odd value
of `L.integralNorm x / 2` has a fixed residue `r₀ : ZMod 8`, then `4 ∣ L.integralNorm x` for all
`x : L`. -/
private theorem forall_four_dvd_of_even_pairing_two_zmod_eight
    {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)
    (heven : L.IsEven) {ℓL mL : L}
    (hℓ : L.integralNorm ℓL = 0) (hb2 : L.integralForm ℓL mL = 2)
    (r₀ : ZMod 8)
    (hconst : ∀ x : L, ¬ Even (L.integralNorm x / 2) → ((L.integralNorm x / 2 : ℤ) : ZMod 8) = r₀) :
    ∀ x : L, (4 : ℤ) ∣ L.integralNorm x := by
  have htwo_div : ∀ x : L, 2 * (L.integralNorm x / 2) = L.integralNorm x := fun x ↦ by
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp
      ((L.even_integralNorm_iff x).mpr ((L.isEven_iff_forall_norm).mp heven x))
    omega
  have hm_even : Even (L.integralNorm mL / 2) := by
    by_contra hm_odd
    have hshift : L.integralNorm ((1 : ℤ) • ℓL + mL) / 2 = 2 + L.integralNorm mL / 2 := by
      have hnorm : L.integralNorm ((1 : ℤ) • ℓL + mL) = 4 + L.integralNorm mL := by
        rw [L.integralNorm_add, one_smul, hℓ, zero_add, hb2]; ring
      have h2 := htwo_div mL
      have h2' := htwo_div ((1 : ℤ) • ℓL + mL)
      omega
    have hshift_odd : ¬ Even (L.integralNorm ((1 : ℤ) • ℓL + mL) / 2) := by
      rw [hshift]
      intro hev
      exact hm_odd (((Int.even_add).mp hev).mp ⟨1, rfl⟩)
    have h1 := hconst mL hm_odd
    have h2 := hconst ((1 : ℤ) • ℓL + mL) hshift_odd
    rw [hshift, Int.cast_add, h1] at h2
    exact (by decide : ((2 : ℤ) : ZMod 8) ≠ 0) (by linear_combination h2)
  obtain ⟨c, hc⟩ := even_iff_two_dvd.mp hm_even
  have hmL4 : L.integralNorm mL = 4 * c := by
    have h2 := htwo_div mL; omega
  let m' : L := mL - c • ℓL
  have hℓm' : L.integralForm ℓL m' = 2 := by
    simp only [m', map_sub, map_zsmul, smul_eq_mul, ← L.integralNorm_apply, hℓ, hb2,
      mul_zero, sub_zero]
  have hm'0 : L.integralNorm m' = 0 := by
    rw [L.integralNorm_sub, L.integralNorm_zsmul, hℓ, mul_zero, add_zero, hmL4,
      map_zsmul, smul_eq_mul, L.isSymm_integralForm.eq mL ℓL, hb2]
    ring
  intro α
  have hα_even : Even (L.integralNorm α / 2) := by
    by_contra hα_odd
    have hexp : ∀ t u : ℤ,
        L.integralNorm (t • ℓL + u • m' + α) / 2 =
          2 * t * u + t * L.integralForm ℓL α + u * L.integralForm m' α +
            L.integralNorm α / 2 := fun t u ↦ by
      have hn : L.integralNorm (t • ℓL + u • m' + α) =
          2 * (2 * t * u + t * L.integralForm ℓL α + u * L.integralForm m' α +
            L.integralNorm α / 2) := by
        rw [L.integralNorm_add, L.integralNorm_add, L.integralNorm_zsmul, L.integralNorm_zsmul,
          hℓ, hm'0, mul_zero, mul_zero]
        simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
          hℓm']
        have h2α := htwo_div α
        linear_combination -h2α
      have h2β := htwo_div (t • ℓL + u • m' + α)
      omega
    have h4_div : ∀ k : ℤ, ¬ Even (2 * k + L.integralNorm α / 2) →
        ((2 * k + L.integralNorm α / 2 : ℤ) : ZMod 8) = r₀ → (4 : ℤ) ∣ k := by
      intro k _ hk
      have h0 := hconst α hα_odd
      rw [Int.cast_add, h0] at hk
      have hd : ((2 * k : ℤ) : ZMod 8) = 0 := by linear_combination hk
      have h8k : (8 : ℤ) ∣ 2 * k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hd
      omega
    have hodd_shift : ∀ k : ℤ, ¬ Even (2 * k + L.integralNorm α / 2) := fun k hev ↦
      hα_odd (((Int.even_add).mp hev).mp ⟨k, by ring⟩)
    have h4_ℓ : (4 : ℤ) ∣ L.integralForm ℓL α := by
      have h20 := hexp 2 0
      simp only [mul_zero, zero_mul, add_zero, zero_add] at h20
      exact h4_div (L.integralForm ℓL α) (hodd_shift _)
        (h20 ▸ hconst ((2 : ℤ) • ℓL + (0 : ℤ) • m' + α) (h20 ▸ hodd_shift _))
    have h4_m' : (4 : ℤ) ∣ L.integralForm m' α := by
      have h02 := hexp 0 2
      simp only [mul_zero, zero_mul, add_zero, zero_add] at h02
      exact h4_div (L.integralForm m' α) (hodd_shift _)
        (h02 ▸ hconst ((0 : ℤ) • ℓL + (2 : ℤ) • m' + α) (h02 ▸ hodd_shift _))
    obtain ⟨A, hA⟩ := h4_ℓ
    obtain ⟨B, hB⟩ := h4_m'
    have h11 := hexp 1 1
    simp only [mul_one, one_mul, hA, hB] at h11
    have hrew : 2 + 4 * A + 4 * B + L.integralNorm α / 2 =
        2 * (1 + 2 * A + 2 * B) + L.integralNorm α / 2 := by ring
    rw [hrew] at h11
    have h4_bad : (4 : ℤ) ∣ 1 + 2 * A + 2 * B :=
      h4_div (1 + 2 * A + 2 * B) (hodd_shift _)
        (h11 ▸ hconst ((1 : ℤ) • ℓL + (1 : ℤ) • m' + α) (h11 ▸ hodd_shift _))
    omega
  obtain ⟨d, hd⟩ := even_iff_two_dvd.mp hα_even
  have h2 := htwo_div α
  exact ⟨d, by omega⟩

end ArithmeticHelpers

/-! ### 2. Section 4.1 & Section 1: Proposition 4.3 (`\label{prop43}`) and Proposition 1.2 -/

section Proposition43

/-- **Proposition 4.3 (`\label{prop43}`, characteristic-package form)**: when
`hyperkahlerHalfDim E = 3`, `A_X < 1`, `q_X(ℓ) = 0`, and `a(m) = 1`, we have `q_X(ℓ, m) = 1`,
`c_X = 15`, `2 * m_X ∈ {2, 6}`, `L.IsEven`, both polynomial identities for `P_RR`, and an isometry
between `ℤℓ ⊕ ℤm` and `hyperbolicPlane`. -/
theorem prop43_characteristic_dim_six_isotropic_one
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 3) (hA1 : A_X < 1)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ) = 0)
    (ha : isotropicMiddleIndex h ℓ m = 1) :
    let ℓL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ
    let mL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology m
    let nX : ℚ := 2 * mX
    L.integralForm ℓL mL = 1 ∧
      cX = 15 ∧
      (nX = 2 ∨ nX = 6) ∧
      L.IsEven ∧
      P_RR = Polynomial.C (1 / 48 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (nX / 16) * Polynomial.X ^ 2 +
        Polynomial.C (13 / 6 : ℚ) * Polynomial.X + 4 ∧
      P_RR = k3nHRRPoly 3 - Polynomial.C ((6 - nX) / 16) * Polynomial.X ^ 2 ∧
      Nonempty (IntegralLattice.Isometry (L.restrict (L.isotropicPairSpan ℓL mL))
        IntegralLattice.hyperbolicPlane) := by
  intro ℓL mL nX
  have hL : IsBeauvilleFujikiLattice X L := hc.isBeauvilleFujikiLattice
  have hc_fuj : IsFujikiConstant E X h.finrank_pos L cX := hc.isFujikiConstant
  have hP : IsHyperkahlerHRR E X L cX P_RR := hc.isHyperkahlerHRR
  have hℓL : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0 := hℓ
  let b : ℤ := L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m)
  have hodd3 : Odd (hyperkahlerHalfDim E) := hdim ▸ ⟨1, by ring⟩
  have hb_pos : 0 < b :=
    pairing_pos_of_odd_of_isotropicMiddleIndex_pos h hodd3 hL hc_fuj hP hℓL (by omega)
  have hlem41 :=
    lemma41_dvd_isotropicMiddleIndex_mul_squareDiffGcd (m := m) h hL hc_fuj hP hℓL
  dsimp only at hlem41
  have hb_dvd720 : b ^ 3 ∣ 720 := by
    have h1 := hlem41.1
    rw [hdim, squareDiffGcd_three, ha, one_mul, show (3 : ℕ).factorial = 6 by rfl] at h1
    have h2 : (6 : ℤ) * b ^ 3 ∣ 6 * 720 := by simpa using h1
    exact (mul_dvd_mul_iff_left (by norm_num : (6 : ℤ) ≠ 0)).mp h2
  have hb_le8 : b ≤ 8 := by
    by_contra hgt
    push Not at hgt
    have hpow : (9 : ℤ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by omega) (by omega : (9 : ℤ) ≤ b) 3
    norm_num at hpow
    have hle := Int.le_of_dvd (by norm_num) hb_dvd720
    omega
  have hb12 : b = 1 ∨ b = 2 := by
    revert hb_dvd720; interval_cases b <;> decide
  have hcxa := fujikiConst_mul_pairing_pow_eq (m := m) h hL hc_fuj hP hℓL
  have hdf3 : (((2 * 3 - 1 : ℕ).doubleFactorial : ℕ) : ℚ) = 15 := by
    norm_num [Nat.doubleFactorial]
  rw [hdim, ha, Int.cast_one, one_mul, hdf3] at hcxa
  change cX * (b : ℚ) ^ 3 = 15 at hcxa
  have hbounds := (mX_pow_lt_bounds hc hA1 hℓ hb_pos).1
  change (isotropicMiddleIndex h ℓ m : ℚ) * mX ^ hyperkahlerHalfDim E <
    (2 : ℚ) ^ hyperkahlerHalfDim E * ((hyperkahlerHalfDim E).factorial : ℚ) *
      (b : ℚ) ^ hyperkahlerHalfDim E at hbounds
  rw [hdim, ha, Int.cast_one, one_mul, show ((3 : ℕ).factorial : ℚ) = 6 by norm_num] at hbounds
  change mX ^ 3 < 2 ^ 3 * 6 * (b : ℚ) ^ 3 at hbounds
  have hcubic := hrr_eq_cubic_of_halfDim_three hc hdim
  have hP_int : ∀ x : L, ∃ z : ℤ, P_RR.eval (L.integralNorm x : ℚ) = (z : ℚ) := fun x ↦ by
    let α := hL.equivIntegralCohomology.symm x
    have hcoe : (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α := by
      have h0 :
          ((hL.equivIntegralCohomology α : L) : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) =
          integralH2ToRat X α := hL.coe_equivIntegralCohomology α
      rwa [show hL.equivIntegralCohomology α = x from LinearEquiv.apply_symm_apply _ _] at h0
    exact hP.2.2.2 α x hcoe
  have hnot_b2 : b ≠ 2 := by
    intro hb2
    have heven : L.IsEven := by
      by_contra hnot_ev
      have hodd_dvd := hlem41.2 hnot_ev
      rw [hdim, squareDiffGcd_three, ha, one_mul] at hodd_dvd
      change ((3 : ℕ).factorial : ℤ) * 2 ^ 3 * b ^ 3 ∣ ((2 ^ 5 * 3 ^ 3 * 5 : ℕ) : ℤ) at hodd_dvd
      rw [hb2] at hodd_dvd
      norm_num [Nat.factorial] at hodd_dvd
    have htwo_div : ∀ x : L, 2 * (L.integralNorm x / 2) = L.integralNorm x := fun x ↦ by
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp
        ((L.even_integralNorm_iff x).mpr ((L.isEven_iff_forall_norm).mp heven x))
      omega
    have hcX2 : cX = 15 / 8 := by
      rw [hb2] at hcxa; push_cast at hcxa; linarith
    obtain ⟨z₀, hz₀⟩ := (lemma42_subleading_integrality hc hℓ hb_pos.ne').1
    change (isotropicMiddleIndex h ℓ m : ℚ) *
      (((L.integralNorm (hL.equivIntegralCohomology m) : ℚ) + nX) / (2 * (b : ℚ)) -
        ((hyperkahlerHalfDim E : ℚ) - 1) / 2) = (z₀ : ℚ) at hz₀
    rw [hdim, ha, hb2] at hz₀
    have hqm2 := htwo_div mL
    let k : ℤ := 2 * z₀ + 2 - L.integralNorm mL / 2
    have hmX_int : mX = (k : ℚ) := by
      have hqmQ : (L.integralNorm (hL.equivIntegralCohomology m) : ℚ) =
          2 * ((L.integralNorm mL / 2 : ℤ) : ℚ) := by
        exact_mod_cast hqm2.symm
      rw [hqmQ] at hz₀
      simp only [k]; push_cast
      field_simp at hz₀
      linarith
    have hk_pos : 1 ≤ k := by
      have hm_pos : (0 : ℚ) < (k : ℚ) := hmX_int ▸ hc.mX_pos
      have hk0 : 0 < k := by exact_mod_cast hm_pos
      omega
    have hk_le7 : k ≤ 7 := by
      rw [hb2, hmX_int] at hbounds
      have hk3 : k ^ 3 < 384 := by exact_mod_cast hbounds
      by_contra hgt; push Not at hgt
      have hpow : (8 : ℤ) ^ 3 ≤ k ^ 3 :=
        pow_le_pow_left₀ (by omega) (by omega : (8 : ℤ) ≤ k) 3
      norm_num at hpow
      omega
    have hdvd48 : ∀ x : L,
        (48 * k : ℤ) ∣ k * (L.integralNorm x / 2 + k) ^ 3 +
          (192 - k ^ 3) * (L.integralNorm x / 2 + k) := fun x ↦ by
      obtain ⟨zx, hzx⟩ := hP_int x
      rw [hcubic, hcX2] at hzx
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hmX_int] at hzx
      have hqx : (L.integralNorm x : ℚ) = 2 * ((L.integralNorm x / 2 : ℤ) : ℚ) := by
        exact_mod_cast (htwo_div x).symm
      rw [hqx] at hzx
      have hkQ_ne : (k : ℚ) ≠ 0 := by positivity
      have heqQ : ((k : ℚ) * ((L.integralNorm x / 2 : ℤ) + (k : ℚ)) ^ 3 +
          (192 - (k : ℚ) ^ 3) * ((L.integralNorm x / 2 : ℤ) + (k : ℚ))) =
          (48 * (k : ℚ)) * (zx : ℚ) := by
        field_simp at hzx
        linarith
      exact ⟨zx, by exact_mod_cast heqQ⟩
    let q : L → ℤ := fun x ↦ L.integralNorm x / 2
    have hscale : ∀ x : L, q ((2 : ℤ) • x) = 4 * q x := fun x ↦ by
      have h1 := htwo_div x
      have h2 := htwo_div ((2 : ℤ) • x)
      have h3 : L.integralNorm ((2 : ℤ) • x) = 4 * L.integralNorm x := by
        rw [L.integralNorm_zsmul]; ring
      dsimp only [q]
      omega
    have hnot_div : ∀ d : ℤ, ¬ d ∣ 2 → ¬ ∀ x : L, d ∣ q x := fun d hd hall ↦ by
      apply hd
      refine L.dvd_two_of_forall_dvd_integralNorm hc.isBeauvilleFujikiLattice.2.2.1 fun x ↦ ?_
      rw [← htwo_div x]
      exact (hall x).trans (dvd_mul_left _ 2)
    have hnot4 : ¬ ∀ x : L, (4 : ℤ) ∣ q x := by
      intro hall
      apply L.not_forall_four_dvd_integralNorm_of_scaleIdeal_eq_top
        hc.isBeauvilleFujikiLattice.2.2.1
      intro x
      obtain ⟨u, hu⟩ := hall x
      exact ⟨2 * u, by have := htwo_div x; dsimp only [q] at hu; omega⟩
    obtain ⟨-, hall2⟩ := prop43_cubic_divisibility_elim ((2 : ℤ) • ·) q hscale hnot4
      (hnot_div 5 (by norm_num)) (hnot_div 7 (by norm_num)) hk_pos hk_le7 hdvd48
    apply L.not_forall_four_dvd_integralNorm_of_scaleIdeal_eq_top
      hc.isBeauvilleFujikiLattice.2.2.1
    intro x
    obtain ⟨u, hu⟩ := hall2 x
    exact ⟨u, by have := htwo_div x; dsimp only [q] at hu; omega⟩
  have hb1 : b = 1 := hb12.resolve_right hnot_b2
  have hcX15 : cX = 15 := by
    rw [hb1] at hcxa; push_cast at hcxa; linarith
  obtain ⟨z₀, hz₀⟩ := (lemma42_subleading_integrality hc hℓ hb_pos.ne').1
  change (isotropicMiddleIndex h ℓ m : ℚ) *
    (((L.integralNorm (hL.equivIntegralCohomology m) : ℚ) + nX) / (2 * (b : ℚ)) -
      ((hyperkahlerHalfDim E : ℚ) - 1) / 2) = (z₀ : ℚ) at hz₀
  rw [hdim, ha, hb1] at hz₀
  let k : ℤ := 2 * z₀ + 2 - L.integralNorm mL
  have hnX_int : nX = (k : ℚ) := by
    change (1 : ℚ) * (((L.integralNorm mL : ℚ) + nX) / (2 * (1 : ℤ)) - ((3 : ℕ) - 1) / 2) =
      (z₀ : ℚ) at hz₀
    simp only [k]
    push_cast at hz₀ ⊢
    field_simp at hz₀
    linarith
  have hsum_even : L.integralNorm mL + k = 2 * (z₀ + 1) := by simp [k]; ring
  have hk_pos : 1 ≤ k := by
    have hn_pos : (0 : ℚ) < (k : ℚ) := hnX_int ▸ mul_pos two_pos hc.mX_pos
    have hk0 : 0 < k := by exact_mod_cast hn_pos
    omega
  have hk_le7 : k ≤ 7 := by
    rw [hb1] at hbounds
    push_cast at hbounds
    norm_num at hbounds
    have hn3 : nX ^ 3 < 384 := by
      have h8 : nX ^ 3 = 8 * mX ^ 3 := by simp only [nX]; ring
      linarith
    rw [hnX_int] at hn3
    have hk3 : k ^ 3 < 384 := by exact_mod_cast hn3
    by_contra hgt; push Not at hgt
    have hpow : (8 : ℤ) ^ 3 ≤ k ^ 3 :=
      pow_le_pow_left₀ (by omega) (by omega : (8 : ℤ) ≤ k) 3
    norm_num at hpow
    omega
  have hdvd48 : ∀ x : L,
      (48 * k : ℤ) ∣ k * (L.integralNorm x + k) ^ 3 +
        (192 - k ^ 3) * (L.integralNorm x + k) := fun x ↦ by
    obtain ⟨zx, hzx⟩ := hP_int x
    rw [hcubic, hcX15] at hzx
    change (Polynomial.C ((15 : ℚ) / 720) * (Polynomial.X + Polynomial.C nX) ^ 3 +
      Polynomial.C (4 / nX - ((15 : ℚ) / 720) * nX ^ 2) *
        (Polynomial.X + Polynomial.C nX)).eval (L.integralNorm x : ℚ) = (zx : ℚ) at hzx
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hnX_int] at hzx
    have hkQ_ne : (k : ℚ) ≠ 0 := by positivity
    have heqQ : ((k : ℚ) * ((L.integralNorm x : ℚ) + (k : ℚ)) ^ 3 +
        (192 - (k : ℚ) ^ 3) * ((L.integralNorm x : ℚ) + (k : ℚ))) =
        (48 * (k : ℚ)) * (zx : ℚ) := by
      field_simp at hzx
      linarith
    exact ⟨zx, by exact_mod_cast heqQ⟩
  have hscale : ∀ x : L, L.integralNorm ((2 : ℤ) • x) = 4 * L.integralNorm x := fun x ↦ by
    rw [L.integralNorm_zsmul]; ring
  have hnot5 : ¬ ∀ x : L, (5 : ℤ) ∣ L.integralNorm x := fun hall ↦ by
    have hd := L.dvd_two_of_forall_dvd_integralNorm hc.isBeauvilleFujikiLattice.2.2.1 hall
    norm_num at hd
  have hnot7 : ¬ ∀ x : L, (7 : ℤ) ∣ L.integralNorm x := fun hall ↦ by
    have hd := L.dvd_two_of_forall_dvd_integralNorm hc.isBeauvilleFujikiLattice.2.2.1 hall
    norm_num at hd
  obtain ⟨hk_cases, hall2⟩ := prop43_cubic_divisibility_elim ((2 : ℤ) • ·) L.integralNorm hscale
    (L.not_forall_four_dvd_integralNorm_of_scaleIdeal_eq_top hc.isBeauvilleFujikiLattice.2.2.1)
    hnot5 hnot7 hk_pos hk_le7 hdvd48
  have heven : L.IsEven := L.isEven_of_forall_two_dvd_integralNorm hall2
  obtain ⟨qm_half, hqm_even⟩ := hall2 mL
  have hk26_int : k = 2 ∨ k = 6 := by
    rcases hk_cases with hk1 | hk2 | hk3 | hk6
    · rw [hk1, hqm_even] at hsum_even; omega
    · exact Or.inl hk2
    · rw [hk3, hqm_even] at hsum_even; omega
    · exact Or.inr hk6
  have hnX_26 : nX = 2 ∨ nX = 6 := by
    rcases hk26_int with hk2 | hk6
    · exact Or.inl (by rw [hnX_int, hk2]; norm_num)
    · exact Or.inr (by rw [hnX_int, hk6]; norm_num)
  have hP_exp : P_RR = Polynomial.C (1 / 48 : ℚ) * Polynomial.X ^ 3 +
      Polynomial.C (nX / 16) * Polynomial.X ^ 2 +
      Polynomial.C (13 / 6 : ℚ) * Polynomial.X + 4 := by
    have hcub' : P_RR = Polynomial.C (15 / 720 : ℚ) * (Polynomial.X + Polynomial.C nX) ^ 3 +
        Polynomial.C (4 / nX - (15 / 720 : ℚ) * nX ^ 2) * (Polynomial.X + Polynomial.C nX) := by
      rw [← hcX15]; exact hcubic
    rw [hcub']
    rcases hnX_26 with hn2 | hn6
    · rw [hn2]
      apply Polynomial.funext; intro t
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
      ring
    · rw [hn6]
      apply Polynomial.funext; intro t
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
      ring
  have hP_k3 : P_RR = k3nHRRPoly 3 - Polynomial.C ((6 - nX) / 16) * Polynomial.X ^ 2 := by
    rw [hP_exp, k3nHRRPoly_three]
    apply Polynomial.funext; intro t
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    ring
  have hm_even : Even (L.integralNorm mL) := even_iff_two_dvd.mpr (hall2 mL)
  exact ⟨hb1, hcX15, hnX_26, heven, hP_exp, hP_k3,
    ⟨L.hyperbolicSublatticeIsometry hℓ hb1 hm_even⟩⟩

/-- **Proposition 4.3 (`\label{prop43}`)** deducing the Hitchin--Sawon bound $A_X < 1$ via
`PaperLib.ComplexManifold.ax_lt_one` from Jiang's symplectic $\mathrm{tp}_{2k}$ decomposition and
positivity on a six-dimensional compact hyper-Kähler manifold with $q_X(\ell) = 0$ and
$a(\mathbf{m}) = 1$. -/
theorem prop43_dim_six_isotropic_one
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 3)
    (hlam_pos : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (i j : ℕ),
      i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hnonneg : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (k : ℕ),
      k ≤ hyperkahlerHalfDim E / 2 →
      0 ≤ deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * k)
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) k)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2 * k)))
    (hexp : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (m : ℕ),
      m ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - m)) =
        ∑ i ∈ Finset.range (m / 2 + 1),
          (((hyperkahlerHalfDim E - m).factorial : ℝ) ^ 2 /
            ((nieperWisskirchenQuotient E X c₂
              (symplecticRealSumClass σ hσ.isClosed)) ^ (m - 2 * i) *
              ((hyperkahlerHalfDim E - 2 * i).factorial : ℝ) ^ 2)) *
            ((Nat.choose (2 * hyperkahlerHalfDim E - 2 * i - m + 1) (m - 2 * i) : ℕ) : ℝ) *
            deRhamAlgebraTopIntegral E X
              ((DirectSum.of _ (4 * i)
                (jiangTpClass E X (hyperkahlerHalfDim E)
                  (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
                  (nieperWisskirchenQuotient E X c₂
                    (symplecticRealSumClass σ hσ.isClosed)) i)) ^ 2 *
               (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
                 (hyperkahlerHalfDim E - 2 * i)))
    (hpos1 : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ 4
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) 1)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2)))
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ) = 0)
    (ha : isotropicMiddleIndex h ℓ m = 1) :
    let ℓL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ
    let mL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology m
    let nX : ℚ := 2 * mX
    L.integralForm ℓL mL = 1 ∧
      cX = 15 ∧
      (nX = 2 ∨ nX = 6) ∧
      L.IsEven ∧
      P_RR = Polynomial.C (1 / 48 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (nX / 16) * Polynomial.X ^ 2 +
        Polynomial.C (13 / 6 : ℚ) * Polynomial.X + 4 ∧
      P_RR = k3nHRRPoly 3 - Polynomial.C ((6 - nX) / 16) * Polynomial.X ^ 2 ∧
      Nonempty (IntegralLattice.Isometry (L.restrict (L.isotropicPairSpan ℓL mL))
        IntegralLattice.hyperbolicPlane) :=
  prop43_characteristic_dim_six_isotropic_one hc hdim
    (ax_lt_one hc (by omega) hlam_pos hconv hnonneg hexp hpos1) hℓ ha

/-- **Introduction Proposition 1.2 (`.tex:508-518`)**: on a compact hyper-Kähler manifold $X$ of
complex dimension $6$ (`finrank ℂ E = 6`) with characteristic package `hc`, Hitchin--Sawon bound
$A_X < 1$ (`[HS, §6]`, `[Jiang, Cor. 5.5]`), and classes $\ell, \mathbf{m} \in H^2(X; \mathbb{Z})$
satisfying $\int_X \ell^6 = 0$ and $\int_X \ell^3 \smile \mathbf{m}^3 = 3! = 6$, we have
$q_X(\ell, \mathbf{m}) = 1$, $q_X$ is even, $c_X = 15$, $n_X \in \{2, 6\}$, and
$P_{RR, X}(T) = \binom{T/2 + 4}{3} - \frac{6 - n_X}{16} T^2$. -/
theorem prop12_dim_six_isotropic_one
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim6 : finrank ℂ E = 6) (hA1 : A_X < 1)
    (ℓ m : (TopCat.of X).integralCohomology 2)
    (hℓ0 : integralH2TopPow E X h.finrank_pos ℓ = 0)
    (hcup : integralH2CupProd E X h.finrank_pos (by omega : 3 + 3 = finrank ℂ E) ℓ m = 6) :
    let ℓL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ
    let mL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology m
    let nX : ℚ := 2 * mX
    L.integralForm ℓL mL = 1 ∧
      L.IsEven ∧
      cX = 15 ∧
      (nX = 2 ∨ nX = 6) ∧
      P_RR = k3nHRRPoly 3 - Polynomial.C ((6 - nX) / 16) * Polynomial.X ^ 2 ∧
      Nonempty (IntegralLattice.Isometry (L.restrict (L.isotropicPairSpan ℓL mL))
        IntegralLattice.hyperbolicPlane) := by
  have hdim : hyperkahlerHalfDim E = 3 := by
    rw [hyperkahlerHalfDim_def, hdim6]
  have hℓ : L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ) = 0 :=
    (integralH2TopPow_eq_zero_iff_integralNorm_eq_zero h hc.isBeauvilleFujikiLattice
      hc.isFujikiConstant ℓ).mp hℓ0
  have ha : isotropicMiddleIndex h ℓ m = 1 := by
    have hidx := integralH2CupProd_eq_isotropicMiddleIndex_mul_factorial (m := m) h
      hc.isBeauvilleFujikiLattice hc.isFujikiConstant hc.isHyperkahlerHRR hℓ
    have hcup' : integralH2CupProd E X h.finrank_pos
        (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by omega)
        ℓ m = 6 := by
      convert hcup using 4
    rw [hcup', hdim, show ((3 : ℕ).factorial : ℤ) = 6 by rfl] at hidx
    omega
  obtain ⟨hb1, hc15, hn26, hev, -, hPk3, hiso⟩ :=
    prop43_characteristic_dim_six_isotropic_one hc hdim hA1 hℓ ha
  exact ⟨hb1, hev, hc15, hn26, hPk3, hiso⟩

end Proposition43

/-! ### 3. Section 4.2 & Section 1: Proposition 4.5 (`\label{prop45}`) and Proposition 1.4 -/

section Proposition45

/-- **Proposition 4.5 (`\label{prop45}`, characteristic-package form)**: when
`hyperkahlerHalfDim E = 3`, `A_X < 1`, `q_X(ℓ) = 0`, and `a(m) = 2`, we have `q_X(ℓ, m) = 1`,
`c_X = 30`, `2 * m_X ∈ {1, 2, 3, 4}`, `L.IsEven`,
`P_RR = (1/24) X^3 + (n_X/8) X^2 + (4/n_X + n_X^2/12) X + 4`, and `ℤℓ ⊕ ℤm` is isometric to
`hyperbolicPlane`. -/
theorem prop45_characteristic_dim_six_isotropic_two
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 3) (hA1 : A_X < 1)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ) = 0)
    (ha : isotropicMiddleIndex h ℓ m = 2) :
    let ℓL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ
    let mL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology m
    let nX : ℚ := 2 * mX
    L.integralForm ℓL mL = 1 ∧
      cX = 30 ∧
      (nX = 1 ∨ nX = 2 ∨ nX = 3 ∨ nX = 4) ∧
      L.IsEven ∧
      P_RR = Polynomial.C (1 / 24 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (nX / 8) * Polynomial.X ^ 2 +
        Polynomial.C (4 / nX + nX ^ 2 / 12) * Polynomial.X + 4 ∧
      Nonempty (IntegralLattice.Isometry (L.restrict (L.isotropicPairSpan ℓL mL))
        IntegralLattice.hyperbolicPlane) := by
  intro ℓL mL nX
  have hL : IsBeauvilleFujikiLattice X L := hc.isBeauvilleFujikiLattice
  have hc_fuj : IsFujikiConstant E X h.finrank_pos L cX := hc.isFujikiConstant
  have hP : IsHyperkahlerHRR E X L cX P_RR := hc.isHyperkahlerHRR
  have hℓL : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0 := hℓ
  let b : ℤ := L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m)
  have hodd3 : Odd (hyperkahlerHalfDim E) := hdim ▸ ⟨1, by ring⟩
  have hb_pos : 0 < b :=
    pairing_pos_of_odd_of_isotropicMiddleIndex_pos h hodd3 hL hc_fuj hP hℓL (by omega)
  have hlem41 :=
    lemma41_dvd_isotropicMiddleIndex_mul_squareDiffGcd (m := m) h hL hc_fuj hP hℓL
  dsimp only at hlem41
  have hb_dvd1440 : b ^ 3 ∣ 1440 := by
    have h1 := hlem41.1
    rw [hdim, squareDiffGcd_three, ha, show (3 : ℕ).factorial = 6 by rfl] at h1
    have h2 : (6 : ℤ) * b ^ 3 ∣ 6 * 1440 := by simpa using h1
    exact (mul_dvd_mul_iff_left (by norm_num : (6 : ℤ) ≠ 0)).mp h2
  have hb_le11 : b ≤ 11 := by
    by_contra hgt
    push Not at hgt
    have hpow : (12 : ℤ) ^ 3 ≤ b ^ 3 :=
      pow_le_pow_left₀ (by omega) (by omega : (12 : ℤ) ≤ b) 3
    norm_num at hpow
    have hle := Int.le_of_dvd (by norm_num) hb_dvd1440
    omega
  have hb12 : b = 1 ∨ b = 2 := by
    revert hb_dvd1440; interval_cases b <;> decide
  have hcxa := fujikiConst_mul_pairing_pow_eq (m := m) h hL hc_fuj hP hℓL
  have hdf3 : (((2 * 3 - 1 : ℕ).doubleFactorial : ℕ) : ℚ) = 15 := by
    norm_num [Nat.doubleFactorial]
  rw [hdim, ha, Int.cast_ofNat, hdf3, show (2 : ℚ) * 15 = 30 by norm_num] at hcxa
  change cX * (b : ℚ) ^ 3 = 30 at hcxa
  have hbounds := (mX_pow_lt_bounds hc hA1 hℓ hb_pos).1
  change (isotropicMiddleIndex h ℓ m : ℚ) * mX ^ hyperkahlerHalfDim E <
    (2 : ℚ) ^ hyperkahlerHalfDim E * ((hyperkahlerHalfDim E).factorial : ℚ) *
      (b : ℚ) ^ hyperkahlerHalfDim E at hbounds
  rw [hdim, ha, Int.cast_ofNat, show ((3 : ℕ).factorial : ℚ) = 6 by norm_num] at hbounds
  change 2 * mX ^ 3 < 2 ^ 3 * 6 * (b : ℚ) ^ 3 at hbounds
  have hcubic := hrr_eq_cubic_of_halfDim_three hc hdim
  have hP_int : ∀ x : L, ∃ z : ℤ, P_RR.eval (L.integralNorm x : ℚ) = (z : ℚ) := fun x ↦ by
    let α := hL.equivIntegralCohomology.symm x
    have hcoe : (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α := by
      have h0 :
          ((hL.equivIntegralCohomology α : L) : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) =
          integralH2ToRat X α := hL.coe_equivIntegralCohomology α
      rwa [show hL.equivIntegralCohomology α = x from LinearEquiv.apply_symm_apply _ _] at h0
    exact hP.2.2.2 α x hcoe
  have hnot_b2 : b ≠ 2 := by
    intro hb2
    have heven : L.IsEven := by
      by_contra hnot_ev
      have hodd_dvd := hlem41.2 hnot_ev
      rw [hdim, squareDiffGcd_three, ha] at hodd_dvd
      change ((3 : ℕ).factorial : ℤ) * 2 ^ 3 * b ^ 3 ∣
        2 * ((2 ^ 5 * 3 ^ 3 * 5 : ℕ) : ℤ) at hodd_dvd
      rw [hb2] at hodd_dvd
      norm_num [Nat.factorial] at hodd_dvd
    have htwo_div : ∀ x : L, 2 * (L.integralNorm x / 2) = L.integralNorm x := fun x ↦ by
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp
        ((L.even_integralNorm_iff x).mpr ((L.isEven_iff_forall_norm).mp heven x))
      omega
    have hcX2 : cX = 15 / 4 := by
      rw [hb2] at hcxa; push_cast at hcxa; linarith
    obtain ⟨z₀, hz₀⟩ := (lemma42_subleading_integrality hc hℓ hb_pos.ne').1
    change (isotropicMiddleIndex h ℓ m : ℚ) *
      (((L.integralNorm (hL.equivIntegralCohomology m) : ℚ) + nX) / (2 * (b : ℚ)) -
        ((hyperkahlerHalfDim E : ℚ) - 1) / 2) = (z₀ : ℚ) at hz₀
    rw [hdim, ha, hb2] at hz₀
    have hqm2 := htwo_div mL
    let k : ℤ := z₀ + 2 - L.integralNorm mL / 2
    have hmX_int : mX = (k : ℚ) := by
      have hqmQ : (L.integralNorm (hL.equivIntegralCohomology m) : ℚ) =
          2 * ((L.integralNorm mL / 2 : ℤ) : ℚ) := by
        exact_mod_cast hqm2.symm
      rw [hqmQ] at hz₀
      simp only [k]; push_cast
      field_simp at hz₀
      linarith
    have hk_pos : 1 ≤ k := by
      have hm_pos : (0 : ℚ) < (k : ℚ) := hmX_int ▸ hc.mX_pos
      have hk0 : 0 < k := by exact_mod_cast hm_pos
      omega
    have hk_le5 : k ≤ 5 := by
      rw [hb2, hmX_int] at hbounds
      have hk3 : 2 * k ^ 3 < 384 := by exact_mod_cast hbounds
      by_contra hgt; push Not at hgt
      have hpow : (6 : ℤ) ^ 3 ≤ k ^ 3 :=
        pow_le_pow_left₀ (by omega) (by omega : (6 : ℤ) ≤ k) 3
      norm_num at hpow
      omega
    have hdvd24 : ∀ x : L,
        (24 * k : ℤ) ∣ k * (L.integralNorm x / 2 + k) ^ 3 +
          (96 - k ^ 3) * (L.integralNorm x / 2 + k) := fun x ↦ by
      obtain ⟨zx, hzx⟩ := hP_int x
      rw [hcubic, hcX2] at hzx
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hmX_int] at hzx
      have hqx : (L.integralNorm x : ℚ) = 2 * ((L.integralNorm x / 2 : ℤ) : ℚ) := by
        exact_mod_cast (htwo_div x).symm
      rw [hqx] at hzx
      have hkQ_ne : (k : ℚ) ≠ 0 := by positivity
      have heqQ : ((k : ℚ) * ((L.integralNorm x / 2 : ℤ) + (k : ℚ)) ^ 3 +
          (96 - (k : ℚ) ^ 3) * ((L.integralNorm x / 2 : ℤ) + (k : ℚ))) =
          (24 * (k : ℚ)) * (zx : ℚ) := by
        field_simp at hzx
        linarith
      exact ⟨zx, by exact_mod_cast heqQ⟩
    have hnot5 : ¬ ∀ x : L, (5 : ℤ) ∣ L.integralNorm x / 2 := fun hall ↦ by
      have hd : (5 : ℤ) ∣ 2 :=
        L.dvd_two_of_forall_dvd_integralNorm hc.isBeauvilleFujikiLattice.2.2.1 fun x ↦ by
        rw [← htwo_div x]
        exact (hall x).trans (dvd_mul_left _ 2)
      norm_num at hd
    obtain ⟨-, hall2 | ⟨r₀, hr₀⟩⟩ :=
      prop45_cubic_divisibility_step (fun x : L ↦ L.integralNorm x / 2) hnot5 hk_pos hk_le5 hdvd24
    · apply L.not_forall_four_dvd_integralNorm_of_scaleIdeal_eq_top
        hc.isBeauvilleFujikiLattice.2.2.1
      intro x
      obtain ⟨u, hu⟩ := hall2 x
      exact ⟨u, by have := htwo_div x; omega⟩
    · exact L.not_forall_four_dvd_integralNorm_of_scaleIdeal_eq_top
        hc.isBeauvilleFujikiLattice.2.2.1
        (forall_four_dvd_of_even_pairing_two_zmod_eight L heven hℓL hb2 r₀ hr₀)
  have hb1 : b = 1 := hb12.resolve_right hnot_b2
  have hcX30 : cX = 30 := by
    rw [hb1] at hcxa; push_cast at hcxa; linarith
  obtain ⟨k, hnX_int⟩ :=
    (lemma42_subleading_integrality hc hℓ hb_pos.ne').2.2 (Or.inr ha)
  change nX = (k : ℚ) at hnX_int
  have hk_pos : 1 ≤ k := by
    have hn_pos : (0 : ℚ) < (k : ℚ) := hnX_int ▸ mul_pos two_pos hc.mX_pos
    have hk0 : 0 < k := by exact_mod_cast hn_pos
    omega
  have hk_le5 : k ≤ 5 := by
    rw [hb1] at hbounds
    push_cast at hbounds
    norm_num at hbounds
    have hn3 : nX ^ 3 < 192 := by
      have h8 : nX ^ 3 = 8 * mX ^ 3 := by simp only [nX]; ring
      linarith
    rw [hnX_int] at hn3
    have hk3 : k ^ 3 < 192 := by exact_mod_cast hn3
    by_contra hgt; push Not at hgt
    have hpow : (6 : ℤ) ^ 3 ≤ k ^ 3 :=
      pow_le_pow_left₀ (by omega) (by omega : (6 : ℤ) ≤ k) 3
    norm_num at hpow
    omega
  have hdvd24 : ∀ x : L,
      (24 * k : ℤ) ∣ k * (L.integralNorm x + k) ^ 3 +
        (96 - k ^ 3) * (L.integralNorm x + k) := fun x ↦ by
    obtain ⟨zx, hzx⟩ := hP_int x
    rw [hcubic, hcX30] at hzx
    change (Polynomial.C ((30 : ℚ) / 720) * (Polynomial.X + Polynomial.C nX) ^ 3 +
      Polynomial.C (4 / nX - ((30 : ℚ) / 720) * nX ^ 2) *
        (Polynomial.X + Polynomial.C nX)).eval (L.integralNorm x : ℚ) = (zx : ℚ) at hzx
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hnX_int] at hzx
    have hkQ_ne : (k : ℚ) ≠ 0 := by positivity
    have heqQ : ((k : ℚ) * ((L.integralNorm x : ℚ) + (k : ℚ)) ^ 3 +
        (96 - (k : ℚ) ^ 3) * ((L.integralNorm x : ℚ) + (k : ℚ))) =
        (24 * (k : ℚ)) * (zx : ℚ) := by
      field_simp at hzx
      linarith
    exact ⟨zx, by exact_mod_cast heqQ⟩
  have hnot5 : ¬ ∀ x : L, (5 : ℤ) ∣ L.integralNorm x := fun hall ↦ by
    have hd := L.dvd_two_of_forall_dvd_integralNorm hc.isBeauvilleFujikiLattice.2.2.1 hall
    norm_num at hd
  obtain ⟨hk_cases, hparity⟩ :=
    prop45_cubic_divisibility_step L.integralNorm hnot5 hk_pos hk_le5 hdvd24
  have heven : L.IsEven := by
    rcases hparity with hall2 | ⟨r₀, hr₀⟩
    · exact L.isEven_of_forall_two_dvd_integralNorm hall2
    · have hm_even : Even (L.integralNorm mL) := by
        by_contra hm_odd
        have hshift := L.integralNorm_zsmul_add hℓL hb1 1
        rw [mul_one] at hshift
        have hshift_odd :
            ¬ Even (L.integralNorm ((1 : ℤ) • hL.equivIntegralCohomology ℓ + mL)) := by
          rw [hshift]
          intro hev
          exact hm_odd (((Int.even_add).mp hev).mp ⟨1, rfl⟩)
        have h1 := hr₀ mL hm_odd
        have h2 := hr₀ ((1 : ℤ) • hL.equivIntegralCohomology ℓ + mL) hshift_odd
        rw [hshift, Int.cast_add, h1] at h2
        exact (by decide : ((2 : ℤ) : ZMod 8) ≠ 0) (by linear_combination h2)
      exact L.isEven_of_forall_not_even_integralNorm_zmod_eight hℓL hb1 hm_even r₀ hr₀
  have hnX_1234 : nX = 1 ∨ nX = 2 ∨ nX = 3 ∨ nX = 4 := by
    rcases hk_cases with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [hnX_int]; norm_num)
    · exact Or.inr (Or.inl (by rw [hnX_int]; norm_num))
    · exact Or.inr (Or.inr (Or.inl (by rw [hnX_int]; norm_num)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hnX_int]; norm_num)))
  have hnX_ne : nX ≠ 0 := mul_ne_zero two_ne_zero hc.mX_pos.ne'
  have hP_exp : P_RR = Polynomial.C (1 / 24 : ℚ) * Polynomial.X ^ 3 +
      Polynomial.C (nX / 8) * Polynomial.X ^ 2 +
      Polynomial.C (4 / nX + nX ^ 2 / 12) * Polynomial.X + 4 := by
    have hcub' : P_RR = Polynomial.C (30 / 720 : ℚ) * (Polynomial.X + Polynomial.C nX) ^ 3 +
        Polynomial.C (4 / nX - (30 / 720 : ℚ) * nX ^ 2) * (Polynomial.X + Polynomial.C nX) := by
      rw [← hcX30]; exact hcubic
    rw [hcub']
    apply Polynomial.funext
    intro t
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    field_simp [hnX_ne]
    ring
  have hm_even : Even (L.integralNorm mL) :=
    (L.even_integralNorm_iff mL).mpr ((L.isEven_iff_forall_norm).mp heven mL)
  exact ⟨hb1, hcX30, hnX_1234, heven, hP_exp,
    ⟨L.hyperbolicSublatticeIsometry hℓ hb1 hm_even⟩⟩

/-- **Proposition 4.5 (`\label{prop45}`)** deducing the Hitchin--Sawon bound $A_X < 1$ via
`PaperLib.ComplexManifold.ax_lt_one` from Jiang's symplectic $\mathrm{tp}_{2k}$ decomposition and
positivity on a six-dimensional compact hyper-Kähler manifold with $q_X(\ell) = 0$ and
$a(\mathbf{m}) = 2$. -/
theorem prop45_dim_six_isotropic_two
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 3)
    (hlam_pos : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (i j : ℕ),
      i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hnonneg : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (k : ℕ),
      k ≤ hyperkahlerHalfDim E / 2 →
      0 ≤ deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * k)
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) k)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2 * k)))
    (hexp : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (m : ℕ),
      m ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - m)) =
        ∑ i ∈ Finset.range (m / 2 + 1),
          (((hyperkahlerHalfDim E - m).factorial : ℝ) ^ 2 /
            ((nieperWisskirchenQuotient E X c₂
              (symplecticRealSumClass σ hσ.isClosed)) ^ (m - 2 * i) *
              ((hyperkahlerHalfDim E - 2 * i).factorial : ℝ) ^ 2)) *
            ((Nat.choose (2 * hyperkahlerHalfDim E - 2 * i - m + 1) (m - 2 * i) : ℕ) : ℝ) *
            deRhamAlgebraTopIntegral E X
              ((DirectSum.of _ (4 * i)
                (jiangTpClass E X (hyperkahlerHalfDim E)
                  (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
                  (nieperWisskirchenQuotient E X c₂
                    (symplecticRealSumClass σ hσ.isClosed)) i)) ^ 2 *
               (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
                 (hyperkahlerHalfDim E - 2 * i)))
    (hpos1 : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ 4
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) 1)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2)))
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ) = 0)
    (ha : isotropicMiddleIndex h ℓ m = 2) :
    let ℓL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ
    let mL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology m
    let nX : ℚ := 2 * mX
    L.integralForm ℓL mL = 1 ∧
      cX = 30 ∧
      (nX = 1 ∨ nX = 2 ∨ nX = 3 ∨ nX = 4) ∧
      L.IsEven ∧
      P_RR = Polynomial.C (1 / 24 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (nX / 8) * Polynomial.X ^ 2 +
        Polynomial.C (4 / nX + nX ^ 2 / 12) * Polynomial.X + 4 ∧
      Nonempty (IntegralLattice.Isometry (L.restrict (L.isotropicPairSpan ℓL mL))
        IntegralLattice.hyperbolicPlane) :=
  prop45_characteristic_dim_six_isotropic_two hc hdim
    (ax_lt_one hc (by omega) hlam_pos hconv hnonneg hexp hpos1) hℓ ha

/-- **Introduction Proposition 1.4 (`.tex:535-548`)**: on a compact hyper-Kähler manifold $X$ of
complex dimension $6$ (`finrank ℂ E = 6`) with characteristic package `hc`, Hitchin--Sawon bound
$A_X < 1$ (`[HS, §6]`, `[Jiang, Cor. 5.5]`), and classes $\ell, \mathbf{m} \in H^2(X; \mathbb{Z})$
satisfying $\int_X \ell^6 = 0$ and $\int_X \ell^3 \smile \mathbf{m}^3 = 2 \cdot 3! = 12$, we have
$q_X(\ell, \mathbf{m}) = 1$, $q_X$ is even, $c_X = 30$, $n_X \in \{1, 2, 3, 4\}$, and
$P_{RR, X}(T) = \frac{1}{24}T^3 + \frac{n_X}{8}T^2 + (\frac{4}{n_X} + \frac{n_X^2}{12})T + 4$. -/
theorem prop14_dim_six_isotropic_two
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim6 : finrank ℂ E = 6) (hA1 : A_X < 1)
    (ℓ m : (TopCat.of X).integralCohomology 2)
    (hℓ0 : integralH2TopPow E X h.finrank_pos ℓ = 0)
    (hcup : integralH2CupProd E X h.finrank_pos (by omega : 3 + 3 = finrank ℂ E) ℓ m = 12) :
    let ℓL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ
    let mL := hc.isBeauvilleFujikiLattice.equivIntegralCohomology m
    let nX : ℚ := 2 * mX
    L.integralForm ℓL mL = 1 ∧
      L.IsEven ∧
      cX = 30 ∧
      (nX = 1 ∨ nX = 2 ∨ nX = 3 ∨ nX = 4) ∧
      P_RR = Polynomial.C (1 / 24 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (nX / 8) * Polynomial.X ^ 2 +
        Polynomial.C (4 / nX + nX ^ 2 / 12) * Polynomial.X + 4 ∧
      Nonempty (IntegralLattice.Isometry (L.restrict (L.isotropicPairSpan ℓL mL))
        IntegralLattice.hyperbolicPlane) := by
  have hdim : hyperkahlerHalfDim E = 3 := by
    rw [hyperkahlerHalfDim_def, hdim6]
  have hℓ : L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ) = 0 :=
    (integralH2TopPow_eq_zero_iff_integralNorm_eq_zero h hc.isBeauvilleFujikiLattice
      hc.isFujikiConstant ℓ).mp hℓ0
  have ha : isotropicMiddleIndex h ℓ m = 2 := by
    have hidx := integralH2CupProd_eq_isotropicMiddleIndex_mul_factorial (m := m) h
      hc.isBeauvilleFujikiLattice hc.isFujikiConstant hc.isHyperkahlerHRR hℓ
    have hcup' : integralH2CupProd E X h.finrank_pos
        (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by omega)
        ℓ m = 12 := by
      convert hcup using 4
    rw [hcup', hdim, show ((3 : ℕ).factorial : ℤ) = 6 by rfl] at hidx
    omega
  obtain ⟨hb1, hc30, hn14, hev, hP, hiso⟩ :=
    prop45_characteristic_dim_six_isotropic_two hc hdim hA1 hℓ ha
  exact ⟨hb1, hev, hc30, hn14, hP, hiso⟩

end Proposition45

/-! ### 4. Conjecture bridges (`.tex:506, 533, 961, 1055`) and algebraic non-vacuity witness -/

section ConjectureBridgesAndWitness

/-- Under the hypotheses of Proposition 1.2 (`.tex:506`), $P_{RR, X}$ equals the conjectured
binomial polynomial `k3nHRRPoly 3` of Conjecture 1.1 (`DHMVConjecture`) if and only if
$n_X = 2 m_X = 6$. -/
theorem prop12_eq_k3nHRRPoly_iff_nX_eq_six
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim6 : finrank ℂ E = 6) (hA1 : A_X < 1)
    (ℓ m : (TopCat.of X).integralCohomology 2)
    (hℓ0 : integralH2TopPow E X h.finrank_pos ℓ = 0)
    (hcup : integralH2CupProd E X h.finrank_pos (by omega : 3 + 3 = finrank ℂ E) ℓ m = 6) :
    P_RR = k3nHRRPoly 3 ↔ 2 * mX = 6 := by
  obtain ⟨-, -, -, _, hPk3, -⟩ := prop12_dim_six_isotropic_one hc hdim6 hA1 ℓ m hℓ0 hcup
  rw [hPk3]
  constructor
  · intro heq
    have hc2 := congrArg (·.coeff 2) heq
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, ite_true, mul_one] at hc2
    linarith
  · intro hn6
    rw [hn6]
    norm_num

/-- Jiang's negative-integer-roots property (`HasNegativeIntRoots P_RR`, the instance of
`[Jiang, Conjecture 1.3]` for `P_RR`) eliminates the $n_X = 2$ branch of Proposition 1.2 (since
$n_X = 2$ forces $A_X = \frac{1}{48} < \frac{1}{2}$, giving non-real roots by Remark 2.5) and
therefore implies Conjecture 1.1 (`DHMVConjecture`) in complex dimension $6$.

Note: taking the pointwise hypothesis `HasNegativeIntRoots P_RR` directly on the given
characteristic package `hc` avoids quantifying over unconstrained counterfeit tuples satisfying
`IsHyperkahlerCharacteristic` and is non-vacuously witnessed by `K3^[3]`
(`k3ThreeHilbert_algebraic_witness`). -/
theorem jiangNegativeIntRootsConjecture_implies_dhmv_dim_six
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim6 : finrank ℂ E = 6) (hA1 : A_X < 1)
    (hroots : HasNegativeIntRoots P_RR)
    (ℓ m : (TopCat.of X).integralCohomology 2)
    (hℓ0 : integralH2TopPow E X h.finrank_pos ℓ = 0)
    (hcup : integralH2CupProd E X h.finrank_pos (by omega : 3 + 3 = finrank ℂ E) ℓ m = 6) :
    2 * mX = 6 ∧ cX = 15 ∧ P_RR = k3nHRRPoly 3 := by
  have hdim : hyperkahlerHalfDim E = 3 := by rw [hyperkahlerHalfDim_def, hdim6]
  obtain ⟨-, -, hc15, hn26, hPk3, -⟩ := prop12_dim_six_isotropic_one hc hdim6 hA1 ℓ m hℓ0 hcup
  have hall_real : ∀ z : ℂ, (Q_RR.map (algebraMap ℚ ℂ)).IsRoot z → z.im = 0 := by
    rw [hasNegativeIntRoots_def] at hroots
    obtain ⟨hdeg_pos, r, -, hfac⟩ := hroots
    intro z hz
    rw [IsRoot.def, hc.qRR_eq_comp, Polynomial.map_comp, eval_comp] at hz
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_ratCast,
      eval_mul, eval_C, eval_X] at hz
    rw [hfac, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Function.comp_def, eval_mul, eval_C, eval_multiset_prod,
      Multiset.map_map, Function.comp_def] at hz
    have hlc_ne : (P_RR.leadingCoeff : ℂ) ≠ 0 := by
      have hlcQ : P_RR.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hdeg_pos
      exact_mod_cast hlcQ
    have hprod0 : (r.map fun k : ℤ ↦ (mX : ℂ) * z - ((k : ℚ) : ℂ)).prod = 0 := by
      have hz' : (P_RR.leadingCoeff : ℂ) *
          (r.map fun k : ℤ ↦ (mX : ℂ) * z - ((k : ℚ) : ℂ)).prod = 0 := by
        simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_ratCast,
          eval_sub, eval_X, eval_C] using hz
      exact (mul_eq_zero.mp hz').resolve_left hlc_ne
    have hw := Multiset.prod_eq_zero_iff.mp hprod0
    obtain ⟨k, -, hwk⟩ := Multiset.mem_map.mp hw
    have him0 : ((mX : ℂ) * z - ((k : ℚ) : ℂ)).im = 0 := by rw [hwk]; simp
    simp only [Complex.sub_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re,
      zero_mul, add_zero, sub_zero] at him0
    exact (mul_eq_zero.mp him0).resolve_left (by exact_mod_cast hc.mX_pos.ne')
  have hge_half : (1 / 2 : ℚ) ≤ A_X := by
    have hiff := qrr_halfDim_three_all_complex_roots_real_iff hc hdim
    exact hiff.2.mp (hiff.1.mp hall_real)
  have hn6 : 2 * mX = 6 := by
    rcases hn26 with hn2 | hn6
    · exfalso
      have hm1 : mX = 1 := by linarith
      have hc_eq := hc.cX_eq
      rw [hdim, hc15, hm1] at hc_eq
      norm_num [Nat.factorial] at hc_eq
      linarith
    · exact hn6
  refine ⟨hn6, hc15, ?_⟩
  rw [hPk3, hn6]
  norm_num

/-- As noted in `.tex:533, 1055`, Conjecture 1.3 (`SmallIsotropicIntersectionConjecture`) rules
out the $a(\mathbf{m}) = 2$ configuration of Proposition 1.4 altogether. -/
theorem smallIsotropicIntersectionConjecture_excludes_prop14
    (hSmall : SmallIsotropicIntersectionConjecture)
    (M : CompactComplexManifold.{0}) (h : IsCompactHyperkahler M.E M.X)
    (hdim6 : finrank ℂ M.E = 6)
    (ℓ m : (TopCat.of M.X).integralCohomology 2)
    (hℓ0 : integralH2TopPow M.E M.X h.finrank_pos ℓ = 0)
    (hcup : integralH2CupProd M.E M.X h.finrank_pos (by omega : 3 + 3 = finrank ℂ M.E) ℓ m = 12) :
    False := by
  have hdim : hyperkahlerHalfDim M.E = 3 := by rw [hyperkahlerHalfDim_def, hdim6]
  rw [smallIsotropicIntersectionConjecture_def] at hSmall
  have hcup' : integralH2CupProd M.E M.X h.finrank_pos
      (show hyperkahlerHalfDim M.E + hyperkahlerHalfDim M.E = finrank ℂ M.E by omega) ℓ m =
      ((2 : ℕ) : ℤ) * ((hyperkahlerHalfDim M.E).factorial : ℤ) := by
    have hc12 : integralH2CupProd M.E M.X h.finrank_pos
        (show hyperkahlerHalfDim M.E + hyperkahlerHalfDim M.E = finrank ℂ M.E by omega)
        ℓ m = 12 := by
      convert hcup using 4
    rw [hc12, hdim]; rfl
  have h2eq1 := hSmall M.E M.X h ℓ m 2 (by decide) (by omega) hℓ0 hcup'
  omega

/-- Concrete non-vacuity witness under standard Lean axioms (`0` megatheorems): the algebraic
$\mathrm{K3}^{[3]}$ invariants `(L = hyperbolicPlane, c_X = 15, n_X = 6, m_X = 3, A_X = 9 / 16,
P_RR = k3nHRRPoly 3)` jointly satisfy scale-`1` evenness, isotropic pairing `1`, Hitchin--Sawon
positivity `0 < A_X < 1`, integer values on all lattice norms, and negative integer roots. -/
theorem k3ThreeHilbert_algebraic_witness :
    let L := IntegralLattice.hyperbolicPlane
    let ℓL : L := IntegralLattice.hyperbolicPlaneBasis 0
    let mL : L := IntegralLattice.hyperbolicPlaneBasis 1
    let cX : ℚ := 15
    let mX : ℚ := 3
    let nX : ℚ := 2 * mX
    let A_X : ℚ := 9 / 16
    let P_RR : ℚ[X] := k3nHRRPoly 3
    L.scaleIdeal = ⊤ ∧
      L.IsEven ∧
      L.integralNorm ℓL = 0 ∧
      L.integralForm ℓL mL = 1 ∧
      cX = ((2 * 3).factorial : ℚ) * A_X / mX ^ 3 ∧
      0 < A_X ∧ A_X < 1 ∧
      nX = 6 ∧
      P_RR = Polynomial.C (1 / 48 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (nX / 16) * Polynomial.X ^ 2 +
        Polynomial.C (13 / 6 : ℚ) * Polynomial.X + 4 ∧
      (∀ x : L, ∃ z : ℤ, P_RR.eval (L.integralNorm x : ℚ) = (z : ℚ)) ∧
      HasNegativeIntRoots P_RR := by
  dsimp only
  refine ⟨IntegralLattice.scaleIdeal_hyperbolicPlane, IntegralLattice.isEven_hyperbolicPlane,
    ?_, ?_, by norm_num [Nat.factorial], by norm_num, by norm_num, by norm_num, ?_, ?_,
    hasNegativeIntRoots_k3nHRRPoly 3⟩
  · have h0 := IntegralLattice.hyperbolicPlane.gramMatrix_apply
      IntegralLattice.hyperbolicPlaneBasis 0 0
    rw [IntegralLattice.gramMatrix_hyperbolicPlaneBasis] at h0
    rw [IntegralLattice.integralNorm_apply]
    simpa using h0.symm
  · have h01 := IntegralLattice.hyperbolicPlane.gramMatrix_apply
      IntegralLattice.hyperbolicPlaneBasis 0 1
    rw [IntegralLattice.gramMatrix_hyperbolicPlaneBasis] at h01
    simpa using h01.symm
  · rw [k3nHRRPoly_three]
    norm_num
  · intro x
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp
      ((IntegralLattice.hyperbolicPlane.even_integralNorm_iff x).mpr
        ((IntegralLattice.hyperbolicPlane.isEven_iff_forall_norm).mp
          IntegralLattice.isEven_hyperbolicPlane x))
    have hq : (IntegralLattice.hyperbolicPlane.integralNorm x : ℚ) = ((2 * k : ℤ) : ℚ) := by
      exact_mod_cast hk
    rw [hq]
    exact k3nHRRPoly_eval_two_mul_int 3 k

end ConjectureBridgesAndWitness

end Papers.arxiv_2506_04177
