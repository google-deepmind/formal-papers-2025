module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08213.TotalSigmaPolynomials
public import Papers.arxiv_2506_08213.TotalSigmaCase2Poly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Upper Bound for the Modified Total Sigma Index

Complete proof of **Theorem 2.6 (`\label{paa}`, `\cite{m1}`)** in Section 2 of Hamoud and Kornosov
(`arXiv:2506.08213v3`): for every finite simple graph $G$ on $n \ge 3$ vertices,
$$\sigma_t(G) \le \mathrm{paperTotalSigmaBound}(n),$$
where $\mathrm{paperTotalSigmaBound}(n)$ is the piecewise modulo-$4$ split-graph maximum
attained by $K_k \vee \overline{K_{n-k}}$ at $k = \lfloor (n + 1) / 4 \rfloor$
(`totalSigmaIndex_le_paperTotalSigmaBound`, `sigmaTotalIrregularity_le_paperTotalSigmaBound`).
-/

namespace Papers.arxiv_2506_08213

public section

open Finset SimpleGraph
section TotalSigmaTheorem

private lemma threshold_case1_quad_identity (n k c M1 : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hc_le : c ≤ k * (n - k))
    (hM1_le : (n - k) * M1 ≤ (n - k) * (k * (k - 1) ^ 2 + (n + k - 2) * c) + c ^ 2) :
    let nz : ℤ := (n : ℤ)
    let kz : ℤ := (k : ℤ)
    let uz : ℤ := ((k * (n - k) - c : ℕ) : ℤ)
    (nz - kz) * (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * (c : ℤ)) ^ 2) ≤
      (nz - kz) ^ 2 * (kz * (nz - 1 - kz) ^ 2) -
        ((3 * nz - 4 * kz) * uz ^ 2 +
          (nz - kz) * ((nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz)) * uz) := by
  intro nz kz uz
  have hcu : c + (k * (n - k) - c) = k * (n - k) := Nat.add_sub_of_le hc_le
  zify [Nat.cast_sub hk1, Nat.cast_sub hkn, Nat.cast_sub (show 2 ≤ n + k by omega)] at hM1_le hcu
  have hnz_nonneg : 0 ≤ nz := Nat.cast_nonneg n
  have hmul : nz * ((nz - kz) * (M1 : ℤ)) ≤
      nz * ((nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * (c : ℤ)) + (c : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_left hM1_le hnz_nonneg
  have hcz : (c : ℤ) = kz * (nz - kz) - uz := by
    dsimp only [uz, nz, kz] at hcu ⊢
    linarith
  have hid : nz * ((nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * (c : ℤ)) + (c : ℤ) ^ 2) -
      (nz - kz) * (kz * (kz - 1) + 2 * (c : ℤ)) ^ 2 =
      (nz - kz) ^ 2 * (kz * (nz - 1 - kz) ^ 2) -
        ((3 * nz - 4 * kz) * uz ^ 2 +
          (nz - kz) * ((nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz)) * uz) := by
    rw [hcz]
    ring
  linarith

private lemma quarter_shift_bounds (n : ℕ) (hn15 : 15 ≤ n) :
    n ≤ 4 * ((n + 1) / 4) + 2 ∧ 4 * ((n + 1) / 4) ≤ n + 1 ∧ 4 ≤ (n + 1) / 4 :=
  ⟨by omega, by omega, by omega⟩

private lemma poly_kq1_bm1 (qz r uz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2) :
    let nz := 4 * qz + r
    let kz := qz + 1
    let bz := nz - kz
    let cz := kz * bz - uz
    nz * (bz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2 - (bz - kz) * uz) -
      bz * (kz * (kz - 1) + 2 * cz) ^ 2 ≤
      bz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) := by
  intro nz kz bz cz
  set A : ℤ := 3 * nz - 4 * kz
  set B1 : ℤ := bz * (bz * (nz - 4 * kz) - 2 * (nz - 2 * kz)) + nz * (bz - kz)
  set C : ℤ := bz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2 - kz * bz * (nz - 1 - kz) ^ 2)
  have hid : bz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) -
      (nz * (bz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2 - (bz - kz) * uz) -
        bz * (kz * (kz - 1) + 2 * cz) ^ 2) =
      A * uz ^ 2 + B1 * uz + C := by
    dsimp only [A, B1, C, cz, bz, kz, nz]; ring
  have hA_pos : 0 < A := by dsimp only [A, kz, nz]; omega
  set t : ℤ := qz - 4
  have ht0 : 0 ≤ t := by omega
  have hdisc : 0 ≤ 4 * A * C - B1 ^ 2 := by
    have hqt : qz = t + 4 := by dsimp only [t]; ring
    dsimp only [A, B1, C, bz, kz, nz]
    rw [hqt]
    have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with h | h | h | h <;> rw [h]
    · have hpoly : 4 * (3 * (4 * (t + 4) + -1) - 4 * (t + 4 + 1)) *
          ((4 * (t + 4) + -1 - (t + 4 + 1)) * ((t + 4) * (4 * (t + 4) + -1 - (t + 4)) *
            (4 * (t + 4) + -1 - 1 - (t + 4)) ^ 2 -
            (t + 4 + 1) * (4 * (t + 4) + -1 - (t + 4 + 1)) *
            (4 * (t + 4) + -1 - 1 - (t + 4 + 1)) ^ 2)) -
          ((4 * (t + 4) + -1 - (t + 4 + 1)) *
            ((4 * (t + 4) + -1 - (t + 4 + 1)) * (4 * (t + 4) + -1 - 4 * (t + 4 + 1)) -
              2 * (4 * (t + 4) + -1 - 2 * (t + 4 + 1))) +
            (4 * (t + 4) + -1) * (4 * (t + 4) + -1 - (t + 4 + 1) - (t + 4 + 1))) ^ 2 =
          767 * t ^ 4 + 9740 * t ^ 3 + 46050 * t ^ 2 + 96000 * t + 74375 := by ring
      rw [hpoly]; positivity
    · have hpoly : 4 * (3 * (4 * (t + 4) + 0) - 4 * (t + 4 + 1)) *
          ((4 * (t + 4) + 0 - (t + 4 + 1)) * ((t + 4) * (4 * (t + 4) + 0 - (t + 4)) *
            (4 * (t + 4) + 0 - 1 - (t + 4)) ^ 2 -
            (t + 4 + 1) * (4 * (t + 4) + 0 - (t + 4 + 1)) *
            (4 * (t + 4) + 0 - 1 - (t + 4 + 1)) ^ 2)) -
          ((4 * (t + 4) + 0 - (t + 4 + 1)) *
            ((4 * (t + 4) + 0 - (t + 4 + 1)) * (4 * (t + 4) + 0 - 4 * (t + 4 + 1)) -
              2 * (4 * (t + 4) + 0 - 2 * (t + 4 + 1))) +
            (4 * (t + 4) + 0) * (4 * (t + 4) + 0 - (t + 4 + 1) - (t + 4 + 1))) ^ 2 =
          704 * t ^ 4 + 9984 * t ^ 3 + 52928 * t ^ 2 + 124288 * t + 109056 := by ring
      rw [hpoly]; positivity
    · have hpoly : 4 * (3 * (4 * (t + 4) + 1) - 4 * (t + 4 + 1)) *
          ((4 * (t + 4) + 1 - (t + 4 + 1)) * ((t + 4) * (4 * (t + 4) + 1 - (t + 4)) *
            (4 * (t + 4) + 1 - 1 - (t + 4)) ^ 2 -
            (t + 4 + 1) * (4 * (t + 4) + 1 - (t + 4 + 1)) *
            (4 * (t + 4) + 1 - 1 - (t + 4 + 1)) ^ 2)) -
          ((4 * (t + 4) + 1 - (t + 4 + 1)) *
            ((4 * (t + 4) + 1 - (t + 4 + 1)) * (4 * (t + 4) + 1 - 4 * (t + 4 + 1)) -
              2 * (4 * (t + 4) + 1 - 2 * (t + 4 + 1))) +
            (4 * (t + 4) + 1) * (4 * (t + 4) + 1 - (t + 4 + 1) - (t + 4 + 1))) ^ 2 =
          479 * t ^ 4 + 7444 * t ^ 3 + 43302 * t ^ 2 + 111736 * t + 107903 := by ring
      rw [hpoly]; positivity
    · have hpoly : 4 * (3 * (4 * (t + 4) + 2) - 4 * (t + 4 + 1)) *
          ((4 * (t + 4) + 2 - (t + 4 + 1)) * ((t + 4) * (4 * (t + 4) + 2 - (t + 4)) *
            (4 * (t + 4) + 2 - 1 - (t + 4)) ^ 2 -
            (t + 4 + 1) * (4 * (t + 4) + 2 - (t + 4 + 1)) *
            (4 * (t + 4) + 2 - 1 - (t + 4 + 1)) ^ 2)) -
          ((4 * (t + 4) + 2 - (t + 4 + 1)) *
            ((4 * (t + 4) + 2 - (t + 4 + 1)) * (4 * (t + 4) + 2 - 4 * (t + 4 + 1)) -
              2 * (4 * (t + 4) + 2 - 2 * (t + 4 + 1))) +
            (4 * (t + 4) + 2) * (4 * (t + 4) + 2 - (t + 4 + 1) - (t + 4 + 1))) ^ 2 =
          92 * t ^ 4 + 1472 * t ^ 3 + 8760 * t ^ 2 + 22944 * t + 22268 := by ring
      rw [hpoly]; positivity
  have hsq : 4 * A * (A * uz ^ 2 + B1 * uz + C) =
      (2 * A * uz + B1) ^ 2 + (4 * A * C - B1 ^ 2) := by ring
  have hpos : 0 ≤ 4 * A * (A * uz ^ 2 + B1 * uz + C) := by
    rw [hsq]
    exact add_nonneg (sq_nonneg _) hdisc
  have hquad_nonneg : 0 ≤ A * uz ^ 2 + B1 * uz + C :=
    nonneg_of_mul_nonneg_right hpos (mul_pos (by norm_num) hA_pos)
  linarith only [hid, hquad_nonneg]

private lemma cubic_q4_le {x y : ℤ} (a b c d qz : ℤ) (hq4 : 4 ≤ qz)
    (hx : y - x = a * (qz - 4) ^ 3 + b * (qz - 4) ^ 2 + c * (qz - 4) + d)
    (ha : 0 ≤ a := by norm_num) (hb : 0 ≤ b := by norm_num)
    (hc : 0 ≤ c := by norm_num) (hd : 0 < d := by norm_num) : x ≤ y := by
  have hq4' : 0 ≤ qz - 4 := by omega
  have hpos : 0 < a * (qz - 4) ^ 3 + b * (qz - 4) ^ 2 + c * (qz - 4) + d := by positivity
  linarith

private lemma poly_case2_v1_ge (qz r dz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hdz_lo : (if r = 2 then 1 else 0) ≤ dz)
    (hA2 : (4 * qz + r) * (2 * (2 * qz + dz) - (4 * qz + r) + 1) - 4 * (2 * qz + dz) < 0) :
    let nz := 4 * qz + r
    let kz := 2 * qz + dz
    let A2 := nz * (2 * kz - nz + 1) - 4 * kz
    let A1 := kz * (nz * (nz + kz - 2) - 4 * kz * (kz - 1))
    let B1' := A1 + 2 * A2 * kz - 2 * nz * kz * (2 * kz - nz)
    2 * (-A2) * kz ≤ B1' := by
  intro nz kz A2 A1 B1'
  dsimp only [B1', A1, A2, nz, kz]
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · simp only [show (-1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz0 : dz = 0 := by
      by_contra hne
      have hdz1 : 1 ≤ dz := by omega
      nlinarith
    subst hdz0
    exact cubic_q4_le 16 156 474 424 qz hq4 (by ring)
  · simp only [show (0 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz0 : dz = 0 := by
      by_contra hne
      have hdz1 : 1 ≤ dz := by omega
      nlinarith
    subst hdz0
    exact cubic_q4_le 16 160 512 512 qz hq4 (by ring)
  · simp only [show (1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz_cases : dz = 0 ∨ dz = 1 := by
      by_contra hgt
      have hdz2 : 2 ≤ dz := by omega
      nlinarith
    rcases hdz_cases with rfl | rfl
    · exact cubic_q4_le 16 164 546 584 qz hq4 (by ring)
    · exact cubic_q4_le 16 180 642 702 qz hq4 (by ring)
  · simp only [↓reduceIte] at hdz_lo
    have hdz1 : dz = 1 := by
      by_contra hne
      have hdz2 : 2 ≤ dz := by omega
      nlinarith
    subst hdz1
    exact cubic_q4_le 16 184 684 810 qz hq4 (by ring)

private lemma poly_case1_kq2 (qz r dz : ℤ) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hdz0 : 0 ≤ dz) (h2k_le : 2 * (qz + 2 + dz) ≤ 4 * qz + r) :
    let nz := 4 * qz + r
    let kz := qz + 2 + dz
    0 ≤ 4 * (3 * nz - 4 * kz) * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) -
      (nz - kz) * ((nz * (nz + kz - 2) - 4 * kz * (kz - 1)) ^ 2 +
        4 * (3 * nz - 4 * kz) * kz * (kz - 1) ^ 2) := by
  intro nz kz
  dsimp only [nz, kz]
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · set yz : ℤ := qz - dz - 2
    have hy0 : 0 ≤ yz := by omega
    rw [show qz = dz + yz + 2 by dsimp only [yz]; ring]
    exact le_of_le_of_eq (by positivity : (0 : ℤ) ≤
      365 + 1299 * yz + 1291 * yz ^ 2 + 381 * yz ^ 3 + 1322 * dz + 3660 * dz * yz +
        2718 * dz * yz ^ 2 + 552 * dz * yz ^ 3 + 1844 * dz ^ 2 + 3664 * dz ^ 2 * yz +
        1720 * dz ^ 2 * yz ^ 2 + 144 * dz ^ 2 * yz ^ 3 + 1236 * dz ^ 3 + 1536 * dz ^ 3 * yz +
        320 * dz ^ 3 * yz ^ 2 + 396 * dz ^ 4 + 224 * dz ^ 4 * yz + 48 * dz ^ 5)
      (by ring)
  · set yz : ℤ := qz - dz - 2
    have hy0 : 0 ≤ yz := by omega
    rw [show qz = dz + yz + 2 by dsimp only [yz]; ring]
    exact le_of_le_of_eq (by positivity : (0 : ℤ) ≤
      896 + 2048 * yz + 1472 * yz ^ 2 + 336 * yz ^ 3 + 2624 * dz + 4992 * dz * yz +
        2848 * dz * yz ^ 2 + 480 * dz * yz ^ 3 + 2976 * dz ^ 2 + 4352 * dz ^ 2 * yz +
        1696 * dz ^ 2 * yz ^ 2 + 144 * dz ^ 2 * yz ^ 3 + 1648 * dz ^ 3 + 1632 * dz ^ 3 * yz +
        320 * dz ^ 3 * yz ^ 2 + 448 * dz ^ 4 + 224 * dz ^ 4 * yz + 48 * dz ^ 5)
      (by ring)
  · set yz : ℤ := qz - dz - 1
    have hy0 : 0 ≤ yz := by omega
    rw [show qz = dz + yz + 1 by dsimp only [yz]; ring]
    exact le_of_le_of_eq (by positivity : (0 : ℤ) ≤
      72 + 384 * yz + 558 * yz ^ 2 + 237 * yz ^ 3 + 348 * dz + 1408 * dz * yz +
        1478 * dz * yz ^ 2 + 408 * dz * yz ^ 3 + 660 * dz ^ 2 + 1888 * dz ^ 2 * yz +
        1240 * dz ^ 2 * yz ^ 2 + 144 * dz ^ 2 * yz ^ 3 + 612 * dz ^ 3 + 1088 * dz ^ 3 * yz +
        320 * dz ^ 3 * yz ^ 2 + 276 * dz ^ 4 + 224 * dz ^ 4 * yz + 48 * dz ^ 5)
      (by ring)
  · set yz : ℤ := qz - dz - 1
    have hy0 : 0 ≤ yz := by omega
    rw [show qz = dz + yz + 1 by dsimp only [yz]; ring]
    exact le_of_le_of_eq (by positivity : (0 : ℤ) ≤
      84 + 268 * yz + 268 * yz ^ 2 + 84 * yz ^ 3 + 536 * dz + 1488 * dz * yz +
        1272 * dz * yz ^ 2 + 336 * dz * yz ^ 3 + 1016 * dz ^ 2 + 2144 * dz ^ 2 * yz +
        1216 * dz ^ 2 * yz ^ 2 + 144 * dz ^ 2 * yz ^ 3 + 848 * dz ^ 3 + 1184 * dz ^ 3 * yz +
        320 * dz ^ 3 * yz ^ 2 + 328 * dz ^ 4 + 224 * dz ^ 4 * yz + 48 * dz ^ 5)
      (by ring)

private lemma threshold_case1_kq_le (n q : ℕ) (hn15 : 15 ≤ n) (hq_eq : q = (n + 1) / 4)
    (a : Fin q → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin q, a i ≤ n - q)
    (M1 : ℕ)
    (hM1 : M1 = q * (q - 1) ^ 2 + 2 * (q - 1) * (∑ i : Fin q, a i) +
      (∑ i : Fin q, a i ^ 2) + (∑ i : Fin q, (2 * i.val + 1) * a i)) :
    (n : ℤ) * (M1 : ℤ) -
      ((q : ℤ) * ((q : ℤ) - 1) + 2 * ((∑ i : Fin q, a i : ℕ) : ℤ)) ^ 2 ≤
      (splitTotalSigmaBound n ((n + 1) / 4) : ℤ) := by
  have hq_lo : n ≤ 4 * q + 2 := by omega
  have hq_hi : 4 * q ≤ n + 1 := by omega
  have hq4 : 4 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqb : q ≤ n - q := by omega
  set c := ∑ i : Fin q, a i
  have hc_le : c ≤ q * (n - q) := by
    calc c ≤ ∑ _ : Fin q, (n - q) := Finset.sum_le_sum fun i _ ↦ ha_le i
      _ = q * (n - q) := by simp
  have hM1_le := threshold_zagreb_bound_le n q hq1 hqb a ha_anti ha_le M1 hM1
  have hquad := threshold_case1_quad_identity n q c M1 hq1 (by omega) hc_le hM1_le
  dsimp only at hquad
  set nz : ℤ := (n : ℤ)
  set qz : ℤ := (q : ℤ)
  set cz : ℤ := (c : ℤ)
  set uz : ℤ := ((q * (n - q) - c : ℕ) : ℤ)
  have hnz15 : 15 ≤ nz := by dsimp only [nz]; exact_mod_cast hn15
  have hqz4 : 4 ≤ qz := by dsimp only [qz]; exact_mod_cast hq4
  have hq_lo_z : nz ≤ 4 * qz + 2 := by dsimp only [nz, qz]; exact_mod_cast hq_lo
  have hq_hi_z : 4 * qz ≤ nz + 1 := by dsimp only [nz, qz]; exact_mod_cast hq_hi
  have hb_pos : 0 < nz - qz := by omega
  have huz_nonneg : 0 ≤ uz := Nat.cast_nonneg _
  have hB_eq : (splitTotalSigmaBound n ((n + 1) / 4) : ℤ) =
      qz * (nz - qz) * (nz - 1 - qz) ^ 2 := by
    rw [splitTotalSigmaBound_def]; dsimp only [nz, qz]
    rw [← hq_eq]
    zify [Nat.cast_sub (show q ≤ n by omega),
      Nat.cast_sub (show q ≤ n - 1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega)]
  set m := (n - q) - a ⟨q - 1, Nat.sub_lt hq1 zero_lt_one⟩
  set mz : ℤ := (m : ℤ)
  have hmz_nonneg : 0 ≤ mz := Nat.cast_nonneg _
  have hmz_le_uz : mz ≤ uz := by
    have hm_le : m ≤ q * (n - q) - c := by
      have h1 : m ≤ ∑ i : Fin q, ((n - q) - a i) :=
        Finset.single_le_sum (f := fun i : Fin q ↦ (n - q) - a i)
          (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨q - 1, Nat.sub_lt hq1 zero_lt_one⟩ : Fin q))
      have hsum_ad : c + ∑ i : Fin q, ((n - q) - a i) = q * (n - q) := by
        dsimp only [c]
        rw [← Finset.sum_add_distrib]
        simp_rw [Nat.add_sub_of_le (ha_le _)]
        simp
      omega
    dsimp only [mz, uz]
    exact_mod_cast hm_le
  set r : ℤ := nz - 4 * qz
  have hr_lo : -1 ≤ r := by omega
  have hr_hi : r ≤ 2 := by omega
  have hnz_sub : nz = 4 * qz + r := by dsimp only [r]; ring
  rw [hB_eq]
  by_cases hu_small : 20 * uz ≤ 53 * qz
  · have hnear := threshold_zagreb_bound_near_top_end n q hq1 (by omega) a ha_anti ha_le M1 hM1
    dsimp only at hnear
    have hbk_z : ((n - q : ℕ) : ℤ) = nz - qz := by
      dsimp only [nz, qz]; zify [show q ≤ n by omega]
    rw [hbk_z] at hnear
    have hcu : cz + uz = qz * (nz - qz) := by
      have h1 : c + (q * (n - q) - c) = q * (n - q) := Nat.add_sub_of_le hc_le
      zify [Nat.cast_sub (show q ≤ n by omega)] at h1
      exact h1
    have hcz_sub : cz = qz * (nz - qz) - uz := by linarith
    by_cases hu2q : 2 * (qz - 1) ≤ uz
    · have hdiff_id : 20 * (qz * (nz - qz) * (nz - 1 - qz) ^ 2 -
          (nz * (M1 : ℤ) - (qz * (qz - 1) + 2 * cz) ^ 2)) =
          20 * nz * ((qz * (nz - 1) ^ 2 + (nz - qz) * qz ^ 2 + mz * (uz - 2 * (qz - 1))) -
            ((M1 : ℤ) + (2 * nz - 1) * uz)) +
            uz * (20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) +
              40 * nz * (qz - 1) - 20 * (nz - 4) * uz) +
            20 * nz * (uz - mz) * (uz - 2 * (qz - 1)) := by
        rw [hcz_sub]
        ring
      have ht1 : 0 ≤ 20 * nz * ((qz * (nz - 1) ^ 2 + (nz - qz) * qz ^ 2 +
          mz * (uz - 2 * (qz - 1))) - ((M1 : ℤ) + (2 * nz - 1) * uz)) :=
        mul_nonneg (by linarith) (by linarith)
      have hcoeff := poly_kq_small_u qz r uz hqz4 hr_lo hr_hi hu_small
      dsimp only at hcoeff
      rw [← hnz_sub] at hcoeff
      have ht2 : 0 ≤ uz * (20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) +
          40 * nz * (qz - 1) - 20 * (nz - 4) * uz) :=
        mul_nonneg huz_nonneg hcoeff
      have ht3 : 0 ≤ 20 * nz * (uz - mz) * (uz - 2 * (qz - 1)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · have hu_lt2q : uz ≤ 2 * (qz - 1) := by omega
      have hdiff_alt : 20 * (qz * (nz - qz) * (nz - 1 - qz) ^ 2 -
          (nz * (M1 : ℤ) - (qz * (qz - 1) + 2 * cz) ^ 2)) =
          20 * nz * ((qz * (nz - 1) ^ 2 + (nz - qz) * qz ^ 2 + mz * (uz - 2 * (qz - 1))) -
            ((M1 : ℤ) + (2 * nz - 1) * uz)) +
            uz * (20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) + 80 * uz) +
            20 * nz * mz * (2 * (qz - 1) - uz) := by
        rw [hcz_sub]
        ring
      have ht1 : 0 ≤ 20 * nz * ((qz * (nz - 1) ^ 2 + (nz - qz) * qz ^ 2 +
          mz * (uz - 2 * (qz - 1))) - ((M1 : ℤ) + (2 * nz - 1) * uz)) :=
        mul_nonneg (by linarith) (by linarith)
      have hcoeff := poly_kq_very_small_u qz r uz hqz4 hr_lo hr_hi huz_nonneg
      dsimp only at hcoeff
      rw [← hnz_sub] at hcoeff
      have ht2 : 0 ≤ uz * (20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) + 80 * uz) :=
        mul_nonneg huz_nonneg hcoeff
      have ht3 : 0 ≤ 20 * nz * mz * (2 * (qz - 1) - uz) :=
        mul_nonneg (mul_nonneg (by linarith) hmz_nonneg) (by linarith)
      linarith
  · have hu_large : 53 * qz + 1 ≤ 20 * uz := by omega
    have hpen_nonneg := poly_kq_large_u qz r uz hqz4 hr_lo hr_hi hu_large
    dsimp only at hpen_nonneg
    rw [← hnz_sub] at hpen_nonneg
    have hmul_le : (nz - qz) * (nz * (M1 : ℤ) - (qz * (qz - 1) + 2 * cz) ^ 2) ≤
        (nz - qz) * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) := by
      have hrew : (nz - qz) ^ 2 * (qz * (nz - 1 - qz) ^ 2) =
          (nz - qz) * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul_le hb_pos

private lemma threshold_case1_le (n k : ℕ) (hn15 : 15 ≤ n) (hk1 : 1 ≤ k) (hkb : k ≤ n - k)
    (a : Fin k → ℕ) (ha_anti : Antitone a) (ha_le : ∀ i : Fin k, a i ≤ n - k)
    (M1 : ℕ)
    (hM1 : M1 = k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
      (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i)) :
    (n : ℤ) * (M1 : ℤ) -
      ((k : ℤ) * ((k : ℤ) - 1) + 2 * ((∑ i : Fin k, a i : ℕ) : ℤ)) ^ 2 ≤
      (paperTotalSigmaBound n : ℤ) := by
  rw [← splitTotalSigmaBound_eq_paperTotalSigmaBound (by omega : 3 ≤ n)]
  set c := ∑ i : Fin k, a i
  have hc_le : c ≤ k * (n - k) := by
    calc c ≤ ∑ _ : Fin k, (n - k) := Finset.sum_le_sum fun i _ ↦ ha_le i
      _ = k * (n - k) := by simp
  have hM1_le := threshold_zagreb_bound_le n k hk1 hkb a ha_anti ha_le M1 hM1
  have hquad := threshold_case1_quad_identity n k c M1 hk1 (by omega) hc_le hM1_le
  dsimp only at hquad
  set q := (n + 1) / 4
  obtain ⟨hq_lo, hq_hi, hq4⟩ := quarter_shift_bounds n hn15
  set nz : ℤ := (n : ℤ)
  set kz : ℤ := (k : ℤ)
  set qz : ℤ := (q : ℤ)
  set cz : ℤ := (c : ℤ)
  set uz : ℤ := ((k * (n - k) - c : ℕ) : ℤ)
  have hnz15 : 15 ≤ nz := by dsimp only [nz]; exact_mod_cast hn15
  have hkz1 : 1 ≤ kz := by dsimp only [kz]; exact_mod_cast hk1
  have hqz4 : 4 ≤ qz := by dsimp only [qz]; exact_mod_cast hq4
  have hq_lo_z : nz ≤ 4 * qz + 2 := by dsimp only [nz, qz]; exact_mod_cast hq_lo
  have hq_hi_z : 4 * qz ≤ nz + 1 := by dsimp only [nz, qz]; exact_mod_cast hq_hi
  have h2k_le_n : 2 * kz ≤ nz := by dsimp only [nz, kz]; omega
  have hb_pos : 0 < nz - kz := by omega
  have h3n4k_pos : 0 < 3 * nz - 4 * kz := by omega
  have huz_nonneg : 0 ≤ uz := Nat.cast_nonneg _
  have hB_eq : (splitTotalSigmaBound n ((n + 1) / 4) : ℤ) =
      qz * (nz - qz) * (nz - 1 - qz) ^ 2 := by
    rw [splitTotalSigmaBound_def]; dsimp only [q, nz, qz]
    zify [Nat.cast_sub (show (n + 1) / 4 ≤ n by omega),
      Nat.cast_sub (show (n + 1) / 4 ≤ n - 1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega)]
  have hsplit_le : kz * (nz - kz) * (nz - 1 - kz) ^ 2 ≤
      (splitTotalSigmaBound n ((n + 1) / 4) : ℤ) := by
    have hnat := splitTotalSigma_le (by omega : 3 ≤ n) (by omega : k ≤ n)
    rw [← splitTotalSigmaBound_eq_paperTotalSigmaBound (by omega : 3 ≤ n)] at hnat
    have hz : ((k * (n - k) * (n - 1 - k) ^ 2 : ℕ) : ℤ) ≤
        (splitTotalSigmaBound n ((n + 1) / 4) : ℤ) := Nat.cast_le.mpr hnat
    zify [Nat.cast_sub (show k ≤ n by omega),
      Nat.cast_sub (show k ≤ n - 1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at hz
    convert hz using 2
  by_cases hkq_lt : k ≤ q - 1
  · have h4k_le : 4 * kz ≤ nz - 3 := by dsimp only [nz, kz, qz] at *; omega
    have hlin_pos : 0 ≤ (nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz) := by
      have hid : (nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz) =
          (nz - 4 * kz - 3) * (nz - kz - 2) + 3 * (nz - 4 * kz - 3) + 5 * (kz - 1) + 8 := by
        ring
      have h1 : 0 ≤ nz - 4 * kz - 3 := by omega
      have h2 : 0 ≤ nz - kz - 2 := by omega
      have h3 : 0 ≤ kz - 1 := by omega
      nlinarith only [hid, h1, h2, h3]
    have hpen_nonneg : 0 ≤ (3 * nz - 4 * kz) * uz ^ 2 +
        (nz - kz) * ((nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz)) * uz := by
      have h1 : 0 ≤ (3 * nz - 4 * kz) * uz ^ 2 := mul_nonneg h3n4k_pos.le (sq_nonneg uz)
      have h2 : 0 ≤ (nz - kz) * ((nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz)) * uz :=
        mul_nonneg (mul_nonneg hb_pos.le hlin_pos) huz_nonneg
      linarith only [h1, h2]
    have hmul_le : (nz - kz) * (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2) ≤
        (nz - kz) * (kz * (nz - kz) * (nz - 1 - kz) ^ 2) := by
      have hrew : (nz - kz) ^ 2 * (kz * (nz - 1 - kz) ^ 2) =
          (nz - kz) * (kz * (nz - kz) * (nz - 1 - kz) ^ 2) := by ring
      linarith only [hquad, hpen_nonneg, hrew]
    exact (le_of_mul_le_mul_left hmul_le hb_pos).trans hsplit_le
  · by_cases hkq_eq : k = q
    · subst hkq_eq
      exact threshold_case1_kq_le n q hn15 rfl a ha_anti ha_le M1 hM1
    · by_cases hkq1 : k = q + 1
      · by_cases ha_last0 : a ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ = 0
        · let a' : Fin q → ℕ := fun i ↦ a ⟨i.val, by omega⟩ + 1
          have ha'_anti : Antitone a' := fun i j hij ↦
            Nat.add_le_add_right (ha_anti (Fin.le_iff_val_le_val.mpr hij)) 1
          have ha'_le : ∀ i : Fin q, a' i ≤ n - q := fun i ↦ by
            have := ha_le ⟨i.val, by omega⟩
            dsimp [a']
            omega
          have hsum_split : (∑ i : Fin k, a i) = ∑ i : Fin q, a ⟨i.val, by omega⟩ := by
            have hk_succ : k = q + 1 := hkq1
            subst hk_succ
            rw [Fin.sum_univ_castSucc]
            have hlast_eq : a (Fin.last q) = 0 := ha_last0
            simp [hlast_eq]
            rfl
          have hsq_split : (∑ i : Fin k, a i ^ 2) = ∑ i : Fin q, a ⟨i.val, by omega⟩ ^ 2 := by
            have hk_succ : k = q + 1 := hkq1
            subst hk_succ
            rw [Fin.sum_univ_castSucc]
            have hlast_eq : a (Fin.last q) = 0 := ha_last0
            simp [hlast_eq]
            rfl
          have hodd_split : (∑ i : Fin k, (2 * i.val + 1) * a i) =
              ∑ i : Fin q, (2 * i.val + 1) * a ⟨i.val, by omega⟩ := by
            have hk_succ : k = q + 1 := hkq1
            subst hk_succ
            rw [Fin.sum_univ_castSucc]
            have hlast_eq : a (Fin.last q) = 0 := ha_last0
            simp [hlast_eq]
            rfl
          have hc'_eq : (∑ i : Fin q, a' i) = (∑ i : Fin k, a i) + q := by
            dsimp [a']
            rw [hsum_split, Finset.sum_add_distrib]
            simp
          have hsq'_eq : (∑ i : Fin q, a' i ^ 2) =
              (∑ i : Fin k, a i ^ 2) + 2 * (∑ i : Fin k, a i) + q := by
            have hterm : ∀ i : Fin q, a' i ^ 2 =
                a ⟨i.val, by omega⟩ ^ 2 + 2 * a ⟨i.val, by omega⟩ + 1 := fun i ↦ by
              dsimp [a']; ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hsq_split, hsum_split]
            simp
          have hodd'_eq : (∑ i : Fin q, (2 * i.val + 1) * a' i) =
              (∑ i : Fin k, (2 * i.val + 1) * a i) + q ^ 2 := by
            have hterm : ∀ i : Fin q, (2 * i.val + 1) * a' i =
                (2 * i.val + 1) * a ⟨i.val, by omega⟩ + (2 * i.val + 1) := fun i ↦ by
              dsimp [a']; ring
            rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
            have hnat : (∑ i : Fin q, (2 * i.val + 1)) = q ^ 2 := by
              simpa using sum_ite_lt_two_mul_add_one q q le_rfl
            rw [hodd_split, hnat]
          have hM1' : M1 = q * (q - 1) ^ 2 + 2 * (q - 1) * (∑ i : Fin q, a' i) +
              (∑ i : Fin q, a' i ^ 2) + (∑ i : Fin q, (2 * i.val + 1) * a' i) := by
            have hk_sub : k - 1 = q := by omega
            rw [hM1, hc'_eq, hsq'_eq, hodd'_eq, hk_sub]
            dsimp only [c]
            have hq1_le : 1 ≤ q := by omega
            zify [Nat.cast_sub hq1_le]
            rw [show (k : ℤ) = (q : ℤ) + 1 by exact_mod_cast hkq1]
            ring
          have hlin_eq : ((k : ℤ) * ((k : ℤ) - 1) + 2 * ((∑ i : Fin k, a i : ℕ) : ℤ)) =
              ((q : ℤ) * ((q : ℤ) - 1) + 2 * ((∑ i : Fin q, a' i : ℕ) : ℤ)) := by
            rw [hc'_eq]
            push_cast
            rw [show (k : ℤ) = (q : ℤ) + 1 by exact_mod_cast hkq1]
            ring
          rw [hlin_eq]
          exact threshold_case1_kq_le n q hn15 rfl a' ha'_anti ha'_le M1 hM1'
        · have ha_last_pos : 1 ≤ a ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ := by omega
          set m := (n - k) - a ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
          set mz : ℤ := (m : ℤ)
          have hmz_le : 1 ≤ (nz - kz) - mz := by
            dsimp only [mz, m, nz, kz]
            zify [Nat.cast_sub (show k ≤ n by omega),
              Nat.cast_sub (ha_le ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩)]
            omega
          set r : ℤ := nz - 4 * qz
          have hr_lo : -1 ≤ r := by omega
          have hr_hi : r ≤ 2 := by omega
          have hnz_sub : nz = 4 * qz + r := by dsimp only [r]; ring
          have hkz_eq : kz = qz + 1 := by dsimp only [kz, qz]; exact_mod_cast hkq1
          have hcu : cz + uz = kz * (nz - kz) := by
            have h1 : c + (k * (n - k) - c) = k * (n - k) := Nat.add_sub_of_le hc_le
            zify [Nat.cast_sub (show k ≤ n by omega)] at h1
            exact h1
          have hcz_sub : cz = kz * (nz - kz) - uz := by linarith only [hcu]
          rw [hB_eq]
          have habm := threshold_zagreb_bound_le_with_m n k hk1 hkb a ha_anti ha_le M1 hM1
          dsimp only at habm
          have hbk_z : ((n - k : ℕ) : ℤ) = nz - kz := by
            dsimp only [nz, kz]; zify [show k ≤ n by omega]
          rw [hbk_z] at habm
          have habm' : (nz - kz) * (M1 : ℤ) ≤
              (nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2 -
                (nz - kz - kz) * (nz - kz - mz) * uz := by
            change (nz - kz) * (M1 : ℤ) ≤
              (nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * (∑ i : Fin k, a i : ℕ)) +
                ((∑ i : Fin k, a i : ℕ) : ℤ) ^ 2 -
                (nz - kz - kz) * (nz - kz - mz) * uz at habm
            exact habm
          have hdrop : (nz - kz - kz) * uz ≤ (nz - kz - kz) * (nz - kz - mz) * uz := by
            have hfac : nz - kz - kz ≤ (nz - kz - kz) * (nz - kz - mz) :=
              le_mul_of_one_le_right (by omega) hmz_le
            exact mul_le_mul_of_nonneg_right hfac huz_nonneg
          have hbm1_le : (nz - kz) * (M1 : ℤ) ≤
              (nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2 -
                (nz - kz - kz) * uz := by
            linarith only [habm', hdrop]
          have hmul_bm1 : nz * ((nz - kz) * (M1 : ℤ)) ≤
              nz * ((nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2 -
                (nz - kz - kz) * uz) :=
            mul_le_mul_of_nonneg_left hbm1_le (by omega : 0 ≤ nz)
          have hpoly := poly_kq1_bm1 qz r uz hqz4 hr_lo hr_hi
          dsimp only at hpoly
          rw [← hnz_sub, ← hkz_eq, ← hcz_sub] at hpoly
          have hmul_le : (nz - kz) * (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2) ≤
              (nz - kz) * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) := by
            have hlhs : (nz - kz) * (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2) =
                nz * ((nz - kz) * (M1 : ℤ)) -
                  (nz - kz) * (kz * (kz - 1) + 2 * cz) ^ 2 := by ring
            linarith only [hmul_bm1, hpoly, hlhs]
          exact le_of_mul_le_mul_left hmul_le hb_pos
      · -- q + 2 ≤ k ≤ n - k
        have hkq2 : q + 2 ≤ k := by omega
        have hcomp : 4 * (3 * nz - 4 * kz) * (nz - kz) *
            (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2) ≤
            (nz - kz) ^ 2 * ((nz * (nz + kz - 2) - 4 * kz * (kz - 1)) ^ 2 +
              4 * (3 * nz - 4 * kz) * kz * (kz - 1) ^ 2) := by
          zify [Nat.cast_sub hk1, Nat.cast_sub (show k ≤ n by omega),
            Nat.cast_sub (show 2 ≤ n + k by omega)] at hM1_le
          have hM1_le' : (nz - kz) * (M1 : ℤ) ≤
              (nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2 := by
            have hsum_cz : (∑ i : Fin k, (a i : ℤ)) = cz := by
              dsimp only [cz, c]; push_cast; rfl
            rw [hsum_cz] at hM1_le
            exact hM1_le
          have hmul : 4 * (3 * nz - 4 * kz) * (nz * ((nz - kz) * (M1 : ℤ))) ≤
              4 * (3 * nz - 4 * kz) *
                (nz * ((nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hM1_le' (by omega : 0 ≤ nz))
              (mul_nonneg (by norm_num) h3n4k_pos.le)
          have hsq_id : 4 * (3 * nz - 4 * kz) *
              (nz * ((nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2) -
                (nz - kz) * (kz * (kz - 1) + 2 * cz) ^ 2) =
              (nz - kz) ^ 2 * ((nz * (nz + kz - 2) - 4 * kz * (kz - 1)) ^ 2 +
                4 * (3 * nz - 4 * kz) * kz * (kz - 1) ^ 2) -
              (2 * (3 * nz - 4 * kz) * cz -
                (nz - kz) * (nz * (nz + kz - 2) - 4 * kz * (kz - 1))) ^ 2 := by
            ring
          have hsq_nonneg : 0 ≤
              (2 * (3 * nz - 4 * kz) * cz -
                (nz - kz) * (nz * (nz + kz - 2) - 4 * kz * (kz - 1))) ^ 2 :=
            sq_nonneg _
          have hlhs : 4 * (3 * nz - 4 * kz) * (nz - kz) *
              (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2) =
              4 * (3 * nz - 4 * kz) * (nz * ((nz - kz) * (M1 : ℤ))) -
                4 * (3 * nz - 4 * kz) * ((nz - kz) * (kz * (kz - 1) + 2 * cz) ^ 2) := by ring
          have hsub_eq : 4 * (3 * nz - 4 * kz) *
              (nz * ((nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2) -
                (nz - kz) * (kz * (kz - 1) + 2 * cz) ^ 2) =
              4 * (3 * nz - 4 * kz) *
                (nz * ((nz - kz) * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2)) -
                4 * (3 * nz - 4 * kz) * ((nz - kz) * (kz * (kz - 1) + 2 * cz) ^ 2) := by ring
          linarith only [hmul, hsq_id, hsq_nonneg, hlhs, hsub_eq]
        have hcomp' : 4 * (3 * nz - 4 * kz) *
            (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2) ≤
            (nz - kz) * ((nz * (nz + kz - 2) - 4 * kz * (kz - 1)) ^ 2 +
              4 * (3 * nz - 4 * kz) * kz * (kz - 1) ^ 2) := by
          have h1 : (nz - kz) * (4 * (3 * nz - 4 * kz) *
              (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2)) =
              4 * (3 * nz - 4 * kz) * (nz - kz) *
                (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2) := by ring
          have h2 : (nz - kz) * ((nz - kz) * ((nz * (nz + kz - 2) - 4 * kz * (kz - 1)) ^ 2 +
                4 * (3 * nz - 4 * kz) * kz * (kz - 1) ^ 2)) =
              (nz - kz) ^ 2 * ((nz * (nz + kz - 2) - 4 * kz * (kz - 1)) ^ 2 +
                4 * (3 * nz - 4 * kz) * kz * (kz - 1) ^ 2) := by ring
          exact le_of_mul_le_mul_left (a := nz - kz) (by linarith only [hcomp, h1, h2]) hb_pos
        set dz : ℤ := kz - (qz + 2)
        have hdz_nonneg : 0 ≤ dz := by
          dsimp only [dz, kz, qz]
          have : q + 2 ≤ k := hkq2
          omega
        set r : ℤ := nz - 4 * qz
        have hr_lo : -1 ≤ r := by omega
        have hr_hi : r ≤ 2 := by omega
        have hnz_sub : nz = 4 * qz + r := by dsimp only [r]; ring
        have hkz_eq : kz = qz + 2 + dz := by dsimp only [dz]; ring
        have h2k_sub : 2 * (qz + 2 + dz) ≤ 4 * qz + r := by
          rw [← hnz_sub, ← hkz_eq]; exact h2k_le_n
        have hpoly_nonneg := poly_case1_kq2 qz r dz hr_lo hr_hi hdz_nonneg h2k_sub
        dsimp only at hpoly_nonneg
        rw [← hnz_sub, ← hkz_eq] at hpoly_nonneg
        rw [hB_eq]
        have htarget : 4 * (3 * nz - 4 * kz) *
            (nz * (M1 : ℤ) - (kz * (kz - 1) + 2 * cz) ^ 2) ≤
            4 * (3 * nz - 4 * kz) * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) := by
          linarith only [hcomp', hpoly_nonneg]
        exact le_of_mul_le_mul_left htarget (mul_pos (by norm_num) h3n4k_pos)

private lemma quad_on_interval_le (a2 a1 a0 u U B : ℤ) (hu0 : 0 ≤ u) (huU : u ≤ U)
    (h0 : a0 ≤ B) (hU : a2 * U ^ 2 + a1 * U + a0 ≤ B)
    (hv : a2 < 0 → 0 < a1 → a1 < 2 * (-a2) * U → 4 * (-a2) * a0 + a1 ^ 2 ≤ 4 * (-a2) * B) :
    a2 * u ^ 2 + a1 * u + a0 ≤ B := by
  by_cases ha2_ge : 0 ≤ a2
  · by_cases hU0 : U = 0
    · subst hU0
      have hu_eq : u = 0 := by omega
      subst hu_eq
      simpa using h0
    · have hU_pos : 0 < U := by omega
      have hid : U * (a2 * u ^ 2 + a1 * u + a0) =
          (U - u) * a0 + u * (a2 * U ^ 2 + a1 * U + a0) - a2 * u * (U - u) * U := by
        ring
      have hconv : 0 ≤ a2 * u * (U - u) * U := by
        have h1 : 0 ≤ a2 * u := mul_nonneg ha2_ge hu0
        have h2 : 0 ≤ U - u := sub_nonneg.mpr huU
        exact mul_nonneg (mul_nonneg h1 h2) (le_of_lt hU_pos)
      have hb1 : (U - u) * a0 ≤ (U - u) * B :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr huU)
      have hb2 : u * (a2 * U ^ 2 + a1 * U + a0) ≤ u * B :=
        mul_le_mul_of_nonneg_left hU hu0
      have hmul : U * (a2 * u ^ 2 + a1 * u + a0) ≤ U * B := by
        have hUB : (U - u) * B + u * B = U * B := by ring
        linarith
      exact le_of_mul_le_mul_left hmul hU_pos
  · have ha2_neg : a2 < 0 := by omega
    by_cases ha1_le : a1 ≤ 0
    · have ht1 : a2 * u ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha2_neg) (sq_nonneg u)
      have ht2 : a1 * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha1_le hu0
      linarith
    · have ha1_pos : 0 < a1 := by omega
      by_cases ha1_ge : 2 * (-a2) * U ≤ a1
      · have hdiff : (a2 * U ^ 2 + a1 * U + a0) - (a2 * u ^ 2 + a1 * u + a0) =
            (U - u) * (a1 - (-a2) * (U + u)) := by ring
        have hUu : U + u ≤ 2 * U := by omega
        have hfac : 0 ≤ a1 - (-a2) * (U + u) := by nlinarith
        have hprod : 0 ≤ (U - u) * (a1 - (-a2) * (U + u)) :=
          mul_nonneg (sub_nonneg.mpr huU) hfac
        linarith
      · have ha1_lt : a1 < 2 * (-a2) * U := by omega
        have hv_bound := hv ha2_neg ha1_pos ha1_lt
        have hcomp : 4 * (-a2) * (a2 * u ^ 2 + a1 * u + a0) =
            4 * (-a2) * a0 + a1 ^ 2 - (2 * (-a2) * u - a1) ^ 2 := by ring
        have hsq : 0 ≤ (2 * (-a2) * u - a1) ^ 2 := sq_nonneg _
        have hmul : 4 * (-a2) * (a2 * u ^ 2 + a1 * u + a0) ≤ 4 * (-a2) * B := by linarith
        exact le_of_mul_le_mul_left hmul (by omega)

private lemma case2_L3_le_three_mul (qz r dz : ℤ) (hq4 : 4 ≤ qz) (hr_hi : r ≤ 2)
    (hdz_gt : qz + 1 ≤ dz) :
    let nz := 4 * qz + r
    let kz := 2 * qz + dz
    nz * (3 * kz - 2) - 4 * kz * (kz - 1) ≤ 3 * (4 * kz - nz) := by
  intro nz kz
  set s : ℤ := dz - (qz + 1)
  have hs0 : 0 ≤ s := by omega
  have h2r : 0 ≤ 2 - r := by omega
  have hq0 : 0 ≤ qz := by omega
  have hid : 3 * (4 * kz - nz) - (nz * (3 * kz - 2) - 4 * kz * (kz - 1)) =
      4 * s ^ 2 + (12 * qz + 10) * s + 14 * qz + 4 +
        (2 - r) * (9 * qz + 4 + 3 * s) := by
    dsimp only [nz, kz, s]
    ring
  have hpos : 0 ≤ 4 * s ^ 2 + (12 * qz + 10) * s + 14 * qz + 4 +
      (2 - r) * (9 * qz + 4 + 3 * s) := by positivity
  linarith only [hid, hpos]

private lemma threshold_case2_le (n k c M1 : ℕ) (hn15 : 15 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (hbk : n - k ≤ k)
    (hM1_ref :
      let b := n - k
      let extra := if c ≤ k then c ^ 2 else if c ≤ 2 * k then k ^ 2 + (c - k) ^ 2 else k * c
      k * M1 ≤ k * (k * (k - 1) ^ 2 + (n + k - 2) * c) + c ^ 2 + (k - b) * extra) :
    (n : ℤ) * (M1 : ℤ) - ((k : ℤ) * ((k : ℤ) - 1) + 2 * (c : ℤ)) ^ 2 ≤
      (paperTotalSigmaBound n : ℤ) := by
  dsimp only at hM1_ref
  rw [← splitTotalSigmaBound_eq_paperTotalSigmaBound (by omega : 3 ≤ n)]
  set q := (n + 1) / 4
  obtain ⟨hq_lo, hq_hi, hq4⟩ := quarter_shift_bounds n hn15
  set nz : ℤ := (n : ℤ)
  set kz : ℤ := (k : ℤ)
  set qz : ℤ := (q : ℤ)
  set cz : ℤ := (c : ℤ)
  set M1z : ℤ := (M1 : ℤ)
  have hnz15 : 15 ≤ nz := by dsimp only [nz]; exact_mod_cast hn15
  have hkz1 : 1 ≤ kz := by dsimp only [kz]; exact_mod_cast hk1
  have hqz4 : 4 ≤ qz := by dsimp only [qz]; exact_mod_cast hq4
  have hq_lo_z : nz ≤ 4 * qz + 2 := by dsimp only [nz, qz]; exact_mod_cast hq_lo
  have hq_hi_z : 4 * qz ≤ nz + 1 := by dsimp only [nz, qz]; exact_mod_cast hq_hi
  have hkn_z : kz ≤ nz - 1 := by dsimp only [nz, kz]; omega
  have hn_le_2k : nz ≤ 2 * kz := by dsimp only [nz, kz]; omega
  have h4kn_pos : 0 < 4 * kz - nz := by omega
  have hcz_nonneg : 0 ≤ cz := Nat.cast_nonneg c
  have hB_eq : (splitTotalSigmaBound n ((n + 1) / 4) : ℤ) =
      qz * (nz - qz) * (nz - 1 - qz) ^ 2 := by
    rw [splitTotalSigmaBound_def]; dsimp only [q, nz, qz]
    zify [Nat.cast_sub (show (n + 1) / 4 ≤ n by omega),
      Nat.cast_sub (show (n + 1) / 4 ≤ n - 1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega)]
  set Bz : ℤ := qz * (nz - qz) * (nz - 1 - qz) ^ 2
  have hA0_le : kz ^ 2 * (nz - kz) * (kz - 1) ^ 2 ≤ kz * Bz := by
    have hnat := splitTotalSigma_le (by omega : 3 ≤ n) (by omega : n - k ≤ n)
    rw [← splitTotalSigmaBound_eq_paperTotalSigmaBound (by omega : 3 ≤ n),
      splitTotalSigmaBound_def] at hnat
    have hz : (((n - k) * (n - (n - k)) * (n - 1 - (n - k)) ^ 2 : ℕ) : ℤ) ≤
        (splitTotalSigmaBound n ((n + 1) / 4) : ℤ) := Nat.cast_le.mpr hnat
    zify [Nat.cast_sub (show k ≤ n by omega),
      Nat.cast_sub (show n - k ≤ n by omega),
      Nat.cast_sub (show n - k ≤ n - 1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at hz
    rw [hB_eq] at hz
    have hid_b : (nz - kz) * (nz - (nz - kz)) * (nz - 1 - (nz - kz)) ^ 2 =
        kz * (nz - kz) * (kz - 1) ^ 2 := by ring
    rw [hid_b] at hz
    have hmul := mul_le_mul_of_nonneg_left hz (by omega : 0 ≤ kz)
    linarith only [hmul, show kz * (kz * (nz - kz) * (kz - 1) ^ 2) =
      kz ^ 2 * (nz - kz) * (kz - 1) ^ 2 by ring]
  set dz : ℤ := kz - 2 * qz
  have hdz_nonneg : 0 ≤ dz := by
    have hsub : (0 : ℤ) ≤ ((k - 2 * q : ℕ) : ℤ) := Nat.cast_nonneg _
    zify [show 2 * q ≤ k by omega] at hsub
    exact hsub
  set r : ℤ := nz - 4 * qz
  have hr_lo : -1 ≤ r := by omega
  have hr_hi : r ≤ 2 := by omega
  have hnz_eq : nz = 4 * qz + r := by dsimp only [r]; ring
  have hkz_eq : kz = 2 * qz + dz := by dsimp only [dz]; ring
  have hdz_lo : (if r = 2 then 1 else 0) ≤ dz := by
    split_ifs with hr2
    · omega
    · exact hdz_nonneg
  set A2 : ℤ := nz * (2 * kz - nz + 1) - 4 * kz
  set A1 : ℤ := kz * (nz * (nz + kz - 2) - 4 * kz * (kz - 1))
  set A0 : ℤ := kz ^ 2 * (nz - kz) * (kz - 1) ^ 2
  have hQ0k_le : A2 * kz ^ 2 + A1 * kz + A0 ≤ kz * Bz := by
    by_cases hdz_q : dz ≤ qz
    · have hp := poly_case2_Q0k qz r dz hqz4 hr_lo hr_hi hdz_lo hdz_q
      dsimp only at hp
      rw [← hnz_eq, ← hkz_eq] at hp
      exact hp
    · have hdz_gt : qz + 1 ≤ dz := by omega
      have hid_Q0k : A2 * kz ^ 2 + A1 * kz + A0 =
          kz ^ 3 * (kz + 1) * (nz - kz - 1) := by
        dsimp only [A2, A1, A0]; ring
      rw [hid_Q0k]
      set s : ℤ := dz - (qz + 1)
      have hs0 : 0 ≤ s := by omega
      have hs_hi : s ≤ r + qz - 2 := by omega
      have hkz_s : kz = 3 * qz + 1 + s := by dsimp only [s]; omega
      have hq0 : 0 ≤ qz := by omega
      have h2r : 0 ≤ 2 - r := by omega
      have hstep1 : (3 * qz + 1 + s) ^ 2 * (3 * qz + 2 + s) * (r + qz - 2 - s) ≤
          (3 * qz + 1) ^ 2 * (3 * qz + 2) * (r + qz - 2) := by
        have hdiff : (3 * qz + 1) ^ 2 * (3 * qz + 2) * (r + qz - 2) -
            (3 * qz + 1 + s) ^ 2 * (3 * qz + 2 + s) * (r + qz - 2 - s) =
            s * (12 * qz ^ 2 + 10 * qz + 2 +
              (2 - r) * (27 * qz ^ 2 + 24 * qz + 5 + (9 * qz + 4) * s + s ^ 2) +
              (18 * qz ^ 2 + 20 * qz + 5) * s + (8 * qz + 4) * s ^ 2 + s ^ 3) := by
          ring
        have hpos : 0 ≤ s * (12 * qz ^ 2 + 10 * qz + 2 +
            (2 - r) * (27 * qz ^ 2 + 24 * qz + 5 + (9 * qz + 4) * s + s ^ 2) +
            (18 * qz ^ 2 + 20 * qz + 5) * s + (8 * qz + 4) * s ^ 2 + s ^ 3) := by
          positivity
        linarith only [hdiff, hpos]
      have hstep2 : (3 * qz + 1) ^ 2 * (3 * qz + 2) * (r + qz - 2) ≤
          qz * (3 * qz + r) * (3 * qz + r - 1) ^ 2 := by
        have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with h | h | h | h <;> rw [h]
        · have hid : qz * (3 * qz + -1) * (3 * qz + -1 - 1) ^ 2 -
              (3 * qz + 1) ^ 2 * (3 * qz + 2) * (-1 + qz - 2) =
              117 * qz ^ 2 + 39 * qz + 6 := by ring
          have hpos : 0 ≤ 117 * qz ^ 2 + 39 * qz + 6 := by positivity
          linarith only [hid, hpos]
        · have hid : qz * (3 * qz + 0) * (3 * qz + 0 - 1) ^ 2 -
              (3 * qz + 1) ^ 2 * (3 * qz + 2) * (0 + qz - 2) =
              60 * qz ^ 2 + 28 * qz + 4 := by ring
          have hpos : 0 ≤ 60 * qz ^ 2 + 28 * qz + 4 := by positivity
          linarith only [hid, hpos]
        · have hid : qz * (3 * qz + 1) * (3 * qz + 1 - 1) ^ 2 -
              (3 * qz + 1) ^ 2 * (3 * qz + 2) * (1 + qz - 2) =
              (3 * qz + 1) * (7 * qz + 2) := by ring
          have hpos : 0 ≤ (3 * qz + 1) * (7 * qz + 2) := by positivity
          linarith only [hid, hpos]
        · have hid : qz * (3 * qz + 2) * (3 * qz + 2 - 1) ^ 2 =
              (3 * qz + 1) ^ 2 * (3 * qz + 2) * (2 + qz - 2) := by ring
          exact hid.ge
      have hprod : kz ^ 2 * (kz + 1) * (nz - kz - 1) ≤ Bz := by
        dsimp only [Bz]
        rw [hnz_eq, hkz_s]
        have h0 : 3 * qz + 1 + s + 1 = 3 * qz + 2 + s := by ring
        have h1 : 4 * qz + r - (3 * qz + 1 + s) - 1 = r + qz - 2 - s := by ring
        have h2 : 4 * qz + r - qz = 3 * qz + r := by ring
        have h3 : 4 * qz + r - 1 - qz = 3 * qz + r - 1 := by ring
        rw [h0, h1, h2, h3]
        exact hstep1.trans hstep2
      have hmul := mul_le_mul_of_nonneg_left hprod (by omega : 0 ≤ kz)
      linarith only [hmul, show kz * (kz ^ 2 * (kz + 1) * (nz - kz - 1)) =
        kz ^ 3 * (kz + 1) * (nz - kz - 1) by ring]
  suffices hgoal : kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2) ≤ kz * Bz by
    rw [hB_eq]
    exact le_of_mul_le_mul_left hgoal (by omega)
  split_ifs at hM1_ref with hc1 hc2
  · zify [Nat.cast_sub hk1, Nat.cast_sub (show 2 ≤ n + k by omega),
      Nat.cast_sub (show n - k ≤ k by omega), Nat.cast_sub (show k ≤ n by omega)] at hM1_ref
    have hquad : kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2) ≤
        A2 * cz ^ 2 + A1 * cz + A0 := by
      have hmul := mul_le_mul_of_nonneg_left hM1_ref (by omega : 0 ≤ nz)
      have hid : nz * (kz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) +
          cz ^ 2 + (kz - (nz - kz)) * cz ^ 2) -
          kz * (kz * (kz - 1) + 2 * cz) ^ 2 =
          A2 * cz ^ 2 + A1 * cz + A0 := by
        dsimp only [A2, A1, A0]; ring
      have hlhs : kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2) =
          nz * (kz * M1z) - kz * (kz * (kz - 1) + 2 * cz) ^ 2 := by ring
      linarith only [hmul, hid, hlhs]
    have hcz_le : cz ≤ kz := by dsimp only [cz, kz]; exact_mod_cast hc1
    refine hquad.trans (quad_on_interval_le A2 A1 A0 cz kz (kz * Bz) hcz_nonneg hcz_le
      hA0_le hQ0k_le fun ha2 _ ha1_lt ↦ ?_)
    have hp := poly_case2_v0_ge qz r dz hqz4 hr_lo hr_hi hdz_lo
      (by dsimp only [A2] at ha2; rw [hnz_eq, hkz_eq] at ha2; exact ha2)
    dsimp only at hp
    rw [← hnz_eq, ← hkz_eq] at hp
    exact False.elim (not_le_of_gt ha1_lt hp)
  · zify [Nat.cast_sub hk1, Nat.cast_sub (show 2 ≤ n + k by omega),
      Nat.cast_sub (show n - k ≤ k by omega), Nat.cast_sub (show k ≤ n by omega),
      Nat.cast_sub (show k ≤ c by omega)] at hM1_ref
    set uz : ℤ := cz - kz
    have huz0 : 0 ≤ uz := by
      have : kz < cz := by dsimp only [kz, cz]; exact_mod_cast (Nat.lt_of_not_le hc1)
      omega
    have huz_le : uz ≤ kz := by
      have : cz ≤ 2 * kz := by dsimp only [cz, kz]; exact_mod_cast hc2
      omega
    have hcz_eq : cz = kz + uz := by dsimp only [uz]; ring
    set B0 : ℤ := A2 * kz ^ 2 + A1 * kz + A0
    set B1 : ℤ := A1 + 2 * A2 * kz
    set B1' : ℤ := B1 - 2 * nz * kz * (2 * kz - nz)
    have hquad : kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2) ≤
        A2 * uz ^ 2 + B1' * uz + B0 := by
      have hmul := mul_le_mul_of_nonneg_left hM1_ref (by omega : 0 ≤ nz)
      have hid : nz * (kz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) +
          cz ^ 2 + (kz - (nz - kz)) * (kz ^ 2 + uz ^ 2)) -
          kz * (kz * (kz - 1) + 2 * cz) ^ 2 =
          A2 * uz ^ 2 + B1' * uz + B0 := by
        dsimp only [B0, B1', B1, A2, A1, A0, uz]; ring
      have hlhs : kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2) =
          nz * (kz * M1z) - kz * (kz * (kz - 1) + 2 * cz) ^ 2 := by ring
      linarith only [hmul, hid, hlhs]
    have hB_end : A2 * kz ^ 2 + B1' * kz + B0 ≤ kz * Bz := by
      by_cases hdz_q : dz ≤ qz
      · have hp := poly_case2_Q12k qz r dz hqz4 hr_lo hr_hi hdz_lo hdz_q
        dsimp only at hp
        rw [← hnz_eq, ← hkz_eq] at hp
        have hid_end : A2 * kz ^ 2 + B1' * kz + B0 =
            nz * (kz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * (2 * kz)) +
              (2 * kz) ^ 2 + (kz - (nz - kz)) * (2 * kz ^ 2)) -
            kz * (kz * (kz - 1) + 4 * kz) ^ 2 := by
          dsimp only [B0, B1', B1, A2, A1, A0]; ring
        rw [hid_end]
        exact hp
      · have hdz_gt : qz + 1 ≤ dz := by omega
        set L3 : ℤ := nz * (3 * kz - 2) - 4 * kz * (kz - 1)
        have hL3_le3 : L3 ≤ 3 * (4 * kz - nz) := by
          have hp := case2_L3_le_three_mul qz r dz hqz4 hr_hi hdz_gt
          dsimp only at hp
          rw [← hnz_eq, ← hkz_eq] at hp
          exact hp
        have hid_end : A2 * kz ^ 2 + B1' * kz + B0 =
            (nz - 4 * kz) * (2 * kz) ^ 2 + kz * L3 * (2 * kz) + A0 := by
          dsimp only [B0, B1', B1, A2, A1, A0, L3]; ring
        have hdec : (nz - 4 * kz) * (2 * kz) ^ 2 + kz * L3 * (2 * kz) + A0 ≤
            (nz - 4 * kz) * kz ^ 2 + kz * L3 * kz + A0 := by
          have hdiff : ((nz - 4 * kz) * kz ^ 2 + kz * L3 * kz + A0) -
              ((nz - 4 * kz) * (2 * kz) ^ 2 + kz * L3 * (2 * kz) + A0) =
              kz ^ 2 * (3 * (4 * kz - nz) - L3) := by ring
          have hpos : 0 ≤ kz ^ 2 * (3 * (4 * kz - nz) - L3) :=
            mul_nonneg (sq_nonneg kz) (sub_nonneg.mpr hL3_le3)
          linarith only [hdiff, hpos]
        have hQ3k : (nz - 4 * kz) * kz ^ 2 + kz * L3 * kz + A0 = B0 := by
          dsimp only [B0, L3, A2, A1, A0]; ring
        linarith only [hid_end, hdec, hQ3k, hQ0k_le]
    refine hquad.trans (quad_on_interval_le A2 B1' B0 uz kz (kz * Bz) huz0 huz_le
      hQ0k_le hB_end fun ha2 _ hb1_lt ↦ ?_)
    have hp := poly_case2_v1_ge qz r dz hqz4 hr_lo hr_hi hdz_lo
      (by dsimp only [A2] at ha2; rw [hnz_eq, hkz_eq] at ha2; exact ha2)
    dsimp only at hp
    rw [← hnz_eq, ← hkz_eq] at hp
    exact False.elim (not_le_of_gt hb1_lt hp)
  · zify [Nat.cast_sub hk1, Nat.cast_sub (show 2 ≤ n + k by omega),
      Nat.cast_sub (show n - k ≤ k by omega), Nat.cast_sub (show k ≤ n by omega)] at hM1_ref
    have h2kc : 2 * kz ≤ cz := by
      have : 2 * k < c := Nat.lt_of_not_le hc2
      dsimp only [kz, cz]; exact_mod_cast (le_of_lt this)
    set L3 : ℤ := nz * (3 * kz - 2) - 4 * kz * (kz - 1)
    have hQ3 : kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2) ≤
        (nz - 4 * kz) * cz ^ 2 + kz * L3 * cz + A0 := by
      have hmul := mul_le_mul_of_nonneg_left hM1_ref (by omega : 0 ≤ nz)
      have hid : nz * (kz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) +
          cz ^ 2 + (kz - (nz - kz)) * (kz * cz)) -
          kz * (kz * (kz - 1) + 2 * cz) ^ 2 =
          (nz - 4 * kz) * cz ^ 2 + kz * L3 * cz + A0 := by
        dsimp only [L3, A0]; ring
      have hlhs : kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2) =
          nz * (kz * M1z) - kz * (kz * (kz - 1) + 2 * cz) ^ 2 := by ring
      linarith only [hmul, hid, hlhs]
    by_cases hL3_le : L3 ≤ 4 * (4 * kz - nz)
    · have hdec : (nz - 4 * kz) * cz ^ 2 + kz * L3 * cz + A0 ≤
          (nz - 4 * kz) * (2 * kz) ^ 2 + kz * L3 * (2 * kz) + A0 := by
        have hdiff : ((nz - 4 * kz) * (2 * kz) ^ 2 + kz * L3 * (2 * kz) + A0) -
            ((nz - 4 * kz) * cz ^ 2 + kz * L3 * cz + A0) =
            (cz - 2 * kz) * ((4 * kz - nz) * (cz + 2 * kz) - kz * L3) := by ring
        have hinner : 0 ≤ (4 * kz - nz) * (cz + 2 * kz) - kz * L3 := by
          have h1 : kz * L3 ≤ kz * (4 * (4 * kz - nz)) :=
            mul_le_mul_of_nonneg_left hL3_le (by omega)
          have h2 : 4 * kz * (4 * kz - nz) ≤ (cz + 2 * kz) * (4 * kz - nz) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          linarith only [h1, h2,
            show kz * (4 * (4 * kz - nz)) = 4 * kz * (4 * kz - nz) by ring,
            show (cz + 2 * kz) * (4 * kz - nz) = (4 * kz - nz) * (cz + 2 * kz) by ring]
        have hprod : 0 ≤ (cz - 2 * kz) * ((4 * kz - nz) * (cz + 2 * kz) - kz * L3) :=
          mul_nonneg (sub_nonneg.mpr h2kc) hinner
        linarith only [hdiff, hprod]
      by_cases hdz_q : dz ≤ qz
      · have h2k_eq : (nz - 4 * kz) * (2 * kz) ^ 2 + kz * L3 * (2 * kz) + A0 =
            nz * (kz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * (2 * kz)) +
              (2 * kz) ^ 2 + (kz - (nz - kz)) * (2 * kz ^ 2)) -
            kz * (kz * (kz - 1) + 4 * kz) ^ 2 := by
          dsimp only [L3, A0]; ring
        have hp := poly_case2_Q12k qz r dz hqz4 hr_lo hr_hi hdz_lo hdz_q
        dsimp only at hp
        rw [← hnz_eq, ← hkz_eq] at hp
        linarith only [hQ3, hdec, h2k_eq, hp]
      · have hdz_gt : qz + 1 ≤ dz := by omega
        have hL3_le3 : L3 ≤ 3 * (4 * kz - nz) := by
          have hp := case2_L3_le_three_mul qz r dz hqz4 hr_hi hdz_gt
          dsimp only at hp
          rw [← hnz_eq, ← hkz_eq] at hp
          exact hp
        have hdec2 : (nz - 4 * kz) * (2 * kz) ^ 2 + kz * L3 * (2 * kz) + A0 ≤
            (nz - 4 * kz) * kz ^ 2 + kz * L3 * kz + A0 := by
          have hdiff : ((nz - 4 * kz) * kz ^ 2 + kz * L3 * kz + A0) -
              ((nz - 4 * kz) * (2 * kz) ^ 2 + kz * L3 * (2 * kz) + A0) =
              kz ^ 2 * (3 * (4 * kz - nz) - L3) := by ring
          have hpos : 0 ≤ kz ^ 2 * (3 * (4 * kz - nz) - L3) :=
            mul_nonneg (sq_nonneg kz) (sub_nonneg.mpr hL3_le3)
          linarith only [hdiff, hpos]
        have hQ3k : (nz - 4 * kz) * kz ^ 2 + kz * L3 * kz + A0 =
            A2 * kz ^ 2 + A1 * kz + A0 := by
          dsimp only [L3, A2, A1, A0]; ring
        linarith only [hQ3, hdec, hdec2, hQ3k, hQ0k_le]
    · have hL3_gt : 4 * (4 * kz - nz) < L3 := by omega
      have hcomp : 4 * (4 * kz - nz) *
          ((nz - 4 * kz) * cz ^ 2 + kz * L3 * cz + A0) ≤
          4 * (4 * kz - nz) * A0 + kz ^ 2 * L3 ^ 2 := by
        have hsq_id : 4 * (4 * kz - nz) *
            ((nz - 4 * kz) * cz ^ 2 + kz * L3 * cz + A0) =
            4 * (4 * kz - nz) * A0 + kz ^ 2 * L3 ^ 2 -
              (2 * (4 * kz - nz) * cz - kz * L3) ^ 2 := by ring
        have hsq_nonneg : 0 ≤ (2 * (4 * kz - nz) * cz - kz * L3) ^ 2 := sq_nonneg _
        linarith only [hsq_id, hsq_nonneg]
      have hp := poly_case2_v3 qz r dz hqz4 hr_lo hr_hi hdz_lo
        (by dsimp only [L3] at hL3_gt; rw [hnz_eq, hkz_eq] at hL3_gt; exact hL3_gt)
      dsimp only at hp
      rw [← hnz_eq, ← hkz_eq] at hp
      have hmul_le : 4 * (4 * kz - nz) *
          (kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2)) ≤
          4 * (4 * kz - nz) * (kz * Bz) := by
        have h1 : 4 * (4 * kz - nz) *
            (kz * (nz * M1z - (kz * (kz - 1) + 2 * cz) ^ 2)) ≤
            4 * (4 * kz - nz) * ((nz - 4 * kz) * cz ^ 2 + kz * L3 * cz + A0) :=
          mul_le_mul_of_nonneg_left hQ3 (by omega)
        linarith only [h1, hcomp, hp,
          show 4 * (4 * kz - nz) * (kz * Bz) = 4 * (4 * kz - nz) * kz * Bz by ring]
      exact le_of_mul_le_mul_left hmul_le (by omega)

/-- **Theorem 2.6 (`\label{paa}`, `\cite{m1}`)**: For every finite simple graph `G` on
$n = \lvert V(G) \rvert \ge 3$ vertices, the modified total $\sigma$-index satisfies
$$\sigma_t(G) \le \mathrm{paperTotalSigmaBound}(\lvert V(G) \rvert),$$
with equality attained by the split graph $K_k \vee \overline{K_{n-k}}$ at
$k = \lfloor (n + 1) / 4 \rfloor$ (`totalSigmaIndex_extremalSplitGraph`,
`splitTotalSigmaBound_eq_paperTotalSigmaBound`). -/
theorem totalSigmaIndex_le_paperTotalSigmaBound
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) :
    totalSigmaIndex G ≤ paperTotalSigmaBound (Fintype.card V) := by
  classical
  have hdec_eq : (‹DecidableRel G.Adj›) = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst hdec_eq
  obtain ⟨G', hdec', hthr', _, _, _, hsig_le⟩ := exists_threshold_ge G
  have hdec_eq' : hdec' = Classical.decRel G'.Adj := Subsingleton.elim _ _
  subst hdec_eq'
  suffices hG' : totalSigmaIndex G' ≤ paperTotalSigmaBound (Fintype.card V) from
    hsig_le.trans hG'
  obtain ⟨k, hk_le, a, ha_anti, ha_le, hsum_deg, hM1⟩ := threshold_firstZagreb_identity G' hthr'
  set n := Fintype.card V
  set c := ∑ i : Fin k, a i
  have hvar := totalSigmaIndex_eq_card_mul_sum_degree_sq_sub G'
  have hsum_cast : (∑ v : V, (G'.degree v : ℤ)) = ((∑ v : V, G'.degree v : ℕ) : ℤ) := by
    push_cast; rfl
  have hsq_cast : (∑ v : V, (G'.degree v : ℤ) ^ 2) = ((∑ v : V, G'.degree v ^ 2 : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hsum_cast, hsum_deg, hsq_cast] at hvar
  by_cases hk0 : k = 0
  · have hsum_a0 : ∀ f : Fin k → ℕ, ∑ i : Fin k, f i = 0 := fun f ↦
      Finset.sum_eq_zero fun i _ ↦ by have := i.isLt; omega
    have hc0 : c = 0 := hsum_a0 a
    have hM1_0 : (∑ v : V, G'.degree v ^ 2) = 0 := by
      dsimp only [c] at hM1
      rw [hM1, hsum_a0, hsum_a0, hsum_a0, hk0]
      simp
    have hvar0 : (totalSigmaIndex G' : ℤ) = 0 := by
      rw [hM1_0, hk0, hc0] at hvar
      simpa using hvar
    have hsig0 : totalSigmaIndex G' = 0 := by exact_mod_cast hvar0
    rw [hsig0]
    exact Nat.zero_le _
  · by_cases hkn : k = n
    · have ha0 : ∀ i : Fin k, a i = 0 := fun i ↦
        Nat.eq_zero_of_le_zero (by have := ha_le i; rw [hkn, Nat.sub_self] at this; exact this)
      have hc0 : c = 0 := Finset.sum_eq_zero fun i _ ↦ ha0 i
      have hM1_k : (∑ v : V, G'.degree v ^ 2) = k * (k - 1) ^ 2 := by
        have hsq0 : ∑ i : Fin k, a i ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [ha0 i]; simp
        have hlin0 : ∑ i : Fin k, (2 * i.val + 1) * a i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [ha0 i]; simp
        rw [hM1, hc0, hsq0, hlin0]
        ring
      have hvark : (totalSigmaIndex G' : ℤ) = 0 := by
        rw [hM1_k, hc0] at hvar
        dsimp only [n] at hvar hkn
        rw [← hkn] at hvar
        push_cast at hvar
        linarith [show (k : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) ^ 2) -
          ((k : ℤ) * ((k : ℤ) - 1) + 2 * 0) ^ 2 = 0 by ring]
      have hsig0 : totalSigmaIndex G' = 0 := by exact_mod_cast hvark
      rw [hsig0]
      exact Nat.zero_le _
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkn' : k ≤ n - 1 := by omega
      have hvar_eq : (totalSigmaIndex G' : ℤ) =
          (n : ℤ) * ((∑ v : V, G'.degree v ^ 2 : ℕ) : ℤ) -
            ((k : ℤ) * ((k : ℤ) - 1) + 2 * (c : ℤ)) ^ 2 := by
        rw [hvar]
        dsimp only [n]
        zify [Nat.cast_sub hk1]
      by_cases hn14 : n ≤ 14
      · exact_mod_cast hvar_eq.le.trans
          (threshold_small_order_le n k hn hn14 hk1 hkn' a ha_anti ha_le
            (∑ v : V, G'.degree v ^ 2) hM1)
      · have hn15 : 15 ≤ n := by omega
        rcases le_total k (n - k) with hkb | hbk
        · exact_mod_cast hvar_eq.le.trans
            (threshold_case1_le n k hn15 hk1 hkb a ha_anti ha_le
              (∑ v : V, G'.degree v ^ 2) hM1)
        · exact_mod_cast hvar_eq.le.trans
            (threshold_case2_le n k c (∑ v : V, G'.degree v ^ 2) hn15 hk1 hkn' hbk
              (threshold_zagreb_bound_ge_refined n k hk1 hkn' hbk a ha_anti ha_le
                (∑ v : V, G'.degree v ^ 2) hM1))

/-- **Theorem 2.6 (`\label{paa}`, `\cite{m1}`, canonical `SimpleGraph.sigmaTotalIrregularity`
form)**: For every finite simple graph `G` on $n = \lvert V(G) \rvert \ge 3$ vertices,
$$\sigma_t(G) \le \mathrm{paperTotalSigmaBound}(\lvert V(G) \rvert).$$ -/
theorem sigmaTotalIrregularity_le_paperTotalSigmaBound
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) :
    G.sigmaTotalIrregularity ≤ (paperTotalSigmaBound (Fintype.card V) : ℝ) := by
  rw [← coe_totalSigmaIndex_eq]
  exact_mod_cast totalSigmaIndex_le_paperTotalSigmaBound G hn

end TotalSigmaTheorem

end

end Papers.arxiv_2506_08213
