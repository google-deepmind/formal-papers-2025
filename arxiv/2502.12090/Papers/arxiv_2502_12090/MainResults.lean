module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shohei Satake, "On cyclotomic
   nearly-doubly-regular tournaments", arXiv:2502.12090v2, https://arxiv.org/abs/2502.12090v2.
   Original paper copyright (c) 2025 Shohei Satake, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.HardyLittlewoodQuadratic
public import Papers.arxiv_2502_12090.CharacterSpectrum
public import Papers.arxiv_2502_12090.QuarticCyclotomy
public import Papers.arxiv_2502_12090.TournamentLemmas

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Main Theorems, Savchenko's Conjecture under Hardy–Littlewood Conjecture F, and Remarks

This module completes the formalization of Shohei Satake,
*On cyclotomic nearly-doubly-regular tournaments* (`arXiv:2502.12090v2`):

1. **Theorem 1 (`\label{theorem-main1}`, `main.tex:71-75`, proof `main.tex:210-214`)**:
   For any finite field $\mathbb{F}_q$ of order $q \equiv 5 \pmod 8$ and primitive element
   $g \in \mathbb{F}_q$, the cyclotomic tournament $CT_q$ (`cyclotomicTournament g 2`) is
   nearly-doubly-regular if and only if $q = s^2 + 4$ for some odd integer $s$.
2. **Theorem 2 (`\label{theorem-main2}`, `main.tex:81-91`, proof `main.tex:277-381`)**:
   For any finite field $\mathbb{F}_q$ of order $q \equiv 5 \pmod 8$ such that $q = s^2 + 4$ for
   some odd integer $s$, the characteristic polynomial and eigenvalue multiset of the adjacency
   matrix of $CT_q$ are given by
   $$\frac{q - 1}{2} \quad (\text{multiplicity } 1),$$
     $$\frac{-1 \pm i\sqrt{q - 2\sqrt{q}}}{2}, \quad
       \frac{-1 \pm i\sqrt{q + 2\sqrt{q}}}{2}
       \quad (\text{multiplicity } \frac{q - 1}{4} \text{ each}),$$
   with all five eigenvalues pairwise distinct and exact `Multiset.count` multiplicities $1$ and
   $(q - 1) / 4$.
3. **Conjecture 3 (`\label{conj:HL}`, `main.tex:95-99`) and Confirmation of Savchenko's
   Conjecture (`main.tex:93-104`)**:
   Assuming `Int.HardyLittlewoodConjectureF` (Hardy–Littlewood Conjecture F), there exist
   infinitely many primes $p \equiv 5 \pmod 8$ such that $CT_p$ is a nearly-doubly-regular
   tournament with the canonical spectrum of Theorem 2. We also verify all eight concrete primes
   $p \in \{5, 13, 29, 53, 173, 229, 293, 733\}$ highlighted in `main.tex:67, 104`.
4. **Remarks 15 and 16 (`\label{rem:primepower}`, `main.tex:383-396`) and
   Concluding Remarks (`main.tex:398-413`)**:
   - If a prime power $q = p^r \equiv 5 \pmod 8$, then $r$ is odd and $p \equiv 5 \pmod 8$.
   - The non-prime prime power $q = 5^3 = 125$ satisfies $125 \equiv 5 \pmod 8$ and
     $125 = 11^2 + 4$, and for any finite field $\mathbb{F}_{125}$ of order $125$ and primitive
     element $g \in \mathbb{F}_{125}$, $CT_{125}$ is a nearly-doubly-regular tournament with the
     canonical spectrum of Theorem 2.
   - The diophantine equation $X^2 + 4 = Y^3$ has the integer solutions $(X, Y) = (\pm 2, 2)$ and
     $(\pm 11, 5)$.
   - The complex adjacency matrix of $CT_q$ is normal
     (`isStarNormal_adjMatrix_cyclotomicTournament`), and for $q \ge 5$ the non-Perron canonical
     eigenvalue moduli satisfy
     $\|\lambda_{1,\pm}\| = (\sqrt{q} - 1) / 2 < (\sqrt{q} + 1) / 2 = \|\lambda_{2,\pm}\|$ and
     $\sqrt{q + 1} / 2 \le \|\lambda_{2,\pm}\|$ (`rem_second_eigenvalue_bound`,
     `main.tex:404-409`).
-/

public section

open Finset Function

namespace Papers.arxiv_2502_12090

/-! ### 1. Proof of Theorem 1 (`\label{theorem-main1}`, `main.tex:71-75, 210-214`) -/

section TheoremMain1

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For $q \equiv 5 \pmod 8$, the cyclotomic connection set
`cyclotomicConnSet g 2 = C_0^{(4)} ∪ C_1^{(4)}` is a
$(q, (q - 1) / 2, (q - 5) / 4)$-almost difference set of $\mathbb{F}_q^+$ if and only if
$q = s^2 + 4$ for some odd integer $s$. -/
theorem isAlmostDifferenceSet_cyclotomicConnSet_two_iff {g : F}
    (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) :
    IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2) ↔
      ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4 := by
  rw [cyclotomicConnSet_two]
  exact thm_DHL hmod hg 0

/-- **Theorem 1 (`\label{theorem-main1}`, `main.tex:71-75`, proof `main.tex:210-214`)**:
Let $q \equiv 5 \pmod 8$ be a prime power (the order of the finite field `F`). Then the
cyclotomic tournament $CT_q$ (`cyclotomicTournament g 2`, where `g` is a primitive element of `F`)
is nearly-doubly-regular if and only if $q = s^2 + 4$ for some odd integer $s$. -/
theorem theorem_main1 {g : F} (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g) :
    IsNearlyDoublyRegularTournament (cyclotomicTournament g 2) ↔
      ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4 := by
  have hmod4 : Fintype.card F % 4 = 1 := by omega
  have hskew : IsSkewPartition (cyclotomicConnSet g 2) :=
    isSkewPartition_cyclotomicConnSet_two hmod hg
  rw [cyclotomicTournament_def, lem_ND2 rfl hmod4 hskew,
    isAlmostDifferenceSet_cyclotomicConnSet_two_iff hmod hg]

end TheoremMain1

/-! ### 2. Proof of Theorem 2 (`\label{theorem-main2}`, `main.tex:81-91, 277-381`) -/

section TheoremMain2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Theorem 2 — Characteristic Polynomial Form (`\label{theorem-main2}`, `main.tex:81-91`)**:
Let $q \equiv 5 \pmod 8$ be a prime power (the order of `F`) such that $q = s^2 + 4$ for some odd
integer $s$. Then the characteristic polynomial of the complex adjacency matrix of $CT_q$ factors
as
$$(X - \lambda_0) (X - \lambda_{1,+})^{(q-1)/4} (X - \lambda_{1,-})^{(q-1)/4}
  (X - \lambda_{2,+})^{(q-1)/4} (X - \lambda_{2,-})^{(q-1)/4},$$
where $\lambda_0 = \frac{q-1}{2}$, $\lambda_{1,\pm} = \frac{-1 \pm i\sqrt{q - 2\sqrt{q}}}{2}$,
and $\lambda_{2,\pm} = \frac{-1 \pm i\sqrt{q + 2\sqrt{q}}}{2}$. -/
theorem theorem_main2_charpoly {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g)
    (hsq : ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4) :
    let q := Fintype.card F
    let m := (q - 1) / 4
    ((cyclotomicTournament g 2).adjMatrix ℂ).charpoly =
      (Polynomial.X - Polynomial.C (canonicalEigenvalue0 q)) *
        (Polynomial.X - Polynomial.C (canonicalEigenvalue1Pos q)) ^ m *
        (Polynomial.X - Polynomial.C (canonicalEigenvalue1Neg q)) ^ m *
        (Polynomial.X - Polynomial.C (canonicalEigenvalue2Pos q)) ^ m *
        (Polynomial.X - Polynomial.C (canonicalEigenvalue2Neg q)) ^ m := by
  have hskew : IsSkewPartition (cyclotomicConnSet g 2) :=
    isSkewPartition_cyclotomicConnSet_two hmod hg
  have hads :
      IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
        ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2) :=
    (isAlmostDifferenceSet_cyclotomicConnSet_two_iff hmod hg).mpr hsq
  have hSD := lem_techmain hmod hg hsq
  rw [cyclotomicTournament_def]
  exact charpoly_adjMatrix_of_almostDifferenceSet_coset hmod hg hskew hads hSD

/-- **Theorem 2 — Eigenvalue Multiset Form (`\label{theorem-main2}`, `main.tex:81-91`)**:
Let $q \equiv 5 \pmod 8$ be a prime power such that $q = s^2 + 4$ for some odd integer $s$.
Then the multiset of all eigenvalues (roots of the characteristic polynomial) of the adjacency
matrix of $CT_q$ consists of $\frac{q-1}{2}$ with multiplicity $1$ and each of the four
eigenvalues $\frac{-1 \pm i\sqrt{q - 2\sqrt{q}}}{2}$, $\frac{-1 \pm i\sqrt{q + 2\sqrt{q}}}{2}$
with multiplicity $\frac{q-1}{4}$. -/
theorem theorem_main2 {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g)
    (hsq : ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4) :
    let q := Fintype.card F
    let m := (q - 1) / 4
    ((cyclotomicTournament g 2).adjMatrix ℂ).charpoly.roots =
      {canonicalEigenvalue0 q} +
        Multiset.replicate m (canonicalEigenvalue1Pos q) +
        Multiset.replicate m (canonicalEigenvalue1Neg q) +
        Multiset.replicate m (canonicalEigenvalue2Pos q) +
        Multiset.replicate m (canonicalEigenvalue2Neg q) := by
  have hskew : IsSkewPartition (cyclotomicConnSet g 2) :=
    isSkewPartition_cyclotomicConnSet_two hmod hg
  have hads :
      IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
        ((Fintype.card F - 5) / 4) (cyclotomicConnSet g 2) :=
    (isAlmostDifferenceSet_cyclotomicConnSet_two_iff hmod hg).mpr hsq
  have hSD := lem_techmain hmod hg hsq
  rw [cyclotomicTournament_def]
  exact roots_charpoly_adjMatrix_of_almostDifferenceSet_coset hmod hg hskew hads hSD

/-- For $q \ge 5$, the five canonical eigenvalues of $CT_q$ are pairwise distinct:
$\lambda_0$ has positive real part $(q - 1) / 2 > 0$ whereas the other four have real part $-1 / 2$,
and their imaginary parts $\pm \sqrt{q - 2\sqrt{q}} / 2$ and $\pm \sqrt{q + 2\sqrt{q}} / 2$ have
distinct signs and magnitudes. -/
theorem canonicalEigenvalues_Nodup {q : ℕ} (hq : 5 ≤ q) :
    ([canonicalEigenvalue0 q, canonicalEigenvalue1Pos q, canonicalEigenvalue1Neg q,
      canonicalEigenvalue2Pos q, canonicalEigenvalue2Neg q] : List ℂ).Nodup := by
  have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_gt2 : 2 < Real.sqrt (q : ℝ) := by
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hm_pos : 0 < (q : ℝ) - 2 * Real.sqrt (q : ℝ) := by
    have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    nlinarith
  have hp_pos : 0 < (q : ℝ) + 2 * Real.sqrt (q : ℝ) := by linarith
  have h1_pos : 0 < Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) := Real.sqrt_pos.mpr hm_pos
  have h2_pos : 0 < Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) := Real.sqrt_pos.mpr hp_pos
  have h1_lt_2 :
      Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) <
        Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) :=
    Real.sqrt_lt_sqrt hm_pos.le (by linarith)
  have hre0 : (canonicalEigenvalue0 q).re = ((q : ℝ) - 1) / 2 := by
    simp [canonicalEigenvalue0_def]
  have hre1P : (canonicalEigenvalue1Pos q).re = -1 / 2 := by
    simp [canonicalEigenvalue1Pos_def, add_div]
  have hre1N : (canonicalEigenvalue1Neg q).re = -1 / 2 := by
    simp [canonicalEigenvalue1Neg_def, sub_div]
  have hre2P : (canonicalEigenvalue2Pos q).re = -1 / 2 := by
    simp [canonicalEigenvalue2Pos_def, add_div]
  have hre2N : (canonicalEigenvalue2Neg q).re = -1 / 2 := by
    simp [canonicalEigenvalue2Neg_def, sub_div]
  have him1P :
      (canonicalEigenvalue1Pos q).im = Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) / 2 := by
    simp [canonicalEigenvalue1Pos_def, add_div]
  have him1N :
      (canonicalEigenvalue1Neg q).im = -Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) / 2 := by
    simp [canonicalEigenvalue1Neg_def, sub_div, neg_div]
  have him2P :
      (canonicalEigenvalue2Pos q).im = Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) / 2 := by
    simp [canonicalEigenvalue2Pos_def, add_div]
  have him2N :
      (canonicalEigenvalue2Neg q).im = -Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) / 2 := by
    simp [canonicalEigenvalue2Neg_def, sub_div, neg_div]
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_, ?_, List.nodup_singleton _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      { have := congrArg Complex.re h; linarith }
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      { have := congrArg Complex.im h; linarith }
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      { have := congrArg Complex.im h; linarith }
  · simp only [List.mem_singleton]
    intro h
    have := congrArg Complex.im h
    linarith

/-- Exact algebraic multiplicities (`Multiset.count` in `charpoly.roots`) of all five eigenvalues
of $CT_q$ in Theorem 2 (`main.tex:90`): multiplicity $1$ for $\frac{q-1}{2}$ and multiplicity
$\frac{q-1}{4}$ for each of the other four eigenvalues. -/
theorem theorem_main2_multiplicities {g : F} (hmod : Fintype.card F % 8 = 5)
    (hg : IsPrimitiveElement g)
    (hsq : ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4) :
    let q := Fintype.card F
    let m := (q - 1) / 4
    let R := ((cyclotomicTournament g 2).adjMatrix ℂ).charpoly.roots
    R.count (canonicalEigenvalue0 q) = 1 ∧
      R.count (canonicalEigenvalue1Pos q) = m ∧
      R.count (canonicalEigenvalue1Neg q) = m ∧
      R.count (canonicalEigenvalue2Pos q) = m ∧
      R.count (canonicalEigenvalue2Neg q) = m := by
  have hroots := theorem_main2 hmod hg hsq
  dsimp only at hroots ⊢
  rw [hroots]
  set q := Fintype.card F
  have hq5 : 5 ≤ q := by omega
  have hnodup := canonicalEigenvalues_Nodup hq5
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnodup
  rcases hnodup with ⟨h0, h1P, h1N, h2P, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0 h1P h1N h2P
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Ne.symm h0.1, Ne.symm h0.2.1, Ne.symm h0.2.2.1, Ne.symm h0.2.2.2]
  · simp [Ne.symm h0.1, Ne.symm h1P.1, Ne.symm h1P.2.1, Ne.symm h1P.2.2]
  · simp [Ne.symm h0.2.1, h1P.1, Ne.symm h1N.1, Ne.symm h1N.2]
  · simp [Ne.symm h0.2.2.1, h1P.2.1, h1N.1, Ne.symm h2P]
  · simp [Ne.symm h0.2.2.2, h1P.2.2, h1N.2, h2P]

end TheoremMain2

/-! ### 3. Conjecture 3 and Savchenko's Conjecture (`main.tex:93-105`) -/

section SavchenkoConjecture

/-- **Confirmation of Savchenko's Conjecture under Hardy–Littlewood Conjecture F
(`main.tex:44, 93-102`)**:
Assuming `Int.HardyLittlewoodConjectureF` (Conjecture 3), there exist
infinitely many primes $p \equiv 5 \pmod 8$ such that the cyclotomic tournament $CT_p$ on
$\mathbb{F}_p = \mathrm{ZMod}\ p$ is a nearly-doubly-regular tournament ($NDR_p$) with the
canonical spectrum of Theorem 2. -/
theorem savchenko_conjecture_of_hardyLittlewoodConjectureF
    (hHL : Int.HardyLittlewoodConjectureF) :
    {p : ℕ | p.Prime ∧ p % 8 = 5 ∧
      ∃ (_ : Fact p.Prime) (g : ZMod p),
        IsPrimitiveElement g ∧
        IsNearlyDoublyRegularTournament (cyclotomicTournament g 2) ∧
        ((cyclotomicTournament g 2).adjMatrix ℂ).charpoly.roots =
          {canonicalEigenvalue0 p} +
            Multiset.replicate ((p - 1) / 4) (canonicalEigenvalue1Pos p) +
            Multiset.replicate ((p - 1) / 4) (canonicalEigenvalue1Neg p) +
            Multiset.replicate ((p - 1) / 4) (canonicalEigenvalue2Pos p) +
            Multiset.replicate ((p - 1) / 4) (canonicalEigenvalue2Neg p)}.Infinite := by
  have hinf := hHL.infinite_odd_prime_sq_add_four
  have hinj : Function.Injective (fun s : ℕ ↦ s ^ 2 + 4) := by
    intro s₁ s₂ hEq
    dsimp only at hEq
    have hsq : s₁ ^ 2 = s₂ ^ 2 := Nat.add_right_cancel hEq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  refine (hinf.image (fun s _ t _ hEq ↦ hinj hEq)).mono ?_
  rintro p ⟨s, ⟨hodd_s, hprime_p, hmod_p⟩, rfl⟩
  have hfact : Fact (s ^ 2 + 4).Prime := ⟨hprime_p⟩
  obtain ⟨g, hg⟩ := exists_isPrimitiveElement (F := ZMod (s ^ 2 + 4))
  have hcard : Fintype.card (ZMod (s ^ 2 + 4)) = s ^ 2 + 4 := ZMod.card (s ^ 2 + 4)
  have hmodF : Fintype.card (ZMod (s ^ 2 + 4)) % 8 = 5 := by rwa [hcard]
  have hsq : ∃ sZ : ℤ, Odd sZ ∧ (Fintype.card (ZMod (s ^ 2 + 4)) : ℤ) = sZ ^ 2 + 4 := by
    refine ⟨(s : ℤ), ?_, ?_⟩
    · rcases hodd_s with ⟨k, rfl⟩
      exact ⟨(k : ℤ), by push_cast; ring⟩
    · rw [hcard]
      push_cast
      ring
  refine ⟨hprime_p, hmod_p, hfact, g, hg, (theorem_main1 hmodF hg).mpr hsq, ?_⟩
  simpa [hcard] using theorem_main2 hmodF hg hsq

/-- All eight primes $p \in \{5, 13, 29, 53, 173, 229, 293, 733\}$ highlighted in
`main.tex:67, 104` satisfy $p \equiv 5 \pmod 8$ and $p = s^2 + 4$ for an odd integer $s$, so
for each of them $CT_p$ is a nearly-doubly-regular tournament with the canonical spectrum. -/
theorem known_cyclotomic_ndr_primes :
    ∀ p ∈ ([5, 13, 29, 53, 173, 229, 293, 733] : List ℕ),
      p.Prime ∧ p % 8 = 5 ∧ ∃ s : ℤ, Odd s ∧ (p : ℤ) = s ^ 2 + 4 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by decide, 1, odd_one, by norm_num⟩
  · exact ⟨by norm_num, by decide, 3, ⟨1, by ring⟩, by norm_num⟩
  · exact ⟨by norm_num, by decide, 5, ⟨2, by ring⟩, by norm_num⟩
  · exact ⟨by norm_num, by decide, 7, ⟨3, by ring⟩, by norm_num⟩
  · exact ⟨by norm_num, by decide, 13, ⟨6, by ring⟩, by norm_num⟩
  · exact ⟨by norm_num, by decide, 15, ⟨7, by ring⟩, by norm_num⟩
  · exact ⟨by norm_num, by decide, 17, ⟨8, by ring⟩, by norm_num⟩
  · exact ⟨by norm_num, by decide, 27, ⟨13, by ring⟩, by norm_num⟩

end SavchenkoConjecture

/-! ### 4. Remarks 15 & 16 and Concluding Remarks -/

section Remarks

/-- **Remark 15 (`\label{rem:primepower}`, `main.tex:385-387`)**:
If a prime power $q = p^r$ satisfies $q \equiv 5 \pmod 8$ for a prime $p$, then the exponent
$r = \log_p q$ must be odd and $p \equiv 5 \pmod 8$. -/
theorem rem_primepower_odd_exponent {p r : ℕ} (hp : p.Prime) (hmod : p ^ r % 8 = 5) :
    Odd r ∧ p % 8 = 5 := by
  have hp_odd : Odd p := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have hp2 : p = 2 := (hp.even_iff).mp hev
    subst hp2
    rcases r with _ | _ | _ | r'
    · norm_num at hmod
    · norm_num at hmod
    · norm_num at hmod
    · have hdvd : 8 ∣ 2 ^ (r' + 3) := ⟨2 ^ r', by ring⟩
      have := Nat.dvd_iff_mod_eq_zero.mp hdvd
      omega
  have hp_sq_mod8 : p ^ 2 % 8 = 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    have hev : Even (k * (k + 1)) := Nat.even_mul_succ_self k
    rcases hev with ⟨m, hm⟩
    have : (2 * k + 1) ^ 2 = 8 * m + 1 := by linarith
    omega
  have hodd_r : Odd r := by
    by_contra hev_r
    rw [Nat.not_odd_iff_even] at hev_r
    rcases hev_r with ⟨m, rfl⟩
    have hpow : p ^ (m + m) % 8 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod, hp_sq_mod8, one_pow]
      decide
    omega
  refine ⟨hodd_r, ?_⟩
  rcases hodd_r with ⟨m, rfl⟩
  have hpow : p ^ (2 * m + 1) % 8 = p % 8 := by
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hp_sq_mod8, one_pow]
    omega
  omega

/-- **Remark 15 (`\label{rem:primepower}`, `main.tex:387-389`)**:
$q = 5^3 = 125$ is a non-prime prime power satisfying $125 \equiv 5 \pmod 8$ and $125 = 11^2 + 4$
with $11$ odd, and $(X, Y) = (\pm 2, 2), (\pm 11, 5)$ are integer solutions to $X^2 + 4 = Y^3$. -/
theorem rem_primepower_125 :
    ¬ Nat.Prime (5 ^ 3) ∧ (5 ^ 3) % 8 = 5 ∧ Odd (11 : ℤ) ∧ ((5 ^ 3 : ℕ) : ℤ) = 11 ^ 2 + 4 ∧
      (∀ X Y : ℤ, (X = 2 ∧ Y = 2) ∨ (X = -2 ∧ Y = 2) ∨ (X = 11 ∧ Y = 5) ∨ (X = -11 ∧ Y = 5) →
        X ^ 2 + 4 = Y ^ 3) := by
  refine ⟨by norm_num, by decide, ⟨5, by ring⟩, by norm_num, ?_⟩
  rintro X Y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · rfl
  · rfl
  · rfl

/-- **Remark 16 (`\label{rem-125}`, `main.tex:392-396`)**:
For any finite field `F` of order $5^3 = 125$ and primitive element `g : F`, the cyclotomic
tournament $CT_{125}$ (`cyclotomicTournament g 2`) is a nearly-doubly-regular tournament
($NDR_{125}$) and has the canonical eigenvalue spectrum of Theorem 2 (with multiplicities
$1, 31, 31, 31, 31$). -/
theorem rem_125_cyclotomicTournament {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 125) {g : F} (hg : IsPrimitiveElement g) :
    IsNearlyDoublyRegularTournament (cyclotomicTournament g 2) ∧
      ((cyclotomicTournament g 2).adjMatrix ℂ).charpoly.roots =
        {canonicalEigenvalue0 125} +
          Multiset.replicate 31 (canonicalEigenvalue1Pos 125) +
          Multiset.replicate 31 (canonicalEigenvalue1Neg 125) +
          Multiset.replicate 31 (canonicalEigenvalue2Pos 125) +
          Multiset.replicate 31 (canonicalEigenvalue2Neg 125) := by
  have hmod : Fintype.card F % 8 = 5 := by rw [hcard]
  have hsq : ∃ s : ℤ, Odd s ∧ (Fintype.card F : ℤ) = s ^ 2 + 4 :=
    ⟨11, ⟨5, by ring⟩, by rw [hcard]; rfl⟩
  refine ⟨(theorem_main1 hmod hg).mpr hsq, ?_⟩
  simpa [hcard] using theorem_main2 hmod hg hsq

/-- **Normality of the Adjacency Matrix of $CT_q$ (`main.tex:332`)**:
For any finite field `F` and connection set `D`, the complex adjacency matrix of
`cyclotomicTournament g l` is normal (`IsStarNormal`). -/
theorem isStarNormal_adjMatrix_cyclotomicTournament {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (g : F) (l : ℕ) :
    IsStarNormal ((cyclotomicTournament g l).adjMatrix ℂ) := by
  classical
  set A := (cyclotomicTournament g l).adjMatrix ℂ
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, Digraph.adjMatrix_conjTranspose]
  ext x y
  simp only [A, Matrix.mul_apply, Digraph.reverse_adj, Digraph.adjMatrix_apply,
    cyclotomicTournament_adj]
  refine Finset.sum_bij (fun z _ ↦ x + y - z) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro z₁ _ z₂ _ hEq
    have : -z₁ = -z₂ := by
      have hsub := congrArg (fun w ↦ w - (x + y)) hEq
      simpa [sub_eq_add_neg, add_assoc] using hsub
    exact neg_inj.mp this
  · intro z _
    exact ⟨x + y - z, mem_univ _, by abel⟩
  · intro z _
    have h1 : x - (x + y - z) = z - y := by abel
    have h2 : y - (x + y - z) = z - x := by abel
    rw [h1, h2]
    split_ifs <;> simp_all

/-- **Section 4 Concluding Remark (2) (`main.tex:404-409`)**:
For $q \ge 5$, the non-Perron canonical eigenvalue moduli of $CT_q$ in Theorem 2 are
$\|\lambda_{2,\pm}\| = \frac{\sqrt{q} + 1}{2}$ and
$\|\lambda_{1,\pm}\| = \frac{\sqrt{q} - 1}{2}$, with
$\|\lambda_{1,\pm}\| < \|\lambda_{2,\pm}\|$ and
$\frac{\sqrt{q + 1}}{2} \le \|\lambda_{2,\pm}\|$. -/
theorem rem_second_eigenvalue_bound {q : ℕ} (hq : 5 ≤ q) :
    ‖canonicalEigenvalue2Pos q‖ = (Real.sqrt (q : ℝ) + 1) / 2 ∧
      ‖canonicalEigenvalue1Pos q‖ = (Real.sqrt (q : ℝ) - 1) / 2 ∧
      ‖canonicalEigenvalue1Pos q‖ < ‖canonicalEigenvalue2Pos q‖ ∧
      Real.sqrt ((q : ℝ) + 1) / 2 ≤ ‖canonicalEigenvalue2Pos q‖ := by
  have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_gt2 : 2 < Real.sqrt (q : ℝ) := by
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
  have hm_pos : 0 ≤ (q : ℝ) - 2 * Real.sqrt (q : ℝ) := by nlinarith
  have hp_pos : 0 ≤ (q : ℝ) + 2 * Real.sqrt (q : ℝ) := by linarith
  have hre2 : (canonicalEigenvalue2Pos q).re = -1 / 2 := by
    simp [canonicalEigenvalue2Pos_def, add_div]
  have him2 :
      (canonicalEigenvalue2Pos q).im = Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) / 2 := by
    simp [canonicalEigenvalue2Pos_def, add_div]
  have hre1 : (canonicalEigenvalue1Pos q).re = -1 / 2 := by
    simp [canonicalEigenvalue1Pos_def, add_div]
  have him1 :
      (canonicalEigenvalue1Pos q).im = Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) / 2 := by
    simp [canonicalEigenvalue1Pos_def, add_div]
  have hnorm2_sq : ‖canonicalEigenvalue2Pos q‖ ^ 2 = ((Real.sqrt (q : ℝ) + 1) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre2, him2]
    have hsq2 : Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) ^ 2 =
        (q : ℝ) + 2 * Real.sqrt (q : ℝ) := Real.sq_sqrt hp_pos
    nlinarith
  have hnorm1_sq : ‖canonicalEigenvalue1Pos q‖ ^ 2 = ((Real.sqrt (q : ℝ) - 1) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre1, him1]
    have hsq1 : Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) ^ 2 =
        (q : ℝ) - 2 * Real.sqrt (q : ℝ) := Real.sq_sqrt hm_pos
    nlinarith
  have hnorm2 : ‖canonicalEigenvalue2Pos q‖ = (Real.sqrt (q : ℝ) + 1) / 2 := by
    have := congrArg Real.sqrt hnorm2_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at this
  have hnorm1 : ‖canonicalEigenvalue1Pos q‖ = (Real.sqrt (q : ℝ) - 1) / 2 := by
    have := congrArg Real.sqrt hnorm1_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at this
  refine ⟨hnorm2, hnorm1, by linarith, ?_⟩
  rw [hnorm2]
  have hle_sq : Real.sqrt ((q : ℝ) + 1) ≤ Real.sqrt (q : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt (q : ℝ) + 1)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  linarith

end Remarks

end Papers.arxiv_2502_12090
