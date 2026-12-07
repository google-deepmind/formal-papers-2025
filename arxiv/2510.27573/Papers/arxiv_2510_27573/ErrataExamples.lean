module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Kowalska, "Sárközy's theorem
   in $\mathbf{F}_2[x]$", arXiv:2510.27573v1, https://arxiv.org/abs/2510.27573v1. Original paper
   copyright (c) 2025 Aleksandra Kowalska, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27573.FourierDefs

import Papers.arxiv_2510_27573.LocalWeights
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample for the Section 9 Proof Step in `arXiv:2510.27573v1`

This module formalizes a compiling counterexample on `(ZMod 2)[X]` documenting the proof-step
discrepancy in `README.md#formalization-notes` for Aleksandra Kowalska, *"Sárközy's theorem
in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573v1`):

- `main_lemma_for_34_step_counterexample` (`main.tex`, Section 9, proof of Lemma 9.1, line 578):
  for $d = x(x+1)(x^2+x+1)$ and $r' = q_1' = 1$,
  $2 \sum_{f \in G_4} 2^{\deg (f, d)} = 126 < 160 = \sum_{f \in G_4} 2^{\deg (f + f^2 r' q_1', d)}$
  (Lemma 9.1 itself holds and is proved via CRT in
  `Papers.arxiv_2510_27573.abs_sum_addCharInf_congr_le` in `CongruenceCharSum.lean`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2510_27573

section SmallPolyHelpers

private theorem zmod2_cases' : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private theorem irreducible_X_add_one : Irreducible (Polynomial.X + (1 : (ZMod 2)[X])) := by
  have h1 : (1 : (ZMod 2)[X]) = Polynomial.C 1 := by simp
  rw [h1]
  exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C (1 : ZMod 2))

private theorem irreducible_x2_x_1 :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + (1 : (ZMod 2)[X])) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [Finset.mem_Icc]
    have hdeg : (Polynomial.X ^ 2 + Polynomial.X + (1 : (ZMod 2)[X])).natDegree = 2 := by
      compute_degree!
    omega
  · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    rcases zmod2_cases' x with rfl | rfl <;> revert hx <;> decide

private noncomputable def poly4 (a b c d : ZMod 2) : (ZMod 2)[X] :=
  Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 +
    Polynomial.C d * Polynomial.X ^ 3

private theorem poly4_eq_of_mem {f : (ZMod 2)[X]} (hf : f ∈ polyDegreeLt 4) :
    f = poly4 (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) := by
  ext n
  have hlt : f.degree < (4 : WithBot ℕ) := mem_polyDegreeLt.mp hf
  simp only [poly4, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rcases Nat.lt_trichotomy n 3 with hn3 | rfl | hn3
  · interval_cases n <;> simp
  · simp
  · have hn4 : 4 ≤ n := by omega
    have hf0 : f.coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (hlt.trans_le (WithBot.coe_le_coe.mpr hn4))
    rw [hf0]
    have h1 : n ≠ 0 := by omega
    have h2 : 1 ≠ n := by omega
    have h3 : n ≠ 2 := by omega
    have h4 : n ≠ 3 := by omega
    simp [h1, h2, h3, h4]

private theorem poly4_inj (v₁ v₂ : Fin 4 → ZMod 2)
    (h : poly4 (v₁ 0) (v₁ 1) (v₁ 2) (v₁ 3) = poly4 (v₂ 0) (v₂ 1) (v₂ 2) (v₂ 3)) :
    v₁ = v₂ := by
  ext i
  fin_cases i
  · exact (by simpa [poly4] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h)
  · exact (by simpa [poly4] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h)
  · exact (by simpa [poly4] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) h)
  · exact (by simpa [poly4] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 3) h)

private theorem poly4_mem {a b c d : ZMod 2} : poly4 a b c d ∈ polyDegreeLt 4 := by
  by_cases h0 : poly4 a b c d = 0
  · rw [h0]; exact zero_mem_polyDegreeLt 4
  · rw [mem_polyDegreeLt_iff_natDegree_lt h0]
    have hle : (poly4 a b c d).natDegree ≤ 3 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        simp only [poly4, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        have h1 : m ≠ 0 := by omega
        have h2 : 1 ≠ m := by omega
        have h3 : m ≠ 2 := by omega
        have h4 : m ≠ 3 := by omega
        simp [h1, h2, h3, h4]
    omega

private theorem polyDegreeLt_four_eq_image :
    polyDegreeLt 4 =
      Finset.univ.image (fun v : Fin 4 → ZMod 2 ↦ poly4 (v 0) (v 1) (v 2) (v 3)) := by
  ext f
  refine ⟨fun hf ↦ Finset.mem_image.mpr ⟨![f.coeff 0, f.coeff 1, f.coeff 2, f.coeff 3],
      Finset.mem_univ _, (poly4_eq_of_mem hf).symm⟩, fun hf ↦ ?_⟩
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hf
  exact poly4_mem

end SmallPolyHelpers

/-! ### Proof Step in Lemma 9.1 (`main.tex` line 578) -/

section MainLemma34Counterexample

private theorem coprime_p1_p2 : IsCoprime (Polynomial.X : (ZMod 2)[X]) (Polynomial.X + 1) :=
  ⟨1, 1, by
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    calc (1 : (ZMod 2)[X]) * Polynomial.X + 1 * (Polynomial.X + 1)
        = (2 : (ZMod 2)[X]) * Polynomial.X + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]⟩

private theorem coprime_p1_p3 :
    IsCoprime (Polynomial.X : (ZMod 2)[X]) (Polynomial.X ^ 2 + Polynomial.X + 1) :=
  ⟨Polynomial.X + 1, 1, by
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    calc (Polynomial.X + 1) * Polynomial.X + 1 * (Polynomial.X ^ 2 + Polynomial.X + 1)
        = (2 : (ZMod 2)[X]) * (Polynomial.X ^ 2 + Polynomial.X) + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]⟩

private theorem coprime_p2_p3 :
    IsCoprime (Polynomial.X + (1 : (ZMod 2)[X])) (Polynomial.X ^ 2 + Polynomial.X + 1) :=
  ⟨Polynomial.X, 1, by
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    calc Polynomial.X * (Polynomial.X + 1) + 1 * (Polynomial.X ^ 2 + Polynomial.X + 1)
        = (2 : (ZMod 2)[X]) * (Polynomial.X ^ 2 + Polynomial.X) + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]⟩

private theorem pow_natDegree_gcd_d_eq (g : (ZMod 2)[X])
    [Decidable (Polynomial.X ∣ g)]
    [Decidable (Polynomial.X + 1 ∣ g)]
    [Decidable (Polynomial.X ^ 2 + Polynomial.X + 1 ∣ g)] :
    let p₁ : (ZMod 2)[X] := Polynomial.X
    let p₂ : (ZMod 2)[X] := Polynomial.X + 1
    let p₃ : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    let d : (ZMod 2)[X] := p₁ * p₂ * p₃
    (2 : ℝ) ^ (EuclideanDomain.gcd g d).natDegree =
      (if p₁ ∣ g then (2 : ℝ) else 1) *
      (if p₂ ∣ g then (2 : ℝ) else 1) *
      (if p₃ ∣ g then (4 : ℝ) else 1) := by
  intro p₁ p₂ p₃ d
  set G := EuclideanDomain.gcd g d
  let d₁ := if p₁ ∣ g then p₁ else 1
  let d₂ := if p₂ ∣ g then p₂ else 1
  let d₃ := if p₃ ∣ g then p₃ else 1
  let e₁ := if p₁ ∣ g then 1 else p₁
  let e₂ := if p₂ ∣ g then 1 else p₂
  let e₃ := if p₃ ∣ g then 1 else p₃
  have hd_eq : (d₁ * d₂ * d₃) * (e₁ * e₂ * e₃) = d := by
    have h1 : d₁ * e₁ = p₁ := by dsimp only [d₁, e₁]; split_ifs <;> ring
    have h2 : d₂ * e₂ = p₂ := by dsimp only [d₂, e₂]; split_ifs <;> ring
    have h3 : d₃ * e₃ = p₃ := by dsimp only [d₃, e₃]; split_ifs <;> ring
    calc (d₁ * d₂ * d₃) * (e₁ * e₂ * e₃) = (d₁ * e₁) * (d₂ * e₂) * (d₃ * e₃) := by ring
      _ = p₁ * p₂ * p₃ := by rw [h1, h2, h3]
  have hdvd1 : d₁ ∣ G := by
    dsimp only [d₁]; split_ifs with h
    · exact EuclideanDomain.dvd_gcd h (dvd_mul_of_dvd_left (dvd_mul_right p₁ p₂) p₃)
    · exact one_dvd G
  have hdvd2 : d₂ ∣ G := by
    dsimp only [d₂]; split_ifs with h
    · exact EuclideanDomain.dvd_gcd h (dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) p₃)
    · exact one_dvd G
  have hdvd3 : d₃ ∣ G := by
    dsimp only [d₃]; split_ifs with h
    · exact EuclideanDomain.dvd_gcd h (dvd_mul_left p₃ (p₁ * p₂))
    · exact one_dvd G
  have hc12 : IsCoprime d₁ d₂ := by
    dsimp only [d₁, d₂]; split_ifs
    · exact coprime_p1_p2
    · exact isCoprime_one_right
    · exact isCoprime_one_left
    · exact isCoprime_one_left
  have hc13 : IsCoprime d₁ d₃ := by
    dsimp only [d₁, d₃]; split_ifs
    · exact coprime_p1_p3
    · exact isCoprime_one_right
    · exact isCoprime_one_left
    · exact isCoprime_one_left
  have hc23 : IsCoprime d₂ d₃ := by
    dsimp only [d₂, d₃]; split_ifs
    · exact coprime_p2_p3
    · exact isCoprime_one_right
    · exact isCoprime_one_left
    · exact isCoprime_one_left
  have hmul_dvd : d₁ * d₂ * d₃ ∣ G :=
    (hc13.mul_left hc23).mul_dvd (hc12.mul_dvd hdvd1 hdvd2) hdvd3
  have he1 : IsCoprime e₁ G := by
    dsimp only [e₁]; split_ifs with h
    · exact isCoprime_one_left
    · exact (isCoprime_of_irreducible_not_dvd Polynomial.irreducible_X
        fun hpG ↦ h (dvd_trans hpG (EuclideanDomain.gcd_dvd_left g d))).symm
  have he2 : IsCoprime e₂ G := by
    dsimp only [e₂]; split_ifs with h
    · exact isCoprime_one_left
    · exact (isCoprime_of_irreducible_not_dvd irreducible_X_add_one
        fun hpG ↦ h (dvd_trans hpG (EuclideanDomain.gcd_dvd_left g d))).symm
  have he3 : IsCoprime e₃ G := by
    dsimp only [e₃]; split_ifs with h
    · exact isCoprime_one_left
    · exact (isCoprime_of_irreducible_not_dvd irreducible_x2_x_1
        fun hpG ↦ h (dvd_trans hpG (EuclideanDomain.gcd_dvd_left g d))).symm
  have hG_dvd : G ∣ d₁ * d₂ * d₃ :=
    (he1.mul_left he2).mul_left he3 |>.symm.dvd_of_dvd_mul_right
      (hd_eq ▸ EuclideanDomain.gcd_dvd_right g d)
  have hG_eq : G = d₁ * d₂ * d₃ := eq_of_associated (associated_of_dvd_dvd hG_dvd hmul_dvd)
  have hd₁0 : d₁ ≠ 0 := by
    dsimp only [d₁]; split_ifs <;> [exact Polynomial.X_ne_zero; exact one_ne_zero]
  have hd₂0 : d₂ ≠ 0 := by
    dsimp only [d₂]; split_ifs
    · exact irreducible_X_add_one.ne_zero
    · exact one_ne_zero
  have hd₃0 : d₃ ≠ 0 := by
    dsimp only [d₃]; split_ifs
    · exact irreducible_x2_x_1.ne_zero
    · exact one_ne_zero
  rw [hG_eq, Polynomial.natDegree_mul (mul_ne_zero hd₁0 hd₂0) hd₃0,
    Polynomial.natDegree_mul hd₁0 hd₂0, pow_add, pow_add]
  have hn1 : (2 : ℝ) ^ d₁.natDegree = if p₁ ∣ g then 2 else 1 := by
    dsimp only [d₁]; split_ifs <;> [simp [p₁]; simp]
  have hn2 : (2 : ℝ) ^ d₂.natDegree = if p₂ ∣ g then 2 else 1 := by
    dsimp only [d₂]; split_ifs
    · have : p₂.natDegree = 1 := by dsimp only [p₂]; compute_degree!
      rw [this]; norm_num
    · simp
  have hn3 : (2 : ℝ) ^ d₃.natDegree = if p₃ ∣ g then 4 else 1 := by
    dsimp only [d₃]; split_ifs
    · have : p₃.natDegree = 2 := by dsimp only [p₃]; compute_degree!
      rw [this]; norm_num
    · simp
  rw [hn1, hn2, hn3]

private theorem dvd_p1_poly4 (a b c d : ZMod 2) :
    Polynomial.X ∣ poly4 a b c d ↔ a = 0 := by
  rw [Polynomial.X_dvd_iff]; simp [poly4]

private theorem dvd_p2_poly4 (a b c d : ZMod 2) :
    Polynomial.X + 1 ∣ poly4 a b c d ↔ a + b + c + d = 0 := by
  have hx1 : Polynomial.X + (1 : (ZMod 2)[X]) = Polynomial.X - Polynomial.C 1 := by
    rw [map_one, sub_eq_add_neg, CharTwo.neg_eq]
  rw [hx1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  simp [poly4]

private theorem dvd_p3_poly4 (a b c d : ZMod 2) :
    Polynomial.X ^ 2 + Polynomial.X + 1 ∣ poly4 a b c d ↔
      a + c + d = 0 ∧ b + c = 0 := by
  have hdiv : poly4 a b c d =
      (Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.C (c + d) + Polynomial.C d * Polynomial.X) +
      (Polynomial.C (a + c + d) + Polynomial.C (b + c) * Polynomial.X) := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    calc poly4 a b c d
        = poly4 a b c d + (2 : (ZMod 2)[X]) *
            (Polynomial.C (c + d) + Polynomial.C (c + d) * Polynomial.X +
              Polynomial.C d * Polynomial.X ^ 2) := by
          rw [h2, zero_mul, add_zero]
      _ = (Polynomial.X ^ 2 + Polynomial.X + 1) *
            (Polynomial.C (c + d) + Polynomial.C d * Polynomial.X) +
            (Polynomial.C (a + c + d) + Polynomial.C (b + c) * Polynomial.X) := by
          dsimp only [poly4]; simp only [map_add]; ring
  set rem := Polynomial.C (a + c + d) + Polynomial.C (b + c) * Polynomial.X
  have hrem_deg : rem.degree < (Polynomial.X ^ 2 + Polynomial.X + (1 : (ZMod 2)[X])).degree := by
    have hd : (Polynomial.X ^ 2 + Polynomial.X + (1 : (ZMod 2)[X])).degree = 2 := by
      rw [Polynomial.degree_eq_natDegree irreducible_x2_x_1.ne_zero]
      have : (Polynomial.X ^ 2 + Polynomial.X + (1 : (ZMod 2)[X])).natDegree = 2 := by
        compute_degree!
      rw [this]; rfl
    rw [hd]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (Polynomial.degree_C_le.trans_lt (by decide))
      ((Polynomial.degree_mul_le _ _).trans_lt
        (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide))))
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hrem_dvd : Polynomial.X ^ 2 + Polynomial.X + 1 ∣ rem := by
      have : rem = poly4 a b c d - (Polynomial.X ^ 2 + Polynomial.X + 1) *
          (Polynomial.C (c + d) + Polynomial.C d * Polynomial.X) := by
        rw [hdiv, add_sub_cancel_left]
      rw [this]; exact dvd_sub h (dvd_mul_right _ _)
    have hrem0 : rem = 0 := by
      by_contra hne
      exact not_lt_of_ge (Polynomial.degree_le_of_dvd hrem_dvd hne) hrem_deg
    have hc0 : a + c + d = 0 := by
      simpa [rem] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hrem0
    have hc1 : b + c = 0 := by
      simpa [rem] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hrem0
    exact ⟨hc0, hc1⟩
  · rw [hdiv]
    dsimp only [rem]
    rw [h1, h2, map_zero, zero_mul, add_zero, add_zero]
    exact dvd_mul_right _ _

private theorem dvd_p1_add_sq (f : (ZMod 2)[X]) : Polynomial.X ∣ f + f ^ 2 := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_add,
    Polynomial.eval_pow]
  rcases zmod2_cases' (f.eval 0) with h | h <;> rw [h] <;> decide

private theorem dvd_p2_add_sq (f : (ZMod 2)[X]) : Polynomial.X + 1 ∣ f + f ^ 2 := by
  have hx1 : Polynomial.X + (1 : (ZMod 2)[X]) = Polynomial.X - Polynomial.C 1 := by
    rw [map_one, sub_eq_add_neg, CharTwo.neg_eq]
  rw [hx1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add,
    Polynomial.eval_pow]
  rcases zmod2_cases' (f.eval 1) with h | h <;> rw [h] <;> decide

private theorem dvd_p3_add_sq_poly4 (a b c d : ZMod 2) :
    Polynomial.X ^ 2 + Polynomial.X + 1 ∣ poly4 a b c d + (poly4 a b c d) ^ 2 ↔
      b + c = 0 := by
  have hfac : poly4 a b c d + (poly4 a b c d) ^ 2 = poly4 a b c d * (poly4 a b c d + 1) := by ring
  have hadd1 : poly4 a b c d + 1 = poly4 (a + 1) b c d := by
    dsimp only [poly4]; simp only [map_add, map_one]; ring
  rw [hfac, irreducible_x2_x_1.prime.dvd_mul, hadd1, dvd_p3_poly4, dvd_p3_poly4]
  rcases zmod2_cases' a with rfl | rfl <;>
    rcases zmod2_cases' b with rfl | rfl <;>
    rcases zmod2_cases' c with rfl | rfl <;>
    rcases zmod2_cases' d with rfl | rfl <;>
    decide

/-- Counterexample to the proof step in Lemma 9.1
(`main.tex`, line 578): for the squarefree polynomial
$d = x(x+1)(x^2+x+1)$ and $r' = q_1' = 1$,
$2 \sum_{f \in G_4} 2^{\deg (f, d)} = 126 < 160 =
\sum_{f \in G_4} 2^{\deg (f + f^2 r' q_1', d)}$. -/
theorem main_lemma_for_34_step_counterexample :
    (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) : (ZMod 2)[X]) ≠ 0 ∧
      Squarefree
        (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) : (ZMod 2)[X]) ∧
      2 * ∑ f ∈ polyDegreeLt
            (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) :
              (ZMod 2)[X]).natDegree,
          (2 : ℝ) ^ (EuclideanDomain.gcd f
            (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1))).natDegree =
        126 ∧
      ∑ f ∈ polyDegreeLt
            (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) :
              (ZMod 2)[X]).natDegree,
          (2 : ℝ) ^ (EuclideanDomain.gcd (f + f ^ 2 * 1 * 1)
            (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1))).natDegree =
        160 ∧
      2 * ∑ f ∈ polyDegreeLt
            (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) :
              (ZMod 2)[X]).natDegree,
          (2 : ℝ) ^ (EuclideanDomain.gcd f
            (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1))).natDegree <
        ∑ f ∈ polyDegreeLt
            (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) :
              (ZMod 2)[X]).natDegree,
          (2 : ℝ) ^ (EuclideanDomain.gcd (f + f ^ 2 * 1 * 1)
            (Polynomial.X * (Polynomial.X + 1) *
              (Polynomial.X ^ 2 + Polynomial.X + 1))).natDegree := by
  classical
  let d : (ZMod 2)[X] := Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1)
  let r' : (ZMod 2)[X] := 1
  let q₁' : (ZMod 2)[X] := 1
  change d ≠ 0 ∧ Squarefree d ∧
    2 * ∑ f ∈ polyDegreeLt d.natDegree,
        (2 : ℝ) ^ (EuclideanDomain.gcd f d).natDegree = 126 ∧
    ∑ f ∈ polyDegreeLt d.natDegree,
        (2 : ℝ) ^ (EuclideanDomain.gcd (f + f ^ 2 * r' * q₁') d).natDegree = 160 ∧
    2 * ∑ f ∈ polyDegreeLt d.natDegree,
        (2 : ℝ) ^ (EuclideanDomain.gcd f d).natDegree <
      ∑ f ∈ polyDegreeLt d.natDegree,
        (2 : ℝ) ^ (EuclideanDomain.gcd (f + f ^ 2 * r' * q₁') d).natDegree
  have hd_ne : d ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero irreducible_X_add_one.ne_zero)
      irreducible_x2_x_1.ne_zero
  have hd_sq : Squarefree d := by
    have h12 : Squarefree (Polynomial.X * (Polynomial.X + 1)) :=
      (squarefree_mul_iff_of_isCoprime Polynomial.X_ne_zero irreducible_X_add_one.ne_zero
        coprime_p1_p2).mpr ⟨Polynomial.irreducible_X.squarefree, irreducible_X_add_one.squarefree⟩
    exact (squarefree_mul_iff_of_isCoprime
      (mul_ne_zero Polynomial.X_ne_zero irreducible_X_add_one.ne_zero)
      irreducible_x2_x_1.ne_zero (coprime_p1_p3.mul_left coprime_p2_p3)).mpr
      ⟨h12, irreducible_x2_x_1.squarefree⟩
  have hd_deg : d.natDegree = 4 := by
    dsimp only [d]
    have hx1_deg : (Polynomial.X + (1 : (ZMod 2)[X])).natDegree = 1 := by compute_degree!
    have hx2_deg : (Polynomial.X ^ 2 + Polynomial.X + (1 : (ZMod 2)[X])).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.natDegree_mul
        (mul_ne_zero Polynomial.X_ne_zero irreducible_X_add_one.ne_zero)
        irreducible_x2_x_1.ne_zero,
      Polynomial.natDegree_mul Polynomial.X_ne_zero irreducible_X_add_one.ne_zero,
      Polynomial.natDegree_X, hx1_deg, hx2_deg]
  let e : (Fin 4 → ZMod 2) ≃ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
    { toFun := fun v ↦ (v 0, v 1, v 2, v 3)
      invFun := fun x ↦ ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, e⟩ ↦ rfl }
  have hsum_eq : ∀ F : (ZMod 2)[X] → ℝ,
      ∑ f ∈ polyDegreeLt 4, F f =
        ∑ x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2, F (poly4 x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    intro F
    rw [polyDegreeLt_four_eq_image,
      Finset.sum_image (fun v₁ _ v₂ _ h ↦ poly4_inj v₁ v₂ h)]
    exact Fintype.sum_equiv e
      (fun v ↦ F (poly4 (v 0) (v 1) (v 2) (v 3)))
      (fun x ↦ F (poly4 x.1 x.2.1 x.2.2.1 x.2.2.2)) fun _ ↦ rfl
  have hzmod2_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum1 : ∑ f ∈ polyDegreeLt d.natDegree,
      (2 : ℝ) ^ (EuclideanDomain.gcd f d).natDegree = 63 := by
    rw [hd_deg]
    dsimp only [d]
    simp_rw [pow_natDegree_gcd_d_eq, hsum_eq, dvd_p1_poly4, dvd_p2_poly4, dvd_p3_poly4]
    simp_rw [Fintype.sum_prod_type]
    simp only [hzmod2_univ, Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton]
    norm_num
    have hz2 : (2 : ZMod 2) = 0 := by decide
    have hz3 : (3 : ZMod 2) = 1 := by decide
    have hz4 : (4 : ZMod 2) = 0 := by decide
    simp only [hz2, hz3, hz4]
    norm_num
  have hsum2 : ∑ f ∈ polyDegreeLt d.natDegree,
      (2 : ℝ) ^ (EuclideanDomain.gcd (f + f ^ 2 * r' * q₁') d).natDegree = 160 := by
    have hrq : ∀ f : (ZMod 2)[X], f + f ^ 2 * r' * q₁' = f + f ^ 2 := fun f ↦ by
      dsimp only [r', q₁']; ring
    simp_rw [hrq]
    rw [hd_deg]
    dsimp only [d]
    simp_rw [pow_natDegree_gcd_d_eq, dvd_p1_add_sq, dvd_p2_add_sq, ite_true, hsum_eq,
      dvd_p3_add_sq_poly4]
    simp_rw [Fintype.sum_prod_type]
    simp only [hzmod2_univ, Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton]
    norm_num
    have hz2 : (2 : ZMod 2) = 0 := by decide
    simp only [hz2]
    norm_num
  refine ⟨hd_ne, hd_sq, by rw [hsum1]; norm_num, hsum2, by rw [hsum1, hsum2]; norm_num⟩

end MainLemma34Counterexample

end Papers.arxiv_2510_27573
