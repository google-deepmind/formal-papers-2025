/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SymmetrizedBidisc
public import PaperLib.Analysis.OperatorDilation.PolydiscModel

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Elementary Symmetric Functions and Symmetrized Polydiscs

Formalizes the elementary symmetric functions `elemSym1`--`elemSym3`, the symmetrized tridisc
`symmetrizedTridisc`, and the Costara and Gorai--Sarkar parametrizations relative to
`Complex.symmetrizedBidisc` from Section 10 (`example.tex`) of
Agler--Evans--Lykova--Young, *Boundary behavior of functions in the Schur-Agler class of the
polydisc* (`arXiv:2508.13742v2`).

## Source correspondence

* `\label{symmetrixfunctions}`, `\label{eqnforgidentities}`: `elemSym1`--`elemSym3`,
  `symmetrizedTridisc`, `mem_symmetrizedBidisc_of_eq`, `mem_symmetrizedTridisc_of_eq`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology OperatorDilation

namespace Papers.arxiv_2508_13742

/-! ### Section 1: Elementary Symmetric Functions and Symmetrized Polydiscs -/

/-- Degree-`1` elementary symmetric polynomial `z 0 + z 1 + z 2`. -/
def elemSym1 (z : Fin 3 → ℂ) : ℂ := z 0 + z 1 + z 2
/-- Definitional formula for `elemSym1`. -/
theorem elemSym1_def (z : Fin 3 → ℂ) : elemSym1 z = z 0 + z 1 + z 2 := by rw [elemSym1]
/-- Evaluation formula for `elemSym1`. -/
theorem elemSym1_apply (z : Fin 3 → ℂ) :
    elemSym1 z = z 0 + z 1 + z 2 := by rw [elemSym1]

/-- Degree-`2` elementary symmetric polynomial. -/
def elemSym2 (z : Fin 3 → ℂ) : ℂ := z 1 * z 2 + z 2 * z 0 + z 0 * z 1
/-- Definitional formula for `elemSym2`. -/
theorem elemSym2_def (z : Fin 3 → ℂ) :
    elemSym2 z = z 1 * z 2 + z 2 * z 0 + z 0 * z 1 := by rw [elemSym2]
/-- Evaluation formula for `elemSym2`. -/
theorem elemSym2_apply (z : Fin 3 → ℂ) :
    elemSym2 z = z 1 * z 2 + z 2 * z 0 + z 0 * z 1 := by rw [elemSym2]

/-- Degree-`3` elementary symmetric polynomial `z 0 * z 1 * z 2`. -/
def elemSym3 (z : Fin 3 → ℂ) : ℂ := z 0 * z 1 * z 2
/-- Definitional formula for `elemSym3`. -/
theorem elemSym3_def (z : Fin 3 → ℂ) : elemSym3 z = z 0 * z 1 * z 2 := by rw [elemSym3]
/-- Evaluation formula for `elemSym3`. -/
theorem elemSym3_apply (z : Fin 3 → ℂ) :
    elemSym3 z = z 0 * z 1 * z 2 := by rw [elemSym3]

/-- The **symmetrized tridisc** `𝔾₃ = {(e₁(z), e₂(z), e₃(z)) : z ∈ polydisc 3}`. -/
def symmetrizedTridisc : Set (ℂ × ℂ × ℂ) :=
  {s | ∃ z : Fin 3 → ℂ, z ∈ polydisc 3 ∧ s = (elemSym1 z, elemSym2 z, elemSym3 z)}
/-- Definitional formula for `symmetrizedTridisc`. -/
theorem symmetrizedTridisc_def :
    symmetrizedTridisc =
      {s | ∃ z : Fin 3 → ℂ, z ∈ polydisc 3 ∧ s = (elemSym1 z, elemSym2 z, elemSym3 z)} := by
  rw [symmetrizedTridisc]
/-- Membership characterization for `symmetrizedTridisc`. -/
theorem mem_symmetrizedTridisc {s : ℂ × ℂ × ℂ} :
    s ∈ symmetrizedTridisc ↔
      ∃ z : Fin 3 → ℂ, z ∈ polydisc 3 ∧ s = (elemSym1 z, elemSym2 z, elemSym3 z) := by
  rw [symmetrizedTridisc]; rfl

private lemma norm_mobius_num_ge_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : 1 ≤ ‖z‖) :
    ‖1 - star a * z‖ ≤ ‖z - a‖ := by
  have hsq : ‖z - a‖ ^ 2 - ‖1 - star a * z‖ ^ 2 = (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im]; ring
  have hnn : 0 ≤ (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma degree_C_mul_X_pow_lt (c : ℂ) {k n : ℕ} (hk : k < n) :
    (Polynomial.C c * Polynomial.X ^ k : Polynomial ℂ).degree < (n : WithBot ℕ) :=
  (Polynomial.degree_mul_le _ _).trans_lt <|
    (add_le_add Polynomial.degree_C_le (le_of_eq (Polynomial.degree_X_pow k))).trans_lt <| by
      rw [zero_add]; exact_mod_cast hk

private lemma degree_X_pow_add_pos {n : ℕ} (hn : 0 < n) {q : Polynomial ℂ}
    (hq : q.degree < (n : WithBot ℕ)) : 0 < (Polynomial.X ^ n + q).degree := by
  rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.degree_X_pow]; exact_mod_cast hn

private lemma exists_two_roots_of_monic_quad (c₁ c₀ : ℂ) :
    ∃ r₀ r₁ : ℂ, ∀ z : ℂ, z ^ 2 - c₁ * z + c₀ = (z - r₀) * (z - r₁) := by
  let q : Polynomial ℂ := -(Polynomial.C c₁ * Polynomial.X ^ 1) + Polynomial.C c₀ * Polynomial.X ^ 0
  have hq : q.degree < ((2 : ℕ) : WithBot ℕ) := (Polynomial.degree_add_le _ _).trans_lt <| max_lt
    (by simpa only [Polynomial.degree_neg] using degree_C_mul_X_pow_lt c₁ (by decide : 1 < 2))
    (degree_C_mul_X_pow_lt c₀ (by decide : 0 < 2))
  obtain ⟨r₀, hr₀⟩ := Complex.exists_root (degree_X_pow_add_pos (by decide : 0 < 2) hq)
  have hr₀_eval : r₀ ^ 2 - c₁ * r₀ + c₀ = 0 := by
    simpa [q, Polynomial.IsRoot, sub_eq_add_neg, add_assoc] using hr₀
  exact ⟨r₀, c₁ - r₀, fun z ↦ by linear_combination hr₀_eval⟩

private lemma exists_three_roots_of_monic_cubic (s₁ s₂ s₃ : ℂ) :
    ∃ r₀ r₁ r₂ : ℂ, ∀ z : ℂ,
      z ^ 3 - s₁ * z ^ 2 + s₂ * z - s₃ = (z - r₀) * (z - r₁) * (z - r₂) := by
  let q : Polynomial ℂ := -(Polynomial.C s₁ * Polynomial.X ^ 2) +
    (Polynomial.C s₂ * Polynomial.X ^ 1 + -(Polynomial.C s₃ * Polynomial.X ^ 0))
  have hq : q.degree < ((3 : ℕ) : WithBot ℕ) := (Polynomial.degree_add_le _ _).trans_lt <| max_lt
    (by simpa only [Polynomial.degree_neg] using degree_C_mul_X_pow_lt s₁ (by decide : 2 < 3))
    ((Polynomial.degree_add_le _ _).trans_lt <| max_lt
      (degree_C_mul_X_pow_lt s₂ (by decide : 1 < 3))
      (by simpa only [Polynomial.degree_neg] using degree_C_mul_X_pow_lt s₃ (by decide : 0 < 3)))
  obtain ⟨r₀, hr₀⟩ := Complex.exists_root (degree_X_pow_add_pos (by decide : 0 < 3) hq)
  have hr₀_eval : r₀ ^ 3 - s₁ * r₀ ^ 2 + s₂ * r₀ - s₃ = 0 := by
    simpa [q, Polynomial.IsRoot, sub_eq_add_neg, add_assoc] using hr₀
  obtain ⟨r₁, r₂, hquad⟩ := exists_two_roots_of_monic_quad (s₁ - r₀) (r₀ ^ 2 - s₁ * r₀ + s₂)
  exact ⟨r₀, r₁, r₂, fun z ↦ by linear_combination hr₀_eval + (z - r₀) * hquad z⟩

/-- **Costara parametrization of `𝔾`** (`example.tex:78`): if `z₂, β ∈ ball 0 1` and
`z₁ = β + star β * z₂`, then `(z₁, z₂) ∈ Complex.symmetrizedBidisc`. -/
theorem mem_symmetrizedBidisc_of_eq {z₁ z₂ β : ℂ} (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hβ : β ∈ ball (0 : ℂ) 1) (hz₁ : z₁ = β + star β * z₂) :
    (z₁, z₂) ∈ Complex.symmetrizedBidisc := by
  rw [mem_ball_zero_iff] at hz₂ hβ
  rw [Complex.mem_symmetrizedBidisc_iff]
  have h1 : 0 < 1 - ‖z₂‖ ^ 2 := by nlinarith [norm_nonneg z₂]
  have hid : z₁ - starRingEnd ℂ z₁ * z₂ = β * ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ z₂ * z₂ = ((‖z₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [hz₁, RCLike.star_def, map_add, map_mul, Complex.conj_conj, Complex.ofReal_sub,
      Complex.ofReal_one]
    linear_combination -β * hconj
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le]
  exact mul_lt_of_lt_one_left h1 hβ

/-- **Costara / Gorai--Sarkar parametrization of `𝔾₃`** (`\label{eqnforgidentities}`,
`example.tex:74-77`): if `s₃ ∈ ball 0 1`, `(z₁, z₂) ∈ Complex.symmetrizedBidisc`,
`s₁ = z₁ + star z₂ * s₃`, and `s₂ = z₂ + star z₁ * s₃`, then
`(s₁, s₂, s₃) ∈ symmetrizedTridisc`. -/
theorem mem_symmetrizedTridisc_of_eq {s₁ s₂ s₃ z₁ z₂ : ℂ} (hs₃ : s₃ ∈ ball (0 : ℂ) 1)
    (hz : (z₁, z₂) ∈ Complex.symmetrizedBidisc) (hs₁ : s₁ = z₁ + star z₂ * s₃)
    (hs₂ : s₂ = z₂ + star z₁ * s₃) : (s₁, s₂, s₃) ∈ symmetrizedTridisc := by
  rw [Complex.symmetrizedBidisc_def] at hz
  rcases hz with ⟨⟨u₀, u₁⟩, ⟨hu₀, hu₁⟩, hpair⟩
  rw [Complex.symmetrizationMap_apply] at hpair
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  rw [mem_ball_zero_iff] at hs₃ hu₀ hu₁
  obtain ⟨r₀, r₁, r₂, hfac⟩ := exists_three_roots_of_monic_cubic s₁ s₂ s₃
  have hroot_lt (w : ℂ) (hw : w ^ 3 - s₁ * w ^ 2 + s₂ * w - s₃ = 0) : ‖w‖ < 1 := by
    by_contra hge
    have hw1 : 1 ≤ ‖w‖ := not_lt.mp hge
    have hid : w ^ 3 - s₁ * w ^ 2 + s₂ * w - s₃ =
        w * ((w - u₀) * (w - u₁)) - s₃ * ((1 - star u₀ * w) * (1 - star u₁ * w)) := by
      rw [hs₁, hs₂, star_add, star_mul']; ring
    have hnorm_eq : ‖w‖ * (‖w - u₀‖ * ‖w - u₁‖) =
        ‖s₃‖ * (‖1 - star u₀ * w‖ * ‖1 - star u₁ * w‖) := by
      have h := congrArg norm (sub_eq_zero.mp (hid ▸ hw))
      rwa [norm_mul, norm_mul, norm_mul, norm_mul] at h
    have hp0 : 0 < ‖w - u₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ not_lt_of_ge (h ▸ hw1) hu₀)
    have hp1 : 0 < ‖w - u₁‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ not_lt_of_ge (h ▸ hw1) hu₁)
    have hprod_le := mul_le_mul (norm_mobius_num_ge_den hu₀ hw1) (norm_mobius_num_ge_den hu₁ hw1)
      (norm_nonneg _) hp0.le
    have hlt1 := (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hs₃ (mul_pos hp0 hp1))
    linarith [mul_le_mul_of_nonneg_right hw1 (mul_pos hp0 hp1).le]
  refine ⟨![r₀, r₁, r₂],
    mem_polydisc.mpr fun j ↦ by fin_cases j <;> exact hroot_lt _ (by rw [hfac]; simp), ?_⟩
  have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1)
  have he₃ : r₀ * r₁ * r₂ = s₃ := by linear_combination h0
  have he₂ : r₁ * r₂ + r₂ * r₀ + r₀ * r₁ = s₂ := by linear_combination (norm := ring) (hm1 - h1) / 2
  have he₁ : r₀ + r₁ + r₂ = s₁ := by linear_combination (norm := ring) (h1 + hm1) / 2 - h0
  simp [elemSym1, elemSym2, elemSym3, he₁, he₂, he₃]

end Papers.arxiv_2508_13742
