module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06013.BirationalMap
public import Papers.arxiv_2503_06013.WeylGroupA5
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fundamental Relations and Translations of $\widetilde{W}((A_2 + A_1)^{(1)})$

This module formalizes the fundamental Coxeter, braid, and diagram relations
(Equations (3.27a)–(3.27b)) and the commuting translations $T_1 = r w_0$ and $T_2 = s_0 s_1 \pi^2$
(Equations (3.28)–(3.29b)) of the extended affine Weyl group
$\widetilde{W}((A_2 + A_1)^{(1)})$ from Section 3.2 of Nobutaka
Nakazono's paper (`arXiv:2503.06013v4`). All results are proved unconditionally under standard
Lean axioms.

## Main declarations

- `s₀A5_sq`, `s₁A5_sq`, `s₂A5_sq`, `πA5_cube`, `πA5_s₀A5`, `πA5_s₁A5`, `πA5_s₂A5`,
  `s₀A5_s₁A5_cube`, `s₁A5_s₂A5_cube`, `s₂A5_s₀A5_cube`: defining relations (3.27a) of
  $\widetilde{W}(A_2^{(1)}) = \langle s_0, s_1, s_2 \rangle \rtimes \langle \pi \rangle$.
- `w₀A5_sq`, `w₁A5_sq`, `rA5_sq`, `rA5_w₀A5`, `w₀A5_w₁A5_zpow_ne_refl`: defining relations
  (3.27b) of $\widetilde{W}(A_1^{(1)}) = \langle w_0, w_1 \rangle \rtimes \langle r \rangle$.
- `s₀A5_comm_rA5`, `s₁A5_comm_rA5`, `s₂A5_comm_rA5`, `πA5_comm_rA5`, `s₀A5_comm_w₀A5`,
  `s₁A5_comm_w₀A5`, `s₂A5_comm_w₀A5`, `πA5_comm_w₀A5`, `s₀A5_comm_w₁A5`, `s₁A5_comm_w₁A5`,
  `s₂A5_comm_w₁A5`, `πA5_comm_w₁A5`: mutual commutativity of the two factors.
- `T₁A5`, `T₂A5` (with `T₁A5_def`, `T₂A5_def`), `T₁A5_comm_T₂A5`: commuting translations
  $T_1 = r w_0$ and $T_2 = s_0 s_1 \pi^2$, together with parameter actions (`T₁A5_a₀`, `T₁A5_a₁`,
  `T₁A5_a₂`, `T₁A5_q`, `T₁A5_c`, `T₂A5_a₀`, `T₂A5_a₁`, `T₂A5_a₂`, `T₂A5_c`, `T₂A5_q`).

## Source correspondence

- `\label{subsection:proof_A5}` (Equations (3.27a)–(3.29b)): `s₀A5_sq`, `s₁A5_sq`, `s₂A5_sq`,
  `πA5_cube`, `πA5_s₀A5`, `πA5_s₁A5`, `πA5_s₂A5`, `s₀A5_s₁A5_cube`, `s₁A5_s₂A5_cube`,
  `s₂A5_s₀A5_cube`, `w₀A5_sq`, `w₁A5_sq`, `rA5_sq`, `rA5_w₀A5`, `w₀A5_w₁A5_zpow_ne_refl`,
  `T₁A5`, `T₁A5_def`, `T₂A5`, `T₂A5_def`, `T₁A5_comm_T₂A5`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06013

section RelationsA5

private def ptA5 : Fin 6 → ℂ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 11 | ⟨5, _⟩ => 13

private def poly6 (P : PolyRing 6) : RatFuncA5 := algebraMap (PolyRing 6) RatFuncA5 P

@[simp] private lemma poly6_X (i : Fin 6) : poly6 (MvPolynomial.X i) = gen i := by
  rw [poly6, gen_def]
@[simp] private lemma poly6_one : poly6 1 = 1 := map_one _
@[simp] private lemma poly6_add (P Q : PolyRing 6) :
    poly6 (P + Q) = poly6 P + poly6 Q := map_add _ P Q
@[simp] private lemma poly6_sub (P Q : PolyRing 6) :
    poly6 (P - Q) = poly6 P - poly6 Q := map_sub _ P Q
@[simp] private lemma poly6_mul (P Q : PolyRing 6) :
    poly6 (P * Q) = poly6 P * poly6 Q := map_mul _ P Q
@[simp] private lemma poly6_pow (P : PolyRing 6) (n : ℕ) :
    poly6 (P ^ n) = poly6 P ^ n := map_pow _ P n

private lemma gen0_A5 : (gen 0 : RatFuncA5) = a₀A5 := a₀A5_def.symm
private lemma gen1_A5 : (gen 1 : RatFuncA5) = a₁A5 := a₁A5_def.symm
private lemma gen2_A5 : (gen 2 : RatFuncA5) = cA5 := cA5_def.symm
private lemma gen3_A5 : (gen 3 : RatFuncA5) = qA5 := qA5_def.symm
private lemma gen4_A5 : (gen 4 : RatFuncA5) = f₀A5 := f₀A5_def.symm
private lemma gen5_A5 : (gen 5 : RatFuncA5) = f₁A5 := f₁A5_def.symm

private lemma rat6_ne_zero {P : PolyRing 6} (h : MvPolynomial.eval ptA5 P ≠ 0) : poly6 P ≠ 0 :=
  rat_ne_zero_of_eval ptA5 h

private lemma poly_1_add_a₀f₀_ne_zero : (1 : RatFuncA5) + a₀A5 * f₀A5 ≠ 0 := by
  have h := rat6_ne_zero (P := 1 + MvPolynomial.X 0 * MvPolynomial.X 4)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen4_A5] using h

private lemma poly_a₀_add_f₀_ne_zero : a₀A5 + f₀A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 + MvPolynomial.X 4)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen4_A5] using h

private lemma poly_1_add_a₁f₁_ne_zero : (1 : RatFuncA5) + a₁A5 * f₁A5 ≠ 0 := by
  have h := rat6_ne_zero (P := 1 + MvPolynomial.X 1 * MvPolynomial.X 5)
    (by simp [ptA5]; norm_num)
  simpa [gen1_A5, gen5_A5] using h

private lemma poly_a₁_add_f₁_ne_zero : a₁A5 + f₁A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 1 + MvPolynomial.X 5)
    (by simp [ptA5]; norm_num)
  simpa [gen1_A5, gen5_A5] using h

private lemma poly_cycA_ne_zero : a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_cycC_ne_zero :
    f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 *
    MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 *
    MvPolynomial.X 5) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

private lemma poly_s0s1_num_ne_zero :
    1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5) ≠ 0 := by
  have h := rat6_ne_zero (P := 1 + MvPolynomial.X 0 * MvPolynomial.X 4 +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 5 * (MvPolynomial.X 0 + MvPolynomial.X 4))
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_s0s1_den_ne_zero :
    a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5) ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 1 *
    (1 + MvPolynomial.X 0 * MvPolynomial.X 4) +
    MvPolynomial.X 5 * (MvPolynomial.X 0 + MvPolynomial.X 4))
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_s1s0_den_ne_zero :
    a₁A5 + f₁A5 + a₀A5 * a₁A5 * f₀A5 + a₀A5 * a₁A5 ^ 2 * f₀A5 * f₁A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 1 + MvPolynomial.X 5 +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 +
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 * MvPolynomial.X 5)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_cycF_ne_zero : a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 *
    MvPolynomial.X 5 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

/-- Coxeter relation $s_0^2 = 1$ (Equation (3.27a)). -/
theorem s₀A5_sq : compAut s₀A5 s₀A5 = RingEquiv.refl RatFuncA5 := by
  have h04' : f₀A5 + a₀A5 ≠ 0 := by convert poly_a₀_add_f₀_ne_zero using 1; ring
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₀A5 fixesC_s₀A5) (fixesC_refl 6) ?_
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5]
  · field_simp [a₀A5_ne_zero]
  · field_simp [a₀A5_ne_zero, poly_1_add_a₀f₀_ne_zero, poly_a₀_add_f₀_ne_zero, h04']

/-- Coxeter relation $s_1^2 = 1$ (Equation (3.27a)). -/
theorem s₁A5_sq : compAut s₁A5 s₁A5 = RingEquiv.refl RatFuncA5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₁A5 fixesC_s₁A5) (fixesC_refl 6) ?_
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5]
  · field_simp [a₁A5_ne_zero]
  · field_simp [a₁A5_ne_zero, poly_1_add_a₁f₁_ne_zero, poly_a₁_add_f₁_ne_zero]

/-- Diagram automorphism relation $\pi^3 = 1$ (Equation (3.27a)). -/
theorem πA5_cube : compAut πA5 (compAut πA5 πA5) = RingEquiv.refl RatFuncA5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_πA5 (fixesC_comp fixesC_πA5 fixesC_πA5)) (fixesC_refl 6) ?_
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5]

/-- Coxeter relation $s_2^2 = 1$ (Equation (3.27a)). -/
theorem s₂A5_sq : compAut s₂A5 s₂A5 = RingEquiv.refl RatFuncA5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hπ3 : ∀ y, πA5 (πA5 (πA5 y)) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun πA5_cube y
  have hs1 : ∀ y, s₁A5 (s₁A5 y) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun s₁A5_sq y
  rw [s₂A5_def]; simp only [compAut_apply, RingEquiv.refl_apply, hπ3, hs1]

/-- Diagram automorphism relation $\pi s_0 = s_1 \pi$ (Equation (3.27a)). -/
theorem πA5_s₀A5 : compAut πA5 s₀A5 = compAut s₁A5 πA5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_πA5 fixesC_s₀A5) (fixesC_comp fixesC_s₁A5 fixesC_πA5) ?_
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5]

/-- Diagram automorphism relation $\pi s_1 = s_2 \pi$ (Equation (3.27a)). -/
theorem πA5_s₁A5 : compAut πA5 s₁A5 = compAut s₂A5 πA5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hπ3 : ∀ y, πA5 (πA5 (πA5 y)) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun πA5_cube y
  rw [s₂A5_def]; simp only [compAut_apply, hπ3]

/-- Diagram automorphism relation $\pi s_2 = s_0 \pi$ (Equation (3.27a)). -/
theorem πA5_s₂A5 : compAut πA5 s₂A5 = compAut s₀A5 πA5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hπ3 : ∀ y, πA5 (πA5 (πA5 y)) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun πA5_cube y
  have h10 : ∀ y, s₁A5 (πA5 y) = πA5 (s₀A5 y) := fun y ↦ by
    simpa only [compAut_apply] using (DFunLike.congr_fun πA5_s₀A5 y).symm
  have h2 : ∀ y, s₀A5 (πA5 (πA5 y)) = πA5 (πA5 (s₁A5 y)) := fun y ↦ by
    calc s₀A5 (πA5 (πA5 y)) = πA5 (πA5 (πA5 (s₀A5 (πA5 (πA5 y))))) := (hπ3 _).symm
      _ = πA5 (πA5 (s₁A5 (πA5 (πA5 (πA5 y))))) := by rw [← h10 (πA5 (πA5 y))]
      _ = πA5 (πA5 (s₁A5 y)) := by rw [hπ3]
  rw [s₂A5_def]; simp only [compAut_apply]; rw [← h2 (πA5 (πA5 x)), hπ3]

private lemma s₀s₁_a₀ : s₀A5 (s₁A5 a₀A5) = a₁A5 := by simp; field_simp [a₀A5_ne_zero]
private lemma s₀s₁_a₁ : s₀A5 (s₁A5 a₁A5) = a₀A5⁻¹ * a₁A5⁻¹ := by simp
private lemma s₀s₁_f₁ : s₀A5 (s₁A5 f₁A5) = f₁A5 * (a₀A5 + f₀A5) / (1 + a₀A5 * f₀A5) := by simp
private lemma s₀s₁_f₀ :
    s₀A5 (s₁A5 f₀A5) =
      f₀A5 * (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5)) /
        (a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5)) := by
  have h10' : 1 + f₀A5 * a₀A5 ≠ 0 := by convert poly_1_add_a₀f₀_ne_zero using 1; ring
  have hs0d : a₁A5 * a₀A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5) ≠ 0 := by
    convert poly_s0s1_den_ne_zero using 1; ring
  simp only [s₁A5_f₀, map_div₀, map_mul, map_add, map_one, s₀A5_f₀, s₀A5_a₁, s₀A5_f₁]
  field_simp [a₀A5_ne_zero, poly_1_add_a₀f₀_ne_zero, h10', poly_s0s1_den_ne_zero, hs0d]

/-- Braid relation $(s_0 s_1)^3 = 1$ (Equation (3.27a)). -/
theorem s₀A5_s₁A5_cube :
    compAut (compAut s₀A5 s₁A5) (compAut (compAut s₀A5 s₁A5) (compAut s₀A5 s₁A5)) =
      RingEquiv.refl RatFuncA5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp (fixesC_comp fixesC_s₀A5 fixesC_s₁A5)
      (fixesC_comp (fixesC_comp fixesC_s₀A5 fixesC_s₁A5)
        (fixesC_comp fixesC_s₀A5 fixesC_s₁A5))) (fixesC_refl 6) ?_
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A5]; field_simp [a₀A5_ne_zero, a₁A5_ne_zero]
  · simp [compAut_apply, gen1_A5]; field_simp [a₀A5_ne_zero, a₁A5_ne_zero]
  · simp [compAut_apply, gen2_A5]
  · simp [compAut_apply, gen3_A5]
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA5) = f₀A5 from gen4_A5]
    set N₁ : RatFuncA5 := 1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5)
    set D₁ : RatFuncA5 := a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5)
    have hN1_ne : N₁ ≠ 0 := poly_s0s1_num_ne_zero
    have hD1_ne : D₁ ≠ 0 := poly_s0s1_den_ne_zero
    have hs12 : ∀ y, s₁A5 (s₁A5 y) = y := fun y ↦ by
      simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun s₁A5_sq y
    have hf0_step : s₀A5 (s₁A5 f₀A5) = f₀A5 * N₁ / D₁ := s₀s₁_f₀
    have hN1 : s₀A5 (s₁A5 N₁) = (a₀A5 + f₀A5) * (1 + a₁A5 * f₁A5) / a₀A5 := by
      change s₀A5 (s₁A5 (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5))) = _
      have h10' : 1 + f₀A5 * a₀A5 ≠ 0 := by rw [mul_comm]; exact poly_1_add_a₀f₀_ne_zero
      simp only [map_add, map_mul, map_one, s₀s₁_a₀, s₀s₁_a₁, hf0_step, s₀s₁_f₁]
      field_simp [a₀A5_ne_zero, a₁A5_ne_zero, poly_1_add_a₀f₀_ne_zero, h10', hD1_ne]
      dsimp only [N₁, D₁]; ring
    have hD1 : s₀A5 (s₁A5 D₁) = (a₀A5 + f₀A5) * (a₁A5 + f₁A5) * N₁ / (a₀A5 * D₁) := by
      change s₀A5 (s₁A5 (a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5))) = _
      simp only [map_add, map_mul, map_one, s₀s₁_a₀, s₀s₁_a₁, hf0_step, s₀s₁_f₁]
      field_simp [a₀A5_ne_zero, a₁A5_ne_zero, poly_1_add_a₀f₀_ne_zero, hD1_ne]
      dsimp only [N₁, D₁]; ring
    have hstep2 : s₀A5 (s₁A5 (s₀A5 (s₁A5 f₀A5))) = s₁A5 f₀A5 := by
      rw [hf0_step]
      simp only [map_div₀, map_mul]
      rw [hf0_step, hN1, hD1, s₁A5_f₀]
      field_simp [a₀A5_ne_zero, poly_a₀_add_f₀_ne_zero, poly_a₁_add_f₁_ne_zero,
        hN1_ne, hD1_ne]
    rw [hstep2, hs12, s₀A5_f₀]
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨5, by decide⟩ : RatFuncA5) = f₁A5 from gen5_A5]
    have h15 : a₁A5 + f₁A5 ≠ 0 := poly_a₁_add_f₁_ne_zero
    have h51 : f₁A5 + a₁A5 ≠ 0 := by convert h15 using 1; ring
    set Qinner : RatFuncA5 :=
      a₀A5 * a₁A5 ^ 2 + a₀A5 * a₁A5 * f₁A5 + f₀A5 + a₁A5 * f₀A5 * f₁A5
    set Qden : RatFuncA5 :=
      a₁A5 + f₁A5 + a₀A5 * a₁A5 * f₀A5 + a₀A5 * a₁A5 ^ 2 * f₀A5 * f₁A5
    have hQden : Qden ≠ 0 := poly_s1s0_den_ne_zero
    set Q : RatFuncA5 := f₁A5 * Qinner / Qden
    have hs₁_s₀_f₁ : s₁A5 (s₀A5 f₁A5) = Q := by
      dsimp only [Q, Qinner, Qden]
      simp only [s₀A5_f₁, map_div₀, map_mul, map_add, map_one, s₁A5_a₀, s₁A5_f₀, s₁A5_f₁]
      field_simp [a₀A5_ne_zero, a₁A5_ne_zero, poly_1_add_a₀f₀_ne_zero, h15, h51]
      apply congrArg₂ (· / ·) <;> ring
    have hs₀_Qinner : s₀A5 Qinner = Qinner := by
      dsimp only [Qinner]
      simp only [map_add, map_mul, map_pow, s₀A5_a₀, s₀A5_a₁, s₀A5_f₀, s₀A5_f₁]
      field_simp [a₀A5_ne_zero, poly_1_add_a₀f₀_ne_zero]; ring
    have hs₀_Qden : s₀A5 Qden = (a₀A5 + f₀A5) * Qden / (1 + a₀A5 * f₀A5) := by
      dsimp only [Qden]
      simp only [map_add, map_mul, map_pow, s₀A5_a₀, s₀A5_a₁, s₀A5_f₀, s₀A5_f₁]
      field_simp [a₀A5_ne_zero, poly_1_add_a₀f₀_ne_zero]; ring
    have hs₀_Q : s₀A5 Q = Q := by
      dsimp only [Q]
      rw [map_div₀, map_mul, s₀A5_f₁, hs₀_Qinner, hs₀_Qden]
      field_simp [poly_a₀_add_f₀_ne_zero, poly_1_add_a₀f₀_ne_zero, hQden]
    have hs₀2 : ∀ y, s₀A5 (s₀A5 y) = y := fun y ↦ by
      simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun s₀A5_sq y
    have hs₁2 : ∀ y, s₁A5 (s₁A5 y) = y := fun y ↦ by
      simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun s₁A5_sq y
    have hstep : s₀A5 (s₁A5 (s₀A5 (s₁A5 f₁A5))) = s₁A5 (s₀A5 f₁A5) := by
      rw [s₁A5_f₁, hs₁_s₀_f₁, hs₀_Q]
    rw [hstep, hs₁2, hs₀2]

private lemma conj_π_cube {a b c d : RatFuncA5 ≃+* RatFuncA5}
    (hca : compAut c πA5 = compAut πA5 a) (hdb : compAut d πA5 = compAut πA5 b)
    (hab : compAut (compAut a b) (compAut (compAut a b) (compAut a b)) =
      RingEquiv.refl RatFuncA5) :
    compAut (compAut c d) (compAut (compAut c d) (compAut c d)) =
      RingEquiv.refl RatFuncA5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hπ3 : ∀ y, πA5 (πA5 (πA5 y)) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun πA5_cube y
  have hca' : ∀ y, c (πA5 y) = πA5 (a y) := fun y ↦ by
    simpa only [compAut_apply] using DFunLike.congr_fun hca y
  have hdb' : ∀ y, d (πA5 y) = πA5 (b y) := fun y ↦ by
    simpa only [compAut_apply] using DFunLike.congr_fun hdb y
  have hab' : ∀ y, a (b (a (b (a (b y))))) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun hab y
  simp only [compAut_apply, RingEquiv.refl_apply]
  calc c (d (c (d (c (d x))))) = c (d (c (d (c (d (πA5 (πA5 (πA5 x)))))))) := by rw [hπ3]
    _ = πA5 (a (b (a (b (a (b (πA5 (πA5 x)))))))) := by simp only [hdb', hca']
    _ = πA5 (πA5 (πA5 x)) := by rw [hab']
    _ = x := hπ3 x

/-- Braid relation $(s_1 s_2)^3 = 1$ (Equation (3.27a)). -/
theorem s₁A5_s₂A5_cube :
    compAut (compAut s₁A5 s₂A5) (compAut (compAut s₁A5 s₂A5) (compAut s₁A5 s₂A5)) =
      RingEquiv.refl RatFuncA5 :=
  conj_π_cube πA5_s₀A5.symm πA5_s₁A5.symm s₀A5_s₁A5_cube

/-- Braid relation $(s_2 s_0)^3 = 1$ (Equation (3.27a)). -/
theorem s₂A5_s₀A5_cube :
    compAut (compAut s₂A5 s₀A5) (compAut (compAut s₂A5 s₀A5) (compAut s₂A5 s₀A5)) =
      RingEquiv.refl RatFuncA5 :=
  conj_π_cube πA5_s₁A5.symm πA5_s₂A5.symm s₁A5_s₂A5_cube

private lemma w₀A5_f₀_simp :
    w₀A5 f₀A5 = f₀A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) /
      (cA5 ^ 2 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5)) := by
  rw [w₀A5_f₀, a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_cycA_ne_zero, poly_cycF_ne_zero]

private lemma w₀A5_f₁_simp :
    w₀A5 f₁A5 = f₁A5 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5) /
      (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5) := by
  rw [w₀A5_f₁, a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_cycA_ne_zero, poly_cycC_ne_zero]

/-- Involution relation $w_0^2 = 1$ (Equation (3.27b)). -/
theorem w₀A5_sq : compAut w₀A5 w₀A5 = RingEquiv.refl RatFuncA5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_w₀A5 fixesC_w₀A5) (fixesC_refl 6) ?_
  have hc := cA5_ne_zero
  set DA := a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5
  set DF := a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2
  set DC := f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5
  have hDA : DA ≠ 0 := poly_cycA_ne_zero
  have hDF : DF ≠ 0 := poly_cycF_ne_zero
  have hDC : DC ≠ 0 := poly_cycC_ne_zero
  have hw₀_f₀ : w₀A5 f₀A5 = f₀A5 * DF / (cA5 ^ 2 * DA) := w₀A5_f₀_simp
  have hw₀_f₁ : w₀A5 f₁A5 = f₁A5 * DA / DC := w₀A5_f₁_simp
  have hw₀_DA : w₀A5 DA = DF / cA5 ^ 2 := by
    change w₀A5 (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5) = DF / cA5 ^ 2
    simp only [map_add, map_mul, w₀A5_a₀, w₀A5_a₁, hw₀_f₀, hw₀_f₁]
    field_simp [hc, hDA, hDC]; dsimp only [DA, DF, DC]; ring
  have hw₀_DF : w₀A5 DF = DA / cA5 ^ 2 := by
    change w₀A5 (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) = DA / cA5 ^ 2
    simp only [map_add, map_mul, map_pow, w₀A5_a₀, w₀A5_a₁, w₀A5_c, hw₀_f₀, hw₀_f₁]
    field_simp [hc, hDA, hDC]; dsimp only [DA, DF, DC]; ring
  have hw₀_DC : w₀A5 DC = DA * DF / (cA5 ^ 2 * DC) := by
    change w₀A5 (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5) =
      DA * DF / (cA5 ^ 2 * DC)
    simp only [map_add, map_mul, map_pow, w₀A5_a₀, w₀A5_a₁, w₀A5_c, hw₀_f₀, hw₀_f₁]
    field_simp [hc, hDA, hDC]; dsimp only [DA, DF, DC]; ring
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A5]
  · simp [compAut_apply, gen1_A5]
  · simp [compAut_apply, gen2_A5]
  · simp [compAut_apply, gen3_A5]
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA5) = f₀A5 from gen4_A5, hw₀_f₀]
    simp only [map_div₀, map_mul, map_pow, w₀A5_c, hw₀_f₀]
    rw [hw₀_DF, hw₀_DA]; field_simp [hc, hDA, hDF]
  · simp only [compAut_apply, RingEquiv.refl_apply]
    rw [show (gen ⟨5, by decide⟩ : RatFuncA5) = f₁A5 from gen5_A5, hw₀_f₁]
    simp only [map_div₀, map_mul, hw₀_f₁]
    rw [hw₀_DA, hw₀_DC]; field_simp [hc, hDA, hDF, hDC]

/-- Involution relation $r^2 = 1$ (Equation (3.27b)). -/
theorem rA5_sq : compAut rA5 rA5 = RingEquiv.refl RatFuncA5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_rA5 fixesC_rA5) (fixesC_refl 6) ?_
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5]
  · field_simp [cA5_ne_zero, qA5_ne_zero]

/-- Semidirect product relation $r w_0 = w_1 r$ (Equation (3.27b)). -/
theorem rA5_w₀A5 : compAut rA5 w₀A5 = compAut w₁A5 rA5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hr2 : ∀ y, rA5 (rA5 y) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun rA5_sq y
  rw [w₁A5_def]; simp only [compAut_apply, hr2]

/-- Involution relation $w_1^2 = 1$ (Equation (3.27b)). -/
theorem w₁A5_sq : compAut w₁A5 w₁A5 = RingEquiv.refl RatFuncA5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hr2 : ∀ y, rA5 (rA5 y) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun rA5_sq y
  have hw2 : ∀ y, w₀A5 (w₀A5 y) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun w₀A5_sq y
  rw [w₁A5_def]; simp only [compAut_apply, RingEquiv.refl_apply, hr2, hw2]

/-- Infinite-order relation $(w_0 w_1)^\infty = 1$ (Equation (3.27b)): $(w_0 w_1)^n \ne 1$ for
all $n \ne 0$. -/
theorem w₀A5_w₁A5_zpow_ne_refl {n : ℤ} (hn : n ≠ 0) :
    zpowAut (compAut w₀A5 w₁A5) n ≠ RingEquiv.refl _ := by
  intro h
  have hq : compAut w₀A5 w₁A5 qA5 = qA5 := by simp [compAut_apply]
  have hq2 : compAut w₀A5 w₁A5 (qA5 ^ 2)⁻¹ = (qA5 ^ 2)⁻¹ := by
    simp only [map_inv₀, map_pow, hq]
  have hc : compAut w₀A5 w₁A5 cA5 = (qA5 ^ 2)⁻¹ * cA5 := by
    simp only [compAut_apply, w₁A5_c, map_mul, map_pow, map_inv₀, w₀A5_q, w₀A5_c, inv_inv,
      inv_pow]
  have hstep := zpowAut_linear_step (inv_ne_zero (pow_ne_zero 2 qA5_ne_zero)) hq2 hc n
  have hev := DFunLike.congr_fun h cA5
  rw [RingEquiv.refl_apply, hstep] at hev
  have h1 : ((qA5 ^ 2)⁻¹) ^ n = 1 := by
    apply mul_right_cancel₀ cA5_ne_zero
    simpa [one_mul] using hev
  have hpow : ∃ m : ℕ, m ≠ 0 ∧ qA5 ^ (2 * m) = 1 := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · refine ⟨m, fun hm ↦ hn (by simp [hm]), ?_⟩
      rw [zpow_natCast, inv_pow, inv_eq_one, ← pow_mul] at h1
      exact h1
    · refine ⟨m, fun hm ↦ hn (by simp [hm]), ?_⟩
      rw [zpow_neg, zpow_natCast, inv_pow, inv_inv, ← pow_mul] at h1
      exact h1
  rcases hpow with ⟨m, hm, hqm⟩
  have hzero : poly6 (MvPolynomial.X 3 ^ (2 * m) - 1) = 0 := by
    rw [poly6_sub, poly6_pow, poly6_X, gen3_A5, poly6_one, hqm, sub_self]
  have hne : poly6 (MvPolynomial.X 3 ^ (2 * m) - 1) ≠ 0 := by
    refine rat6_ne_zero ?_
    simp only [map_sub, map_pow, map_one, MvPolynomial.eval_X, ptA5]
    have hlt : (1 : ℕ) < 7 ^ (2 * m) := Nat.one_lt_pow (by omega) (by decide)
    have hc7 : (7 : ℂ) ^ (2 * m) ≠ 1 := by exact_mod_cast hlt.ne'
    exact sub_ne_zero.mpr hc7
  exact hne hzero

/-- Commutation $s_0 r = r s_0$ between $\widetilde{W}(A_2^{(1)})$ and
$\widetilde{W}(A_1^{(1)})$. -/
theorem s₀A5_comm_rA5 : compAut s₀A5 rA5 = compAut rA5 s₀A5 := by
  have h04' : f₀A5 + a₀A5 ≠ 0 := by convert poly_a₀_add_f₀_ne_zero using 1; ring
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₀A5 fixesC_rA5) (fixesC_comp fixesC_rA5 fixesC_s₀A5) ?_
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5]
  field_simp [a₀A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_1_add_a₀f₀_ne_zero, poly_a₀_add_f₀_ne_zero, h04']; ring

/-- Commutation $\pi r = r \pi$ between $\widetilde{W}(A_2^{(1)})$ and
$\widetilde{W}(A_1^{(1)})$. -/
theorem πA5_comm_rA5 : compAut πA5 rA5 = compAut rA5 πA5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_πA5 fixesC_rA5) (fixesC_comp fixesC_rA5 fixesC_πA5) ?_
  intro i
  fin_cases i <;> simp [compAut_apply, gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5]

private lemma poly_s0_cycC_ne_zero :
    a₀A5 * f₀A5 * f₁A5 * (a₀A5 + f₀A5) + a₀A5 * a₁A5 * cA5 ^ 2 * (1 + a₀A5 * f₀A5) +
      cA5 ^ 2 * f₁A5 * (a₀A5 + f₀A5) ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 5 *
    (MvPolynomial.X 0 + MvPolynomial.X 4) + MvPolynomial.X 0 * MvPolynomial.X 1 *
    MvPolynomial.X 2 ^ 2 * (1 + MvPolynomial.X 0 * MvPolynomial.X 4) +
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5 * (MvPolynomial.X 0 + MvPolynomial.X 4))
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

/-- Commutation $s_0 w_0 = w_0 s_0$ between $\widetilde{W}(A_2^{(1)})$ and
$\widetilde{W}(A_1^{(1)})$. -/
theorem s₀A5_comm_w₀A5 : compAut s₀A5 w₀A5 = compAut w₀A5 s₀A5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_s₀A5 fixesC_w₀A5) (fixesC_comp fixesC_w₀A5 fixesC_s₀A5) ?_
  set DA := a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5
  set DF := a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2
  set DC := f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5
  set S0DC := a₀A5 * f₀A5 * f₁A5 * (a₀A5 + f₀A5) + a₀A5 * a₁A5 * cA5 ^ 2 * (1 + a₀A5 * f₀A5) +
    cA5 ^ 2 * f₁A5 * (a₀A5 + f₀A5)
  have hDA : DA ≠ 0 := poly_cycA_ne_zero
  have hDC : DC ≠ 0 := poly_cycC_ne_zero
  have hS0DC : S0DC ≠ 0 := poly_s0_cycC_ne_zero
  have hw₀_f₀ : w₀A5 f₀A5 = f₀A5 * DF / (cA5 ^ 2 * DA) := w₀A5_f₀_simp
  have hw₀_f₁ : w₀A5 f₁A5 = f₁A5 * DA / DC := w₀A5_f₁_simp
  have hs₀_DA : s₀A5 DA = DA / a₀A5 := by
    change s₀A5 (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5) = DA / a₀A5
    simp only [map_add, map_mul, s₀A5_a₀, s₀A5_a₁, s₀A5_f₀, s₀A5_f₁]
    field_simp [a₀A5_ne_zero, poly_1_add_a₀f₀_ne_zero]; dsimp only [DA]; ring
  have hs₀_DF : s₀A5 DF = DF / a₀A5 := by
    change s₀A5 (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) = DF / a₀A5
    simp only [map_add, map_mul, map_pow, s₀A5_a₀, s₀A5_a₁, s₀A5_c, s₀A5_f₀, s₀A5_f₁]
    field_simp [a₀A5_ne_zero, poly_1_add_a₀f₀_ne_zero]; dsimp only [DF]; ring
  have hs₀_DC : s₀A5 DC = S0DC / (a₀A5 * (1 + a₀A5 * f₀A5)) := by
    change s₀A5 (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5) =
      S0DC / (a₀A5 * (1 + a₀A5 * f₀A5))
    have h10' : 1 + f₀A5 * a₀A5 ≠ 0 := by rw [mul_comm]; exact poly_1_add_a₀f₀_ne_zero
    rw [eq_div_iff (mul_ne_zero a₀A5_ne_zero poly_1_add_a₀f₀_ne_zero)]
    simp only [map_add, map_mul, map_pow, s₀A5_a₀, s₀A5_a₁, s₀A5_c, s₀A5_f₀, s₀A5_f₁]
    field_simp [a₀A5_ne_zero, poly_1_add_a₀f₀_ne_zero, h10']; dsimp only [S0DC]; ring
  have hw₀_num1 : a₀A5 + w₀A5 f₀A5 = (a₀A5 + f₀A5) * DC / (cA5 ^ 2 * DA) := by
    rw [hw₀_f₀]
    field_simp [cA5_ne_zero, hDA]; dsimp only [DA, DF, DC]; ring
  have hw₀_den1 : 1 + a₀A5 * w₀A5 f₀A5 = S0DC / (cA5 ^ 2 * DA) := by
    rw [hw₀_f₀]
    field_simp [cA5_ne_zero, hDA]; dsimp only [DA, DF, S0DC]; ring
  intro i
  fin_cases i
  · simp [compAut_apply, gen0_A5]
  · simp [compAut_apply, gen1_A5]
  · simp [compAut_apply, gen2_A5]
  · simp [compAut_apply, gen3_A5]
  · simp only [compAut_apply]
    rw [show (gen ⟨4, by decide⟩ : RatFuncA5) = f₀A5 from gen4_A5]
    simp only [s₀A5_f₀, hw₀_f₀, map_div₀, map_mul, map_pow, s₀A5_c]
    rw [hs₀_DF, hs₀_DA]
    field_simp [a₀A5_ne_zero, cA5_ne_zero, hDA]
  · simp only [compAut_apply]
    rw [show (gen ⟨5, by decide⟩ : RatFuncA5) = f₁A5 from gen5_A5]
    simp only [s₀A5_f₁, hw₀_f₁, map_div₀, map_mul, map_add, map_one, w₀A5_a₀, s₀A5_f₁]
    rw [hs₀_DA, hs₀_DC, hw₀_num1, hw₀_den1]
    field_simp [a₀A5_ne_zero, cA5_ne_zero, hDA, hDC, poly_1_add_a₀f₀_ne_zero, hS0DC]

/-- Commutation $\pi w_0 = w_0 \pi$ between $\widetilde{W}(A_2^{(1)})$ and
$\widetilde{W}(A_1^{(1)})$. -/
theorem πA5_comm_w₀A5 : compAut πA5 w₀A5 = compAut w₀A5 πA5 := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp fixesC_πA5 fixesC_w₀A5) (fixesC_comp fixesC_w₀A5 fixesC_πA5) ?_
  intro i
  fin_cases i <;>
    simp [compAut_apply, gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5]

private lemma conj_π_comm {g : RatFuncA5 ≃+* RatFuncA5}
    (hπg : compAut πA5 g = compAut g πA5) (hs₀g : compAut s₀A5 g = compAut g s₀A5) :
    compAut s₁A5 g = compAut g s₁A5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hπ3 : ∀ y, πA5 (πA5 (πA5 y)) = y := fun y ↦ by
    simpa only [compAut_apply, RingEquiv.refl_apply] using DFunLike.congr_fun πA5_cube y
  have h10 : ∀ y, s₁A5 (πA5 y) = πA5 (s₀A5 y) := fun y ↦ by
    simpa only [compAut_apply] using (DFunLike.congr_fun πA5_s₀A5 y).symm
  have hgπ : ∀ y, πA5 (g y) = g (πA5 y) := fun y ↦ by
    simpa only [compAut_apply] using DFunLike.congr_fun hπg y
  have hgs₀ : ∀ y, s₀A5 (g y) = g (s₀A5 y) := fun y ↦ by
    simpa only [compAut_apply] using DFunLike.congr_fun hs₀g y
  simp only [compAut_apply]
  calc s₁A5 (g x) = s₁A5 (g (πA5 (πA5 (πA5 x)))) := by rw [hπ3]
    _ = s₁A5 (πA5 (πA5 (πA5 (g x)))) := by rw [← hgπ, ← hgπ, ← hgπ]
    _ = πA5 (s₀A5 (πA5 (πA5 (g x)))) := by rw [h10]
    _ = πA5 (s₀A5 (g (πA5 (πA5 x)))) := by rw [hgπ x, hgπ (πA5 x)]
    _ = πA5 (g (s₀A5 (πA5 (πA5 x)))) := by rw [hgs₀]
    _ = g (πA5 (s₀A5 (πA5 (πA5 x)))) := by rw [← hgπ]
    _ = g (s₁A5 (πA5 (πA5 (πA5 x)))) := by rw [← h10]
    _ = g (s₁A5 x) := by rw [hπ3]

private lemma conj_π_comm₂ {g : RatFuncA5 ≃+* RatFuncA5}
    (hπg : compAut πA5 g = compAut g πA5) (hs₁g : compAut s₁A5 g = compAut g s₁A5) :
    compAut s₂A5 g = compAut g s₂A5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hgπ : ∀ y, πA5 (g y) = g (πA5 y) := fun y ↦ by
    simpa only [compAut_apply] using DFunLike.congr_fun hπg y
  have hgs₁ : ∀ y, s₁A5 (g y) = g (s₁A5 y) := fun y ↦ by
    simpa only [compAut_apply] using DFunLike.congr_fun hs₁g y
  rw [s₂A5_def]; simp only [compAut_apply, hgπ, hgs₁]

/-- Commutation $s_1 r = r s_1$ (Section 3.2). -/
theorem s₁A5_comm_rA5 : compAut s₁A5 rA5 = compAut rA5 s₁A5 :=
  conj_π_comm πA5_comm_rA5 s₀A5_comm_rA5
/-- Commutation $s_2 r = r s_2$ (Section 3.2). -/
theorem s₂A5_comm_rA5 : compAut s₂A5 rA5 = compAut rA5 s₂A5 :=
  conj_π_comm₂ πA5_comm_rA5 s₁A5_comm_rA5
/-- Commutation $s_1 w_0 = w_0 s_1$ (Section 3.2). -/
theorem s₁A5_comm_w₀A5 : compAut s₁A5 w₀A5 = compAut w₀A5 s₁A5 :=
  conj_π_comm πA5_comm_w₀A5 s₀A5_comm_w₀A5
/-- Commutation $s_2 w_0 = w_0 s_2$ (Section 3.2). -/
theorem s₂A5_comm_w₀A5 : compAut s₂A5 w₀A5 = compAut w₀A5 s₂A5 :=
  conj_π_comm₂ πA5_comm_w₀A5 s₁A5_comm_w₀A5

private lemma comm_w₁_of_comm_r_w₀ {g : RatFuncA5 ≃+* RatFuncA5}
    (hgr : compAut g rA5 = compAut rA5 g) (hgw : compAut g w₀A5 = compAut w₀A5 g) :
    compAut g w₁A5 = compAut w₁A5 g := by
  refine RingEquiv.ext fun x ↦ ?_
  have h1 : ∀ y, g (rA5 y) = rA5 (g y) := fun y ↦ by
    simpa only [compAut_apply] using DFunLike.congr_fun hgr y
  have h2 : ∀ y, g (w₀A5 y) = w₀A5 (g y) := fun y ↦ by
    simpa only [compAut_apply] using DFunLike.congr_fun hgw y
  rw [w₁A5_def]; simp only [compAut_apply, h1, h2]

/-- Commutation $s_0 w_1 = w_1 s_0$ (Section 3.2). -/
theorem s₀A5_comm_w₁A5 : compAut s₀A5 w₁A5 = compAut w₁A5 s₀A5 :=
  comm_w₁_of_comm_r_w₀ s₀A5_comm_rA5 s₀A5_comm_w₀A5
/-- Commutation $s_1 w_1 = w_1 s_1$ (Section 3.2). -/
theorem s₁A5_comm_w₁A5 : compAut s₁A5 w₁A5 = compAut w₁A5 s₁A5 :=
  comm_w₁_of_comm_r_w₀ s₁A5_comm_rA5 s₁A5_comm_w₀A5
/-- Commutation $s_2 w_1 = w_1 s_2$ (Section 3.2). -/
theorem s₂A5_comm_w₁A5 : compAut s₂A5 w₁A5 = compAut w₁A5 s₂A5 :=
  comm_w₁_of_comm_r_w₀ s₂A5_comm_rA5 s₂A5_comm_w₀A5
/-- Commutation $\pi w_1 = w_1 \pi$ (Section 3.2). -/
theorem πA5_comm_w₁A5 : compAut πA5 w₁A5 = compAut w₁A5 πA5 :=
  comm_w₁_of_comm_r_w₀ πA5_comm_rA5 πA5_comm_w₀A5

section Translations

/-- Translation $T_1 = r w_0$ in $\widetilde{W}((A_2 + A_1)^{(1)})$ (Equation (3.28)). -/
def T₁A5 : RatFuncA5 ≃+* RatFuncA5 := compAut rA5 w₀A5

/-- Unfolding lemma for `T₁A5`. -/
theorem T₁A5_def : T₁A5 = compAut rA5 w₀A5 := by rfl

/-- Translation $T_2 = s_0 s_1 \pi^2$ in $\widetilde{W}((A_2 + A_1)^{(1)})$ (Equation (3.28)). -/
def T₂A5 : RatFuncA5 ≃+* RatFuncA5 :=
  compAut (compAut s₀A5 s₁A5) (compAut πA5 πA5)

/-- Unfolding lemma for `T₂A5`. -/
theorem T₂A5_def : T₂A5 = compAut (compAut s₀A5 s₁A5) (compAut πA5 πA5) := by rfl

theorem fixesC_T₁A5 : FixesC T₁A5 := fixesC_comp fixesC_rA5 fixesC_w₀A5
theorem fixesC_T₂A5 : FixesC T₂A5 :=
  fixesC_comp (fixesC_comp fixesC_s₀A5 fixesC_s₁A5)
    (fixesC_comp fixesC_πA5 fixesC_πA5)

@[simp] theorem T₁A5_const (z : ℂ) : T₁A5 (const 6 z) = const 6 z := fixesC_T₁A5.apply z
@[simp] theorem T₂A5_const (z : ℂ) : T₂A5 (const 6 z) = const 6 z := fixesC_T₂A5.apply z

/-- Commutativity $T_1 T_2 = T_2 T_1$ of the translations (Section 3.2). -/
theorem T₁A5_comm_T₂A5 : compAut T₁A5 T₂A5 = compAut T₂A5 T₁A5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hs₀r : ∀ y, rA5 (s₀A5 y) = s₀A5 (rA5 y) := fun y ↦ by
    simpa only [compAut_apply] using (DFunLike.congr_fun s₀A5_comm_rA5 y).symm
  have hs₁r : ∀ y, rA5 (s₁A5 y) = s₁A5 (rA5 y) := fun y ↦ by
    simpa only [compAut_apply] using (DFunLike.congr_fun s₁A5_comm_rA5 y).symm
  have hπr : ∀ y, rA5 (πA5 y) = πA5 (rA5 y) := fun y ↦ by
    simpa only [compAut_apply] using (DFunLike.congr_fun πA5_comm_rA5 y).symm
  have hs₀w : ∀ y, w₀A5 (s₀A5 y) = s₀A5 (w₀A5 y) := fun y ↦ by
    simpa only [compAut_apply] using (DFunLike.congr_fun s₀A5_comm_w₀A5 y).symm
  have hs₁w : ∀ y, w₀A5 (s₁A5 y) = s₁A5 (w₀A5 y) := fun y ↦ by
    simpa only [compAut_apply] using (DFunLike.congr_fun s₁A5_comm_w₀A5 y).symm
  have hπw : ∀ y, w₀A5 (πA5 y) = πA5 (w₀A5 y) := fun y ↦ by
    simpa only [compAut_apply] using (DFunLike.congr_fun πA5_comm_w₀A5 y).symm
  simp only [T₁A5, T₂A5, compAut_apply, hs₀r, hs₁r, hπr, hs₀w, hs₁w, hπw]

/-- Equation (3.29a): $T_1$ fixes $a_0$. -/
@[simp] theorem T₁A5_a₀ : T₁A5 a₀A5 = a₀A5 := by simp [T₁A5]
/-- Equation (3.29a): $T_1$ fixes $a_1$. -/
@[simp] theorem T₁A5_a₁ : T₁A5 a₁A5 = a₁A5 := by simp [T₁A5]
/-- Equation (3.29a): $T_1$ fixes $a_2$. -/
@[simp] theorem T₁A5_a₂ : T₁A5 a₂A5 = a₂A5 := by simp [T₁A5]
/-- Equation (3.29a): $T_1$ fixes $q$. -/
@[simp] theorem T₁A5_q : T₁A5 qA5 = qA5 := by simp [T₁A5]
/-- Equation (3.29a): $T_1(c) = q c$. -/
@[simp] theorem T₁A5_c : T₁A5 cA5 = qA5 * cA5 := by
  simp only [T₁A5, compAut_apply, w₀A5_c, map_inv₀, rA5_c, mul_inv, inv_inv]

/-- Equation (3.29b): $T_2(a_0) = q a_0$. -/
@[simp] theorem T₂A5_a₀ : T₂A5 a₀A5 = qA5 * a₀A5 := by
  simp only [T₂A5, compAut_apply, πA5_a₀, πA5_a₁, s₁A5_a₂, map_mul, s₀A5_a₂, s₀A5_a₁]
  rw [a₂A5_def]; field_simp [a₀A5_ne_zero, a₁A5_ne_zero]

/-- Equation (3.29b): $T_2$ fixes $a_1$. -/
@[simp] theorem T₂A5_a₁ : T₂A5 a₁A5 = a₁A5 := by
  simp only [T₂A5, compAut_apply, πA5_a₁, πA5_a₂, s₁A5_a₀, map_mul, s₀A5_a₀, s₀A5_a₁]
  field_simp [a₀A5_ne_zero]

/-- Equation (3.29b): $T_2(a_2) = q^{-1} a_2$. -/
@[simp] theorem T₂A5_a₂ : T₂A5 a₂A5 = qA5⁻¹ * a₂A5 := by
  simp only [T₂A5, compAut_apply, πA5_a₂, πA5_a₀, s₁A5_a₁, map_inv₀, s₀A5_a₁, mul_inv]
  rw [a₂A5_def]; field_simp [a₀A5_ne_zero, a₁A5_ne_zero, qA5_ne_zero]

/-- Equation (3.29b): $T_2$ fixes $c$. -/
@[simp] theorem T₂A5_c : T₂A5 cA5 = cA5 := by simp [T₂A5]
/-- Equation (3.29b): $T_2$ fixes $q$. -/
@[simp] theorem T₂A5_q : T₂A5 qA5 = qA5 := by simp [T₂A5]

end Translations

end RelationsA5

end Papers.arxiv_2503_06013
