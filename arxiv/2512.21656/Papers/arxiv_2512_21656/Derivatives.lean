module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li,
   Ye Ji, Chungang Zhu, "Regularity analysis and verification of Coons volume mappings",
   arXiv:2512.21656v1, https://arxiv.org/abs/2512.21656. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21656.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.Ring

/-!
# First-Order Partial Derivatives and Jacobian Determinant of Coons Volume Mappings

Formalizes Eq. (7) of `arXiv:2512.21656v1`: the first-order partial derivatives `∂_u T`, `∂_v T`,
and `∂_w T` of a Coons volume mapping decomposed as `F₁'(·) • λ_i + φ_i`, the Jacobian determinant
`jacobianDet`, and a constructive counterexample witnessing the `S₅ ↔ S₆` swap in the printed
Eq. (9) formulas for `φ₂` and `φ₃`.

## Main declarations

- `Papers.arxiv_2512_21656.hasDerivAt_coonsMap_u`
- `Papers.arxiv_2512_21656.hasDerivAt_coonsMap_v`
- `Papers.arxiv_2512_21656.hasDerivAt_coonsMap_w`
- `Papers.arxiv_2512_21656.phi2_phi3_eq9_erratum_witness`
- `Papers.arxiv_2512_21656.jacobianDet`, `Papers.arxiv_2512_21656.jacobianDet_def`

## Source correspondence

From `manuscript_elsevier.tex` (`arXiv:2512.21656v1`):
- Section 2.1: Eq. (7).

## Formalization Notes

See `README.md#formalization-notes` for the swapped `S₅` and `S₆` partial derivatives in
`φ₂` and `φ₃` in Eq. (9), witnessed by `phi2_phi3_eq9_erratum_witness`.
-/

public section

namespace Papers.arxiv_2512_21656

private lemma hasDerivAt_piLp_iff {f : ℝ → Vec3} {d : Vec3} {x : ℝ} :
    HasDerivAt f d x ↔ ∀ c : Fin 3, HasDerivAt (fun t ↦ f t c) (d c) x := by
  refine ⟨fun hf c ↦ ?_, fun hc ↦ ?_⟩
  · exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f x) c).comp_hasDerivAt x hf
  · have hpi := hasFDerivAt_pi.mpr fun c ↦ (hc c).hasFDerivAt
    have hcomp := ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun c ↦ f x c)).comp x hpi).hasDerivAt
    convert hcomp using 1
    · ext t c; rfl
    · exact PiLp.ext fun c ↦ by simp

private lemma hasDerivAt_coord {f : ℝ → Vec3} {d : Vec3} {x : ℝ}
    (hf : HasDerivAt f d x) (c : Fin 3) : HasDerivAt (fun t ↦ f t c) (d c) x :=
  (hasDerivAt_piLp_iff.mp hf) c

private lemma coonsMap_eq_u_decomp (B : BlendingPair) (S : BoundarySurfaces) (u v w : ℝ) :
    coonsMap B S u v w =
      B.F₁ u • lambda1 B S v w +
      (B.F₀ v • S.S₃ u w + B.F₁ v • S.S₄ u w + B.F₀ w • S.S₁ u v + B.F₁ w • S.S₂ u v -
       (B.F₀ v * B.F₀ w) • S.S₁ u 0 - (B.F₁ v * B.F₀ w) • S.S₁ u 1 -
       (B.F₀ v * B.F₁ w) • S.S₂ u 0 - (B.F₁ v * B.F₁ w) • S.S₂ u 1) +
      (S.S₆ v w - B.F₀ v • S.S₃ 0 w - B.F₁ v • S.S₄ 0 w - B.F₀ w • S.S₁ 0 v - B.F₁ w • S.S₂ 0 v +
       (B.F₀ w * B.F₀ v) • S.S₁ 0 0 + (B.F₀ w * B.F₁ v) • S.S₁ 0 1 +
       (B.F₁ w * B.F₀ v) • S.S₂ 0 0 + (B.F₁ w * B.F₁ v) • S.S₂ 0 1) := by
  ext i
  simp only [coonsMap_def, lambda1_def, B.F₀_eq_one_sub u, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private lemma coonsMap_eq_v_decomp (B : BlendingPair) (S : BoundarySurfaces) (u v w : ℝ) :
    coonsMap B S u v w =
      B.F₁ v • lambda2 B S u w +
      (B.F₀ u • S.S₆ v w + B.F₁ u • S.S₅ v w + B.F₀ w • S.S₁ u v + B.F₁ w • S.S₂ u v -
       (B.F₀ u * B.F₀ w) • S.S₁ 0 v - (B.F₁ u * B.F₀ w) • S.S₁ 1 v -
       (B.F₀ u * B.F₁ w) • S.S₂ 0 v - (B.F₁ u * B.F₁ w) • S.S₂ 1 v) +
      (S.S₃ u w - B.F₀ u • S.S₃ 0 w - B.F₁ u • S.S₃ 1 w - B.F₀ w • S.S₁ u 0 - B.F₁ w • S.S₂ u 0 +
       (B.F₀ w * B.F₀ u) • S.S₁ 0 0 + (B.F₀ w * B.F₁ u) • S.S₁ 1 0 +
       (B.F₁ w * B.F₀ u) • S.S₂ 0 0 + (B.F₁ w * B.F₁ u) • S.S₂ 1 0) := by
  ext i
  simp only [coonsMap_def, lambda2_def, B.F₀_eq_one_sub v, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private lemma coonsMap_eq_w_decomp (B : BlendingPair) (S : BoundarySurfaces) (u v w : ℝ) :
    coonsMap B S u v w =
      B.F₁ w • lambda3 B S u v +
      (B.F₀ u • S.S₆ v w + B.F₁ u • S.S₅ v w + B.F₀ v • S.S₃ u w + B.F₁ v • S.S₄ u w -
       (B.F₀ u * B.F₀ v) • S.S₃ 0 w - (B.F₁ u * B.F₀ v) • S.S₃ 1 w -
       (B.F₀ u * B.F₁ v) • S.S₄ 0 w - (B.F₁ u * B.F₁ v) • S.S₄ 1 w) +
      (S.S₁ u v - B.F₀ u • S.S₁ 0 v - B.F₁ u • S.S₁ 1 v - B.F₀ v • S.S₁ u 0 - B.F₁ v • S.S₁ u 1 +
       (B.F₀ u * B.F₀ v) • S.S₁ 0 0 + (B.F₀ u * B.F₁ v) • S.S₁ 0 1 +
       (B.F₁ u * B.F₀ v) • S.S₁ 1 0 + (B.F₁ u * B.F₁ v) • S.S₁ 1 1) := by
  ext i
  simp only [coonsMap_def, lambda3_def, B.F₀_eq_one_sub w, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Partial derivative identity Eq. (7a): `∂_u T(u, v, w) = F₁'(u) • λ₁(v, w) + φ₁(u, v, w)`. -/
theorem hasDerivAt_coonsMap_u (B : BlendingPair) (S : BoundarySurfaces)
    (dS₁u dS₂u dS₃u dS₄u : ℝ → ℝ → Vec3) (u v w : ℝ)
    (hS₁ : HasDerivAt (fun x ↦ S.S₁ x v) (dS₁u u v) u)
    (hS₂ : HasDerivAt (fun x ↦ S.S₂ x v) (dS₂u u v) u)
    (hS₃ : HasDerivAt (fun x ↦ S.S₃ x w) (dS₃u u w) u)
    (hS₄ : HasDerivAt (fun x ↦ S.S₄ x w) (dS₄u u w) u)
    (hS₁0 : HasDerivAt (fun x ↦ S.S₁ x 0) (dS₁u u 0) u)
    (hS₁1 : HasDerivAt (fun x ↦ S.S₁ x 1) (dS₁u u 1) u)
    (hS₂0 : HasDerivAt (fun x ↦ S.S₂ x 0) (dS₂u u 0) u)
    (hS₂1 : HasDerivAt (fun x ↦ S.S₂ x 1) (dS₂u u 1) u) :
    HasDerivAt (fun x ↦ coonsMap B S x v w)
      (B.F₁' u • lambda1 B S v w + phi1 B dS₁u dS₂u dS₃u dS₄u u v w) u := by
  rw [hasDerivAt_piLp_iff]
  intro c
  have hf1 : HasDerivAt (fun x ↦ B.F₁ x * lambda1 B S v w c)
      (B.F₁' u * lambda1 B S v w c) u :=
    (B.hasDerivAt_F₁ u).mul_const _
  have hs3 := (hasDerivAt_coord hS₃ c).const_mul (B.F₀ v)
  have hs4 := (hasDerivAt_coord hS₄ c).const_mul (B.F₁ v)
  have hs1 := (hasDerivAt_coord hS₁ c).const_mul (B.F₀ w)
  have hs2 := (hasDerivAt_coord hS₂ c).const_mul (B.F₁ w)
  have hs10 := (hasDerivAt_coord hS₁0 c).const_mul (B.F₀ v * B.F₀ w)
  have hs11 := (hasDerivAt_coord hS₁1 c).const_mul (B.F₁ v * B.F₀ w)
  have hs20 := (hasDerivAt_coord hS₂0 c).const_mul (B.F₀ v * B.F₁ w)
  have hs21 := (hasDerivAt_coord hS₂1 c).const_mul (B.F₁ v * B.F₁ w)
  have hsum := (((((((hf1.fun_add hs3).fun_add hs4).fun_add hs1).fun_add hs2).fun_sub
    hs10).fun_sub hs11).fun_sub hs20).fun_sub hs21
  have hconst := hsum.add_const
    (S.S₆ v w c - B.F₀ v * S.S₃ 0 w c - B.F₁ v * S.S₄ 0 w c - B.F₀ w * S.S₁ 0 v c -
      B.F₁ w * S.S₂ 0 v c + (B.F₀ w * B.F₀ v) * S.S₁ 0 0 c +
      (B.F₀ w * B.F₁ v) * S.S₁ 0 1 c + (B.F₁ w * B.F₀ v) * S.S₂ 0 0 c +
      (B.F₁ w * B.F₁ v) * S.S₂ 0 1 c)
  have hfun : (fun x ↦ coonsMap B S x v w c) = fun x ↦
      B.F₁ x * lambda1 B S v w c + B.F₀ v * S.S₃ x w c + B.F₁ v * S.S₄ x w c +
      B.F₀ w * S.S₁ x v c + B.F₁ w * S.S₂ x v c -
      (B.F₀ v * B.F₀ w) * S.S₁ x 0 c - (B.F₁ v * B.F₀ w) * S.S₁ x 1 c -
      (B.F₀ v * B.F₁ w) * S.S₂ x 0 c - (B.F₁ v * B.F₁ w) * S.S₂ x 1 c +
      (S.S₆ v w c - B.F₀ v * S.S₃ 0 w c - B.F₁ v * S.S₄ 0 w c - B.F₀ w * S.S₁ 0 v c -
       B.F₁ w * S.S₂ 0 v c + (B.F₀ w * B.F₀ v) * S.S₁ 0 0 c +
       (B.F₀ w * B.F₁ v) * S.S₁ 0 1 c + (B.F₁ w * B.F₀ v) * S.S₂ 0 0 c +
       (B.F₁ w * B.F₁ v) * S.S₂ 0 1 c) := by
    ext x
    rw [coonsMap_eq_u_decomp B S x v w]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  convert hconst using 1
  simp only [phi1_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Partial derivative identity Eq. (7b): `∂_v T(u, v, w) = F₁'(v) • λ₂(u, w) + φ₂(u, v, w)`. -/
theorem hasDerivAt_coonsMap_v (B : BlendingPair) (S : BoundarySurfaces)
    (dS₁v dS₂v dS₅v dS₆v : ℝ → ℝ → Vec3) (u v w : ℝ)
    (hS₁ : HasDerivAt (fun x ↦ S.S₁ u x) (dS₁v u v) v)
    (hS₂ : HasDerivAt (fun x ↦ S.S₂ u x) (dS₂v u v) v)
    (hS₅ : HasDerivAt (fun x ↦ S.S₅ x w) (dS₅v v w) v)
    (hS₆ : HasDerivAt (fun x ↦ S.S₆ x w) (dS₆v v w) v)
    (hS₁0 : HasDerivAt (fun x ↦ S.S₁ 0 x) (dS₁v 0 v) v)
    (hS₁1 : HasDerivAt (fun x ↦ S.S₁ 1 x) (dS₁v 1 v) v)
    (hS₂0 : HasDerivAt (fun x ↦ S.S₂ 0 x) (dS₂v 0 v) v)
    (hS₂1 : HasDerivAt (fun x ↦ S.S₂ 1 x) (dS₂v 1 v) v) :
    HasDerivAt (fun x ↦ coonsMap B S u x w)
      (B.F₁' v • lambda2 B S u w + phi2 B dS₁v dS₂v dS₅v dS₆v u v w) v := by
  rw [hasDerivAt_piLp_iff]
  intro c
  have hf1 : HasDerivAt (fun x ↦ B.F₁ x * lambda2 B S u w c)
      (B.F₁' v * lambda2 B S u w c) v :=
    (B.hasDerivAt_F₁ v).mul_const _
  have hs6 := (hasDerivAt_coord hS₆ c).const_mul (B.F₀ u)
  have hs5 := (hasDerivAt_coord hS₅ c).const_mul (B.F₁ u)
  have hs1 := (hasDerivAt_coord hS₁ c).const_mul (B.F₀ w)
  have hs2 := (hasDerivAt_coord hS₂ c).const_mul (B.F₁ w)
  have hs10 := (hasDerivAt_coord hS₁0 c).const_mul (B.F₀ u * B.F₀ w)
  have hs11 := (hasDerivAt_coord hS₁1 c).const_mul (B.F₁ u * B.F₀ w)
  have hs20 := (hasDerivAt_coord hS₂0 c).const_mul (B.F₀ u * B.F₁ w)
  have hs21 := (hasDerivAt_coord hS₂1 c).const_mul (B.F₁ u * B.F₁ w)
  have hsum := (((((((hf1.fun_add hs6).fun_add hs5).fun_add hs1).fun_add hs2).fun_sub
    hs10).fun_sub hs11).fun_sub hs20).fun_sub hs21
  have hconst := hsum.add_const
    (S.S₃ u w c - B.F₀ u * S.S₃ 0 w c - B.F₁ u * S.S₃ 1 w c - B.F₀ w * S.S₁ u 0 c -
      B.F₁ w * S.S₂ u 0 c + (B.F₀ w * B.F₀ u) * S.S₁ 0 0 c +
      (B.F₀ w * B.F₁ u) * S.S₁ 1 0 c + (B.F₁ w * B.F₀ u) * S.S₂ 0 0 c +
      (B.F₁ w * B.F₁ u) * S.S₂ 1 0 c)
  have hfun : (fun x ↦ coonsMap B S u x w c) = fun x ↦
      B.F₁ x * lambda2 B S u w c + B.F₀ u * S.S₆ x w c + B.F₁ u * S.S₅ x w c +
      B.F₀ w * S.S₁ u x c + B.F₁ w * S.S₂ u x c -
      (B.F₀ u * B.F₀ w) * S.S₁ 0 x c - (B.F₁ u * B.F₀ w) * S.S₁ 1 x c -
      (B.F₀ u * B.F₁ w) * S.S₂ 0 x c - (B.F₁ u * B.F₁ w) * S.S₂ 1 x c +
      (S.S₃ u w c - B.F₀ u * S.S₃ 0 w c - B.F₁ u * S.S₃ 1 w c - B.F₀ w * S.S₁ u 0 c -
       B.F₁ w * S.S₂ u 0 c + (B.F₀ w * B.F₀ u) * S.S₁ 0 0 c +
       (B.F₀ w * B.F₁ u) * S.S₁ 1 0 c + (B.F₁ w * B.F₀ u) * S.S₂ 0 0 c +
       (B.F₁ w * B.F₁ u) * S.S₂ 1 0 c) := by
    ext x
    rw [coonsMap_eq_v_decomp B S u x w]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  convert hconst using 1
  simp only [phi2_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Partial derivative identity Eq. (7c): `∂_w T(u, v, w) = F₁'(w) • λ₃(u, v) + φ₃(u, v, w)`. -/
theorem hasDerivAt_coonsMap_w (B : BlendingPair) (S : BoundarySurfaces)
    (dS₃w dS₄w dS₅w dS₆w : ℝ → ℝ → Vec3) (u v w : ℝ)
    (hS₃ : HasDerivAt (fun x ↦ S.S₃ u x) (dS₃w u w) w)
    (hS₄ : HasDerivAt (fun x ↦ S.S₄ u x) (dS₄w u w) w)
    (hS₅ : HasDerivAt (fun x ↦ S.S₅ v x) (dS₅w v w) w)
    (hS₆ : HasDerivAt (fun x ↦ S.S₆ v x) (dS₆w v w) w)
    (hS₃0 : HasDerivAt (fun x ↦ S.S₃ 0 x) (dS₃w 0 w) w)
    (hS₃1 : HasDerivAt (fun x ↦ S.S₃ 1 x) (dS₃w 1 w) w)
    (hS₄0 : HasDerivAt (fun x ↦ S.S₄ 0 x) (dS₄w 0 w) w)
    (hS₄1 : HasDerivAt (fun x ↦ S.S₄ 1 x) (dS₄w 1 w) w) :
    HasDerivAt (fun x ↦ coonsMap B S u v x)
      (B.F₁' w • lambda3 B S u v + phi3 B dS₃w dS₄w dS₅w dS₆w u v w) w := by
  rw [hasDerivAt_piLp_iff]
  intro c
  have hf1 : HasDerivAt (fun x ↦ B.F₁ x * lambda3 B S u v c)
      (B.F₁' w * lambda3 B S u v c) w :=
    (B.hasDerivAt_F₁ w).mul_const _
  have hs6 := (hasDerivAt_coord hS₆ c).const_mul (B.F₀ u)
  have hs5 := (hasDerivAt_coord hS₅ c).const_mul (B.F₁ u)
  have hs3 := (hasDerivAt_coord hS₃ c).const_mul (B.F₀ v)
  have hs4 := (hasDerivAt_coord hS₄ c).const_mul (B.F₁ v)
  have hs30 := (hasDerivAt_coord hS₃0 c).const_mul (B.F₀ u * B.F₀ v)
  have hs31 := (hasDerivAt_coord hS₃1 c).const_mul (B.F₁ u * B.F₀ v)
  have hs40 := (hasDerivAt_coord hS₄0 c).const_mul (B.F₀ u * B.F₁ v)
  have hs41 := (hasDerivAt_coord hS₄1 c).const_mul (B.F₁ u * B.F₁ v)
  have hsum := (((((((hf1.fun_add hs6).fun_add hs5).fun_add hs3).fun_add hs4).fun_sub
    hs30).fun_sub hs31).fun_sub hs40).fun_sub hs41
  have hconst := hsum.add_const
    (S.S₁ u v c - B.F₀ u * S.S₁ 0 v c - B.F₁ u * S.S₁ 1 v c - B.F₀ v * S.S₁ u 0 c -
      B.F₁ v * S.S₁ u 1 c + (B.F₀ u * B.F₀ v) * S.S₁ 0 0 c +
      (B.F₀ u * B.F₁ v) * S.S₁ 0 1 c + (B.F₁ u * B.F₀ v) * S.S₁ 1 0 c +
      (B.F₁ u * B.F₁ v) * S.S₁ 1 1 c)
  have hfun : (fun x ↦ coonsMap B S u v x c) = fun x ↦
      B.F₁ x * lambda3 B S u v c + B.F₀ u * S.S₆ v x c + B.F₁ u * S.S₅ v x c +
      B.F₀ v * S.S₃ u x c + B.F₁ v * S.S₄ u x c -
      (B.F₀ u * B.F₀ v) * S.S₃ 0 x c - (B.F₁ u * B.F₀ v) * S.S₃ 1 x c -
      (B.F₀ u * B.F₁ v) * S.S₄ 0 x c - (B.F₁ u * B.F₁ v) * S.S₄ 1 x c +
      (S.S₁ u v c - B.F₀ u * S.S₁ 0 v c - B.F₁ u * S.S₁ 1 v c - B.F₀ v * S.S₁ u 0 c -
       B.F₁ v * S.S₁ u 1 c + (B.F₀ u * B.F₀ v) * S.S₁ 0 0 c +
       (B.F₀ u * B.F₁ v) * S.S₁ 0 1 c + (B.F₁ u * B.F₀ v) * S.S₁ 1 0 c +
       (B.F₁ u * B.F₁ v) * S.S₁ 1 1 c) := by
    ext x
    rw [coonsMap_eq_w_decomp B S u v x]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  convert hconst using 1
  simp only [phi3_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Counterexample witnessing the `S₅ ↔ S₆` swap in the printed Eq. (9) formulas for `φ₂` and `φ₃`
in `arXiv:2512.21656v1`: taking a compatible hexahedron whose right face `S₅` has a bubble
`b(v, w) = v(1 - v)w(1 - w)` vanishing on all four edges (`S₅(v, w) = (1, v + b, w + b)`) while
the other five faces match the identity cube, at `(0, 1/4, 1/4)` the true partial derivatives of
`T = coonsMap linearBlending S` match the repaired `φ₂, φ₃` (`(0, 1, 0)` and `(0, 0, 1)`) while
the printed Eq. (9) expressions with `F₀(u)` pairing with `S₅` evaluate to
`(0, 35/32, 3/32)` and `(0, 3/32, 35/32)`. -/
theorem phi2_phi3_eq9_erratum_witness :
    let b : ℝ → ℝ → ℝ := fun v w ↦ v * (1 - v) * w * (1 - w)
    let bv : ℝ → ℝ → ℝ := fun v w ↦ (1 - 2 * v) * w * (1 - w)
    let bw : ℝ → ℝ → ℝ := fun v w ↦ v * (1 - v) * (1 - 2 * w)
    let S : BoundarySurfaces :=
      { S₁ := fun u v ↦ mkVec3 u v 0
        S₂ := fun u v ↦ mkVec3 u v 1
        S₃ := fun u w ↦ mkVec3 u 0 w
        S₄ := fun u w ↦ mkVec3 u 1 w
        S₅ := fun v w ↦ mkVec3 1 (v + b v w) (w + b v w)
        S₆ := fun v w ↦ mkVec3 0 v w
        compat_S₁_S₆ := fun _ ↦ rfl
        compat_S₁_S₅ := fun v ↦ by simp [b]
        compat_S₁_S₃ := fun _ ↦ rfl
        compat_S₁_S₄ := fun _ ↦ rfl
        compat_S₂_S₃ := fun _ ↦ rfl
        compat_S₂_S₄ := fun _ ↦ rfl
        compat_S₂_S₆ := fun _ ↦ rfl
        compat_S₂_S₅ := fun v ↦ by simp [b]
        compat_S₃_S₆ := fun _ ↦ rfl
        compat_S₃_S₅ := fun w ↦ by simp [b]
        compat_S₄_S₆ := fun _ ↦ rfl
        compat_S₄_S₅ := fun w ↦ by simp [b] }
    let dS₁v : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 0 1 0
    let dS₂v : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 0 1 0
    let dS₅v : ℝ → ℝ → Vec3 := fun v w ↦ mkVec3 0 (1 + bv v w) (bv v w)
    let dS₆v : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 0 1 0
    let dS₃w : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 0 0 1
    let dS₄w : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 0 0 1
    let dS₅w : ℝ → ℝ → Vec3 := fun v w ↦ mkVec3 0 (bw v w) (1 + bw v w)
    let dS₆w : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 0 0 1
    let printedPhi2 (u v w : ℝ) : Vec3 :=
      linearBlending.F₀ u • dS₅v v w + linearBlending.F₁ u • dS₆v v w +
      linearBlending.F₀ w • dS₁v u v + linearBlending.F₁ w • dS₂v u v -
      (linearBlending.F₀ u * linearBlending.F₀ w) • dS₁v 0 v -
      (linearBlending.F₁ u * linearBlending.F₀ w) • dS₁v 1 v -
      (linearBlending.F₀ u * linearBlending.F₁ w) • dS₂v 0 v -
      (linearBlending.F₁ u * linearBlending.F₁ w) • dS₂v 1 v
    let printedPhi3 (u v w : ℝ) : Vec3 :=
      linearBlending.F₀ u • dS₅w v w + linearBlending.F₁ u • dS₆w v w +
      linearBlending.F₀ v • dS₃w u w + linearBlending.F₁ v • dS₄w u w -
      (linearBlending.F₀ u * linearBlending.F₀ v) • dS₃w 0 w -
      (linearBlending.F₁ u * linearBlending.F₀ v) • dS₃w 1 w -
      (linearBlending.F₀ u * linearBlending.F₁ v) • dS₄w 0 w -
      (linearBlending.F₁ u * linearBlending.F₁ v) • dS₄w 1 w
    deriv (fun y ↦ coonsMap linearBlending S 0 y (1 / 4)) (1 / 4) =
        phi2 linearBlending dS₁v dS₂v dS₅v dS₆v 0 (1 / 4) (1 / 4) ∧
    deriv (fun y ↦ coonsMap linearBlending S 0 y (1 / 4)) (1 / 4) ≠
        printedPhi2 0 (1 / 4) (1 / 4) ∧
    deriv (fun z ↦ coonsMap linearBlending S 0 (1 / 4) z) (1 / 4) =
        phi3 linearBlending dS₃w dS₄w dS₅w dS₆w 0 (1 / 4) (1 / 4) ∧
    deriv (fun z ↦ coonsMap linearBlending S 0 (1 / 4) z) (1 / 4) ≠
        printedPhi3 0 (1 / 4) (1 / 4) := by
  intro b bv bw S dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w printedPhi2 printedPhi3
  have hcoord : ∀ u v w, coonsMap linearBlending S u v w =
      mkVec3 u (v + u * b v w) (w + u * b v w) := by
    intro u v w
    ext c
    fin_cases c <;>
      (simp only [coonsMap_def, linearBlending_F₀, linearBlending_F₁, S,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
       try simp only [Fin.zero_eta, mkVec3_apply_zero];
       try simp only [Fin.mk_one, mkVec3_apply_one];
       try simp only [Fin.reduceFinMk, mkVec3_apply_two];
       ring)
  have hdv : HasDerivAt (fun y ↦ coonsMap linearBlending S 0 y (1 / 4)) (mkVec3 0 1 0) (1 / 4) := by
    have hfun : (fun y ↦ coonsMap linearBlending S 0 y (1 / 4)) =
        fun y ↦ mkVec3 0 y (1 / 4) := by
      ext y c
      rw [hcoord]
      fin_cases c <;> simp [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    rw [hfun, hasDerivAt_piLp_iff]
    intro c
    fin_cases c
    · simpa [mkVec3_apply_zero] using hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)
    · simpa [mkVec3_apply_one] using hasDerivAt_id' (1 / 4 : ℝ)
    · simpa [mkVec3_apply_two] using hasDerivAt_const (1 / 4 : ℝ) (1 / 4 : ℝ)
  have hdw : HasDerivAt (fun z ↦ coonsMap linearBlending S 0 (1 / 4) z) (mkVec3 0 0 1) (1 / 4) := by
    have hfun : (fun z ↦ coonsMap linearBlending S 0 (1 / 4) z) =
        fun z ↦ mkVec3 0 (1 / 4) z := by
      ext z c
      rw [hcoord]
      fin_cases c <;> simp [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    rw [hfun, hasDerivAt_piLp_iff]
    intro c
    fin_cases c
    · simpa [mkVec3_apply_zero] using hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)
    · simpa [mkVec3_apply_one] using hasDerivAt_const (1 / 4 : ℝ) (1 / 4 : ℝ)
    · simpa [mkVec3_apply_two] using hasDerivAt_id' (1 / 4 : ℝ)
  have hp2 : phi2 linearBlending dS₁v dS₂v dS₅v dS₆v 0 (1 / 4) (1 / 4) = mkVec3 0 1 0 := by
    ext c
    fin_cases c <;>
      (simp only [phi2_def, linearBlending_F₀, linearBlending_F₁, dS₁v, dS₂v, dS₅v, dS₆v,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
       try simp only [Fin.zero_eta, mkVec3_apply_zero];
       try simp only [Fin.mk_one, mkVec3_apply_one];
       try simp only [Fin.reduceFinMk, mkVec3_apply_two];
       norm_num)
  have hp3 : phi3 linearBlending dS₃w dS₄w dS₅w dS₆w 0 (1 / 4) (1 / 4) = mkVec3 0 0 1 := by
    ext c
    fin_cases c <;>
      (simp only [phi3_def, linearBlending_F₀, linearBlending_F₁, dS₃w, dS₄w, dS₅w, dS₆w,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
       try simp only [Fin.zero_eta, mkVec3_apply_zero];
       try simp only [Fin.mk_one, mkVec3_apply_one];
       try simp only [Fin.reduceFinMk, mkVec3_apply_two];
       norm_num)
  refine ⟨hdv.deriv.trans hp2.symm, ?_, hdw.deriv.trans hp3.symm, ?_⟩
  · intro h
    have h2 := congrArg (fun x : Vec3 ↦ x 2) h
    rw [hdv.deriv] at h2
    simp only [printedPhi2, linearBlending_F₀, linearBlending_F₁, dS₁v, dS₂v, dS₅v, dS₆v, bv,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_apply_two] at h2
    norm_num at h2
  · intro h
    have h1 := congrArg (fun x : Vec3 ↦ x 1) h
    rw [hdw.deriv] at h1
    simp only [printedPhi3, linearBlending_F₀, linearBlending_F₁, dS₃w, dS₄w, dS₅w, dS₆w, bw,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_apply_one] at h1
    norm_num at h1

/-- Jacobian determinant of a Coons volume mapping `T` at `(u, v, w)`, defined as
`det3 (∂_u T) (∂_v T) (∂_w T)` via `deriv`. -/
noncomputable def jacobianDet (T : ℝ → ℝ → ℝ → Vec3) (u v w : ℝ) : ℝ :=
  det3 (deriv (fun x ↦ T x v w) u) (deriv (fun y ↦ T u y w) v) (deriv (fun z ↦ T u v z) w)

/-- Definitional formula for `jacobianDet`. -/
theorem jacobianDet_def (T : ℝ → ℝ → ℝ → Vec3) (u v w : ℝ) :
    jacobianDet T u v w =
      det3 (deriv (fun x ↦ T x v w) u) (deriv (fun y ↦ T u y w) v)
        (deriv (fun z ↦ T u v z) w) := by rfl

end Papers.arxiv_2512_21656
