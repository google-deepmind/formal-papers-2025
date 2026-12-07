
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritwik Prabin Kalita, Anshul Prajapati,
   Punit Sharma, "On structured condition number of rational matrix functions",
   arXiv:2509.21101, https://arxiv.org/abs/2509.21101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21101.TPalindromic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# $*$-Palindromic Structured Condition Numbers (Theorem 3.11 and Remark 3.12)

This module formalizes the $*$-palindromic analysis in Section 3.4 of Kalita, Prajapati, and
Sharma (*On structured condition number of rational matrix functions*, `arXiv:2509.21101`):

1. **Theorem 3.11**: equality characterization for $\lambda \neq 0$
   (`scond_starPal_eq_ucond_iff`) and two-sided bounds with $B_2(\lambda)$
   (`one_div_pi_palB2_div_le_scond_starPal`, `quarter_palB2_div_le_scond_starPal`,
   `scond_starPal_bounds`).
2. **Remark 3.12**: universal lower comparison
   $\frac{1}{\pi}\kappa(\lambda, G) \le \kappa^{\mathrm{pal}_*}(\lambda, G)$
   (`one_div_pi_ucond_le_scond_starPal`, `quarter_ucond_le_scond_starPal`).

## Source correspondence

- Theorem 3.11: `scond_starPal_eq_ucond_iff`,
  `one_div_pi_palB2_div_le_scond_starPal`, `quarter_palB2_div_le_scond_starPal`,
  `scond_starPal_bounds`.
- Remark 3.12: `one_div_pi_ucond_le_scond_starPal`, `quarter_ucond_le_scond_starPal`.
-/

public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Complex

section StarPalindromic

variable {d m n : ℕ}

/-- **Theorem 3.11** (equality characterization, $\lambda \neq 0$):
For a $*$-palindromic RMF $G$ and $\lambda \neq 0$,
$\kappa^{\mathrm{pal}_*}(\lambda, G) = \kappa(\lambda, G)$ if and only if $x^* y = 0$ or
$\mathrm{sign}(w_j(\lambda))^2 = \mathrm{sign}(\lambda^d)$ for all $j = 1, \dots, m$
(equivalently $\arg(w_j(\lambda)) - \frac{d}{2}\arg(\lambda) \in \pi\mathbb{Z}$). -/
theorem scond_starPal_eq_ucond_iff (G : RationalMatrixFunction d m n)
    {lam : ℂ} (hlam : lam ≠ 0)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond (starPalSet d m n) G lam x y = ucond G lam x y ↔
      ⟪x, y⟫_ℂ = 0 ∨
        ∀ j : Fin m, (csign (G.weight j lam)) ^ 2 = csign (lam ^ d) := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  rw [scond_eq_ucond_iff starPalSet_isRealSubspace G hlam hassump htrip]
  constructor
  · rintro ⟨ω, dG, hω, hdGPal, hdGball, hpoly, hrat⟩
    by_cases hxy : ⟪x, y⟫_ℂ = 0
    · exact Or.inl hxy
    · right
      have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (hω.symm ▸ one_ne_zero)
      have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0] at hx1
      have h0_pair := (exists_mulVec_and_conjTranspose_mulVec_eq_iff hx_ne
        ((ω * csign (lam ^ (0 : Fin (d + 1)).1)) • y)
        ((ω * csign (lam ^ (0 : Fin (d + 1)).rev.1)) • y)).mp
        ⟨dG.dPoly 0, hpoly 0, by rw [hdGPal.1 0]; exact hpoly (0 : Fin (d + 1)).rev⟩
      simp only [Fin.val_zero, pow_zero, csign_one, mul_one, Fin.rev_zero, Fin.val_last,
        inner_smul_right, inner_smul_left] at h0_pair
      have hstar_eq : star ω * star ⟪x, y⟫_ℂ = ω * csign (lam ^ d) * ⟪x, y⟫_ℂ := by
        have hcs_star : csign (lam ^ d) * star (csign (lam ^ d)) = 1 := by
          rw [mul_comm]; exact star_mul_self_of_norm_one (norm_csign _)
        have hyx : ⟪y, x⟫_ℂ = star ⟪x, y⟫_ℂ := by
          rw [← inner_conj_symm y x, starRingEnd_apply]
        simp only [map_mul, ← Complex.star_def, hyx] at h0_pair
        calc star ω * star ⟪x, y⟫_ℂ
            = (csign (lam ^ d) * star (csign (lam ^ d))) * (star ω * star ⟪x, y⟫_ℂ) := by
                rw [hcs_star, one_mul]
          _ = csign (lam ^ d) * (star ω * star (csign (lam ^ d)) * star ⟪x, y⟫_ℂ) := by ring
          _ = csign (lam ^ d) * (ω * ⟪x, y⟫_ℂ) := by rw [← h0_pair]
          _ = ω * csign (lam ^ d) * ⟪x, y⟫_ℂ := by ring
      intro j
      have hj_herm := (exists_hermitian_mulVec_eq_iff hx_ne
        ((ω * csign (G.weight j lam)) • y)).mp ⟨dG.dRat j, hdGPal.2 j, hrat j⟩
      rw [inner_smul_right] at hj_herm
      have hj_real : star (ω * csign (G.weight j lam) * ⟪x, y⟫_ℂ) =
          ω * csign (G.weight j lam) * ⟪x, y⟫_ℂ :=
        Complex.conj_eq_iff_im.mpr hj_herm
      rw [star_mul', star_mul'] at hj_real
      have hstep : star (csign (G.weight j lam)) * (ω * csign (lam ^ d) * ⟪x, y⟫_ℂ) =
          ω * csign (G.weight j lam) * ⟪x, y⟫_ℂ := by
        calc star (csign (G.weight j lam)) * (ω * csign (lam ^ d) * ⟪x, y⟫_ℂ)
            = star (csign (G.weight j lam)) * (star ω * star ⟪x, y⟫_ℂ) := by rw [hstar_eq]
          _ = star ω * star (csign (G.weight j lam)) * star ⟪x, y⟫_ℂ := by ring
          _ = ω * csign (G.weight j lam) * ⟪x, y⟫_ℂ := hj_real
      have hcancel1 : star (csign (G.weight j lam)) * (ω * csign (lam ^ d)) =
          ω * csign (G.weight j lam) := by
        apply mul_right_cancel₀ hxy
        calc star (csign (G.weight j lam)) * (ω * csign (lam ^ d)) * ⟪x, y⟫_ℂ
            = star (csign (G.weight j lam)) * (ω * csign (lam ^ d) * ⟪x, y⟫_ℂ) := by ring
          _ = ω * csign (G.weight j lam) * ⟪x, y⟫_ℂ := hstep
      have hcancel2 : star (csign (G.weight j lam)) * csign (lam ^ d) =
          csign (G.weight j lam) := by
        apply mul_left_cancel₀ hω_ne
        calc ω * (star (csign (G.weight j lam)) * csign (lam ^ d))
            = star (csign (G.weight j lam)) * (ω * csign (lam ^ d)) := by ring
          _ = ω * csign (G.weight j lam) := hcancel1
      have hcs_w : csign (G.weight j lam) * star (csign (G.weight j lam)) = 1 := by
        rw [mul_comm]; exact star_mul_self_of_norm_one (norm_csign _)
      calc (csign (G.weight j lam)) ^ 2
          = csign (G.weight j lam) * csign (G.weight j lam) := sq _
        _ = csign (G.weight j lam) * (star (csign (G.weight j lam)) * csign (lam ^ d)) := by
            rw [hcancel2]
        _ = (csign (G.weight j lam) * star (csign (G.weight j lam))) * csign (lam ^ d) := by ring
        _ = csign (lam ^ d) := by rw [hcs_w, one_mul]
  · intro hcond
    by_cases hxy0 : ⟪x, y⟫_ℂ = 0
    · have hyx0 : ⟪y, x⟫_ℂ = 0 := by
        rw [← inner_conj_symm y x, hxy0, map_zero]
      have hpair : ∀ k : Fin (d + 1), k.1 < k.rev.1 →
          ∃ A : Matrix (Fin n) (Fin n) ℂ, ‖A‖ ≤ 1 ∧
            A.toEuclideanLin x = csign (lam ^ k.1) • y ∧
            Aᴴ.toEuclideanLin x = csign (lam ^ k.rev.1) • y := fun k _ ↦
        exists_l2OpNorm_le_one_palindromic_star hx1 hy1
          (norm_csign _) (norm_csign _) (by simp [hxy0, hyx0])
      have hmid : ∀ k : Fin (d + 1),
          ∃ B : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian ∧ ‖B‖ ≤ 1 ∧
            B.toEuclideanLin x = csign (lam ^ k.1) • y := fun k ↦
        exists_l2OpNorm_le_one_hermitian_mulVec_eq hx1
          (by rw [norm_smul, norm_csign, hy1, mul_one]) (by simp [inner_smul_right, hxy0])
      have hratEx : ∀ j : Fin m,
          ∃ E : Matrix (Fin n) (Fin n) ℂ, E.IsHermitian ∧ ‖E‖ ≤ 1 ∧
            E.toEuclideanLin x = csign (G.weight j lam) • y := fun j ↦
        exists_l2OpNorm_le_one_hermitian_mulVec_eq hx1
          (by rw [norm_smul, norm_csign, hy1, mul_one]) (by simp [inner_smul_right, hxy0])
      let dPoly : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
        if hk1 : k.1 < k.rev.1 then (hpair k hk1).choose
        else if hk2 : k.rev.1 < k.1 then (hpair k.rev (by simpa using hk2)).chooseᴴ
        else (hmid k).choose
      refine ⟨1, ⟨dPoly, fun j ↦ (hratEx j).choose⟩, norm_one,
        ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.1⟩,
        ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.2.1⟩, fun k ↦ ?_, fun j ↦ ?_⟩
      · rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · have hnot : ¬ k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; omega
          simp only [dPoly, dite_eq_left hlt, dite_eq_right hnot, Fin.rev_rev]
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          have hnot2 : ¬ k.rev.1 < k.1 := by omega
          have hkeq : k.rev = k := Fin.ext heq.symm
          rw [hkeq]
          simp only [dPoly, dite_eq_right hnot1, dite_eq_right hnot2]
          exact (hmid k).choose_spec.1.eq
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          have hlt' : k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt
          simp only [dPoly, dite_eq_right hnot1, dite_eq_left hgt, dite_eq_left hlt',
            Matrix.conjTranspose_conjTranspose]
      · dsimp only [dPoly]
        split_ifs with hk1 hk2
        · exact (hpair k hk1).choose_spec.1
        · exact (l2OpNorm_conjTranspose_le _).trans
            (hpair k.rev (by simpa using hk2)).choose_spec.1
        · exact (hmid k).choose_spec.2.1
      · rw [one_mul]
        rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · simp only [dPoly, dite_eq_left hlt]
          exact (hpair k hlt).choose_spec.2.1
        · have hnot : ¬ k.1 < k.rev.1 := by omega
          have hnot2 : ¬ k.rev.1 < k.1 := by omega
          simp only [dPoly, dite_eq_right hnot, dite_eq_right hnot2]
          exact (hmid k).choose_spec.2.2
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          simp only [dPoly, dite_eq_right hnot1, dite_eq_left hgt]
          have hrev_spec := (hpair k.rev (by rw [Fin.rev_rev]; exact hgt)).choose_spec.2.2
          simpa using hrev_spec
      · rw [one_mul]
        exact (hratEx j).choose_spec.2.2
    · have hphase : ∀ j : Fin m, (csign (G.weight j lam)) ^ 2 = csign (lam ^ d) :=
        hcond.resolve_left hxy0
      let α : ℂ := csign (lam ^ d) * (star (csign ⟪x, y⟫_ℂ)) ^ 2
      have hα_norm : ‖α‖ = 1 := by
        simp [α, norm_csign]
      let θ : ℝ := Complex.arg α / 2
      let η : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      let ω : ℂ := star η
      have hη_norm : ‖η‖ = 1 := by
        dsimp only [η]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hω : ‖ω‖ = 1 := by rw [norm_star, hη_norm]
      have hη_sq : η ^ 2 = α := by
        rw [sq, ← Complex.exp_add]
        have h2θ : Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) =
            (Complex.arg α : ℂ) * Complex.I := by
          simp only [θ, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
        rw [h2θ]
        have hpolar := Complex.norm_mul_exp_arg_mul_I α
        rw [hα_norm, Complex.ofReal_one, one_mul] at hpolar
        exact hpolar
      have hη_star : star η * η = 1 := star_mul_self_of_norm_one hη_norm
      have hcs_xy_star : star (csign ⟪x, y⟫_ℂ) * csign ⟪x, y⟫_ℂ = 1 :=
        star_mul_self_of_norm_one (norm_csign _)
      have hxy_polar : ⟪x, y⟫_ℂ = star (csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ) := by
        calc ⟪x, y⟫_ℂ = (star (csign ⟪x, y⟫_ℂ) * csign ⟪x, y⟫_ℂ) * ⟪x, y⟫_ℂ := by
                rw [hcs_xy_star, one_mul]
          _ = star (csign ⟪x, y⟫_ℂ) * (csign ⟪x, y⟫_ℂ * ⟪x, y⟫_ℂ) := by ring
          _ = star (csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ) := by rw [csign_mul_self]
      have hyx_polar : ⟪y, x⟫_ℂ = csign ⟪x, y⟫_ℂ * (‖⟪x, y⟫_ℂ‖ : ℂ) := by
        calc ⟪y, x⟫_ℂ = star ⟪x, y⟫_ℂ := by rw [← inner_conj_symm y x, starRingEnd_apply]
          _ = star (star (csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ)) := by
              conv_lhs => arg 1; rw [hxy_polar]
          _ = csign ⟪x, y⟫_ℂ * (‖⟪x, y⟫_ℂ‖ : ℂ) := by
              rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
      have hpair : ∀ k : Fin (d + 1), k.1 < k.rev.1 →
          ∃ A : Matrix (Fin n) (Fin n) ℂ, ‖A‖ ≤ 1 ∧
            A.toEuclideanLin x = (ω * csign (lam ^ k.1)) • y ∧
            Aᴴ.toEuclideanLin x = (ω * csign (lam ^ k.rev.1)) • y := by
        intro k _
        refine exists_l2OpNorm_le_one_palindromic_star hx1 hy1
          (by rw [norm_mul, hω, norm_csign, mul_one])
          (by rw [norm_mul, hω, norm_csign, mul_one]) ?_
        have hk_sum : k.1 + k.rev.1 = d := by simp [Fin.val_rev]; omega
        have hcs_prod : csign (lam ^ k.1) * csign (lam ^ k.rev.1) = csign (lam ^ d) := by
          rw [← csign_mul (pow_ne_zero _ hlam) (pow_ne_zero _ hlam), ← pow_add, hk_sum]
        have hcs_rev_star : star (csign (lam ^ k.rev.1)) * csign (lam ^ k.rev.1) = 1 :=
          star_mul_self_of_norm_one (norm_csign _)
        have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (hη_norm.symm ▸ one_ne_zero)
        have hcs_rev_ne : csign (lam ^ k.rev.1) ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [norm_csign]; exact one_ne_zero)
        apply mul_left_cancel₀ (mul_ne_zero hη_ne hcs_rev_ne)
        rw [hxy_polar, hyx_polar]
        calc (η * csign (lam ^ k.rev.1)) *
              ((ω * csign (lam ^ k.1)) * (star (csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ)))
            = (star η * η) * (csign (lam ^ k.1) * csign (lam ^ k.rev.1)) *
                star (csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ) := by dsimp [ω]; ring
          _ = 1 * csign (lam ^ d) * star (csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ) := by
              rw [hη_star, hcs_prod]
          _ = csign (lam ^ d) * star (csign ⟪x, y⟫_ℂ) *
                (star (csign ⟪x, y⟫_ℂ) * csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ) := by
              rw [hcs_xy_star]; ring
          _ = α * 1 * csign ⟪x, y⟫_ℂ * (‖⟪x, y⟫_ℂ‖ : ℂ) := by dsimp only [α]; ring
          _ = η ^ 2 * (star (csign (lam ^ k.rev.1)) * csign (lam ^ k.rev.1)) *
                csign ⟪x, y⟫_ℂ * (‖⟪x, y⟫_ℂ‖ : ℂ) := by rw [← hη_sq, hcs_rev_star]
          _ = (η * csign (lam ^ k.rev.1)) *
                (star (ω * csign (lam ^ k.rev.1)) * (csign ⟪x, y⟫_ℂ * (‖⟪x, y⟫_ℂ‖ : ℂ))) := by
              dsimp [ω]; simp only [← Complex.star_def, star_mul', star_star]; ring
      have hmid : ∀ k : Fin (d + 1), k.1 = k.rev.1 →
          ∃ B : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian ∧ ‖B‖ ≤ 1 ∧
            B.toEuclideanLin x = (ω * csign (lam ^ k.1)) • y := by
        intro k hkeq
        refine exists_l2OpNorm_le_one_hermitian_mulVec_eq hx1
          (by rw [norm_smul, norm_mul, hω, norm_csign, hy1, mul_one, mul_one]) ?_
        rw [inner_smul_right, hxy_polar]
        have hk_sum : k.1 + k.rev.1 = d := by simp [Fin.val_rev]; omega
        have hcs_sq : (csign (lam ^ k.1)) ^ 2 = csign (lam ^ d) := by
          calc (csign (lam ^ k.1)) ^ 2
              = csign (lam ^ k.1) * csign (lam ^ k.rev.1) := by rw [← hkeq, sq]
            _ = csign (lam ^ d) := by
                rw [← csign_mul (pow_ne_zero _ hlam) (pow_ne_zero _ hlam), ← pow_add, hk_sum]
        let u := ω * csign (lam ^ k.1) * star (csign ⟪x, y⟫_ℂ)
        have hu_sq : u ^ 2 = 1 := by
          calc u ^ 2
              = (star η) ^ 2 * (csign (lam ^ k.1)) ^ 2 * (star (csign ⟪x, y⟫_ℂ)) ^ 2 := by
                  dsimp [u, ω]; ring
            _ = (star η) ^ 2 * α := by
                  dsimp only [α]; rw [hcs_sq]; ring
            _ = (star η) ^ 2 * η ^ 2 := by rw [← hη_sq]
            _ = (star η * η) ^ 2 := by ring
            _ = 1 := by rw [hη_star, one_pow]
        have hu_im : u.im = 0 := by
          rcases sq_eq_one_iff.mp hu_sq with h1 | h1 <;> simp [h1]
        have heq_u : ω * csign (lam ^ k.1) * (star (csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ)) =
            u * (‖⟪x, y⟫_ℂ‖ : ℂ) := by dsimp [u]; ring
        rw [heq_u, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hu_im]
        ring
      have hratEx : ∀ j : Fin m,
          ∃ E : Matrix (Fin n) (Fin n) ℂ, E.IsHermitian ∧ ‖E‖ ≤ 1 ∧
            E.toEuclideanLin x = (ω * csign (G.weight j lam)) • y := by
        intro j
        refine exists_l2OpNorm_le_one_hermitian_mulVec_eq hx1
          (by rw [norm_smul, norm_mul, hω, norm_csign, hy1, mul_one, mul_one]) ?_
        rw [inner_smul_right, hxy_polar]
        let u := ω * csign (G.weight j lam) * star (csign ⟪x, y⟫_ℂ)
        have hu_sq : u ^ 2 = 1 := by
          calc u ^ 2
              = (star η) ^ 2 * (csign (G.weight j lam)) ^ 2 * (star (csign ⟪x, y⟫_ℂ)) ^ 2 := by
                  dsimp [u, ω]; ring
            _ = (star η) ^ 2 * α := by
                  dsimp only [α]; rw [hphase j]; ring
            _ = (star η) ^ 2 * η ^ 2 := by rw [← hη_sq]
            _ = (star η * η) ^ 2 := by ring
            _ = 1 := by rw [hη_star, one_pow]
        have hu_im : u.im = 0 := by
          rcases sq_eq_one_iff.mp hu_sq with h1 | h1 <;> simp [h1]
        have heq_u : ω * csign (G.weight j lam) * (star (csign ⟪x, y⟫_ℂ) * (‖⟪x, y⟫_ℂ‖ : ℂ)) =
            u * (‖⟪x, y⟫_ℂ‖ : ℂ) := by dsimp [u]; ring
        rw [heq_u, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hu_im]
        ring
      let dPoly : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
        if hk1 : k.1 < k.rev.1 then (hpair k hk1).choose
        else if hk2 : k.rev.1 < k.1 then (hpair k.rev (by simpa using hk2)).chooseᴴ
        else (hmid k (by omega)).choose
      refine ⟨ω, ⟨dPoly, fun j ↦ (hratEx j).choose⟩, hω,
        ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.1⟩,
        ⟨fun k ↦ ?_, fun j ↦ (hratEx j).choose_spec.2.1⟩, fun k ↦ ?_,
        fun j ↦ (hratEx j).choose_spec.2.2⟩
      · rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · have hnot : ¬ k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; omega
          simp only [dPoly, dite_eq_left hlt, dite_eq_right hnot, Fin.rev_rev]
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          have hnot2 : ¬ k.rev.1 < k.1 := by omega
          have hkeq : k.rev = k := Fin.ext heq.symm
          rw [hkeq]
          simp only [dPoly, dite_eq_right hnot1, dite_eq_right hnot2]
          exact (hmid k heq).choose_spec.1.eq
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          have hlt' : k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt
          simp only [dPoly, dite_eq_right hnot1, dite_eq_left hgt, dite_eq_left hlt',
            Matrix.conjTranspose_conjTranspose]
      · dsimp only [dPoly]
        split_ifs with hk1 hk2
        · exact (hpair k hk1).choose_spec.1
        · exact (l2OpNorm_conjTranspose_le _).trans
            (hpair k.rev (by simpa using hk2)).choose_spec.1
        · exact (hmid k (by omega)).choose_spec.2.1
      · rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · simp only [dPoly, dite_eq_left hlt]
          exact (hpair k hlt).choose_spec.2.1
        · have hnot : ¬ k.1 < k.rev.1 := by omega
          have hnot2 : ¬ k.rev.1 < k.1 := by omega
          simp only [dPoly, dite_eq_right hnot, dite_eq_right hnot2]
          exact (hmid k heq).choose_spec.2.2
        · have hnot1 : ¬ k.1 < k.rev.1 := by omega
          simp only [dPoly, dite_eq_right hnot1, dite_eq_left hgt]
          have hrev_spec := (hpair k.rev (by rw [Fin.rev_rev]; exact hgt)).choose_spec.2.2
          simpa using hrev_spec

/-- Lower bound for $*$-palindromic perturbations:
$\frac{1}{\pi} \frac{B_2(\lambda)}{|y^* G'(\lambda) x|} \le
\kappa^{\mathrm{pal}_*}(\lambda, G)$. -/
theorem one_div_pi_palB2_div_le_scond_starPal (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    (1 / Real.pi : ℝ) * (palB2 d m G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖) ≤
      scond (starPalSet d m n) G lam x y := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  let denom : ℝ := ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖
  let L := Finset.univ.filter (fun k : Fin (d + 1) ↦ k.1 ≤ k.rev.1)
  have hmemL : ∀ k : Fin (d + 1), k.1 ≤ k.rev.1 → k ∈ L := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  let φ : ℂ := csign ⟪x, y⟫_ℂ
  have hφ_norm : ‖φ‖ = 1 := norm_csign _
  have hH_ex : ∃ H : Matrix (Fin n) (Fin n) ℂ,
      H.IsHermitian ∧ ‖H‖ ≤ 1 ∧ ⟪y, H.toEuclideanLin x⟫_ℂ = φ := by
    have hmem := (mem_structuredBilinearImage_hermitian_iff hx1 hy1 φ).mpr
      ⟨1, 0, by norm_num, by simp [φ]⟩
    exact hmem
  have hK_ex : ∃ K : Matrix (Fin n) (Fin n) ℂ,
      IsSkewHermitian K ∧ ‖K‖ ≤ 1 ∧ ⟪y, K.toEuclideanLin x⟫_ℂ = φ * Complex.I := by
    have hmem := (mem_structuredBilinearImage_skewHermitian_iff hx1 hy1 (φ * Complex.I)).mpr
      ⟨0, 1, by norm_num, by simp [φ]⟩
    exact hmem
  let H := hH_ex.choose
  let K := hK_ex.choose
  have hH_herm : H.IsHermitian := hH_ex.choose_spec.1
  have hH_norm : ‖H‖ ≤ 1 := hH_ex.choose_spec.2.1
  have hH_yx : ⟪y, H.toEuclideanLin x⟫_ℂ = φ := hH_ex.choose_spec.2.2
  have hK_skew : IsSkewHermitian K := hK_ex.choose_spec.1
  have hK_norm : ‖K‖ ≤ 1 := hK_ex.choose_spec.2.1
  have hK_yx : ⟪y, K.toEuclideanLin x⟫_ℂ = φ * Complex.I := hK_ex.choose_spec.2.2
  let I := (L × Fin 2) ⊕ Fin m
  let f : I → ℂ := fun i ↦ match i with
    | Sum.inl (k, idx) =>
      if idx = 0 then
        ((if k.1.1 < k.1.rev.1 then (1 : ℝ) else 1 / 2) : ℂ) * φ *
          (lam ^ k.1.1 + lam ^ k.1.rev.1)
      else
        ((if k.1.1 < k.1.rev.1 then (1 : ℝ) else 0) : ℂ) * (φ * Complex.I) *
          (lam ^ k.1.1 - lam ^ k.1.rev.1)
    | Sum.inr j => φ * G.weight j lam
  have hf_sum : ∑ i : I, ‖f i‖ = palB2 d m G lam := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, one_ne_zero]
    have hL_sum : ∑ k : L,
        (‖((if k.1.1 < k.1.rev.1 then (1 : ℝ) else 1 / 2) : ℂ) * φ *
            (lam ^ k.1.1 + lam ^ k.1.rev.1)‖ +
          ‖((if k.1.1 < k.1.rev.1 then (1 : ℝ) else 0) : ℂ) * (φ * Complex.I) *
            (lam ^ k.1.1 - lam ^ k.1.rev.1)‖) =
        (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
          (‖lam ^ k.1 + lam ^ k.rev.1‖ + ‖lam ^ k.1 - lam ^ k.rev.1‖) := by
      rw [sum_fin_pal_fold_real _ (fun k ↦ by
        simp [Fin.rev_rev, norm_sub_rev, add_comm])]
      rw [← Finset.sum_coe_sort L]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hlt
      · simp [hφ_norm, Complex.norm_I]
      · have heq : k.1.rev = k.1 :=
          Fin.ext (le_antisymm (not_lt.mp hlt) (Finset.mem_filter.mp k.2).2)
        simp [heq, hφ_norm]
    have hR_sum : ∑ j : Fin m, ‖φ * G.weight j lam‖ = ∑ j : Fin m, ‖G.weight j lam‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, hφ_norm, one_mul]
    rw [hL_sum, hR_sum, palB2_def]
  obtain ⟨σ, hσ_sign, hσ_ge⟩ := exists_signs_norm_sum_ge_two_div_pi Finset.univ f
  let a₀ : Fin (d + 1) → ℝ := fun k ↦
    if hk : k.1 ≤ k.rev.1 then σ (Sum.inl (⟨k, hmemL k hk⟩, 0)) else 0
  let a₁ : Fin (d + 1) → ℝ := fun k ↦
    if hlt : k.1 < k.rev.1 then σ (Sum.inl (⟨k, hmemL k hlt.le⟩, 1)) else 0
  have ha₀_norm : ∀ k : Fin (d + 1), k.1 ≤ k.rev.1 → |a₀ k| = 1 := fun k hk ↦ by
    simp only [a₀, dite_eq_left hk]; exact hσ_sign _
  have ha₁_norm : ∀ k : Fin (d + 1), |a₁ k| ≤ 1 := fun k ↦ by
    dsimp only [a₁]; split_ifs with hlt
    · exact (hσ_sign _).le
    · norm_num
  have ha₁_zero : ∀ k : Fin (d + 1), ¬ k.1 < k.rev.1 → a₁ k = 0 := fun k hnot ↦ by
    simp only [a₁, dite_eq_right hnot]
  let dPoly : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    if k.1 ≤ k.rev.1 then
      (1 / 2 : ℂ) • ((a₀ k : ℂ) • H + (a₁ k : ℂ) • K)
    else
      ((1 / 2 : ℂ) • ((a₀ k.rev : ℂ) • H + (a₁ k.rev : ℂ) • K))ᴴ
  let dG : PerturbationTuple d m n :=
    ⟨dPoly, fun j ↦ ((1 / 2 : ℂ) * (σ (Sum.inr j) : ℂ)) • H⟩
  have hdG_pal : dG ∈ starPalSet d m n := by
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
      · have hle : k.1 ≤ k.rev.1 := hlt.le
        have hnot : ¬ k.rev.1 ≤ k.rev.rev.1 := by rw [Fin.rev_rev]; omega
        simp only [dG, dPoly, ite_eq_left hle, ite_eq_right hnot, Fin.rev_rev]
      · have hle : k.1 ≤ k.rev.1 := by omega
        have hnot : ¬ k.1 < k.rev.1 := by omega
        have hkeq : k.rev = k := Fin.ext heq.symm
        simp only [dG, dPoly, ite_eq_left hle, ha₁_zero k hnot, Complex.ofReal_zero, zero_smul,
          add_zero, Matrix.conjTranspose_smul, Complex.star_def, map_div₀, map_one, map_ofNat,
          Complex.conj_ofReal, hH_herm.eq, hkeq]
      · have hnot : ¬ k.1 ≤ k.rev.1 := not_le.mpr hgt
        have hle' : k.rev.1 ≤ k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt.le
        simp only [dG, dPoly, ite_eq_right hnot, ite_eq_left hle',
          Matrix.conjTranspose_conjTranspose]
    · dsimp only [dG]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, map_mul, map_div₀,
        map_one, map_ofNat, Complex.conj_ofReal, hH_herm.eq]
  have hdG_ball : dG.InUnitBall := by
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · have hhalf_bound : ∀ k' : Fin (d + 1), k'.1 ≤ k'.rev.1 →
          ‖(1 / 2 : ℂ) • ((a₀ k' : ℂ) • H + (a₁ k' : ℂ) • K)‖ ≤ 1 := by
        intro k' hk'
        rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat]
        have h1 : ‖(a₀ k' : ℂ) • H‖ ≤ 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ha₀_norm k' hk', one_mul]
          exact hH_norm
        have h2 : ‖(a₁ k' : ℂ) • K‖ ≤ 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [ha₁_norm k', hK_norm, norm_nonneg K]
        have h3 : ‖(a₀ k' : ℂ) • H + (a₁ k' : ℂ) • K‖ ≤ 2 := by
          linarith [norm_add_le ((a₀ k' : ℂ) • H) ((a₁ k' : ℂ) • K)]
        linarith
      dsimp only [dG, dPoly]
      split_ifs with hk
      · exact hhalf_bound k hk
      · exact (l2OpNorm_conjTranspose_le _).trans
          (hhalf_bound k.rev (by rw [Fin.rev_rev]; omega))
    · dsimp only [dG]
      rw [norm_smul, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, hσ_sign, mul_one]
      nlinarith [hH_norm, norm_nonneg H]
  have heval_eq :
      ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ = (1 / 2 : ℂ) * ∑ i : I, (σ i : ℂ) * f i := by
    rw [inner_evalAt_eq, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_add]
    simp only [Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, one_ne_zero]
    congr 1
    · let g : Fin (d + 1) → ℂ := fun k ↦
        if k.1 < k.rev.1 then
          (a₀ k : ℂ) * φ * (lam ^ k.1 + lam ^ k.rev.1) +
            (a₁ k : ℂ) * (φ * Complex.I) * (lam ^ k.1 - lam ^ k.rev.1)
        else if k.rev.1 < k.1 then
          (a₀ k.rev : ℂ) * φ * (lam ^ k.rev.1 + lam ^ k.1) +
            (a₁ k.rev : ℂ) * (φ * Complex.I) * (lam ^ k.rev.1 - lam ^ k.1)
        else
          (a₀ k : ℂ) * φ * (lam ^ k.1 + lam ^ k.rev.1)
      have hfold := sum_fin_pal_fold g (fun k ↦ by
        rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
        · have hnot : ¬ k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; omega
          simp only [g, ite_eq_left hlt, ite_eq_right hnot, Fin.rev_rev]
        · have hkeq : k.rev = k := Fin.ext heq.symm
          rw [hkeq]
        · have hnot : ¬ k.1 < k.rev.1 := by omega
          have hlt' : k.rev.1 < k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt
          simp only [g, ite_eq_right hnot, ite_eq_left hgt, ite_eq_left hlt', Fin.rev_rev])
      have hLHS : ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
          (1 / 4 : ℂ) * ∑ k : Fin (d + 1), g k := by
        have hpair_sum :
            (2 : ℂ) * ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
              ∑ k : Fin (d + 1),
                (lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ +
                  lam ^ k.rev.1 * ⟪y, (dG.dPoly k.rev).toEuclideanLin x⟫_ℂ) := by
          have hrev_sum :
              ∑ k : Fin (d + 1), lam ^ k.rev.1 * ⟪y, (dG.dPoly k.rev).toEuclideanLin x⟫_ℂ =
                ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ :=
            Equiv.sum_comp Fin.revPerm (fun k : Fin (d + 1) ↦
              lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ)
          rw [Finset.sum_add_distrib, hrev_sum, two_mul]
        have hplain_inner : ∀ u v : ℝ,
            ⟪y, ((1 / 2 : ℂ) • ((u : ℂ) • H + (v : ℂ) • K)).toEuclideanLin x⟫_ℂ =
              (1 / 2 : ℂ) * ((u : ℂ) * φ + (v : ℂ) * (φ * Complex.I)) := fun u v ↦ by
          simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
            inner_smul_right, inner_add_right, hH_yx, hK_yx]
        have hconj_inner : ∀ u v : ℝ,
            ⟪y, (((1 / 2 : ℂ) • ((u : ℂ) • H + (v : ℂ) • K))ᴴ).toEuclideanLin x⟫_ℂ =
              (1 / 2 : ℂ) * ((u : ℂ) * φ - (v : ℂ) * (φ * Complex.I)) := fun u v ↦ by
          have hH_ct : (((1 / 2 : ℂ) • ((u : ℂ) • H + (v : ℂ) • K))ᴴ) =
              (1 / 2 : ℂ) • ((u : ℂ) • H + ((-v : ℝ) : ℂ) • K) := by
            rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
              Matrix.conjTranspose_smul, Complex.star_def, map_div₀, map_one, map_ofNat,
              Complex.conj_ofReal, Complex.conj_ofReal, hH_herm.eq, hK_skew,
              Complex.ofReal_neg, smul_neg, neg_smul]
          rw [hH_ct, hplain_inner, Complex.ofReal_neg]
          ring
        have hterm : ∀ k : Fin (d + 1),
            lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ +
              lam ^ k.rev.1 * ⟪y, (dG.dPoly k.rev).toEuclideanLin x⟫_ℂ =
                (1 / 2 : ℂ) * g k := by
          intro k
          rcases lt_trichotomy k.1 k.rev.1 with hlt | heq | hgt
          · have hle : k.1 ≤ k.rev.1 := hlt.le
            have hnot : ¬ k.rev.1 ≤ k.rev.rev.1 := by rw [Fin.rev_rev]; omega
            simp only [g, dG, dPoly, ite_eq_left hle, ite_eq_right hnot, ite_eq_left hlt,
              Fin.rev_rev, hplain_inner, hconj_inner]
            ring
          · have hle : k.1 ≤ k.rev.1 := by omega
            have hnot1 : ¬ k.1 < k.rev.1 := by omega
            have hkeq : k.rev = k := Fin.ext heq.symm
            have hdPoly_eq :
                ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ = (1 / 2 : ℂ) * (a₀ k : ℂ) * φ := by
              have h0 := hplain_inner (a₀ k) 0
              simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_mul] at h0
              dsimp only [dG, dPoly]
              rw [ite_eq_left hle, ha₁_zero k hnot1]
              simp only [Complex.ofReal_zero, zero_smul, add_zero]
              rw [h0]; ring
            have hdPoly_rev_eq :
                ⟪y, (dG.dPoly k.rev).toEuclideanLin x⟫_ℂ = (1 / 2 : ℂ) * (a₀ k : ℂ) * φ := by
              rw [hkeq]; exact hdPoly_eq
            have hg_eq : g k = (a₀ k : ℂ) * φ * (lam ^ k.1 + lam ^ k.rev.1) := by
              simp only [g, ite_eq_right hnot1, hkeq, lt_irrefl, ↓reduceIte]
            rw [hdPoly_eq, hdPoly_rev_eq, hg_eq, hkeq]
            ring
          · have hnot1 : ¬ k.1 < k.rev.1 := by omega
            have hnot2 : ¬ k.1 ≤ k.rev.1 := not_le.mpr hgt
            have hle' : k.rev.1 ≤ k.rev.rev.1 := by rw [Fin.rev_rev]; exact hgt.le
            simp only [g, dG, dPoly, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hle',
              ite_eq_left hgt, hplain_inner, hconj_inner]
            ring
        calc ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ
            = (1 / 2 : ℂ) * ((2 : ℂ) *
                ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ) := by ring
          _ = (1 / 2 : ℂ) * ∑ k : Fin (d + 1), (1 / 2 : ℂ) * g k := by
              rw [hpair_sum, Finset.sum_congr rfl fun k _ ↦ hterm k]
          _ = (1 / 4 : ℂ) * ∑ k : Fin (d + 1), g k := by
              rw [← Finset.mul_sum]; ring
      have hquarter_g : (1 / 4 : ℂ) * ∑ k : Fin (d + 1), g k =
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * ∑ k : Fin (d + 1), g k) := by ring
      rw [hLHS, hquarter_g, hfold, ← Finset.sum_coe_sort L]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_le : k.1.1 ≤ k.1.rev.1 := (Finset.mem_filter.mp k.2).2
      have ha₀_k : a₀ k.1 = σ (Sum.inl (k, 0)) := by
        simp only [a₀, dite_eq_left hk_le]
      split_ifs with hlt
      · have ha₁_k : a₁ k.1 = σ (Sum.inl (k, 1)) := by
          simp only [a₁, dite_eq_left hlt]
        simp only [g, ite_eq_left hlt, ha₀_k, ha₁_k, Complex.ofReal_one, one_mul]
        ring
      · have heq : k.1.rev = k.1 := Fin.ext (le_antisymm (not_lt.mp hlt) hk_le)
        simp only [g, ite_eq_right hlt, ha₀_k, heq, lt_irrefl, ↓reduceIte, sub_self,
          mul_zero, add_zero]
        ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dG, map_smul, LinearMap.smul_apply, inner_smul_right, hH_yx]
      ring
  have hle_sup : ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ ≤
      sSup {r : ℝ | ∃ dG' ∈ starPalSet d m n, dG'.InUnitBall ∧
        r = ‖⟪y, (dG'.evalAt G lam).toEuclideanLin x⟫_ℂ‖} :=
    le_csSup (scond_set_nonempty_bddAbove starPalSet_isRealSubspace.zero_mem G lam hx1 hy1).2
      ⟨dG, hdG_pal, hdG_ball, rfl⟩
  have hnorm_half : ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ =
      (1 / 2 : ℝ) * ‖∑ i : I, (σ i : ℂ) * f i‖ := by
    rw [heval_eq, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
  have hone_div_pi : (1 / Real.pi : ℝ) * palB2 d m G lam ≤
      ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ := by
    rw [hnorm_half, ← hf_sum]
    have hmul := mul_le_mul_of_nonneg_left hσ_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (1 / Real.pi : ℝ) * ∑ i : I, ‖f i‖
        = (1 / 2 : ℝ) * ((2 / Real.pi : ℝ) * ∑ i : I, ‖f i‖) := by ring
      _ ≤ (1 / 2 : ℝ) * ‖∑ i : I, (σ i : ℂ) * f i‖ := hmul
  rw [scond_eq_scondVar starPalSet_isRealSubspace.toIsRealCone G hsimple htrip, scondVar_def]
  calc (1 / Real.pi : ℝ) * (palB2 d m G lam / denom)
      = ((1 / Real.pi : ℝ) * palB2 d m G lam) / denom := by ring
    _ ≤ ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ / denom :=
        div_le_div_of_nonneg_right hone_div_pi (norm_nonneg _)
    _ ≤ sSup {r : ℝ | ∃ dG' ∈ starPalSet d m n, dG'.InUnitBall ∧
          r = ‖⟪y, (dG'.evalAt G lam).toEuclideanLin x⟫_ℂ‖} / denom :=
        div_le_div_of_nonneg_right hle_sup (norm_nonneg _)

/-- Corollary lower bound for $*$-palindromic perturbations:
$\frac{1}{4} \frac{B_2(\lambda)}{|y^* G'(\lambda) x|} \le
\kappa^{\mathrm{pal}_*}(\lambda, G)$. -/
theorem quarter_palB2_div_le_scond_starPal (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    (1 / 4 : ℝ) * (palB2 d m G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖) ≤
      scond (starPalSet d m n) G lam x y := by
  have hpi := one_div_pi_palB2_div_le_scond_starPal G hsimple htrip
  have hnonneg : 0 ≤ palB2 d m G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ :=
    div_nonneg (palB2_nonneg G lam) (norm_nonneg _)
  have hconst : (1 / 4 : ℝ) ≤ 1 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_four]
  exact (mul_le_mul_of_nonneg_right hconst hnonneg).trans hpi

/-- **Theorem 3.11** (two-sided bounds):
For a $*$-palindromic RMF $G$,
$$\frac{1}{\pi} \frac{B_2(\lambda)}{|y^* G'(\lambda) x|} \le
\kappa^{\mathrm{pal}_*}(\lambda, G) \le \frac{B_2(\lambda)}{|y^* G'(\lambda) x|},$$
where $B_2(\lambda) = \mathrm{palB2}\;d\;m\;G\;\lambda$. -/
theorem scond_starPal_bounds (G : RationalMatrixFunction d m n) (lam : ℂ)
    (hassump : G.SatisfiesAssumption lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    (1 / Real.pi : ℝ) *
        (palB2 d m G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖) ≤
      scond (starPalSet d m n) G lam x y ∧
    scond (starPalSet d m n) G lam x y ≤
      palB2 d m G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
  have ⟨_, hx1, hy1, _, _⟩ := htrip
  let denom : ℝ := ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖
  have hdenom : 0 < denom :=
    norm_pos_iff.mpr (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hassump.1 htrip)
  refine ⟨one_div_pi_palB2_div_le_scond_starPal G hassump.1 htrip, ?_⟩
  rw [scond_eq_scondVar starPalSet_isRealSubspace.toIsRealCone G hassump.1 htrip, scondVar_def]
  obtain ⟨dG, hdG_pal, hdG_ball, hsup_eq⟩ :=
    exists_scond_attained starPalSet_isRealSubspace G lam x y
  change sSup {r : ℝ | ∃ dG' ∈ starPalSet d m n, dG'.InUnitBall ∧
    r = ‖⟪y, (dG'.evalAt G lam).toEuclideanLin x⟫_ℂ‖} / denom ≤ palB2 d m G lam / denom
  rw [hsup_eq]
  refine div_le_div_of_nonneg_right ?_ hdenom.le
  rw [inner_evalAt_eq]
  let H : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    (1 / 2 : ℂ) • (dG.dPoly k + (dG.dPoly k)ᴴ)
  let K : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    (1 / 2 : ℂ) • (dG.dPoly k - (dG.dPoly k)ᴴ)
  have hH_rev : ∀ k : Fin (d + 1), H k.rev = H k := fun k ↦ by
    simp [H, hdG_pal.1 k, hdG_pal.1 k.rev, Fin.rev_rev, add_comm]
  have hK_rev : ∀ k : Fin (d + 1), K k.rev = -K k := fun k ↦ by
    simp only [K, hdG_pal.1 k, hdG_pal.1 k.rev, Fin.rev_rev, ← smul_neg]
    congr 1; abel
  have hH_norm : ∀ k : Fin (d + 1), ‖H k‖ ≤ 1 := fun k ↦ by
    dsimp only [H]
    rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat]
    have h1 : ‖dG.dPoly k + (dG.dPoly k)ᴴ‖ ≤ 2 := by
      linarith [norm_add_le (dG.dPoly k) (dG.dPoly k)ᴴ,
        l2OpNorm_conjTranspose_le (dG.dPoly k), hdG_ball.1 k]
    linarith
  have hK_norm : ∀ k : Fin (d + 1), ‖K k‖ ≤ 1 := fun k ↦ by
    dsimp only [K]
    rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat]
    have h1 : ‖dG.dPoly k - (dG.dPoly k)ᴴ‖ ≤ 2 := by
      linarith [norm_sub_le (dG.dPoly k) (dG.dPoly k)ᴴ,
        l2OpNorm_conjTranspose_le (dG.dPoly k), hdG_ball.1 k]
    linarith
  have hpoly_fold :
      ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
        (1 / 2 : ℂ) * ∑ k : Fin (d + 1),
          ((lam ^ k.1 + lam ^ k.rev.1) * ⟪y, (H k).toEuclideanLin x⟫_ℂ +
            (lam ^ k.1 - lam ^ k.rev.1) * ⟪y, (K k).toEuclideanLin x⟫_ℂ) := by
    have hdecomp : ∀ k : Fin (d + 1), dG.dPoly k = H k + K k := fun k ↦ by
      simp only [H, K, ← smul_add]
      have hid : dG.dPoly k + (dG.dPoly k)ᴴ + (dG.dPoly k - (dG.dPoly k)ᴴ) =
          (2 : ℂ) • dG.dPoly k := by
        rw [two_smul]; abel
      rw [hid, smul_smul]; norm_num
    have h2 : (2 : ℂ) * ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ =
        ∑ k : Fin (d + 1),
          ((lam ^ k.1 + lam ^ k.rev.1) * ⟪y, (H k).toEuclideanLin x⟫_ℂ +
            (lam ^ k.1 - lam ^ k.rev.1) * ⟪y, (K k).toEuclideanLin x⟫_ℂ) := by
      have hrev_sum :
          ∑ k : Fin (d + 1), lam ^ k.rev.1 * ⟪y, (dG.dPoly k.rev).toEuclideanLin x⟫_ℂ =
            ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ :=
        Equiv.sum_comp Fin.revPerm (fun k : Fin (d + 1) ↦
          lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ)
      rw [two_mul]
      conv_lhs => rhs; rw [← hrev_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdecomp k, hdecomp k.rev, hH_rev k, hK_rev k]
      simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
        inner_add_right, inner_neg_right]
      ring
    calc ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ
        = (1 / 2 : ℂ) * ((2 : ℂ) *
            ∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ) := by ring
      _ = _ := by rw [h2]
  have hpoly_bound : ‖∑ k : Fin (d + 1), lam ^ k.1 * ⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
        (‖lam ^ k.1 + lam ^ k.rev.1‖ + ‖lam ^ k.1 - lam ^ k.rev.1‖) := by
    rw [hpoly_fold, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hH_inner : ‖⟪y, (H k).toEuclideanLin x⟫_ℂ‖ ≤ 1 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((H k).toEuclideanLin x)
      have hop := Matrix.l2_opNorm_mulVec (H k) x
      change ‖(H k).toEuclideanLin x‖ ≤ ‖H k‖ * ‖x‖ at hop
      rw [hy1, one_mul] at hcs
      rw [hx1, mul_one] at hop
      exact hcs.trans (hop.trans (hH_norm k))
    have hH_term : ‖(lam ^ k.1 + lam ^ k.rev.1) * ⟪y, (H k).toEuclideanLin x⟫_ℂ‖ ≤
        ‖lam ^ k.1 + lam ^ k.rev.1‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hH_inner
    have hK_inner : ‖⟪y, (K k).toEuclideanLin x⟫_ℂ‖ ≤ 1 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((K k).toEuclideanLin x)
      have hop := Matrix.l2_opNorm_mulVec (K k) x
      change ‖(K k).toEuclideanLin x‖ ≤ ‖K k‖ * ‖x‖ at hop
      rw [hy1, one_mul] at hcs
      rw [hx1, mul_one] at hop
      exact hcs.trans (hop.trans (hK_norm k))
    have hK_term : ‖(lam ^ k.1 - lam ^ k.rev.1) * ⟪y, (K k).toEuclideanLin x⟫_ℂ‖ ≤
        ‖lam ^ k.1 - lam ^ k.rev.1‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hK_inner
    exact (norm_add_le _ _).trans (add_le_add hH_term hK_term)
  have hrat_bound : ‖∑ j : Fin m, G.weight j lam * ⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ ≤
      ∑ j : Fin m, ‖G.weight j lam‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    have hrat_inner : ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ ≤ 1 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) y ((dG.dRat j).toEuclideanLin x)
      have hop := Matrix.l2_opNorm_mulVec (dG.dRat j) x
      change ‖(dG.dRat j).toEuclideanLin x‖ ≤ ‖dG.dRat j‖ * ‖x‖ at hop
      rw [hy1, one_mul] at hcs
      rw [hx1, mul_one] at hop
      exact hcs.trans (hop.trans (hdG_ball.2 j))
    exact mul_le_of_le_one_right (norm_nonneg _) hrat_inner
  rw [palB2_def]
  exact (norm_add_le _ _).trans (add_le_add hpoly_bound hrat_bound)

/-- **Remark 3.12** (universal lower comparison with $\kappa(\lambda, G)$):
For every $*$-palindromic RMF $G$ and simple eigenvalue $\lambda$ with normalized eigentriplet
$(\lambda, x, y)$, $\frac{1}{\pi}\,\kappa(\lambda, G) \le \kappa^{\mathrm{pal}_*}(\lambda, G)$. -/
theorem one_div_pi_ucond_le_scond_starPal (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    (1 / Real.pi : ℝ) * ucond G lam x y ≤ scond (starPalSet d m n) G lam x y := by
  rw [ucond_eq G hsimple htrip]
  calc (1 / Real.pi : ℝ) * (unstrWeightSum G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖)
      ≤ (1 / Real.pi : ℝ) * (palB2 d m G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (unstrWeightSum_le_palB2 G lam) (norm_nonneg _))
          (by positivity)
    _ ≤ scond (starPalSet d m n) G lam x y :=
        one_div_pi_palB2_div_le_scond_starPal G hsimple htrip

/-- **Remark 3.12** (corollary $\frac{1}{4}$ comparison): For every $*$-palindromic RMF $G$ and
simple eigenvalue $\lambda$ with normalized eigentriplet $(\lambda, x, y)$,
$\frac{1}{4}\,\kappa(\lambda, G) \le \kappa^{\mathrm{pal}_*}(\lambda, G)$. -/
theorem quarter_ucond_le_scond_starPal (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    (1 / 4 : ℝ) * ucond G lam x y ≤ scond (starPalSet d m n) G lam x y := by
  have hpi := one_div_pi_ucond_le_scond_starPal G hsimple htrip
  have hu : 0 ≤ ucond G lam x y := (ucond_pos G hsimple htrip).le
  have hconst : (1 / 4 : ℝ) ≤ 1 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_four]
  exact (mul_le_mul_of_nonneg_right hconst hu).trans hpi

end StarPalindromic

end Papers.arxiv_2509_21101
