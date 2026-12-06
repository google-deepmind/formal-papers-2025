module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2504_09661.KasteningBlocks

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Kastening's Simplification: Plane-Wave Eigenvectors and Unitary Diagonalization `R_±`

Formalization of the plane-wave spectral analysis and unitary diagonalization of the $2n \times 2n$
sector transfer matrices $\mathcal{V}^\pm$ in Subsection 7.3 (`chapter:6`, lines 5328–5539) of
"Ising 100: review of solutions" (`arXiv:2504.09661v1`):

1. **Plane-wave ansatz, $2 \times 2$ block $M_k$, dispersion $\gamma_k$, and phase $\delta_k$**:
   - Roots of $\mp 1$: `kastZ` ($z_k = e^{i\pi k/n}$), `kastZ_pow_n`.
   - Momentum block `kastMk` ($M_k = A + z_k B + z_k^{-1} B^\dagger$), Hermiticity
     (`kastMk_isHermitian`), $\det M_k = 1$ (`det_kastMk`), $\mathrm{Tr}(M_k) = 2\cosh\gamma_k$
     (`trace_kastMk`), $|o_k|^2 = \sinh^2\gamma_k$ (`normSq_kastMkOffDiag`).
   - Dispersion `kastGamma` (signed zero mode $\gamma_0 = 2(\bar a - b)$ and mirror symmetry
     $\gamma_{2n-k} = \gamma_k$), exact derivative `hasDerivAt_kastGammaCont` and positivity on
     $(0, n)$, and strict ordering $0 < |\gamma_0| < \gamma_1 < \dots < \gamma_n$
     (`kastGamma_strict_ordering`).
   - Phase `kastDelta` with $o_k = i e^{i\delta_k}\sinh\gamma_k$ (`kastMkOffDiag_eq_I_mul_exp`),
     $\delta_0 = 0$, and $\delta_{2n-k} = -\delta_k$ (`kastDelta_symm`).
   - Explicit 2-component eigenvectors `kastUkUpVec`/`kastUkDownVec` and $2n$-vectors `kastPhiVec`,
     eigenvalue equations (`kastCalV_mulVec_phiUp`, `kastCalV_mulVec_phiDown`), and mutual
     orthonormality (`kastPhiVec_dotProduct`).
2. **Unitary diagonalizers $R_\pm$**:
   - $2 \times 2$ blocks `kastBlockD` ($D_{kl}$), column representation `kastBlockD_eq_cols`,
     unitary `kastRInvParam`/`kastRParam` (`kastRParam_unitary`), and diagonalization
     $R_\pm \mathcal{V}^\pm R_\pm^{-1} = \mathrm{diag}(e^{\pm\gamma_l})$ (`kastR_conj_kastCalV`).

## Source correspondence
- Section 7 (`chapter:6`, lines 5328–5539) of `arXiv:2504.09661v1`.

## Formalization notes
- Lines 5517–5518 print the opposite sign on $\delta_l$ in the first column of $D_{kl}$ compared
  to eqs. 5494–5513, 5522, and 5527.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Matrix QuantumInformation ProbabilityTheory

/-! ### 1. Plane-Wave Ansatz, `2 × 2` Block `M_k`, Dispersion `γ_k`, and Phase `δ_k` (L5328–5459) -/

private def blockEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  { toFun := fun ⟨r, p⟩ ↦ ⟨2 * r.val + p.val, by omega⟩
    invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ two_pos⟩)
    left_inv := fun ⟨r, p⟩ ↦ by ext <;> dsimp only <;> omega
    right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }

private lemma sqrt_inv_mul_self_C {x : ℝ} (hx : 0 ≤ x) :
    (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * (((Real.sqrt x)⁻¹ : ℝ) : ℂ) = (x : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hx, Complex.ofReal_inv]

/-- Plane-wave root of $\mp 1$: $z_k = e^{i\pi k / n}$ (L5352). -/
noncomputable def kastZ (n k : ℕ) : ℂ :=
  Complex.exp (I * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ))

/-- Definitional formula for `kastZ`. -/
theorem kastZ_def (n k : ℕ) :
    kastZ n k = Complex.exp (I * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) := by rfl

/-- Sector root condition $z_k^n = (-1)^k$ (odd $k \implies -1$, even $k \implies 1$, L5348). -/
theorem kastZ_pow_n {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    kastZ n k ^ n = if k % 2 = 1 then (-1 : ℂ) else 1 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kastZ_def, ← Complex.exp_nat_mul,
    show (n : ℂ) * (I * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) =
      (k : ℂ) * ((Real.pi : ℂ) * I) by field_simp [hnC],
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte]
    exact (Nat.even_iff.mpr h0).neg_one_pow
  · simp only [h1, ↓reduceIte]
    exact (Nat.odd_iff.mpr h1).neg_one_pow

/-- Conjugate-inverse identity $(z_k)^* = z_k^{-1} = e^{-i\pi k / n}$. -/
theorem star_kastZ (n k : ℕ) :
    star (kastZ n k) = Complex.exp (-(I * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ))) := by
  rw [kastZ_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  ring

/-- Complement symmetry $z_{2n - k} = z_k^{-1}$ for $k \le 2n$ and $n \ge 1$ (L5520). -/
theorem kastZ_sub_symm {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    kastZ n (2 * n - k) = Complex.exp (-(I * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ))) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kastZ_def]
  have hcast : ((2 * n - k : ℕ) : ℂ) = 2 * (n : ℂ) - (k : ℂ) := by
    rw [Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast]
  have hexp : I * (Real.pi : ℂ) * (2 * (n : ℂ) - (k : ℂ)) / (n : ℂ) =
      -(I * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) + 2 * (Real.pi : ℂ) * I := by
    field_simp [hnC]; ring
  rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Kastening's $2 \times 2$ momentum block $M(w) = A + e^{iw} B + e^{-iw} B^\dagger$ (eq. 5354). -/
noncomputable def kastMk (aDual b w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  kastBlockA aDual b + Complex.exp ((w : ℂ) * I) • kastBlockB aDual b +
    Complex.exp (-((w : ℂ) * I)) • (kastBlockB aDual b)ᴴ

/-- Definitional formula for `kastMk`. -/
theorem kastMk_def (aDual b w : ℝ) :
    kastMk aDual b w =
      kastBlockA aDual b + Complex.exp ((w : ℂ) * I) • kastBlockB aDual b +
        Complex.exp (-((w : ℂ) * I)) • (kastBlockB aDual b)ᴴ := by rfl

/-- Diagonal entry $d(w) = \cosh 2\bar a \cosh 2b - \cos w \sinh 2\bar a \sinh 2b$ (eq. 5358). -/
noncomputable def kastMkDiag (aDual b w : ℝ) : ℝ :=
  Real.cosh (2 * aDual) * Real.cosh (2 * b) -
    Real.cos w * Real.sinh (2 * aDual) * Real.sinh (2 * b)

/-- Definitional formula for `kastMkDiag`. -/
theorem kastMkDiag_def (aDual b w : ℝ) :
    kastMkDiag aDual b w =
      Real.cosh (2 * aDual) * Real.cosh (2 * b) -
        Real.cos w * Real.sinh (2 * aDual) * Real.sinh (2 * b) := by rfl

/-- Upper off-diagonal entry
$o(w) = -\sin w \sinh 2b + i(\sinh 2\bar a \cosh 2b - \cos w \cosh 2\bar a \sinh 2b)$ (eq. 5362). -/
noncomputable def kastMkOffDiag (aDual b w : ℝ) : ℂ :=
  ((-Real.sin w * Real.sinh (2 * b) : ℝ) : ℂ) +
    I * ((Real.sinh (2 * aDual) * Real.cosh (2 * b) -
      Real.cos w * Real.cosh (2 * aDual) * Real.sinh (2 * b) : ℝ) : ℂ)

/-- Definitional formula for `kastMkOffDiag`. -/
theorem kastMkOffDiag_def (aDual b w : ℝ) :
    kastMkOffDiag aDual b w =
      ((-Real.sin w * Real.sinh (2 * b) : ℝ) : ℂ) +
        I * ((Real.sinh (2 * aDual) * Real.cosh (2 * b) -
          Real.cos w * Real.cosh (2 * aDual) * Real.sinh (2 * b) : ℝ) : ℂ) := by rfl

/-- Equality of `kastMkDiag` with Kaufman's `kaufmanMkDiag`. -/
theorem kastMkDiag_eq_kaufmanMkDiag (aDual b w : ℝ) :
    kastMkDiag aDual b w = kaufmanMkDiag aDual b w := by
  rw [kastMkDiag_def, kaufmanMkDiag_def]

/-- Explicit entries of `kastMk aDual b w` (eqs. 5354–5362). -/
theorem kastMk_entries (aDual b w : ℝ) :
    kastMk aDual b w 0 0 = (kastMkDiag aDual b w : ℂ) ∧
    kastMk aDual b w 1 1 = (kastMkDiag aDual b w : ℂ) ∧
    kastMk aDual b w 0 1 = kastMkOffDiag aDual b w ∧
    kastMk aDual b w 1 0 = star (kastMkOffDiag aDual b w) := by
  have he_pos : Complex.exp ((w : ℂ) * I) = (Real.cos w : ℂ) + (Real.sin w : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he_neg : Complex.exp (-((w : ℂ) * I)) = (Real.cos w : ℂ) - (Real.sin w : ℂ) * I := by
    rw [show -((w : ℂ) * I) = ((-w : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hcsC : (Real.cosh aDual : ℂ) ^ 2 - (Real.sinh aDual : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq aDual
  have hch2C : (Real.cosh (2 * aDual) : ℂ) =
      (Real.cosh aDual : ℂ) ^ 2 + (Real.sinh aDual : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [Real.cosh_two_mul aDual, Real.cosh_sq_sub_sinh_sq aDual] :
      Real.cosh (2 * aDual) = Real.cosh aDual ^ 2 + Real.sinh aDual ^ 2)
  have hI : I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [kastMk_def, kastBlockA_def, kastBlockB_def, kastMkDiag_def,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, smul_eq_mul, he_pos, he_neg, Complex.star_def, map_mul, map_neg,
      map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  · simp only [kastMk_def, kastBlockA_def, kastBlockB_def, kastMkDiag_def,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, he_pos, he_neg, Complex.star_def,
      map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  · simp only [kastMk_def, kastBlockA_def, kastBlockB_def, kastMkOffDiag_def,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      he_pos, he_neg, Complex.star_def, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, hch2C]
    linear_combination (Real.sin w : ℂ) * (Real.sinh (2 * b) : ℂ) *
      ((Real.cosh aDual : ℂ) ^ 2 - (Real.sinh aDual : ℂ) ^ 2) * hI -
      (Real.sin w : ℂ) * (Real.sinh (2 * b) : ℂ) * hcsC
  · simp only [kastMk_def, kastBlockA_def, kastBlockB_def, kastMkOffDiag_def,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      he_pos, he_neg, Complex.star_def, map_add, map_sub, map_mul, map_neg, map_pow,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_neg, hch2C]
    linear_combination (Real.sin w : ℂ) * (Real.sinh (2 * b) : ℂ) *
      ((Real.cosh aDual : ℂ) ^ 2 - (Real.sinh aDual : ℂ) ^ 2) * hI -
      (Real.sin w : ℂ) * (Real.sinh (2 * b) : ℂ) * hcsC

/-- Hermiticity of the $2 \times 2$ momentum block $M(w)^\dagger = M(w)$ (eq. 5354). -/
theorem kastMk_isHermitian (aDual b w : ℝ) : (kastMk aDual b w).IsHermitian := by
  rcases kastMk_entries aDual b w with ⟨h00, h11, h01, h10⟩
  ext p q
  rw [Matrix.conjTranspose_apply]
  fin_cases p <;> fin_cases q <;> simp [h00, h11, h01, h10]

/-- Unit determinant $\det M(w) = 1$ (eqs. 5365–5369). -/
theorem det_kastMk (aDual b w : ℝ) : (kastMk aDual b w).det = 1 := by
  rcases kastMk_entries aDual b w with ⟨h00, h11, h01, h10⟩
  rw [Matrix.det_fin_two, h00, h11, h01, h10, kastMkDiag_def, kastMkOffDiag_def]
  simp only [Complex.star_def, map_add, map_sub, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
  have ha : (Real.cosh (2 * aDual) : ℂ) ^ 2 - (Real.sinh (2 * aDual) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * aDual)
  have hb : (Real.cosh (2 * b) : ℂ) ^ 2 - (Real.sinh (2 * b) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * b)
  have hw : (Real.cos w : ℂ) ^ 2 + (Real.sin w : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq w
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (Real.cosh (2 * b) : ℂ) ^ 2 * ha -
    (Real.cos w : ℂ) ^ 2 * (Real.sinh (2 * b) : ℂ) ^ 2 * ha -
    (Real.sinh (2 * b) : ℂ) ^ 2 * hw + hb +
    ((Real.sinh (2 * aDual) : ℂ) * (Real.cosh (2 * b) : ℂ) -
      (Real.cos w : ℂ) * (Real.cosh (2 * aDual) : ℂ) * (Real.sinh (2 * b) : ℂ)) ^ 2 * hI

/-- Trace identity $\mathrm{Tr}(M(w)) = 2\cosh\gamma(w)$ (eq. 5377). -/
theorem trace_kastMk (aDual b w : ℝ) :
    (kastMk aDual b w).trace = 2 * (Real.cosh (kaufmanGammaAngle aDual b w) : ℂ) := by
  rcases kastMk_entries aDual b w with ⟨h00, h11, _, _⟩
  rw [Matrix.trace_fin_two, h00, h11, cosh_kaufmanGammaAngle, kastMkDiag_def]
  ring

/-- Off-diagonal modulus identity $o(w)^* o(w) = \sinh^2 \gamma(w)$ (eq. 5381). -/
theorem normSq_kastMkOffDiag (aDual b w : ℝ) :
    star (kastMkOffDiag aDual b w) * kastMkOffDiag aDual b w =
      (Real.sinh (kaufmanGammaAngle aDual b w) : ℂ) ^ 2 := by
  have hdet := det_kastMk aDual b w
  rcases kastMk_entries aDual b w with ⟨h00, h11, h01, h10⟩
  rw [Matrix.det_fin_two, h00, h11, h01, h10, kastMkDiag_def, ← cosh_kaufmanGammaAngle] at hdet
  have hcs : (Real.cosh (kaufmanGammaAngle aDual b w) : ℂ) ^ 2 -
      (Real.sinh (kaufmanGammaAngle aDual b w) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (kaufmanGammaAngle aDual b w)
  linear_combination hcs - hdet

/-- Kastening's indexed dispersion $\gamma_k$: signed zero mode $\gamma_0 = 2(\bar a - b)$ and
nonnegative $\gamma_k = \mathrm{arcosh}(d_k)$ for $k \ge 1$ (L5388). -/
noncomputable def kastGamma (n : ℕ) (aDual b : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 * (aDual - b) else kaufmanGammaAngle aDual b ((k : ℝ) * Real.pi / (n : ℝ))

/-- Definitional formula for `kastGamma`. -/
theorem kastGamma_def (n : ℕ) (aDual b : ℝ) (k : ℕ) :
    kastGamma n aDual b k =
      if k = 0 then 2 * (aDual - b)
      else kaufmanGammaAngle aDual b ((k : ℝ) * Real.pi / (n : ℝ)) := by rfl

/-- Zero-mode signed dispersion $\gamma_0 = 2(\bar a - b)$ (L5388). -/
@[simp]
theorem kastGamma_zero (n : ℕ) (aDual b : ℝ) : kastGamma n aDual b 0 = 2 * (aDual - b) := by rfl

/-- Hyperbolic cosine identity $\cosh \gamma_k = d(\pi k / n)$ for all $k$ (including $k = 0$). -/
theorem cosh_kastGamma (n : ℕ) (aDual b : ℝ) (k : ℕ) :
    Real.cosh (kastGamma n aDual b k) = kastMkDiag aDual b ((k : ℝ) * Real.pi / (n : ℝ)) := by
  rw [kastGamma_def]
  split_ifs with hk
  · subst hk
    simp only [Nat.cast_zero, zero_mul, zero_div, kastMkDiag_def, Real.cos_zero, one_mul]
    rw [show 2 * (aDual - b) = 2 * aDual - 2 * b by ring, Real.cosh_sub]
  · rw [cosh_kaufmanGammaAngle, kastMkDiag_def]

/-- Boundary normalization $\gamma_k = 2\bar a$ at $b = 0$ for $\bar a \ge 0$ (L5388). -/
theorem kastGamma_b_zero (n : ℕ) {aDual : ℝ} (ha : 0 ≤ aDual) (k : ℕ) :
    kastGamma n aDual 0 k = 2 * aDual := by
  rw [kastGamma_def]
  split_ifs with hk
  · ring
  · rw [kaufmanGammaAngle_def, kaufmanMkDiag_def]
    simp [Real.arcosh_cosh (by linarith : (0 : ℝ) ≤ 2 * aDual)]

/-- Mirror symmetry $\gamma_{2n - k} = \gamma_k$ for $1 \le k < 2n$ (L5389). -/
theorem kastGamma_symm {n : ℕ} (hn : 1 ≤ n) (aDual b : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 * n) :
    kastGamma n aDual b (2 * n - k) = kastGamma n aDual b k := by
  have hk0 : k ≠ 0 := by omega
  have h2k0 : 2 * n - k ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [kastGamma_def, h2k0, hk0, ↓reduceIte, kaufmanGammaAngle_def, kaufmanMkDiag_def]
  have hcos : Real.cos (((2 * n - k : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by
    rw [Nat.cast_sub (by omega : k ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]
    have harg : (2 * (n : ℝ) - (k : ℝ)) * Real.pi / (n : ℝ) =
        2 * Real.pi - (k : ℝ) * Real.pi / (n : ℝ) := by field_simp [hnR]
    rw [harg, Real.cos_two_pi_sub]
  rw [hcos]

/-- Exact match between `kastGamma` on sector indices and `kaufmanSectorGamma`. -/
theorem kastGamma_eq_kaufmanSectorGamma (n : ℕ) (s : Bool) (aDual b : ℝ) (r : Fin n) :
    kastGamma n aDual b (if s then 2 * r.val + 1 else 2 * r.val) =
      kaufmanSectorGamma n s aDual b r := by
  cases s
  · by_cases hr : r.val = 0 <;> simp [kastGamma_def, kaufmanSectorGamma_def, hr]
  · simp [kastGamma_def, kaufmanSectorGamma_def]

/-- Continuous extension $\gamma(x) = \mathrm{arcosh}(d(\pi x / n))$ on $\mathbb{R}$ (L5392). -/
noncomputable def kastGammaCont (n : ℕ) (aDual b x : ℝ) : ℝ :=
  kaufmanGammaAngle aDual b (Real.pi * x / (n : ℝ))

/-- Definitional formula for `kastGammaCont`. -/
theorem kastGammaCont_def (n : ℕ) (aDual b x : ℝ) :
    kastGammaCont n aDual b x = kaufmanGammaAngle aDual b (Real.pi * x / (n : ℝ)) := by rfl

private lemma one_lt_kastMkDiag_of_sin_pos {aDual b w : ℝ} (hb : 0 < b)
    (hsin : 0 < Real.sin w) : 1 < kastMkDiag aDual b w := by
  have hcs := one_le_kaufmanMkDiag aDual b w
  rw [← kastMkDiag_eq_kaufmanMkDiag] at hcs
  have hsq : kastMkDiag aDual b w ^ 2 =
      1 + (-Real.sin w * Real.sinh (2 * b)) ^ 2 +
        (Real.sinh (2 * aDual) * Real.cosh (2 * b) -
          Real.cos w * Real.cosh (2 * aDual) * Real.sinh (2 * b)) ^ 2 := by
    rw [kastMkDiag_def]
    have ha2 := Real.cosh_sq_sub_sinh_sq (2 * aDual)
    have hb2 := Real.cosh_sq_sub_sinh_sq (2 * b)
    have hw2 := Real.cos_sq_add_sin_sq w
    linear_combination
      Real.cosh (2 * b) ^ 2 * ha2 - Real.cos w ^ 2 * Real.sinh (2 * b) ^ 2 * ha2 -
      Real.sinh (2 * b) ^ 2 * hw2 + hb2
  have hshb : 0 < Real.sinh (2 * b) := Real.sinh_pos_iff.mpr (by linarith)
  have hterm : 0 < (-Real.sin w * Real.sinh (2 * b)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsin.ne') hshb.ne')
  have hgt : 1 < kastMkDiag aDual b w ^ 2 := by
    nlinarith [sq_nonneg (Real.sinh (2 * aDual) * Real.cosh (2 * b) -
      Real.cos w * Real.cosh (2 * aDual) * Real.sinh (2 * b))]
  nlinarith

/-- **Exact derivative of the continuous dispersion $\gamma(x)$** (eqs. 5393–5400):
for $n \ge 1$, $\bar a > 0$, $b > 0$, and $x \in (0, n)$,
$$\frac{d\gamma}{dx} = \frac{\pi}{n} \frac{\sinh 2\bar a \sinh 2b}{\sinh \gamma(x)}
\sin\!\left(\frac{\pi x}{n}\right) > 0.$$ -/
theorem hasDerivAt_kastGammaCont {n : ℕ} (hn : 1 ≤ n) {aDual b x : ℝ}
    (ha : 0 < aDual) (hb : 0 < b) (hx0 : 0 < x) (hxn : x < (n : ℝ)) :
    HasDerivAt (kastGammaCont n aDual b)
      ((Real.pi / (n : ℝ)) *
        (Real.sinh (2 * aDual) * Real.sinh (2 * b) /
          Real.sinh (kastGammaCont n aDual b x)) *
        Real.sin (Real.pi * x / (n : ℝ))) x ∧
    0 < (Real.pi / (n : ℝ)) *
      (Real.sinh (2 * aDual) * Real.sinh (2 * b) /
        Real.sinh (kastGammaCont n aDual b x)) *
      Real.sin (Real.pi * x / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < Real.pi * x / (n : ℝ) := div_pos (mul_pos Real.pi_pos hx0) hn_pos
  have hw_lt : Real.pi * x / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * x / (n : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt
  have hd_gt : 1 < kastMkDiag aDual b (Real.pi * x / (n : ℝ)) :=
    one_lt_kastMkDiag_of_sin_pos hb hsin_pos
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / (n : ℝ)) (Real.pi / (n : ℝ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / (n : ℝ)) * t) ((Real.pi / (n : ℝ)) * 1) x :=
      (hasDerivAt_id x).const_mul (Real.pi / (n : ℝ))
    simpa [mul_div_assoc, mul_comm, mul_left_comm] using h1
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t / (n : ℝ)))
      (-Real.sin (Real.pi * x / (n : ℝ)) * (Real.pi / (n : ℝ))) x := hlin.cos
  have hd : HasDerivAt (fun t : ℝ ↦ kaufmanMkDiag aDual b (Real.pi * t / (n : ℝ)))
      (Real.sin (Real.pi * x / (n : ℝ)) * (Real.pi / (n : ℝ)) *
        Real.sinh (2 * aDual) * Real.sinh (2 * b)) x := by
    have h1 := ((hcos.mul_const (Real.sinh (2 * aDual))).mul_const (Real.sinh (2 * b))).const_sub
      (Real.cosh (2 * aDual) * Real.cosh (2 * b))
    convert h1 using 1
    · ext t; rw [kaufmanMkDiag_def]
    · ring
  have harc : HasDerivAt Real.arcosh
      (Real.sqrt (kaufmanMkDiag aDual b (Real.pi * x / (n : ℝ)) ^ 2 - 1))⁻¹
      (kaufmanMkDiag aDual b (Real.pi * x / (n : ℝ))) :=
    Real.hasDerivAt_arcosh (by rwa [Set.mem_Ioi, ← kastMkDiag_eq_kaufmanMkDiag])
  have hcomp : HasDerivAt (kastGammaCont n aDual b)
      ((Real.sqrt (kaufmanMkDiag aDual b (Real.pi * x / (n : ℝ)) ^ 2 - 1))⁻¹ *
        (Real.sin (Real.pi * x / (n : ℝ)) * (Real.pi / (n : ℝ)) *
          Real.sinh (2 * aDual) * Real.sinh (2 * b))) x := by
    have h := harc.comp x hd
    convert h using 1
    ext t; rw [Function.comp_apply, kastGammaCont_def, kaufmanGammaAngle_def]
  have hsinh_eq : Real.sinh (kastGammaCont n aDual b x) =
      Real.sqrt (kaufmanMkDiag aDual b (Real.pi * x / (n : ℝ)) ^ 2 - 1) := by
    rw [kastGammaCont_def, kaufmanGammaAngle_def,
      Real.sinh_arcosh (one_le_kaufmanMkDiag aDual b _)]
  have hderiv : HasDerivAt (kastGammaCont n aDual b)
      ((Real.pi / (n : ℝ)) *
        (Real.sinh (2 * aDual) * Real.sinh (2 * b) /
          Real.sinh (kastGammaCont n aDual b x)) *
        Real.sin (Real.pi * x / (n : ℝ))) x := by
    convert hcomp using 1
    rw [hsinh_eq]; ring
  have hsinh_pos : 0 < Real.sinh (kastGammaCont n aDual b x) := by
    rw [hsinh_eq]
    refine Real.sqrt_pos.mpr ?_
    rw [← kastMkDiag_eq_kaufmanMkDiag]
    nlinarith
  have hsha : 0 < Real.sinh (2 * aDual) := Real.sinh_pos_iff.mpr (by linarith)
  have hshb : 0 < Real.sinh (2 * b) := Real.sinh_pos_iff.mpr (by linarith)
  exact ⟨hderiv, by positivity⟩

/-- **Strict ordering of the dispersion branches** (eqs. 5404–5409): for $n \ge 1$, $\bar a > 0$,
and $b > 0$,
$$0 \le |\gamma_0| < \gamma_1 < \gamma_2 < \dots < \gamma_n,$$
with $\gamma_0 > 0$ for $\bar a > b$ and $-\gamma_0 > 0$ for $\bar a < b$. -/
theorem kastGamma_strict_ordering {n : ℕ} (hn : 1 ≤ n) {aDual b : ℝ}
    (ha : 0 < aDual) (hb : 0 < b) :
    (∀ j k : ℕ, j < k → k ≤ n → |kastGamma n aDual b j| < kastGamma n aDual b k) ∧
    (b < aDual → 0 < kastGamma n aDual b 0) ∧
    (aDual < b → 0 < -kastGamma n aDual b 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsha : 0 < Real.sinh (2 * aDual) := Real.sinh_pos_iff.mpr (by linarith)
  have hshb : 0 < Real.sinh (2 * b) := Real.sinh_pos_iff.mpr (by linarith)
  refine ⟨fun j k hjk hkn ↦ ?_, fun hba ↦ by rw [kastGamma_zero]; linarith,
    fun hab ↦ by rw [kastGamma_zero]; linarith⟩
  have hk0 : k ≠ 0 := by omega
  have hgj_nonneg : 0 ≤ |kastGamma n aDual b j| := abs_nonneg _
  have hgk_nonneg : 0 ≤ kastGamma n aDual b k := by
    simp only [kastGamma_def, hk0, ↓reduceIte]; exact kaufmanGammaAngle_nonneg _ _ _
  have hcj : Real.cosh |kastGamma n aDual b j| =
      kastMkDiag aDual b ((j : ℝ) * Real.pi / (n : ℝ)) := by
    rw [Real.cosh_abs, cosh_kastGamma]
  have hck : Real.cosh (kastGamma n aDual b k) =
      kastMkDiag aDual b ((k : ℝ) * Real.pi / (n : ℝ)) := cosh_kastGamma n aDual b k
  have hcos_lt : Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) <
      Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) := by
    refine Real.strictAntiOn_cos ?_ ?_ ?_
    · exact ⟨by positivity, by
        rw [div_le_iff₀ hn_pos]
        have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith [Real.pi_pos]⟩
    · exact ⟨by positivity, by
        rw [div_le_iff₀ hn_pos]
        have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
        nlinarith [Real.pi_pos]⟩
    · have hjkr : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hjkr Real.pi_pos) hn_pos
  have hcosh_lt : Real.cosh |kastGamma n aDual b j| < Real.cosh (kastGamma n aDual b k) := by
    rw [hcj, hck, kastMkDiag_def, kastMkDiag_def]
    have hprod : 0 < Real.sinh (2 * aDual) * Real.sinh (2 * b) := mul_pos hsha hshb
    nlinarith
  by_contra hle
  push Not at hle
  have hge : Real.cosh (kastGamma n aDual b k) ≤ Real.cosh |kastGamma n aDual b j| := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hgk_nonneg, abs_abs]
    exact hle
  linarith

/-- Kastening's phase angle $\delta_k$ satisfying $o_k = i e^{i\delta_k}\sinh\gamma_k$,
$\delta_0 = 0$, $\delta_n = 0$, and $\delta_{2n - k} = -\delta_k$ (eqs. 5385, 5419–5432, 5520). -/
noncomputable def kastDelta (n : ℕ) (aDual b : ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ k = n then 0
  else if k < n then
    (-I * kastMkOffDiag aDual b ((k : ℝ) * Real.pi / (n : ℝ))).arg
  else
    -(-I * kastMkOffDiag aDual b (((2 * n - k : ℕ) : ℝ) * Real.pi / (n : ℝ))).arg

/-- Definitional formula for `kastDelta`. -/
theorem kastDelta_def (n : ℕ) (aDual b : ℝ) (k : ℕ) :
    kastDelta n aDual b k =
      if k = 0 ∨ k = n then 0
      else if k < n then
        (-I * kastMkOffDiag aDual b ((k : ℝ) * Real.pi / (n : ℝ))).arg
      else
        -(-I * kastMkOffDiag aDual b (((2 * n - k : ℕ) : ℝ) * Real.pi / (n : ℝ))).arg := by rfl

/-- Zero-mode phase $\delta_0 = 0$ (eq. 5432). -/
@[simp]
theorem kastDelta_zero (n : ℕ) (aDual b : ℝ) : kastDelta n aDual b 0 = 0 := by
  simp [kastDelta_def]

/-- Midpoint phase $\delta_n = 0$. -/
@[simp]
theorem kastDelta_mid (n : ℕ) (aDual b : ℝ) : kastDelta n aDual b n = 0 := by
  simp [kastDelta_def]

/-- Odd symmetry $\delta_{2n - k} = -\delta_k$ for $1 \le k < 2n$ (L5520). -/
theorem kastDelta_symm {n : ℕ} (aDual b : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 * n) :
    kastDelta n aDual b (2 * n - k) = -kastDelta n aDual b k := by
  by_cases hkn : k = n
  · have hsub : 2 * n - k = n := by omega
    rw [hsub, hkn, kastDelta_mid, neg_zero]
  · have h1 : ¬(k = 0 ∨ k = n) := by omega
    have h2 : ¬(2 * n - k = 0 ∨ 2 * n - k = n) := by omega
    simp only [kastDelta_def, h1, h2, ↓reduceIte]
    by_cases hlt : k < n
    · have hge : ¬(2 * n - k < n) := by omega
      have hsub : 2 * n - (2 * n - k) = k := by omega
      simp only [hlt, hge, ↓reduceIte, hsub]
    · have hlt2 : 2 * n - k < n := by omega
      simp only [hlt, hlt2, ↓reduceIte, neg_neg]

/-- Zero-coupling phase $\delta_k = 0$ at $b = 0$ for $\bar a > 0$ (L5626). -/
theorem kastDelta_b_zero (n : ℕ) {aDual : ℝ} (ha : 0 < aDual) (k : ℕ) :
    kastDelta n aDual 0 k = 0 := by
  have harg : ∀ w : ℝ, (-I * kastMkOffDiag aDual 0 w).arg = 0 := fun w ↦ by
    have hval : -I * kastMkOffDiag aDual 0 w = ((Real.sinh (2 * aDual) : ℝ) : ℂ) := by
      rw [kastMkOffDiag_def]
      simp only [mul_zero, Real.sinh_zero, Real.cosh_zero, mul_one, sub_zero, Complex.ofReal_zero,
        zero_add]
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [hval, Complex.arg_ofReal_of_nonneg (Real.sinh_pos_iff.mpr (by linarith)).le]
  rw [kastDelta_def]
  split_ifs
  · rfl
  · exact harg _
  · rw [neg_eq_zero]; exact harg _

private lemma norm_neg_I_mul_kastMkOffDiag (aDual b w : ℝ) :
    ‖-I * kastMkOffDiag aDual b w‖ = Real.sinh (kaufmanGammaAngle aDual b w) := by
  have hge : 1 ≤ kaufmanMkDiag aDual b w := one_le_kaufmanMkDiag aDual b w
  rw [kaufmanGammaAngle_def, Real.sinh_arcosh hge]
  have hsq : ‖-I * kastMkOffDiag aDual b w‖ ^ 2 = kaufmanMkDiag aDual b w ^ 2 - 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
    simp only [kastMkOffDiag_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, one_mul, zero_add]
    rw [kaufmanMkDiag_def]
    have ha := Real.cosh_sq_sub_sinh_sq (2 * aDual)
    have hb := Real.cosh_sq_sub_sinh_sq (2 * b)
    have hw := Real.cos_sq_add_sin_sq w
    linear_combination
      -(Real.cosh (2 * b) ^ 2 * ha) + Real.cos w ^ 2 * Real.sinh (2 * b) ^ 2 * ha +
      Real.sinh (2 * b) ^ 2 * hw - hb
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Phase cosine and sine identities (eqs. 5420–5421): for $n \ge 1$, $\bar a + b \ge 0$, and
$k < 2n$,
$$\cos\delta_k \sinh\gamma_k = \sinh 2\bar a \cosh 2b - \cos\frac{\pi k}{n}\cosh 2\bar a \sinh 2b,
\qquad \sin\delta_k \sinh\gamma_k = \sin\frac{\pi k}{n}\sinh 2b.$$ -/
theorem kastDelta_trig_identities {n : ℕ} (hn : 1 ≤ n) {aDual b : ℝ} (hab : 0 ≤ aDual + b)
    {k : ℕ} (hk : k < 2 * n) :
    Real.cos (kastDelta n aDual b k) * Real.sinh (kastGamma n aDual b k) =
      Real.sinh (2 * aDual) * Real.cosh (2 * b) -
        Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) * Real.cosh (2 * aDual) * Real.sinh (2 * b) ∧
    Real.sin (kastDelta n aDual b k) * Real.sinh (kastGamma n aDual b k) =
      Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) * Real.sinh (2 * b) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmid : ∀ w : ℝ,
      Real.cos ((-I * kastMkOffDiag aDual b w).arg) * Real.sinh (kaufmanGammaAngle aDual b w) =
        Real.sinh (2 * aDual) * Real.cosh (2 * b) -
          Real.cos w * Real.cosh (2 * aDual) * Real.sinh (2 * b) ∧
      Real.sin ((-I * kastMkOffDiag aDual b w).arg) * Real.sinh (kaufmanGammaAngle aDual b w) =
        Real.sin w * Real.sinh (2 * b) := fun w ↦ by
    have hre : (-I * kastMkOffDiag aDual b w).re =
        Real.sinh (2 * aDual) * Real.cosh (2 * b) -
          Real.cos w * Real.cosh (2 * aDual) * Real.sinh (2 * b) := by
      rw [kastMkOffDiag_def]
      simp only [mul_add, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
        Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (-I * kastMkOffDiag aDual b w).im = Real.sin w * Real.sinh (2 * b) := by
      rw [kastMkOffDiag_def]
      simp only [mul_add, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
        Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    constructor
    · rw [mul_comm, ← norm_neg_I_mul_kastMkOffDiag, Complex.norm_mul_cos_arg, hre]
    · rw [mul_comm, ← norm_neg_I_mul_kastMkOffDiag, Complex.norm_mul_sin_arg, him]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [kastDelta_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, kastGamma_zero,
      Nat.cast_zero, zero_div]
    constructor
    · rw [show 2 * (aDual - b) = 2 * aDual - 2 * b by ring, Real.sinh_sub]
    · simp
  · by_cases hkn : k = n
    · have harg : (k : ℝ) * Real.pi / (n : ℝ) = Real.pi := by
        rw [hkn]; exact mul_div_cancel_left₀ _ hnR
      rw [hkn, kastDelta_mid]
      simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, hkn ▸ harg,
        Real.cos_pi, Real.sin_pi]
      constructor
      · simp only [kastGamma_def, show n ≠ 0 by omega, ↓reduceIte, hkn ▸ harg,
          kaufmanGammaAngle_def, kaufmanMkDiag_def, Real.cos_pi]
        have hch : Real.cosh (2 * aDual) * Real.cosh (2 * b) -
            (-1) * Real.sinh (2 * aDual) * Real.sinh (2 * b) = Real.cosh (2 * (aDual + b)) := by
          rw [show 2 * (aDual + b) = 2 * aDual + 2 * b by ring, Real.cosh_add]; ring
        rw [hch, Real.arcosh_cosh (by linarith),
          show 2 * (aDual + b) = 2 * aDual + 2 * b by ring, Real.sinh_add]
        ring
      · simp
    · by_cases hlt : k < n
      · simp only [kastDelta_def, hk0, hkn, or_self, hlt, ↓reduceIte, kastGamma_def]
        exact hmid ((k : ℝ) * Real.pi / (n : ℝ))
      · have hnot : ¬(k = 0 ∨ k = n) := by omega
        have h2k0 : 2 * n - k ≠ 0 := by omega
        have hsym := kastGamma_symm hn aDual b (by omega) hk
        rw [← hsym]
        simp only [kastDelta_def, hnot, hlt, ↓reduceIte, kastGamma_def, h2k0,
          Real.cos_neg, Real.sin_neg, neg_mul]
        have hspec := hmid (((2 * n - k : ℕ) : ℝ) * Real.pi / (n : ℝ))
        have harg : ((2 * n - k : ℕ) : ℝ) * Real.pi / (n : ℝ) =
            2 * Real.pi - (k : ℝ) * Real.pi / (n : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hnR]
        rw [harg, Real.cos_two_pi_sub, Real.sin_two_pi_sub] at hspec
        rw [harg, ← neg_mul]
        exact ⟨hspec.1, by linarith [hspec.2]⟩

/-- Exponential phase form $o_k = i e^{i\delta_k} \sinh\gamma_k$ (eq. 5385). -/
theorem kastMkOffDiag_eq_I_mul_exp {n : ℕ} (hn : 1 ≤ n) {aDual b : ℝ} (hab : 0 ≤ aDual + b)
    {k : ℕ} (hk : k < 2 * n) :
    kastMkOffDiag aDual b ((k : ℝ) * Real.pi / (n : ℝ)) =
      I * Complex.exp ((kastDelta n aDual b k : ℂ) * I) *
        (Real.sinh (kastGamma n aDual b k) : ℂ) := by
  rcases kastDelta_trig_identities hn hab hk with ⟨hcos, hsin⟩
  rw [kastMkOffDiag_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcosC : (Real.cos (kastDelta n aDual b k) : ℂ) * (Real.sinh (kastGamma n aDual b k) : ℂ) =
      ((Real.sinh (2 * aDual) * Real.cosh (2 * b) -
        Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) * Real.cosh (2 * aDual) *
          Real.sinh (2 * b) : ℝ) : ℂ) := by exact_mod_cast hcos
  have hsinC : (Real.sin (kastDelta n aDual b k) : ℂ) * (Real.sinh (kastGamma n aDual b k) : ℂ) =
      ((Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) * Real.sinh (2 * b) : ℝ) : ℂ) := by
    exact_mod_cast hsin
  have hI2 : I * I = -1 := Complex.I_mul_I
  rw [← hcosC, neg_mul, Complex.ofReal_neg, ← hsinC]
  linear_combination
    -(Real.sin (kastDelta n aDual b k) : ℂ) * (Real.sinh (kastGamma n aDual b k) : ℂ) * hI2

/-- Hyperbolic normal form of $M_k$ in terms of $(\gamma_k, \delta_k)$ (eqs. 5354, 5379, 5385). -/
theorem kastMk_eq_hyperbolic {n : ℕ} (hn : 1 ≤ n) {aDual b : ℝ} (hab : 0 ≤ aDual + b)
    {k : ℕ} (hk : k < 2 * n) :
    kastMk aDual b ((k : ℝ) * Real.pi / (n : ℝ)) =
      !![(Real.cosh (kastGamma n aDual b k) : ℂ),
         I * Complex.exp ((kastDelta n aDual b k : ℂ) * I) *
           (Real.sinh (kastGamma n aDual b k) : ℂ);
         -I * Complex.exp (-((kastDelta n aDual b k : ℂ) * I)) *
           (Real.sinh (kastGamma n aDual b k) : ℂ),
         (Real.cosh (kastGamma n aDual b k) : ℂ)] := by
  rcases kastMk_entries aDual b ((k : ℝ) * Real.pi / (n : ℝ)) with ⟨h00, h11, h01, h10⟩
  have hch := cosh_kastGamma n aDual b k
  have hof := kastMkOffDiag_eq_I_mul_exp hn hab hk
  have hstar : star (I * Complex.exp ((kastDelta n aDual b k : ℂ) * I) *
      (Real.sinh (kastGamma n aDual b k) : ℂ)) =
      -I * Complex.exp (-((kastDelta n aDual b k : ℂ) * I)) *
        (Real.sinh (kastGamma n aDual b k) : ℂ) := by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; congr 1; ring
  ext p q
  fin_cases p <;> fin_cases q
  · simp [h00, hch]
  · simp [h01, hof]
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h10, hof, hstar]
  · simp [h11, hch]

/-- Upper $2$-component eigenvector $u^\uparrow(\delta) = \frac{1}{\sqrt{2}}
\begin{pmatrix} e^{i\delta/2} \\ -i e^{-i\delta/2} \end{pmatrix}$ (eq. 5435). -/
noncomputable def kastUkUpVec (δ : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I),
    ((Real.sqrt 2)⁻¹ : ℝ) * (-I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))]

/-- Definitional formula for `kastUkUpVec`. -/
theorem kastUkUpVec_def (δ : ℝ) :
    kastUkUpVec δ =
      ![((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I),
        ((Real.sqrt 2)⁻¹ : ℝ) * (-I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))] := by rfl

/-- Lower $2$-component eigenvector $u^\downarrow(\delta) = \frac{1}{\sqrt{2}}
\begin{pmatrix} -i e^{i\delta/2} \\ e^{-i\delta/2} \end{pmatrix}$ (eq. 5436). -/
noncomputable def kastUkDownVec (δ : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ) * (-I) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I),
    ((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))]

/-- Definitional formula for `kastUkDownVec`. -/
theorem kastUkDownVec_def (δ : ℝ) :
    kastUkDownVec δ =
      ![((Real.sqrt 2)⁻¹ : ℝ) * (-I) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I),
        ((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))] := by rfl

/-- Orthonormality of the $2$-component eigenvectors $u^\uparrow(\delta), u^\downarrow(\delta)$
(L5333, L5439). -/
theorem kastUk_orthonormal (δ : ℝ) :
    star (kastUkUpVec δ) ⬝ᵥ kastUkUpVec δ = 1 ∧
    star (kastUkDownVec δ) ⬝ᵥ kastUkDownVec δ = 1 ∧
    star (kastUkUpVec δ) ⬝ᵥ kastUkDownVec δ = 0 ∧
    star (kastUkDownVec δ) ⬝ᵥ kastUkUpVec δ = 0 := by
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    simpa using sqrt_inv_mul_self_C (by norm_num : (0 : ℝ) ≤ 2)
  have hexp1 : Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) *
      Complex.exp (((δ / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hexp2 : Complex.exp (((δ / 2 : ℝ) : ℂ) * I) *
      Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hconj1 : starRingEnd ℂ (Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) =
      Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hconj2 : starRingEnd ℂ (Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) =
      Complex.exp (((δ / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hI2 : I * I = -1 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, kastUkUpVec_def, kastUkDownVec_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
      map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_neg, hconj1, hconj2]
  · calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-(I * I)) *
            (Complex.exp (((δ / 2 : ℝ) : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by
          ring
      _ = 1 := by rw [hsq2, hexp1, hexp2, hI2]; norm_num
  · calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-(I * I)) *
            (Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (((δ / 2 : ℝ) : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by
          ring
      _ = 1 := by rw [hsq2, hexp1, hexp2, hI2]; norm_num
  · calc _ = -I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) +
          I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (((δ / 2 : ℝ) : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by
          ring
      _ = 0 := by rw [hexp1, hexp2]; ring
  · calc _ = I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) -
          I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (((δ / 2 : ℝ) : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by
          ring
      _ = 0 := by rw [hexp1, hexp2]; ring

/-- Upper $2 \times 2$ eigenvalue equation $M_k u_k^\uparrow = e^{+\gamma_k} u_k^\uparrow$
(eqs. 5373, 5435). -/
theorem kastMk_mulVec_ukUp {n : ℕ} (hn : 1 ≤ n) {aDual b : ℝ} (hab : 0 ≤ aDual + b)
    {k : ℕ} (hk : k < 2 * n) :
    kastMk aDual b ((k : ℝ) * Real.pi / (n : ℝ)) *ᵥ kastUkUpVec (kastDelta n aDual b k) =
      (Real.exp (kastGamma n aDual b k) : ℂ) • kastUkUpVec (kastDelta n aDual b k) := by
  rw [kastMk_eq_hyperbolic hn hab hk]
  set γ := kastGamma n aDual b k
  set δ := kastDelta n aDual b k
  have h1 : Complex.exp ((δ : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) =
      Complex.exp (((δ / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-((δ : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I) =
      Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp : (Real.exp γ : ℂ) = (Real.cosh γ : ℂ) + (Real.sinh γ : ℂ) := by
    exact_mod_cast (Real.cosh_add_sinh γ).symm
  have hI2 : I * I = -1 := Complex.I_mul_I
  ext p
  fin_cases p <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      kastUkUpVec_def, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp]
  · calc _ = (Real.cosh γ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            Complex.exp (((δ / 2 : ℝ) : ℂ) * I) -
          (I * I) * (Real.sinh γ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp ((δ : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by ring
      _ = _ := by rw [hI2, h1]; ring
  · calc _ = -I * (Real.sinh γ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-((δ : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) -
          I * (Real.cosh γ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by ring
      _ = _ := by rw [h2]; ring

/-- Lower $2 \times 2$ eigenvalue equation $M_k u_k^\downarrow = e^{-\gamma_k} u_k^\downarrow$
(eqs. 5373, 5436). -/
theorem kastMk_mulVec_ukDown {n : ℕ} (hn : 1 ≤ n) {aDual b : ℝ} (hab : 0 ≤ aDual + b)
    {k : ℕ} (hk : k < 2 * n) :
    kastMk aDual b ((k : ℝ) * Real.pi / (n : ℝ)) *ᵥ kastUkDownVec (kastDelta n aDual b k) =
      (Real.exp (-kastGamma n aDual b k) : ℂ) • kastUkDownVec (kastDelta n aDual b k) := by
  rw [kastMk_eq_hyperbolic hn hab hk]
  set γ := kastGamma n aDual b k
  set δ := kastDelta n aDual b k
  have h1 : Complex.exp ((δ : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) =
      Complex.exp (((δ / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-((δ : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I) =
      Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp : (Real.exp (-γ) : ℂ) = (Real.cosh γ : ℂ) - (Real.sinh γ : ℂ) := by
    exact_mod_cast (Real.cosh_sub_sinh γ).symm
  have hI2 : I * I = -1 := Complex.I_mul_I
  ext p
  fin_cases p <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      kastUkDownVec_def, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp]
  · calc _ = -I * (Real.cosh γ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            Complex.exp (((δ / 2 : ℝ) : ℂ) * I) +
          I * (Real.sinh γ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp ((δ : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by ring
      _ = _ := by rw [h1]; ring
  · calc _ = (I * I) * (Real.sinh γ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-((δ : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) +
          (Real.cosh γ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by ring
      _ = _ := by rw [hI2, h2]; ring

/-- Plane-wave $2n$-vector $\phi_k(u) = \frac{1}{\sqrt{n}} (z_k u, z_k^2 u, \dots, z_k^n u)^T$
(eq. 5330). -/
noncomputable def kastPhiVec (n k : ℕ) (u : Fin 2 → ℂ) : Fin (2 * n) → ℂ :=
  fun i ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * kastZ n k ^ (i.val / 2 + 1) *
    u ⟨i.val % 2, Nat.mod_lt _ two_pos⟩

/-- Definitional formula for `kastPhiVec`. -/
theorem kastPhiVec_apply (n k : ℕ) (u : Fin 2 → ℂ) (i : Fin (2 * n)) :
    kastPhiVec n k u i =
      (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * kastZ n k ^ (i.val / 2 + 1) *
        u ⟨i.val % 2, Nat.mod_lt _ two_pos⟩ := by rfl

private lemma fin_two_n_block_div_mod {n : ℕ} (r : Fin n) (p : Fin 2) :
    (2 * r.val + p.val) / 2 = r.val ∧ (2 * r.val + p.val) % 2 = p.val := by
  omega

/-- **Plane-wave reduction of $\mathcal{V}^\pm$ to $M_k$** (eqs. 5333–5351): for all $n \ge 1$ and
every $k$ matching sector `s` (odd $k$ for `s = true`, even $k$ for `s = false`),
$$\mathcal{V}^\pm \phi_k(u) = \phi_k(M_k u).$$ -/
theorem kastCalV_mulVec_phiVec {n : ℕ} (hn : 1 ≤ n) (s : Bool) (aDual b : ℝ) (k : ℕ)
    (hk : k % 2 = if s then 1 else 0) (u : Fin 2 → ℂ) :
    kastCalV n s aDual b *ᵥ kastPhiVec n k u =
      kastPhiVec n k (kastMk aDual b ((k : ℝ) * Real.pi / (n : ℝ)) *ᵥ u) := by
  have hz_pow : kastZ n k ^ n = if s then (-1 : ℂ) else 1 := by
    rw [kastZ_pow_n hn k, hk]; cases s <;> simp
  have hz_ne : kastZ n k ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : (kastZ n k)⁻¹ = Complex.exp (-((((k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * I)) := by
    rw [kastZ_def, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hz_pos : kastZ n k = Complex.exp ((((k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * I) := by
    rw [kastZ_def]; congr 1; push_cast; ring
  ext i
  obtain ⟨r, p, rfl⟩ : ∃ r : Fin n, ∃ p : Fin 2, i = blockEquiv n (r, p) :=
    ⟨((blockEquiv n).symm i).1, ((blockEquiv n).symm i).2, ((blockEquiv n).apply_symm_apply i).symm⟩
  dsimp only [blockEquiv, Equiv.coe_fn_mk]
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (blockEquiv n) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hphi_at : ∀ (t : Fin n) (q : Fin 2),
      kastPhiVec n k u ⟨2 * t.val + q.val, by omega⟩ =
        (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * kastZ n k ^ (t.val + 1) * u q := fun t q ↦ by
    rw [kastPhiVec_apply]
    have hdm := fin_two_n_block_div_mod t q
    simp only [hdm.1, hdm.2, Fin.eta]
  have hsum_t : ∀ t : Fin n,
      (∑ q : Fin 2, kastCalV n s aDual b ⟨2 * r.val + p.val, by omega⟩
          ⟨2 * t.val + q.val, by omega⟩ * kastPhiVec n k u ⟨2 * t.val + q.val, by omega⟩) =
        (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
          ((if t = r then kastZ n k ^ (r.val + 1) * (kastBlockA aDual b *ᵥ u) p else 0) +
           (if r.val + 1 = t.val then
              kastZ n k ^ (r.val + 2) * (kastBlockB aDual b *ᵥ u) p else 0) +
           (if t.val + 1 = r.val then
              kastZ n k ^ r.val * ((kastBlockB aDual b)ᴴ *ᵥ u) p else 0) +
           (if r.val = 0 ∧ t.val + 1 = n then
              (if s then (-1 : ℂ) else 1) * kastZ n k ^ n *
                ((kastBlockB aDual b)ᴴ *ᵥ u) p else 0) +
           (if r.val + 1 = n ∧ t.val = 0 then
              (if s then (-1 : ℂ) else 1) * kastZ n k ^ 1 *
                (kastBlockB aDual b *ᵥ u) p else 0)) := fun t ↦ by
    have hterm : ∀ q : Fin 2,
        kastCalV n s aDual b ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩ *
          kastPhiVec n k u ⟨2 * t.val + q.val, by omega⟩ =
        (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
          ((if t = r then kastZ n k ^ (r.val + 1) * (kastBlockA aDual b p q * u q) else 0) +
           (if r.val + 1 = t.val then
              kastZ n k ^ (r.val + 2) * (kastBlockB aDual b p q * u q) else 0) +
           (if t.val + 1 = r.val then
              kastZ n k ^ r.val * ((kastBlockB aDual b)ᴴ p q * u q) else 0) +
           (if r.val = 0 ∧ t.val + 1 = n then
              (if s then (-1 : ℂ) else 1) * kastZ n k ^ n *
                ((kastBlockB aDual b)ᴴ p q * u q) else 0) +
           (if r.val + 1 = n ∧ t.val = 0 then
              (if s then (-1 : ℂ) else 1) * kastZ n k ^ 1 *
                (kastBlockB aDual b p q * u q) else 0)) := fun q ↦ by
      rw [kastCalV_block hn s aDual b r t p q, hphi_at t q]
      simp only [add_mul, mul_add]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
      · by_cases h : t = r
        · subst h; simp only [↓reduceIte]; ring
        · simp [h, Ne.symm h]
      · by_cases h : r.val + 1 = t.val
        · simp only [h, ↓reduceIte, show t.val + 1 = r.val + 2 by omega]; ring
        · simp [h]
      · by_cases h : t.val + 1 = r.val
        · simp only [h, ↓reduceIte]; ring
        · simp [h]
      · by_cases h : r.val = 0 ∧ t.val + 1 = n
        · simp only [h, and_self, ↓reduceIte]; ring
        · simp [h]
      · by_cases h : r.val + 1 = n ∧ t.val = 0
        · simp only [h, and_self, ↓reduceIte]; ring
        · simp [h]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    refine congrArg _ (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_)
    · by_cases h : t = r
      · simp only [h, ↓reduceIte, ← Finset.mul_sum]; rfl
      · simp [h]
    · by_cases h : r.val + 1 = t.val
      · simp only [h, ↓reduceIte, ← Finset.mul_sum]; rfl
      · simp [h]
    · by_cases h : t.val + 1 = r.val
      · simp only [h, ↓reduceIte, ← Finset.mul_sum]; rfl
      · simp [h]
    · by_cases h : r.val = 0 ∧ t.val + 1 = n
      · simp only [h, and_self, ↓reduceIte, ← Finset.mul_sum]; rfl
      · simp [h]
    · by_cases h : r.val + 1 = n ∧ t.val = 0
      · simp only [h, and_self, ↓reduceIte, ← Finset.mul_sum]; rfl
      · simp [h]
  simp only [blockEquiv, Equiv.coe_fn_mk, hsum_t, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [kastPhiVec_apply]
  have hdm := fin_two_n_block_div_mod r p
  simp only [hdm.1, hdm.2, Fin.eta]
  rw [mul_assoc ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ))]
  congr 1
  have hsumA : (∑ t : Fin n,
      if t = r then kastZ n k ^ (r.val + 1) * (kastBlockA aDual b *ᵥ u) p else 0) =
      kastZ n k ^ (r.val + 1) * (kastBlockA aDual b *ᵥ u) p := by simp
  have hsumB : (∑ t : Fin n,
        if r.val + 1 = t.val then kastZ n k ^ (r.val + 2) * (kastBlockB aDual b *ᵥ u) p else 0) +
      (∑ t : Fin n,
        if r.val + 1 = n ∧ t.val = 0 then
          (if s then (-1 : ℂ) else 1) * kastZ n k ^ 1 * (kastBlockB aDual b *ᵥ u) p else 0) =
      kastZ n k ^ (r.val + 2) * (kastBlockB aDual b *ᵥ u) p := by
    by_cases hlast : r.val + 1 = n
    · have h1 : ∀ t : Fin n, ¬(r.val + 1 = t.val) := fun t ↦ by omega
      have h2 : ∀ t : Fin n, (r.val + 1 = n ∧ t.val = 0) ↔ t = ⟨0, by omega⟩ := fun t ↦ by
        simp [hlast, Fin.ext_iff]
      simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq',
        Finset.mem_univ]
      have hpow : kastZ n k ^ (r.val + 2) = (if s then (-1 : ℂ) else 1) * kastZ n k ^ 1 := by
        rw [show r.val + 2 = n + 1 by omega, pow_succ, hz_pow, pow_one]
      rw [hpow]
    · have hlt : r.val + 1 < n := by omega
      have h1 : ∀ t : Fin n, (r.val + 1 = t.val) ↔ t = ⟨r.val + 1, hlt⟩ := fun t ↦ by
        simp [Fin.ext_iff, eq_comm]
      have h2 : ∀ t : Fin n, ¬(r.val + 1 = n ∧ t.val = 0) := fun t ↦ by omega
      simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
  have hsumBh : (∑ t : Fin n,
        if t.val + 1 = r.val then kastZ n k ^ r.val * ((kastBlockB aDual b)ᴴ *ᵥ u) p else 0) +
      (∑ t : Fin n,
        if r.val = 0 ∧ t.val + 1 = n then
          (if s then (-1 : ℂ) else 1) * kastZ n k ^ n * ((kastBlockB aDual b)ᴴ *ᵥ u) p else 0) =
      kastZ n k ^ r.val * ((kastBlockB aDual b)ᴴ *ᵥ u) p := by
    by_cases hfirst : r.val = 0
    · rw [hz_pow, hfirst, pow_zero]
      have h1 : ∀ t : Fin n, ¬(t.val + 1 = 0) := fun t ↦ by omega
      have h2 : ∀ t : Fin n, t.val + 1 = n ↔ t = ⟨n - 1, by omega⟩ := fun t ↦ by
        simp only [Fin.ext_iff]; omega
      simp only [h1, true_and, h2, ↓reduceIte, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq',
        Finset.mem_univ]
      have hsq : (if s then (-1 : ℂ) else 1) * (if s then (-1 : ℂ) else 1) = 1 := by
        cases s <;> norm_num
      rw [hsq]
    · have h1 : ∀ t : Fin n, (t.val + 1 = r.val) ↔ t = ⟨r.val - 1, by omega⟩ := fun t ↦ by
        simp only [Fin.ext_iff]; omega
      have h2 : ∀ t : Fin n, ¬(r.val = 0 ∧ t.val + 1 = n) := fun t ↦ by omega
      simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
  have hrearr :
      (∑ t : Fin n, if t = r then kastZ n k ^ (r.val + 1) * (kastBlockA aDual b *ᵥ u) p else 0) +
      (∑ t : Fin n, if r.val + 1 = t.val then
        kastZ n k ^ (r.val + 2) * (kastBlockB aDual b *ᵥ u) p else 0) +
      (∑ t : Fin n, if t.val + 1 = r.val then
        kastZ n k ^ r.val * ((kastBlockB aDual b)ᴴ *ᵥ u) p else 0) +
      (∑ t : Fin n, if r.val = 0 ∧ t.val + 1 = n then
        (if s then (-1 : ℂ) else 1) * kastZ n k ^ n * ((kastBlockB aDual b)ᴴ *ᵥ u) p else 0) +
      (∑ t : Fin n, if r.val + 1 = n ∧ t.val = 0 then
        (if s then (-1 : ℂ) else 1) * kastZ n k ^ 1 * (kastBlockB aDual b *ᵥ u) p else 0) =
      kastZ n k ^ (r.val + 1) * (kastBlockA aDual b *ᵥ u) p +
      kastZ n k ^ (r.val + 2) * (kastBlockB aDual b *ᵥ u) p +
      kastZ n k ^ r.val * ((kastBlockB aDual b)ᴴ *ᵥ u) p := by
    linear_combination hsumA + hsumB + hsumBh
  rw [hrearr, kastMk_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hz_pos, ← hz_inv]
  have hpow1 : kastZ n k ^ (r.val + 2) = kastZ n k ^ (r.val + 1) * kastZ n k := pow_succ _ _
  have hpow2 : kastZ n k ^ (r.val + 1) * (kastZ n k)⁻¹ = kastZ n k ^ r.val := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hz_ne, mul_one]
  rw [hpow1, mul_add, mul_add, ← mul_assoc _ (kastZ n k)⁻¹, hpow2]
  ring

/-- Upper eigenvector equation $\mathcal{V}^\pm \phi_k^\uparrow = e^{+\gamma_k} \phi_k^\uparrow$
for matching sector parity (L5352, L5435). -/
theorem kastCalV_mulVec_phiUp {n : ℕ} (hn : 1 ≤ n) (s : Bool) {aDual b : ℝ} (hab : 0 ≤ aDual + b)
    {k : ℕ} (hk : k < 2 * n) (hpar : k % 2 = if s then 1 else 0) :
    kastCalV n s aDual b *ᵥ kastPhiVec n k (kastUkUpVec (kastDelta n aDual b k)) =
      (Real.exp (kastGamma n aDual b k) : ℂ) •
        kastPhiVec n k (kastUkUpVec (kastDelta n aDual b k)) := by
  rw [kastCalV_mulVec_phiVec hn s aDual b k hpar, kastMk_mulVec_ukUp hn hab hk]
  ext i; simp only [kastPhiVec_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Lower $2n$-eigenvector equation $\mathcal{V}^\pm \phi_k^\downarrow = e^{-\gamma_k}
\phi_k^\downarrow$ for matching sector parity (L5352, L5436). -/
theorem kastCalV_mulVec_phiDown {n : ℕ} (hn : 1 ≤ n) (s : Bool) {aDual b : ℝ} (hab : 0 ≤ aDual + b)
    {k : ℕ} (hk : k < 2 * n) (hpar : k % 2 = if s then 1 else 0) :
    kastCalV n s aDual b *ᵥ kastPhiVec n k (kastUkDownVec (kastDelta n aDual b k)) =
      (Real.exp (-kastGamma n aDual b k) : ℂ) •
        kastPhiVec n k (kastUkDownVec (kastDelta n aDual b k)) := by
  rw [kastCalV_mulVec_phiVec hn s aDual b k hpar, kastMk_mulVec_ukDown hn hab hk]
  ext i; simp only [kastPhiVec_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Geometric sum over roots of unity $\sum_{r=0}^{n-1} e^{2\pi i d(r+1)/n} = n \delta_{n \mid d}$
(eqs. 5445–5451). -/
theorem sum_exp_two_pi_div_kast {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    (∑ r : Fin n, Complex.exp (2 * (Real.pi : ℂ) * I * (d : ℂ) * ((r.val + 1 : ℕ) : ℂ) /
        (n : ℂ))) = if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * (d : ℂ) / (n : ℂ))
  have hpow : ∀ r : Fin n,
      Complex.exp (2 * (Real.pi : ℂ) * I * (d : ℂ) * ((r.val + 1 : ℕ) : ℂ) / (n : ℂ)) =
        ζ * ζ ^ r.val := fun r ↦ by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hnC]; ring
  simp_rw [hpow, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) n]
  by_cases hd : (n : ℤ) ∣ d
  · rcases hd with ⟨m, rfl⟩
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      rw [show 2 * (Real.pi : ℂ) * I * (((n : ℤ) * m : ℤ) : ℂ) / (n : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; field_simp [hnC]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hζ]
  · simp only [hd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdm : (d : ℂ) = (n : ℂ) * (m : ℂ) := by
        have h' : (2 * (Real.pi : ℂ) * I) * ((d : ℂ) / (n : ℂ)) =
            (2 * (Real.pi : ℂ) * I) * (m : ℂ) := by
          linear_combination hm
        have h'' := mul_left_cancel₀ hpi h'
        exact (div_eq_iff hnC).mp h'' |>.trans (mul_comm _ _)
      have hdmZ : d = (n : ℤ) * m := by exact_mod_cast hdm
      exact hd ⟨m, hdmZ⟩
    have hζn : ζ ^ n = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul,
        show (n : ℂ) * (2 * (Real.pi : ℂ) * I * (d : ℂ) / (n : ℂ)) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * I) by field_simp [hnC]]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hgeom := geom_sum_mul ζ n
    rw [hζn, sub_self] at hgeom
    have hsum0 : (∑ j ∈ Finset.range n, ζ ^ j) = 0 := by
      rcases mul_eq_zero.mp hgeom with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hζ_ne
    rw [hsum0, mul_zero]

/-- **Mutual orthonormality of plane-wave eigenvectors** (eqs. 5440–5459): for $n \ge 1$ and any
same-parity $k, l < 2n$,
$$\phi_k(u)^\dagger \phi_l(v) = \delta_{kl}\, u^\dagger v.$$ -/
theorem kastPhiVec_dotProduct {n : ℕ} (hn : 1 ≤ n) {k l : ℕ} (hk : k < 2 * n) (hl : l < 2 * n)
    (hpar : k % 2 = l % 2) (u v : Fin 2 → ℂ) :
    star (kastPhiVec n k u) ⬝ᵥ kastPhiVec n l v = if k = l then star u ⬝ᵥ v else 0 := by
  have hsqn : (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) =
      ((n : ℂ))⁻¹ := by
    simpa using sqrt_inv_mul_self_C (Nat.cast_nonneg n)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dotProduct, ← Fintype.sum_equiv (blockEquiv n) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hfact : ∀ (r : Fin n) (p : Fin 2),
      star (kastPhiVec n k u (blockEquiv n (r, p))) * kastPhiVec n l v (blockEquiv n (r, p)) =
        (((n : ℂ))⁻¹ *
          Complex.exp (2 * (Real.pi : ℂ) * I * ((((l : ℤ) - (k : ℤ)) / 2 : ℤ) : ℂ) *
            ((r.val + 1 : ℕ) : ℂ) / (n : ℂ))) * (star (u p) * v p) := fun r p ↦ by
    dsimp only [blockEquiv, Equiv.coe_fn_mk]
    rw [kastPhiVec_apply, kastPhiVec_apply]
    have hdm := fin_two_n_block_div_mod r p
    have hstarR : star ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) = (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp only [hdm.1, hdm.2, Fin.eta, star_mul', star_pow, star_kastZ, hstarR]
    have heven : (2 : ℤ) ∣ ((l : ℤ) - (k : ℤ)) := by omega
    have h2div : (2 : ℂ) * ((((l : ℤ) - (k : ℤ)) / 2 : ℤ) : ℂ) = (l : ℂ) - (k : ℂ) := by
      have hz : (2 : ℤ) * (((l : ℤ) - (k : ℤ)) / 2) = (l : ℤ) - (k : ℤ) :=
        Int.mul_ediv_cancel' heven
      exact_mod_cast hz
    have hexp : Complex.exp (-(I * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ))) ^ (r.val + 1) *
        kastZ n l ^ (r.val + 1) =
        Complex.exp (2 * (Real.pi : ℂ) * I * ((((l : ℤ) - (k : ℤ)) / 2 : ℤ) : ℂ) *
          ((r.val + 1 : ℕ) : ℂ) / (n : ℂ)) := by
      rw [kastZ_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hnum : (2 : ℂ) * (Real.pi : ℂ) * I * ((((l : ℤ) - (k : ℤ)) / 2 : ℤ) : ℂ) =
          I * (Real.pi : ℂ) * ((l : ℂ) - (k : ℂ)) := by
        calc _ = I * (Real.pi : ℂ) * (2 * ((((l : ℤ) - (k : ℤ)) / 2 : ℤ) : ℂ)) := by ring
          _ = _ := by rw [h2div]
      rw [hnum]; field_simp [hnC]; ring
    calc _ = ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (-(I * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ))) ^ (r.val + 1) *
            kastZ n l ^ (r.val + 1)) * (star (u p) * v p) := by ring
      _ = _ := by rw [hsqn, hexp]
  simp_rw [Pi.star_apply, hfact, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_exp_two_pi_div_kast hn (((l : ℤ) - (k : ℤ)) / 2)]
  have hdiv_iff : ((n : ℤ) ∣ ((l : ℤ) - (k : ℤ)) / 2) ↔ k = l := by
    constructor
    · rintro ⟨m, hm⟩
      have h2m : (l : ℤ) - (k : ℤ) = 2 * ((n : ℤ) * m) := by omega
      have hm0 : m = 0 := by nlinarith
      subst hm0; omega
    · rintro rfl; simp
  simp only [hdiv_iff]
  split_ifs
  · rw [inv_mul_cancel₀ hnC, one_mul]; rfl
  · simp

/-! ### 2. Unitary Diagonalizers `R_±` and `2 × 2` Blocks `D_{kl}` (L5462–5539) -/

/-- Sector mode index $l_\nu^\pm \in \{0, \dots, 2n - 1\}$: odd $2\nu + 1$ for `s = true`,
even $2\nu$ for `s = false`. -/
def kastModeIdx {n : ℕ} (s : Bool) (ν : Fin n) : ℕ :=
  if s then 2 * ν.val + 1 else 2 * ν.val

/-- Definitional formula for `kastModeIdx`. -/
theorem kastModeIdx_def {n : ℕ} (s : Bool) (ν : Fin n) :
    kastModeIdx s ν = if s then 2 * ν.val + 1 else 2 * ν.val := by rfl

/-- Complement mode index $(2n - l_\nu^\pm) \bmod 2n$ pairing the second column of $D_{k,l}$. -/
def kastModeComp (n : ℕ) (s : Bool) (ν : Fin n) : ℕ :=
  (2 * n - kastModeIdx s ν) % (2 * n)

private lemma kastModeIdx_lt {n : ℕ} (s : Bool) (ν : Fin n) : kastModeIdx s ν < 2 * n := by
  rw [kastModeIdx_def]; cases s <;> dsimp <;> omega

private lemma kastModeIdx_parity {n : ℕ} (s : Bool) (ν : Fin n) :
    kastModeIdx s ν % 2 = if s then 1 else 0 := by
  rw [kastModeIdx_def]; cases s <;> dsimp <;> omega

private lemma kastModeComp_lt {n : ℕ} (hn : 1 ≤ n) (s : Bool) (ν : Fin n) :
    kastModeComp n s ν < 2 * n :=
  Nat.mod_lt _ (by omega)

private lemma kastModeComp_parity {n : ℕ} (s : Bool) (ν : Fin n) :
    kastModeComp n s ν % 2 = if s then 1 else 0 := by
  unfold kastModeComp
  rw [kastModeIdx_def]
  cases s
  · dsimp
    by_cases h0 : ν.val = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : 2 * n - 2 * ν.val < 2 * n)]; omega
  · dsimp
    rw [Nat.mod_eq_of_lt (by omega : 2 * n - (2 * ν.val + 1) < 2 * n)]; omega

/-- $2 \times 2$ block $D_{kl}(\delta)$ of $R_\pm^{-1}$ (eq. 5522, with $k = r + 1$). -/
noncomputable def kastBlockD (n : ℕ) (r : Fin n) (l : ℕ) (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    !![Complex.exp (I * ((((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) +
         ((δ / 2 : ℝ) : ℂ))),
       -I * Complex.exp (I * (-(((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) -
         ((δ / 2 : ℝ) : ℂ)));
       -I * Complex.exp (I * ((((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) -
         ((δ / 2 : ℝ) : ℂ))),
       Complex.exp (I * (-(((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) +
         ((δ / 2 : ℝ) : ℂ)))]

/-- Definitional formula for `kastBlockD`. -/
theorem kastBlockD_def (n : ℕ) (r : Fin n) (l : ℕ) (δ : ℝ) :
    kastBlockD n r l δ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        !![Complex.exp (I * ((((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) +
             ((δ / 2 : ℝ) : ℂ))),
           -I * Complex.exp (I * (-(((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) -
             ((δ / 2 : ℝ) : ℂ)));
           -I * Complex.exp (I * ((((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) -
             ((δ / 2 : ℝ) : ℂ))),
           Complex.exp (I * (-(((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) +
             ((δ / 2 : ℝ) : ℂ)))] := by rfl

/-- Column representation $D_{kl} = (z_l^k u_l^\uparrow, z_{2n-l}^k u_{2n-l}^\downarrow)$
(eq. 5527). -/
theorem kastBlockD_eq_cols {n : ℕ} (hn : 1 ≤ n) (r : Fin n) {l : ℕ} (hl : l < 2 * n) (δ : ℝ)
    (p : Fin 2) :
    kastBlockD n r l δ p 0 = kastZ n l ^ (r.val + 1) * kastUkUpVec δ p ∧
    kastBlockD n r l δ p 1 =
      kastZ n ((2 * n - l) % (2 * n)) ^ (r.val + 1) * kastUkDownVec (-δ) p := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_comp : kastZ n ((2 * n - l) % (2 * n)) =
      Complex.exp (-(I * (Real.pi : ℂ) * (l : ℂ) / (n : ℂ))) := by
    by_cases hl0 : l = 0
    · subst hl0; simp [kastZ_def]
    · rw [Nat.mod_eq_of_lt (by omega : 2 * n - l < 2 * n)]
      exact kastZ_sub_symm hn (by omega)
  constructor
  · fin_cases p <;>
      simp only [kastBlockD_def, kastUkUpVec_def, kastZ_def, Matrix.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← Complex.exp_nat_mul]
    · calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (((r.val + 1 : ℕ) : ℂ) * (I * (Real.pi : ℂ) * (l : ℂ) / (n : ℂ))) *
              Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; field_simp [hnC]
        _ = _ := by ring
    · calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-I) *
            (Complex.exp (((r.val + 1 : ℕ) : ℂ) * (I * (Real.pi : ℂ) * (l : ℂ) / (n : ℂ))) *
              Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by
            rw [← Complex.exp_add, ← mul_assoc]; congr 1; congr 1
            push_cast; field_simp [hnC]; ring
        _ = _ := by ring
  · rw [hz_comp]
    fin_cases p <;>
      simp only [kastBlockD_def, kastUkDownVec_def, Matrix.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← Complex.exp_nat_mul]
    · calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-I) *
            (Complex.exp (((r.val + 1 : ℕ) : ℂ) * (-(I * (Real.pi : ℂ) * (l : ℂ) / (n : ℂ)))) *
              Complex.exp ((((-δ) / 2 : ℝ) : ℂ) * I)) := by
            rw [← Complex.exp_add, ← mul_assoc]; congr 1; congr 1
            push_cast; field_simp [hnC]; ring
        _ = _ := by ring
    · calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (((r.val + 1 : ℕ) : ℂ) * (-(I * (Real.pi : ℂ) * (l : ℂ) / (n : ℂ)))) *
              Complex.exp (-((((-δ) / 2 : ℝ) : ℂ) * I))) := by
            rw [← Complex.exp_add]; congr 2; push_cast; field_simp [hnC]
        _ = _ := by ring

/-- Parametric unitary inverse diagonalizer $R_\pm^{-1}(\delta)$ built from $2 \times 2$ blocks
$\frac{1}{\sqrt{n}} D_{k, l_\nu^\pm}(\delta_{l_\nu^\pm})$ (eqs. 5488–5489, 5531–5538). -/
noncomputable def kastRInvParam (n : ℕ) (s : Bool) (δ : ℕ → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.val / 2 < n then
      if hj : j.val / 2 < n then
        (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
          kastBlockD n ⟨i.val / 2, hi⟩ (kastModeIdx s ⟨j.val / 2, hj⟩)
            (δ (kastModeIdx s ⟨j.val / 2, hj⟩))
            ⟨i.val % 2, Nat.mod_lt _ two_pos⟩ ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
      else 0
    else 0

/-- Entrywise evaluation of `kastRInvParam` on block coordinates. -/
theorem kastRInvParam_block {n : ℕ} (s : Bool) (δ : ℕ → ℝ) (r ν : Fin n) (p q : Fin 2) :
    kastRInvParam n s δ ⟨2 * r.val + p.val, by omega⟩ ⟨2 * ν.val + q.val, by omega⟩ =
      (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
        kastBlockD n r (kastModeIdx s ν) (δ (kastModeIdx s ν)) p q := by
  have h1 := fin_two_n_block_div_mod r p
  have h2 := fin_two_n_block_div_mod ν q
  simp only [kastRInvParam, Matrix.of_apply, h1.1, h1.2, h2.1, h2.2, r.isLt, ν.isLt, ↓reduceDIte,
    Fin.eta]

/-- Parametric unitary diagonalizer $R_\pm(\delta) = (R_\pm^{-1}(\delta))^\dagger$. -/
noncomputable def kastRParam (n : ℕ) (s : Bool) (δ : ℕ → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (kastRInvParam n s δ)ᴴ

/-- Definitional formula for `kastRParam`. -/
theorem kastRParam_def (n : ℕ) (s : Bool) (δ : ℕ → ℝ) :
    kastRParam n s δ = (kastRInvParam n s δ)ᴴ := by rfl

private lemma kastRInvParam_col {n : ℕ} (hn : 1 ≤ n) (s : Bool) (δ : ℕ → ℝ) (ν : Fin n) :
    (fun i : Fin (2 * n) ↦ kastRInvParam n s δ i ⟨2 * ν.val, by omega⟩) =
      kastPhiVec n (kastModeIdx s ν) (kastUkUpVec (δ (kastModeIdx s ν))) ∧
    (fun i : Fin (2 * n) ↦ kastRInvParam n s δ i ⟨2 * ν.val + 1, by omega⟩) =
      kastPhiVec n (kastModeComp n s ν) (kastUkDownVec (-δ (kastModeIdx s ν))) := by
  constructor
  · ext i
    let e := blockEquiv n
    obtain ⟨r, p, rfl⟩ : ∃ r : Fin n, ∃ p : Fin 2, i = e (r, p) :=
      ⟨(e.symm i).1, (e.symm i).2, (e.apply_symm_apply i).symm⟩
    dsimp only [e, blockEquiv, Equiv.coe_fn_mk]
    rw [kastPhiVec_apply]
    have hdm := fin_two_n_block_div_mod r p
    simp only [hdm.1, hdm.2, Fin.eta]
    have hcol := kastRInvParam_block s δ r ν p 0
    simp only [Fin.val_zero, add_zero] at hcol
    rw [hcol, (kastBlockD_eq_cols hn r (kastModeIdx_lt s ν) _ p).1, mul_assoc]
  · ext i
    let e := blockEquiv n
    obtain ⟨r, p, rfl⟩ : ∃ r : Fin n, ∃ p : Fin 2, i = e (r, p) :=
      ⟨(e.symm i).1, (e.symm i).2, (e.apply_symm_apply i).symm⟩
    dsimp only [e, blockEquiv, Equiv.coe_fn_mk]
    rw [kastPhiVec_apply]
    have hdm := fin_two_n_block_div_mod r p
    simp only [hdm.1, hdm.2, Fin.eta]
    have hcol := kastRInvParam_block s δ r ν p 1
    simp only [Fin.val_one] at hcol
    rw [hcol, (kastBlockD_eq_cols hn r (kastModeIdx_lt s ν) _ p).2, mul_assoc]
    rfl

private lemma kastDelta_at_comp {n : ℕ} {δ : ℕ → ℝ} (hδ0 : δ 0 = 0)
    (hδs : ∀ k, 1 ≤ k → k < 2 * n → δ (2 * n - k) = -δ k) (s : Bool) (ν : Fin n) :
    -δ (kastModeIdx s ν) = δ (kastModeComp n s ν) := by
  unfold kastModeComp
  rw [kastModeIdx_def]
  cases s
  · dsimp
    by_cases h0 : ν.val = 0
    · simp [h0, hδ0]
    · rw [Nat.mod_eq_of_lt (by omega : 2 * n - 2 * ν.val < 2 * n),
        hδs (2 * ν.val) (by omega) (by omega)]
  · dsimp
    rw [Nat.mod_eq_of_lt (by omega : 2 * n - (2 * ν.val + 1) < 2 * n),
      hδs (2 * ν.val + 1) (by omega) (by omega)]

/-- **Unitarity of $R_\pm(\delta)$** (L5622): for all $n \ge 1$ and any real phase function $\delta$
with $\delta_0 = 0$ and $\delta_{2n - k} = -\delta_k$ for $1 \le k < 2n$,
$R_\pm(\delta) R_\pm^{-1}(\delta) = I_{2n}$ and $R_\pm^{-1}(\delta) R_\pm(\delta) = I_{2n}$. -/
theorem kastRParam_unitary {n : ℕ} (hn : 1 ≤ n) (s : Bool) {δ : ℕ → ℝ}
    (hδ0 : δ 0 = 0) (hδs : ∀ k, 1 ≤ k → k < 2 * n → δ (2 * n - k) = -δ k) :
    kastRParam n s δ * kastRInvParam n s δ = 1 ∧
    kastRInvParam n s δ * kastRParam n s δ = 1 := by
  have hleft : kastRParam n s δ * kastRInvParam n s δ = 1 := by
    ext j₁ j₂
    obtain ⟨ν₁, q₁, rfl⟩ : ∃ ν₁ : Fin n, ∃ q₁ : Fin 2, j₁ = blockEquiv n (ν₁, q₁) :=
      ⟨((blockEquiv n).symm j₁).1, ((blockEquiv n).symm j₁).2,
        ((blockEquiv n).apply_symm_apply j₁).symm⟩
    obtain ⟨ν₂, q₂, rfl⟩ : ∃ ν₂ : Fin n, ∃ q₂ : Fin 2, j₂ = blockEquiv n (ν₂, q₂) :=
      ⟨((blockEquiv n).symm j₂).1, ((blockEquiv n).symm j₂).2,
        ((blockEquiv n).apply_symm_apply j₂).symm⟩
    dsimp only [blockEquiv, Equiv.coe_fn_mk]
    rw [kastRParam_def, Matrix.mul_apply, Matrix.one_apply]
    change (star fun i ↦ kastRInvParam n s δ i ⟨2 * ν₁.val + q₁.val, by omega⟩) ⬝ᵥ
        (fun i ↦ kastRInvParam n s δ i ⟨2 * ν₂.val + q₂.val, by omega⟩) = _
    have hidx_inj : ∀ a b : Fin n, kastModeIdx s a = kastModeIdx s b ↔ a = b := fun a b ↦ by
      constructor
      · intro h; rw [kastModeIdx_def, kastModeIdx_def] at h
        cases s <;> dsimp at h <;> exact Fin.ext (by omega)
      · rintro rfl; rfl
    have hcomp_inj : ∀ a b : Fin n, kastModeComp n s a = kastModeComp n s b ↔ a = b := fun a b ↦ by
      constructor
      · intro h; unfold kastModeComp at h; rw [kastModeIdx_def, kastModeIdx_def] at h
        cases s
        · dsimp at h
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
          · exact Fin.ext (by omega)
          · rw [ha, mul_zero, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : 2 * n - 2 * b.val < 2 * n)] at h; omega
          · rw [hb, mul_zero, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : 2 * n - 2 * a.val < 2 * n)] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega : 2 * n - 2 * a.val < 2 * n),
              Nat.mod_eq_of_lt (by omega : 2 * n - 2 * b.val < 2 * n)] at h
            exact Fin.ext (by omega)
        · dsimp at h
          rw [Nat.mod_eq_of_lt (by omega : 2 * n - (2 * a.val + 1) < 2 * n),
            Nat.mod_eq_of_lt (by omega : 2 * n - (2 * b.val + 1) < 2 * n)] at h
          exact Fin.ext (by omega)
      · rintro rfl; rfl
    fin_cases q₁ <;> fin_cases q₂
    · simp only [Fin.zero_eta, add_zero, (blockEquiv n).apply_eq_iff_eq, Prod.mk.injEq, and_true]
      rw [(kastRInvParam_col hn s δ ν₁).1, (kastRInvParam_col hn s δ ν₂).1,
        kastPhiVec_dotProduct hn (kastModeIdx_lt s ν₁) (kastModeIdx_lt s ν₂)
          ((kastModeIdx_parity s ν₁).trans (kastModeIdx_parity s ν₂).symm)]
      simp only [hidx_inj]
      by_cases hν : ν₁ = ν₂
      · subst hν; simp [(kastUk_orthonormal _).1]
      · simp [hν]
    · simp only [Fin.zero_eta, Fin.mk_one, add_zero, (blockEquiv n).apply_eq_iff_eq, Prod.mk.injEq,
        zero_ne_one, and_false, ↓reduceIte]
      rw [(kastRInvParam_col hn s δ ν₁).1, (kastRInvParam_col hn s δ ν₂).2,
        kastDelta_at_comp hδ0 hδs s ν₂,
        kastPhiVec_dotProduct hn (kastModeIdx_lt s ν₁) (kastModeComp_lt hn s ν₂)
          ((kastModeIdx_parity s ν₁).trans (kastModeComp_parity s ν₂).symm)]
      split_ifs with heq
      · rw [heq]; exact (kastUk_orthonormal _).2.2.1
      · rfl
    · simp only [Fin.zero_eta, Fin.mk_one, add_zero, (blockEquiv n).apply_eq_iff_eq, Prod.mk.injEq,
        one_ne_zero, and_false, ↓reduceIte]
      rw [(kastRInvParam_col hn s δ ν₁).2, (kastRInvParam_col hn s δ ν₂).1,
        kastDelta_at_comp hδ0 hδs s ν₁,
        kastPhiVec_dotProduct hn (kastModeComp_lt hn s ν₁) (kastModeIdx_lt s ν₂)
          ((kastModeComp_parity s ν₁).trans (kastModeIdx_parity s ν₂).symm)]
      split_ifs with heq
      · rw [heq]; exact (kastUk_orthonormal _).2.2.2
      · rfl
    · simp only [Fin.mk_one, (blockEquiv n).apply_eq_iff_eq, Prod.mk.injEq, and_true]
      rw [(kastRInvParam_col hn s δ ν₁).2, (kastRInvParam_col hn s δ ν₂).2,
        kastPhiVec_dotProduct hn (kastModeComp_lt hn s ν₁) (kastModeComp_lt hn s ν₂)
          ((kastModeComp_parity s ν₁).trans (kastModeComp_parity s ν₂).symm)]
      simp only [hcomp_inj]
      by_cases hν : ν₁ = ν₂
      · subst hν; simp [(kastUk_orthonormal _).2.1]
      · simp [hν]
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

/-- **Diagonalization of $\mathcal{V}^\pm$ by $R_\pm$** (eqs. 5463–5485): for $n \ge 1$ and
$\bar a + b \ge 0$,
$$R_\pm \mathcal{V}^\pm R_\pm^{-1} = \mathrm{diag}\bigl(e^{+\gamma_{l_0}}, e^{-\gamma_{l_0}},
\dots, e^{+\gamma_{l_{n-1}}}, e^{-\gamma_{l_{n-1}}}\bigr).$$ -/
theorem kastR_conj_kastCalV {n : ℕ} (hn : 1 ≤ n) (s : Bool) {aDual b : ℝ} (hab : 0 ≤ aDual + b) :
    kastRParam n s (kastDelta n aDual b) * kastCalV n s aDual b *
        kastRInvParam n s (kastDelta n aDual b) =
      Matrix.diagonal fun j : Fin (2 * n) ↦
        if j.val % 2 = 0 then
          (Real.exp (kaufmanSectorGamma n s aDual b ⟨j.val / 2, by omega⟩) : ℂ)
        else
          (Real.exp (-kaufmanSectorGamma n s aDual b ⟨j.val / 2, by omega⟩) : ℂ) := by
  set δ := kastDelta n aDual b
  set D := Matrix.diagonal fun j : Fin (2 * n) ↦
    if j.val % 2 = 0 then
      (Real.exp (kaufmanSectorGamma n s aDual b ⟨j.val / 2, by omega⟩) : ℂ)
    else
      (Real.exp (-kaufmanSectorGamma n s aDual b ⟨j.val / 2, by omega⟩) : ℂ)
  have hunit := kastRParam_unitary hn s (kastDelta_zero n aDual b)
    (fun k hk1 hk2 ↦ kastDelta_symm aDual b hk1 hk2)
  have hVR : kastCalV n s aDual b * kastRInvParam n s δ = kastRInvParam n s δ * D := by
    ext i j
    obtain ⟨ν, q, rfl⟩ : ∃ ν : Fin n, ∃ q : Fin 2, j = blockEquiv n (ν, q) :=
      ⟨((blockEquiv n).symm j).1, ((blockEquiv n).symm j).2,
        ((blockEquiv n).apply_symm_apply j).symm⟩
    dsimp only [blockEquiv, Equiv.coe_fn_mk]
    have hgamma_eq : kastGamma n aDual b (kastModeIdx s ν) = kaufmanSectorGamma n s aDual b ν :=
      kastGamma_eq_kaufmanSectorGamma n s aDual b ν
    have hgamma_comp : kastGamma n aDual b (kastModeComp n s ν) =
        kastGamma n aDual b (kastModeIdx s ν) := by
      unfold kastModeComp; rw [kastModeIdx_def]
      cases s
      · dsimp
        by_cases h0 : ν.val = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * n - 2 * ν.val < 2 * n)]
          exact kastGamma_symm hn aDual b (by omega) (by omega)
      · dsimp
        rw [Nat.mod_eq_of_lt (by omega : 2 * n - (2 * ν.val + 1) < 2 * n)]
        exact kastGamma_symm hn aDual b (by omega) (by omega)
    fin_cases q
    · simp only [add_zero]
      have hlhs : (kastCalV n s aDual b * kastRInvParam n s δ) i ⟨2 * ν.val, by omega⟩ =
          (kastCalV n s aDual b *ᵥ fun k ↦ kastRInvParam n s δ k ⟨2 * ν.val, by omega⟩) i := rfl
      rw [hlhs, (kastRInvParam_col hn s δ ν).1,
        kastCalV_mulVec_phiUp hn s hab (kastModeIdx_lt s ν) (kastModeIdx_parity s ν),
        Pi.smul_apply, smul_eq_mul, ← (kastRInvParam_col hn s δ ν).1, hgamma_eq]
      simp only [D, Matrix.mul_diagonal]
      have hdm : (2 * ν.val) / 2 = ν.val ∧ (2 * ν.val) % 2 = 0 := by omega
      simp only [hdm.1, hdm.2, ↓reduceIte, Fin.eta]
      exact mul_comm _ _
    · have hlhs : (kastCalV n s aDual b * kastRInvParam n s δ) i ⟨2 * ν.val + 1, by omega⟩ =
          (kastCalV n s aDual b *ᵥ fun k ↦ kastRInvParam n s δ k ⟨2 * ν.val + 1, by omega⟩) i := rfl
      rw [hlhs, (kastRInvParam_col hn s δ ν).2,
        kastDelta_at_comp (kastDelta_zero n aDual b)
          (fun k hk1 hk2 ↦ kastDelta_symm aDual b hk1 hk2) s ν,
        kastCalV_mulVec_phiDown hn s hab (kastModeComp_lt hn s ν) (kastModeComp_parity s ν),
        Pi.smul_apply, smul_eq_mul,
        ← kastDelta_at_comp (kastDelta_zero n aDual b)
          (fun k hk1 hk2 ↦ kastDelta_symm aDual b hk1 hk2) s ν,
        ← (kastRInvParam_col hn s δ ν).2, hgamma_comp, hgamma_eq]
      simp only [D, Matrix.mul_diagonal]
      have hdm : (2 * ν.val + 1) / 2 = ν.val ∧ (2 * ν.val + 1) % 2 = 1 := by omega
      simp only [hdm.1, hdm.2, one_ne_zero, ↓reduceIte, Fin.eta]
      exact mul_comm _ _
  calc kastRParam n s δ * kastCalV n s aDual b * kastRInvParam n s δ =
        kastRParam n s δ * (kastCalV n s aDual b * kastRInvParam n s δ) := Matrix.mul_assoc _ _ _
    _ = (kastRParam n s δ * kastRInvParam n s δ) * D := by rw [hVR, ← Matrix.mul_assoc]
    _ = D := by rw [hunit.1, Matrix.one_mul]

end Papers.arxiv_2504_09661
