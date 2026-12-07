module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2506_16420.MeanFieldGHF
import Mathlib.Tactic.Ring

/-!
# GHF Molecular Spin-Orbital Frames and Dirac Bra-Ket Representation (Section 3.4)

Formalization under standard Lean axioms of the Dirac bra-ket resolution and general
`O(N_b)` molecular-orbital frames for the GHF Aufbau projector and tangent Darboux basis from
Section 3.4 of Laura Grazioli, Yukuan Hu, and Eric Cancès (`arXiv:2506.16420v2`,
`LR_Kahler_v2.tex` lines 660–669).

## Main declarations

* `ketBra`, `ketBra_def`, `ketBra_apply`, `ketBra_conjTranspose`, `ketBra_standardBasis`:
  Dirac bra-ket rank-one matrix `|u\rangle\langle v|`.
* `ghfAufbauProjector_eq_sum_ketBra`, `diagonal_eq_sum_ketBra`, `coe_ghfBasisU_eq_ketBra`,
  `coe_grassmannJ_ghfBasisU_eq_ketBra`: standard-basis Dirac bra-ket forms.
* `orthogonalToUnitary`, `coe_orthogonalToUnitary`, `moOrbital`, `moOrbital_def`,
  `moOrbital_apply`, `moOrbital_orthonormal`, `moProjector_eq_sum_ketBra`,
  `moFock_eq_sum_ketBra`, `moBasisU_eq_ketBra`, `moJBasisU_eq_ketBra`:
  `O(N_b)` molecular spin-orbital frame and generalized Dirac bra-ket resolutions.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.4
  (`\label{subsec:mean-field_models}`, lines 660–669).

## Formalization Notes

None.
-/

public section
open Complex Matrix
noncomputable section
namespace Papers.arxiv_2506_16420

section OrbitalFrames

private theorem conjTranspose_single_one {N m : ℕ} (i : Fin N) (a : Fin m) :
    (Matrix.single i a (1 : ℂ))ᴴ = Matrix.single a i 1 := by
  ext r s; simp [Matrix.single_apply, and_comm]

private theorem conj_ofReal_inv_sqrt2 :
    starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) = (1 / (Real.sqrt 2 : ℂ)) := by
  have h1 : (1 / (Real.sqrt 2 : ℂ)) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [h1, Complex.conj_ofReal]

/-- Dirac bra-ket rank-one matrix `|u\rangle\langle v| := (u_p \overline{v_q})_{p,q}`
(`LR_Kahler_v2.tex` lines 660–669). -/
def ketBra {n : ℕ} (u v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p q ↦ u p * star (v q)

theorem ketBra_def {n : ℕ} (u v : Fin n → ℂ) :
    ketBra u v = Matrix.of fun p q ↦ u p * star (v q) := by rfl

@[simp, grind =]
theorem ketBra_apply {n : ℕ} (u v : Fin n → ℂ) (p q : Fin n) :
    ketBra u v p q = u p * star (v q) := by rfl

@[simp]
theorem ketBra_conjTranspose {n : ℕ} (u v : Fin n → ℂ) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext p q; simp [mul_comm]

theorem ketBra_standardBasis {n : ℕ} (p q : Fin n) :
    ketBra (Pi.single p (1 : ℂ)) (Pi.single q (1 : ℂ)) = Matrix.single p q 1 := by
  ext r s
  simp only [ketBra_apply, Matrix.single_apply, Pi.single_apply]
  by_cases hr : r = p <;> by_cases hs : s = q
  · subst hr; subst hs; simp
  · simp [hr, hs, Ne.symm hs]
  · simp [hr, hs, Ne.symm hr]
  · simp [hr, hs, Ne.symm hr]

private theorem single_block_eq_ketBra {N m Nb : ℕ} (hdim : N + m = Nb) (i : Fin N) (a : Fin m) :
    blockMatrix hdim 0 (Matrix.single i a (1 : ℂ)) 0 0 =
      ketBra (Pi.single (blockSumEquiv hdim (Sum.inl i)) 1)
        (Pi.single (blockSumEquiv hdim (Sum.inr a)) 1) := by
  rw [ketBra_standardBasis]
  ext p q
  obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
  obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
  simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.single_apply, (blockSumEquiv hdim).injective.eq_iff]
  rcases sp with i' | a' <;> rcases sq with j' | b' <;> simp [Matrix.single_apply, eq_comm]

private theorem single_block_lower_eq_ketBra {N m Nb : ℕ} (hdim : N + m = Nb)
    (i : Fin N) (a : Fin m) :
    blockMatrix hdim 0 0 (Matrix.single a i (1 : ℂ)) 0 =
      ketBra (Pi.single (blockSumEquiv hdim (Sum.inr a)) 1)
        (Pi.single (blockSumEquiv hdim (Sum.inl i)) 1) := by
  rw [ketBra_standardBasis]
  ext p q
  obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
  obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
  simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.single_apply, (blockSumEquiv hdim).injective.eq_iff]
  rcases sp with i' | a' <;> rcases sq with j' | b' <;> simp [Matrix.single_apply, eq_comm]

/-- Dirac bra-ket resolution `\gamma_\star = \sum_{i=1}^N |\varphi_i\rangle\langle\varphi_i|`
(`LR_Kahler_v2.tex` line 664). -/
theorem ghfAufbauProjector_eq_sum_ketBra {N m Nb : ℕ} (hdim : N + m = Nb) :
    (ghfAufbauProjector hdim).1 =
      ∑ i : Fin N, ketBra (Pi.single (blockSumEquiv hdim (Sum.inl i)) 1)
        (Pi.single (blockSumEquiv hdim (Sum.inl i)) 1) := by
  ext p q
  obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
  obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
  simp only [coe_ghfAufbauProjector, blockProj_def, blockMatrix_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply, ketBra_standardBasis,
    Matrix.single_apply, (blockSumEquiv hdim).injective.eq_iff]
  rcases sp with i' | a' <;> rcases sq with j' | b'
  · by_cases hij : i' = j'
    · subst hij
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, ↓reduceIte, Sum.inl.injEq]
      rw [Finset.sum_eq_single i']
      · simp
      · intro k _ hki; simp [hki]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hij, ↓reduceIte, Sum.inl.injEq]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i'
      · subst hki; simp [hij]
      · simp [hki]
  · simp
  · simp
  · simp

/-- Dirac bra-ket resolution `H_{\gamma_\star} = \sum_{n=1}^{N_b} \varepsilon_n
|\varphi_n\rangle\langle\varphi_n|` (`LR_Kahler_v2.tex` line 661). -/
theorem diagonal_eq_sum_ketBra {Nb : ℕ} (ε : Fin Nb → ℝ) :
    Matrix.diagonal (fun n ↦ (ε n : ℂ)) =
      ∑ n : Fin Nb, (ε n : ℂ) • ketBra (Pi.single n 1) (Pi.single n 1) := by
  ext p q
  simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, ketBra_standardBasis,
    Matrix.single_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hkp; simp [hkp]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · simp only [hpq, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkp : k = p
    · subst hkp; simp [hpq]
    · simp [hkp]

/-- Intrinsic Dirac bra-ket form `E_{ia} = \frac{|\varphi_i\rangle\langle\varphi_a| +
|\varphi_a\rangle\langle\varphi_i|}{\sqrt{2}}` (`LR_Kahler_v2.tex` line 668). -/
theorem coe_ghfBasisU_eq_ketBra {N m Nb : ℕ} (hdim : N + m = Nb) (i : Fin N) (a : Fin m) :
    (ghfBasisU hdim (i, a) : Matrix (Fin Nb) (Fin Nb) ℂ) =
      (1 / Real.sqrt 2 : ℂ) •
        (ketBra (Pi.single (blockSumEquiv hdim (Sum.inl i)) 1)
          (Pi.single (blockSumEquiv hdim (Sum.inr a)) 1) +
        ketBra (Pi.single (blockSumEquiv hdim (Sum.inr a)) 1)
          (Pi.single (blockSumEquiv hdim (Sum.inl i)) 1)) := by
  rw [coe_ghfBasisU, ← single_block_eq_ketBra hdim i a, ← single_block_lower_eq_ketBra hdim i a,
    blockMatrix_add, blockMatrix_smul]
  simp

/-- Intrinsic Dirac bra-ket form `J_{\gamma_\star} E_{ia} =
\frac{i |\varphi_i\rangle\langle\varphi_a| - i |\varphi_a\rangle\langle\varphi_i|}{\sqrt{2}}`
(`LR_Kahler_v2.tex` line 668). -/
theorem coe_grassmannJ_ghfBasisU_eq_ketBra {N m Nb : ℕ} (hdim : N + m = Nb)
    (i : Fin N) (a : Fin m) :
    (grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim (i, a)) :
      Matrix (Fin Nb) (Fin Nb) ℂ) =
      (1 / Real.sqrt 2 : ℂ) •
        (Complex.I • ketBra (Pi.single (blockSumEquiv hdim (Sum.inl i)) 1)
          (Pi.single (blockSumEquiv hdim (Sum.inr a)) 1) -
        Complex.I • ketBra (Pi.single (blockSumEquiv hdim (Sum.inr a)) 1)
          (Pi.single (blockSumEquiv hdim (Sum.inl i)) 1)) := by
  rw [coe_grassmannJ_ghfBasisU, ← single_block_eq_ketBra hdim i a,
    ← single_block_lower_eq_ketBra hdim i a, blockMatrix_smul, blockMatrix_smul, blockMatrix_sub,
    blockMatrix_smul]
  simp only [smul_zero, sub_zero, zero_sub, ← neg_smul, smul_smul]
  have h1 : (1 / (Real.sqrt 2 : ℂ)) * Complex.I = Complex.I / (Real.sqrt 2 : ℂ) := by ring
  have h2 : (1 / (Real.sqrt 2 : ℂ)) * (-Complex.I) = (-Complex.I) / (Real.sqrt 2 : ℂ) := by ring
  rw [h1, h2]

/-- Embed a real orthogonal matrix `\Phi \in O(N_b)` into `U(N_b)`. -/
def orthogonalToUnitary {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) :
    Matrix.unitaryGroup (Fin Nb) ℂ :=
  ⟨Φ.1.map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    have hΦ : Φ.1 * Φ.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mp Φ.2
    have hstar : star (Φ.1.map Complex.ofReal) = Φ.1ᵀ.map Complex.ofReal := by
      ext r s; simp [Matrix.star_apply]
    rw [hstar, Matrix.mul_apply, Matrix.one_apply]
    have hpq := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hΦ p) q)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] at hpq
    split_ifs at hpq ⊢ <;> simp_all [Matrix.map_apply]⟩

@[simp]
theorem coe_orthogonalToUnitary {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) :
    (orthogonalToUnitary Φ).1 = Φ.1.map Complex.ofReal := by rfl

/-- The `n`-th real molecular spin-orbital `\varphi_n` defined by the `n`-th column of
`\Phi \in O(N_b)`. -/
def moOrbital {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (n : Fin Nb) : Fin Nb → ℂ :=
  fun p ↦ (Φ.1 p n : ℂ)

theorem moOrbital_def {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (n : Fin Nb) :
    moOrbital Φ n = fun p ↦ (Φ.1 p n : ℂ) := by rfl

@[simp, grind =]
theorem moOrbital_apply {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (n p : Fin Nb) :
    moOrbital Φ n p = (Φ.1 p n : ℂ) := by rfl

/-- Orthonormality `\langle \varphi_m | \varphi_n \rangle = \delta_{mn}` of the real MO basis
(`LR_Kahler_v2.tex` line 661). -/
theorem moOrbital_orthonormal {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (m n : Fin Nb) :
    (∑ p : Fin Nb, star (moOrbital Φ m p) * moOrbital Φ n p) = if m = n then 1 else 0 := by
  have hΦ : Φ.1ᵀ * Φ.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin Nb) ℝ).mp Φ.2
  have hmn := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hΦ m) n)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
    Complex.ofReal_mul] at hmn
  split_ifs at hmn ⊢ <;> simp_all [moOrbital_apply]

private theorem orthogonalToUnitary_conj_ketBra_single {Nb : ℕ}
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (m n : Fin Nb) :
    (orthogonalToUnitary Φ).1 * ketBra (Pi.single m 1) (Pi.single n 1) *
      star (orthogonalToUnitary Φ).1 = ketBra (moOrbital Φ m) (moOrbital Φ n) := by
  ext p q
  rw [ketBra_standardBasis]
  simp only [Matrix.mul_apply, Matrix.star_apply, coe_orthogonalToUnitary, Matrix.map_apply,
    Matrix.single_apply, mul_ite, mul_zero, ketBra_apply, moOrbital_apply, RCLike.star_def,
    Complex.conj_ofReal]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [hkm.symm]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro l _ hln
    have h0 : ∑ k : Fin Nb, (if m = k ∧ n = l then (Φ.1 p k : ℂ) * 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hln.symm]
    rw [h0, zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Generalized Aufbau projector in a general real MO basis `\Phi \in O(N_b)`:
`\gamma_\star = \sum_{i=1}^N |\varphi_i\rangle\langle\varphi_i|`. -/
theorem moProjector_eq_sum_ketBra {N m Nb : ℕ} (hdim : N + m = Nb)
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) :
    (orthogonalToUnitary Φ).1 * blockProj N m hdim * star (orthogonalToUnitary Φ).1 =
      ∑ i : Fin N, ketBra (moOrbital Φ (blockSumEquiv hdim (Sum.inl i)))
        (moOrbital Φ (blockSumEquiv hdim (Sum.inl i))) := by
  rw [← coe_ghfAufbauProjector hdim, ghfAufbauProjector_eq_sum_ketBra hdim, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact orthogonalToUnitary_conj_ketBra_single Φ _ _

/-- Generalized spectral resolution `H_{\gamma_\star} = \sum_{n=1}^{N_b} \varepsilon_n
|\varphi_n\rangle\langle\varphi_n|` in a general real MO basis `\Phi \in O(N_b)`. -/
theorem moFock_eq_sum_ketBra {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (ε : Fin Nb → ℝ) :
    (orthogonalToUnitary Φ).1 * Matrix.diagonal (fun n ↦ (ε n : ℂ)) *
      star (orthogonalToUnitary Φ).1 =
      ∑ n : Fin Nb, (ε n : ℂ) • ketBra (moOrbital Φ n) (moOrbital Φ n) := by
  rw [diagonal_eq_sum_ketBra ε, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, orthogonalToUnitary_conj_ketBra_single]

/-- Generalized Dirac bra-ket form of `E_{ia}` in a general real MO basis `\Phi \in O(N_b)`. -/
theorem moBasisU_eq_ketBra {N m Nb : ℕ} (hdim : N + m = Nb)
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) {γ : GrassmannProjector N Nb}
    (hγ : γ.1 = (orthogonalToUnitary Φ).1 * blockProj N m hdim * star (orthogonalToUnitary Φ).1)
    (i : Fin N) (a : Fin m) :
    (grassmannTangentBlockEquiv hdim (orthogonalToUnitary Φ) hγ
      ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1) : Matrix (Fin Nb) (Fin Nb) ℂ) =
      (1 / Real.sqrt 2 : ℂ) •
        (ketBra (moOrbital Φ (blockSumEquiv hdim (Sum.inl i)))
          (moOrbital Φ (blockSumEquiv hdim (Sum.inr a))) +
        ketBra (moOrbital Φ (blockSumEquiv hdim (Sum.inr a)))
          (moOrbital Φ (blockSumEquiv hdim (Sum.inl i)))) := by
  rw [coe_grassmannTangentBlockEquiv_apply]
  have h0 : blockMatrix hdim 0 ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1)
      (((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1)ᴴ) 0 =
      (ghfBasisU hdim (i, a) : Matrix (Fin Nb) (Fin Nb) ℂ) := by
    rw [coe_ghfBasisU, Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal_inv_sqrt2,
      conjTranspose_single_one]
  rw [h0, coe_ghfBasisU_eq_ketBra hdim i a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, orthogonalToUnitary_conj_ketBra_single,
    orthogonalToUnitary_conj_ketBra_single]

/-- Generalized Dirac bra-ket form of `J_{\gamma_\star} E_{ia}` in a general real MO basis
`\Phi \in O(N_b)`. -/
theorem moJBasisU_eq_ketBra {N m Nb : ℕ} (hdim : N + m = Nb)
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) {γ : GrassmannProjector N Nb}
    (hγ : γ.1 = (orthogonalToUnitary Φ).1 * blockProj N m hdim * star (orthogonalToUnitary Φ).1)
    (i : Fin N) (a : Fin m) :
    (grassmannJ γ (grassmannTangentBlockEquiv hdim (orthogonalToUnitary Φ) hγ
      ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1)) : Matrix (Fin Nb) (Fin Nb) ℂ) =
      (1 / Real.sqrt 2 : ℂ) •
        (Complex.I • ketBra (moOrbital Φ (blockSumEquiv hdim (Sum.inl i)))
          (moOrbital Φ (blockSumEquiv hdim (Sum.inr a))) -
        Complex.I • ketBra (moOrbital Φ (blockSumEquiv hdim (Sum.inr a)))
          (moOrbital Φ (blockSumEquiv hdim (Sum.inl i)))) := by
  rw [grassmannJ_block, coe_grassmannTangentBlockEquiv_apply]
  have h0 : blockMatrix hdim 0 (Complex.I • ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1))
      ((Complex.I • ((1 / Real.sqrt 2 : ℂ) • Matrix.single i a 1))ᴴ) 0 =
      (grassmannJ (ghfAufbauProjector hdim) (ghfBasisU hdim (i, a)) :
        Matrix (Fin Nb) (Fin Nb) ℂ) := by
    rw [coe_grassmannJ_ghfBasisU, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      conjTranspose_single_one, RCLike.star_def, Complex.conj_I, conj_ofReal_inv_sqrt2,
      smul_smul, smul_smul]
    have h1 : Complex.I * (1 / (Real.sqrt 2 : ℂ)) = Complex.I / (Real.sqrt 2 : ℂ) := by ring
    have h2 : (-Complex.I) * (1 / (Real.sqrt 2 : ℂ)) = (-Complex.I) / (Real.sqrt 2 : ℂ) := by ring
    rw [h1, h2]
  rw [h0, coe_grassmannJ_ghfBasisU_eq_ketBra hdim i a, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, orthogonalToUnitary_conj_ketBra_single,
    orthogonalToUnitary_conj_ketBra_single]

end OrbitalFrames

end Papers.arxiv_2506_16420
