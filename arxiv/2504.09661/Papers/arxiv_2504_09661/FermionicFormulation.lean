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


public import PaperLib.Probability.ParabolicSPDE.RatioEstimator
public import Papers.arxiv_2504_09661.FermionicFormulationGrassmann
public import Papers.arxiv_2504_09661.FermionicFormulationPlechko
public import Papers.arxiv_2504_09661.OnsagerIdentities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fermionic Formulation: 2D Fourier Decoupling, Samuel 4×4 Determinant, and Onsager Limit

Formalization of Section 5 (`chapter:5`, lines 3504–3759) of "Ising 100: review of solutions"
(`arXiv:2504.09661v1`), re-exporting the Grassmann/Berezin Gaussian integral foundations from
`Papers.«arxiv-2504.09661».FermionicFormulationGrassmann` and the Plechko factorization, mirror
ordering, 1D ring fermionization, and local vertex results from
`Papers.«arxiv-2504.09661».FermionicFormulationPlechko`.

## Main declarations
- `finNeg`, `fourierPhase`, `fourierPhase_orthog_sub`, `fourierPhase_orthog_add`,
  `fourierPhase_orthog_neg_add`, `fourierTransformPos`, `fourierTransformNeg`,
  `fourier_blochHoriz`, `fourier_blochVert`, `fourier_sameSite_opp`, `fourier_mixed_XX`,
  `fourier_mixed_OO`:
  exact 2D discrete Fourier orthogonality and momentum-space decoupling of Samuel's Bloch-wall,
  monomer, and corner terms into $(s, t)$ and $(-s, -t)$ pairs.
- `samuelMomentumAction`, `samuelBipartiteMat`, `det_samuelBipartiteMat`,
  `grassmannInt_samuelMomentumAction`, `samuelMat`, `det_samuelMat`, `fermionicDet`,
  `det_samuelMat_ising`, `det_samuelMat_ising_neg`, `det_samuelBipartiteMat_ising_neg`:
  8-mode Berezin reduction to the $4 \times 4$ Samuel determinant and Ising specializations.
- `fermionicReducedFreeEnergy`, `fermionicIntegral_neg_pi_pi_eq_onsager`,
  `tendsto_fermionicFreeEnergy`, `tendsto_fermionicFreeEnergy_lowTemp`:
  thermodynamic limit of the fermionic free energy via `ProbabilityTheory.tendsto_riemannSum_rect`
  recovering `onsagerFreeEnergy` at both high-temperature and low-temperature couplings.

## Source correspondence
- Section 5 (`chapter:5`, lines 2989–3759) of `arXiv:2504.09661v1` (with Sections 5.1/5.10 in
  `FermionicFormulationGrassmann.lean` and Sections 5.2–5.7 in `FermionicFormulationPlechko.lean`).

## Formalization notes
Section 5 compiled-source discrepancies (lines 3075–3078, 3286/3361–3364, 3488/3500,
3533/3538–3539, and 3686–3701) are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. 2D Discrete Fourier Transform & Momentum-Space Decoupling -/

/-- Periodic negation $s \mapsto (-s) \bmod L$ on `Fin L`. -/
def finNeg {L : ℕ} (s : Fin L) : Fin L :=
  ⟨(L - s.val) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 s))⟩

/-- Coordinate value of `finNeg`. -/
@[simp, grind =]
theorem finNeg_val {L : ℕ} (s : Fin L) : (finNeg s).val = (L - s.val) % L := by
  rfl

/-- `finNeg` is an involution on `Fin L`. -/
theorem finNeg_involutive {L : ℕ} (s : Fin L) : finNeg (finNeg s) = s := by
  apply Fin.ext
  have hs := s.isLt
  by_cases h0 : s.val = 0
  · simp [finNeg, h0]
  · have hlt : L - s.val < L := by omega
    have h1 : (L - s.val) % L = L - s.val := Nat.mod_eq_of_lt hlt
    have h2 : L - (L - s.val) = s.val := by omega
    simp [finNeg, h1, h2, Nat.mod_eq_of_lt hs]

/-- Discrete Fourier phase factor $\omega_L(k) = \exp(2\pi i k / L)$. -/
noncomputable def fourierPhase (L : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ))

/-- Definitional formula for `fourierPhase`. -/
theorem fourierPhase_def (L : ℕ) (k : ℤ) :
    fourierPhase L k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) := by
  rfl

/-- Multiplicativity of `fourierPhase`: $\omega_L(k_1 + k_2) = \omega_L(k_1)\omega_L(k_2)$. -/
theorem fourierPhase_add (L : ℕ) (k₁ k₂ : ℤ) :
    fourierPhase L (k₁ + k₂) = fourierPhase L k₁ * fourierPhase L k₂ := by
  rw [fourierPhase_def, fourierPhase_def, fourierPhase_def, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Unit value of `fourierPhase` at $k = 0$. -/
@[simp]
theorem fourierPhase_zero (L : ℕ) : fourierPhase L 0 = 1 := by
  simp [fourierPhase_def]

/-- Power formula $\omega_L(k)^n = \omega_L(n k)$. -/
theorem fourierPhase_pow (L : ℕ) (k : ℤ) (n : ℕ) :
    fourierPhase L k ^ n = fourierPhase L ((n : ℤ) * k) := by
  rw [fourierPhase_def, fourierPhase_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Periodicity of `fourierPhase` modulo `L`: $\omega_L(k + L) = \omega_L(k)$ for $L \ge 1$. -/
theorem fourierPhase_add_period {L : ℕ} (hL : 1 ≤ L) (k : ℤ) :
    fourierPhase L (k + (L : ℤ)) = fourierPhase L k := by
  rw [fourierPhase_add, fourierPhase_def L (L : ℤ)]
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((L : ℤ) : ℂ) / (L : ℂ) = 2 * Real.pi * Complex.I := by
    push_cast; field_simp [hLc]
  rw [h1, Complex.exp_two_pi_mul_I, mul_one]

/-- Exact 1D discrete Fourier orthogonality (difference form, repaired eq. 3533):
$$\sum_{\alpha=0}^{L-1} e^{2\pi i \alpha (s - s') / L} = L\,\delta_{s, s'}.$$ -/
theorem fourierPhase_orthog_sub {L : ℕ} (hL : 1 ≤ L) (s s' : Fin L) :
    (∑ α : Fin L, fourierPhase L ((α : ℤ) * ((s : ℤ) - (s' : ℤ)))) =
      if s = s' then (L : ℂ) else 0 := by
  have hpow : ∀ α : Fin L,
      fourierPhase L ((α : ℤ) * ((s : ℤ) - (s' : ℤ))) =
        (fourierPhase L ((s : ℤ) - (s' : ℤ))) ^ (α : ℕ) := fun α ↦
    (fourierPhase_pow L ((s : ℤ) - (s' : ℤ)) α.val).symm
  simp_rw [hpow, Fin.sum_univ_eq_sum_range]
  by_cases hss' : s = s'
  · subst hss'
    simp
  · rw [ite_eq_right hss']
    let r : ℂ := fourierPhase L ((s : ℤ) - (s' : ℤ))
    have hr_ne : r ≠ 1 := by
      intro h1
      dsimp only [r] at h1
      rw [fourierPhase_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrat : (((s : ℤ) - (s' : ℤ) : ℤ) : ℂ) = (n : ℂ) * (L : ℂ) := by
        have hmul : (2 : ℂ) * Real.pi * Complex.I * (((s : ℤ) - (s' : ℤ) : ℤ) : ℂ) =
            (2 : ℂ) * Real.pi * Complex.I * ((n : ℂ) * (L : ℂ)) := by
          have h' := congrArg (· * (L : ℂ)) hn
          have hLcancel : 2 * (Real.pi : ℂ) * Complex.I * (((s : ℤ) - (s' : ℤ) : ℤ) : ℂ) /
              (L : ℂ) * (L : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (((s : ℤ) - (s' : ℤ) : ℤ) : ℂ) :=
            div_mul_cancel₀ _ hLc
          rw [hLcancel] at h'
          calc 2 * (Real.pi : ℂ) * Complex.I * (((s : ℤ) - (s' : ℤ) : ℤ) : ℂ)
              = (n : ℂ) * (2 * Real.pi * Complex.I) * (L : ℂ) := h'
            _ = 2 * Real.pi * Complex.I * ((n : ℂ) * (L : ℂ)) := by ring
        exact mul_left_cancel₀ h2piI hmul
      have hint : (s : ℤ) - (s' : ℤ) = n * (L : ℤ) := by
        exact_mod_cast hrat
      have hs := s.isLt
      have hs' := s'.isLt
      have hne : (s : ℤ) ≠ (s' : ℤ) := fun h ↦ hss' (Fin.ext (by omega))
      rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · nlinarith
      · omega
      · nlinarith
    rw [geom_sum_eq hr_ne]
    have hrL : r ^ L = 1 := by
      dsimp only [r]
      rw [fourierPhase_pow, fourierPhase_def]
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((L : ℤ) * ((s : ℤ) - (s' : ℤ)) : ℤ) : ℂ) /
          (L : ℂ) = (((s : ℤ) - (s' : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hLc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hrL, sub_self, zero_div]

/-- Exact 1D discrete Fourier orthogonality (sum form, eq. 3555):
$$\sum_{\alpha=0}^{L-1} e^{2\pi i \alpha (s + s') / L} = L\,\delta_{s', -s \bmod L}.$$ -/
theorem fourierPhase_orthog_add {L : ℕ} (hL : 1 ≤ L) (s s' : Fin L) :
    (∑ α : Fin L, fourierPhase L ((α : ℤ) * ((s : ℤ) + (s' : ℤ)))) =
      if s' = finNeg s then (L : ℂ) else 0 := by
  have hmod : ∀ α : Fin L,
      fourierPhase L ((α : ℤ) * ((s : ℤ) + (s' : ℤ))) =
        fourierPhase L ((α : ℤ) * ((s' : ℤ) - (finNeg s : ℤ))) := by
    intro α
    have hs := s.isLt
    by_cases h0 : s.val = 0
    · have hfn : (finNeg s).val = 0 := by simp [finNeg, h0]
      have hs0 : (s : ℤ) = 0 := by omega
      have hfn0 : (finNeg s : ℤ) = 0 := by omega
      congr 1; rw [hs0, hfn0]; ring
    · have hfn : (finNeg s).val = L - s.val := Nat.mod_eq_of_lt (by omega)
      have hdiff : (α : ℤ) * ((s : ℤ) + (s' : ℤ)) =
          (α : ℤ) * ((s' : ℤ) - (finNeg s : ℤ)) + ((α : ℤ) * (L : ℤ)) := by
        have hfnZ : (finNeg s : ℤ) = (L : ℤ) - (s : ℤ) := by omega
        rw [hfnZ]; ring
      rw [hdiff, fourierPhase_add, fourierPhase_def L ((α : ℤ) * (L : ℤ))]
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((α : ℤ) * (L : ℤ) : ℤ) : ℂ) / (L : ℂ) =
          ((α : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hLc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hmod]
  exact fourierPhase_orthog_sub hL s' (finNeg s)

/-- Exact 1D discrete Fourier orthogonality (conjugate sum form, eq. 3564):
$$\sum_{\alpha=0}^{L-1} e^{-2\pi i \alpha (s + s') / L} = L\,\delta_{s', -s \bmod L}.$$ -/
theorem fourierPhase_orthog_neg_add {L : ℕ} (hL : 1 ≤ L) (s s' : Fin L) :
    (∑ α : Fin L, fourierPhase L (-(α : ℤ) * ((s : ℤ) + (s' : ℤ)))) =
      if s' = finNeg s then (L : ℂ) else 0 := by
  have hmod : ∀ α : Fin L,
      fourierPhase L (-(α : ℤ) * ((s : ℤ) + (s' : ℤ))) =
        fourierPhase L ((α : ℤ) * ((finNeg s : ℤ) - (s' : ℤ))) := by
    intro α
    have hs := s.isLt
    by_cases h0 : s.val = 0
    · have hfn : (finNeg s).val = 0 := by simp [finNeg, h0]
      have hs0 : (s : ℤ) = 0 := by omega
      have hfn0 : (finNeg s : ℤ) = 0 := by omega
      congr 1; rw [hs0, hfn0]; ring
    · have hfn : (finNeg s).val = L - s.val := Nat.mod_eq_of_lt (by omega)
      have hdiff : -(α : ℤ) * ((s : ℤ) + (s' : ℤ)) =
          (α : ℤ) * ((finNeg s : ℤ) - (s' : ℤ)) + ((-(α : ℤ)) * (L : ℤ)) := by
        have hfnZ : (finNeg s : ℤ) = (L : ℤ) - (s : ℤ) := by omega
        rw [hfnZ]; ring
      rw [hdiff, fourierPhase_add, fourierPhase_def L ((-(α : ℤ)) * (L : ℤ))]
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((-(α : ℤ)) * (L : ℤ) : ℤ) : ℂ) / (L : ℂ) =
          ((-(α : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hLc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hmod]
  rw [fourierPhase_orthog_sub hL (finNeg s) s']
  by_cases h : s' = finNeg s
  · subst h; simp
  · have h' : finNeg s ≠ s' := Ne.symm h
    simp [h, h']

/-- Positive-exponent 2D discrete Fourier transform (eq. 3528):
$$\eta_{\alpha,\beta} = \frac{1}{\sqrt{L_1 L_2}}
  \sum_{s,t} e^{2\pi i (\alpha s / L_1 + \beta t / L_2)} a_{s,t}.$$ -/
noncomputable def fourierTransformPos {L₁ L₂ : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a : Fin L₁ × Fin L₂ → E) (α : Fin L₁) (β : Fin L₂) : E :=
  ((Real.sqrt ((L₁ * L₂ : ℕ) : ℝ) : ℂ)⁻¹) •
    ∑ s : Fin L₁, ∑ t : Fin L₂,
      (fourierPhase L₁ ((α : ℤ) * (s : ℤ)) * fourierPhase L₂ ((β : ℤ) * (t : ℤ))) • a (s, t)

/-- Negative-exponent (conjugate) 2D discrete Fourier transform (eq. 3529):
$$\eta^\dagger_{\alpha,\beta} = \frac{1}{\sqrt{L_1 L_2}}
  \sum_{s,t} e^{-2\pi i (\alpha s / L_1 + \beta t / L_2)} a^\dagger_{s,t}.$$ -/
noncomputable def fourierTransformNeg {L₁ L₂ : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a : Fin L₁ × Fin L₂ → E) (α : Fin L₁) (β : Fin L₂) : E :=
  ((Real.sqrt ((L₁ * L₂ : ℕ) : ℝ) : ℂ)⁻¹) •
    ∑ s : Fin L₁, ∑ t : Fin L₂,
      (fourierPhase L₁ (-((α : ℤ) * (s : ℤ))) * fourierPhase L₂ (-((β : ℤ) * (t : ℤ)))) •
        a (s, t)

private lemma inv_sqrt_mul_self_eq_inv {L₁ L₂ : ℕ} :
    ((Real.sqrt ((L₁ * L₂ : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((L₁ * L₂ : ℕ) : ℝ) : ℂ)⁻¹) =
      ((L₁ : ℂ) * (L₂ : ℂ))⁻¹ := by
  rw [← mul_inv, ← sq]
  congr 1
  have hsq : ((Real.sqrt ((L₁ * L₂ : ℕ) : ℝ) : ℂ)) ^ 2 = ((L₁ * L₂ : ℕ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt (Nat.cast_nonneg _)
  rw [hsq]; push_cast; rfl

/-- Exact 2D Fourier transform of the horizontal Bloch-wall term
$\sum_{\alpha,\beta} \eta^{h^X}_{\alpha,\beta}\eta^{h^O}_{\alpha+1,\beta}$ (eqs. 3537–3539). -/
theorem fourier_blochHoriz {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {A : Type*} [Ring A] [Algebra ℂ A] (aX aO : Fin L₁ × Fin L₂ → A) :
    (∑ α : Fin L₁, ∑ β : Fin L₂,
        fourierTransformPos aX α β * fourierTransformNeg aO (finNext α) β) =
      ∑ s : Fin L₁, ∑ t : Fin L₂, fourierPhase L₁ (-(s : ℤ)) • (aX (s, t) * aO (s, t)) := by
  have hL1c : (L₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL2c : (L₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnext : ∀ (α s' : Fin L₁),
      fourierPhase L₁ (-((finNext α : ℤ) * (s' : ℤ))) =
        fourierPhase L₁ (-((α : ℤ) * (s' : ℤ))) * fourierPhase L₁ (-(s' : ℤ)) := by
    intro α s'
    have hα := α.isLt
    by_cases hlt : α.val + 1 < L₁
    · have hv : (finNext α).val = α.val + 1 := Nat.mod_eq_of_lt hlt
      rw [← fourierPhase_add]; congr 1; simp only [hv]; push_cast; ring
    · have heq : α.val + 1 = L₁ := by omega
      have hv : (finNext α).val = 0 := by simp [finNext_val, heq]
      rw [← fourierPhase_add]
      have hdiff : -((finNext α : ℤ) * (s' : ℤ)) =
          (-((α : ℤ) * (s' : ℤ)) + -(s' : ℤ)) + ((s' : ℤ) * (L₁ : ℤ)) := by
        have hαZ : (α : ℤ) + 1 = (L₁ : ℤ) := by omega
        simp only [hv]; push_cast; linear_combination (s' : ℤ) * hαZ
      rw [hdiff, fourierPhase_add, fourierPhase_def L₁ ((s' : ℤ) * (L₁ : ℤ))]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((s' : ℤ) * (L₁ : ℤ) : ℤ) : ℂ) / (L₁ : ℂ) =
          ((s' : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hL1c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  conv_lhs =>
    simp only [fourierTransformPos, fourierTransformNeg, smul_mul_smul_comm,
      inv_sqrt_mul_self_eq_inv, ← Finset.smul_sum, hnext]
  have hexp :
      (∑ α : Fin L₁, ∑ β : Fin L₂,
          (∑ s : Fin L₁, ∑ t : Fin L₂,
              (fourierPhase L₁ ((α : ℤ) * (s : ℤ)) * fourierPhase L₂ ((β : ℤ) * (t : ℤ))) •
                aX (s, t)) *
          (∑ s' : Fin L₁, ∑ t' : Fin L₂,
              (fourierPhase L₁ (-((α : ℤ) * (s' : ℤ))) * fourierPhase L₁ (-(s' : ℤ)) *
                fourierPhase L₂ (-((β : ℤ) * (t' : ℤ)))) • aO (s', t'))) =
      ∑ s : Fin L₁, ∑ t : Fin L₂, ∑ s' : Fin L₁, ∑ t' : Fin L₂,
        ((∑ α : Fin L₁, fourierPhase L₁ ((α : ℤ) * ((s : ℤ) - (s' : ℤ)))) *
          (∑ β : Fin L₂, fourierPhase L₂ ((β : ℤ) * ((t : ℤ) - (t' : ℤ)))) *
          fourierPhase L₁ (-(s' : ℤ))) • (aX (s, t) * aO (s', t')) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    have hmove : ∀ {ι : Type} [Fintype ι] (G : ι → Fin L₁ → Fin L₂ → Fin L₁ → Fin L₂ → A),
        (∑ i : ι, ∑ s : Fin L₁, ∑ t : Fin L₂, ∑ s' : Fin L₁, ∑ t' : Fin L₂, G i s t s' t') =
          ∑ s : Fin L₁, ∑ t : Fin L₂, ∑ s' : Fin L₁, ∑ t' : Fin L₂, ∑ i : ι, G i s t s' t' := by
      intro ι _ G
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_comm]
    let H : Fin L₁ → Fin L₂ → Fin L₁ → Fin L₂ → Fin L₁ → Fin L₂ → A := fun α β s t s' t' ↦
      (fourierPhase L₁ ((α : ℤ) * (s : ℤ)) * fourierPhase L₂ ((β : ℤ) * (t : ℤ)) *
        (fourierPhase L₁ (-((α : ℤ) * (s' : ℤ))) * fourierPhase L₁ (-(s' : ℤ)) *
          fourierPhase L₂ (-((β : ℤ) * (t' : ℤ))))) • (aX (s, t) * aO (s', t'))
    calc
      (∑ α : Fin L₁, ∑ β : Fin L₂, ∑ s : Fin L₁, ∑ t : Fin L₂, ∑ s' : Fin L₁, ∑ t' : Fin L₂,
          H α β s t s' t')
          = ∑ s : Fin L₁, ∑ t : Fin L₂, ∑ s' : Fin L₁, ∑ t' : Fin L₂, ∑ α : Fin L₁, ∑ β : Fin L₂,
              (fourierPhase L₁ ((α : ℤ) * ((s : ℤ) - (s' : ℤ))) *
                fourierPhase L₂ ((β : ℤ) * ((t : ℤ) - (t' : ℤ))) *
                fourierPhase L₁ (-(s' : ℤ))) • (aX (s, t) * aO (s', t')) := by
            trans ∑ α : Fin L₁, ∑ s : Fin L₁, ∑ t : Fin L₂, ∑ s' : Fin L₁, ∑ t' : Fin L₂,
                ∑ β : Fin L₂, H α β s t s' t'
            · exact Finset.sum_congr rfl fun α _ ↦ hmove (H α)
            · rw [hmove (fun α s t s' t' ↦ ∑ β : Fin L₂, H α β s t s' t')]
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
                Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun t' _ ↦
                Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
              dsimp only [H]
              congr 1
              have h1 : fourierPhase L₁ ((α : ℤ) * (s : ℤ)) *
                  fourierPhase L₁ (-((α : ℤ) * (s' : ℤ))) =
                  fourierPhase L₁ ((α : ℤ) * ((s : ℤ) - (s' : ℤ))) := by
                rw [← fourierPhase_add]; congr 1; ring
              have h2 : fourierPhase L₂ ((β : ℤ) * (t : ℤ)) *
                  fourierPhase L₂ (-((β : ℤ) * (t' : ℤ))) =
                  fourierPhase L₂ ((β : ℤ) * ((t : ℤ) - (t' : ℤ))) := by
                rw [← fourierPhase_add]; congr 1; ring
              calc fourierPhase L₁ ((α : ℤ) * (s : ℤ)) * fourierPhase L₂ ((β : ℤ) * (t : ℤ)) *
                      (fourierPhase L₁ (-((α : ℤ) * (s' : ℤ))) * fourierPhase L₁ (-(s' : ℤ)) *
                        fourierPhase L₂ (-((β : ℤ) * (t' : ℤ))))
                  = (fourierPhase L₁ ((α : ℤ) * (s : ℤ)) *
                      fourierPhase L₁ (-((α : ℤ) * (s' : ℤ)))) *
                    (fourierPhase L₂ ((β : ℤ) * (t : ℤ)) *
                      fourierPhase L₂ (-((β : ℤ) * (t' : ℤ)))) *
                    fourierPhase L₁ (-(s' : ℤ)) := by ring
                _ = _ := by rw [h1, h2]
      _ = _ := by
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
              Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
            simp_rw [← Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun α _ ↦ by rw [Finset.sum_mul]
  rw [hexp]
  simp_rw [fourierPhase_orthog_sub hL₁, fourierPhase_orthog_sub hL₂]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte, smul_smul]
      congr 1; field_simp [hL1c, hL2c]
    · intro t' _ ht'; simp [Ne.symm ht']
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · intro s' _ hs'
    apply Finset.sum_eq_zero; intro t' _; simp [Ne.symm hs']
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Exact 2D Fourier transform of the vertical Bloch-wall term
$\sum_{\alpha,\beta} \eta^{v^X}_{\alpha,\beta}\eta^{v^O}_{\alpha,\beta+1}$ (eqs. 3544–3546). -/
theorem fourier_blochVert {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {A : Type*} [Ring A] [Algebra ℂ A] (aX aO : Fin L₁ × Fin L₂ → A) :
    (∑ α : Fin L₁, ∑ β : Fin L₂,
        fourierTransformPos aX α β * fourierTransformNeg aO α (finNext β)) =
      ∑ s : Fin L₁, ∑ t : Fin L₂, fourierPhase L₂ (-(t : ℤ)) • (aX (s, t) * aO (s, t)) := by
  have hswap := fourier_blochHoriz hL₂ hL₁ (fun p : Fin L₂ × Fin L₁ ↦ aX (p.2, p.1))
    (fun p : Fin L₂ × Fin L₁ ↦ aO (p.2, p.1))
  have hL : (∑ α : Fin L₁, ∑ β : Fin L₂,
      fourierTransformPos aX α β * fourierTransformNeg aO α (finNext β)) =
      ∑ β : Fin L₂, ∑ α : Fin L₁,
        fourierTransformPos (fun p : Fin L₂ × Fin L₁ ↦ aX (p.2, p.1)) β α *
          fourierTransformNeg (fun p : Fin L₂ × Fin L₁ ↦ aO (p.2, p.1)) (finNext β) α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    · simp only [fourierTransformPos, Nat.mul_comm L₂ L₁]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm]
    · simp only [fourierTransformNeg, Nat.mul_comm L₂ L₁]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm]
  rw [hL, hswap, Finset.sum_comm]

/-- Exact 2D Fourier transform of a same-site $X$–$O$ quadratic term
$\sum_{\alpha,\beta} \eta^{X}_{\alpha,\beta}\eta^{O}_{\alpha,\beta}$ (monomer and $a_1, a_3$
corner terms, eq. 3569). -/
theorem fourier_sameSite_opp {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {A : Type*} [Ring A] [Algebra ℂ A] (aX aO : Fin L₁ × Fin L₂ → A) :
    (∑ α : Fin L₁, ∑ β : Fin L₂,
        fourierTransformPos aX α β * fourierTransformNeg aO α β) =
      ∑ s : Fin L₁, ∑ t : Fin L₂, aX (s, t) * aO (s, t) := by
  have hL1c : (L₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL2c : (L₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let aO' : Fin L₁ × Fin L₂ → A := fun p ↦ fourierPhase L₁ (p.1 : ℤ) • aO p
  have hshift : ∀ α β, fourierTransformNeg aO α β = fourierTransformNeg aO' (finNext α) β := by
    intro α β
    simp only [fourierTransformNeg, aO', smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    have hα := α.isLt
    have hnext : fourierPhase L₁ (-((finNext α : ℤ) * (s : ℤ))) * fourierPhase L₁ (s : ℤ) =
        fourierPhase L₁ (-((α : ℤ) * (s : ℤ))) := by
      by_cases hlt : α.val + 1 < L₁
      · have hv : (finNext α).val = α.val + 1 := Nat.mod_eq_of_lt hlt
        rw [← fourierPhase_add]; congr 1; simp only [hv]; push_cast; ring
      · have heq : α.val + 1 = L₁ := by omega
        have hv : (finNext α).val = 0 := by simp [finNext_val, heq]
        rw [← fourierPhase_add]
        have hdiff : -((finNext α : ℤ) * (s : ℤ)) + (s : ℤ) =
            -((α : ℤ) * (s : ℤ)) + ((s : ℤ) * (L₁ : ℤ)) := by
          have hαZ : (α : ℤ) + 1 = (L₁ : ℤ) := by omega
          simp only [hv]; push_cast; linear_combination (s : ℤ) * hαZ
        rw [hdiff, fourierPhase_add, fourierPhase_def L₁ ((s : ℤ) * (L₁ : ℤ))]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((s : ℤ) * (L₁ : ℤ) : ℤ) : ℂ) / (L₁ : ℂ) =
            ((s : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hL1c]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    calc fourierPhase L₁ (-((α : ℤ) * (s : ℤ))) * fourierPhase L₂ (-((β : ℤ) * (t : ℤ)))
        = (fourierPhase L₁ (-((finNext α : ℤ) * (s : ℤ))) * fourierPhase L₁ (s : ℤ)) *
            fourierPhase L₂ (-((β : ℤ) * (t : ℤ))) := by rw [hnext]
      _ = fourierPhase L₁ (-((finNext α : ℤ) * (s : ℤ))) *
            fourierPhase L₂ (-((β : ℤ) * (t : ℤ))) * fourierPhase L₁ (s : ℤ) := by ring
  simp_rw [hshift]
  rw [fourier_blochHoriz hL₁ hL₂ aX aO']
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [aO']
  rw [mul_smul_comm, smul_smul, ← fourierPhase_add, neg_add_cancel, fourierPhase_zero, one_smul]

/-- Exact 2D Fourier transform of the mixed $X$–$X$ corner term
$\sum_{\alpha,\beta} \eta^{v^X}_{\alpha,\beta}\eta^{h^X}_{\alpha,\beta} =
\sum_{s,t} a^{v^X}_{s,t} a^{h^X}_{-s,-t}$ (eqs. 3551–3556). -/
theorem fourier_mixed_XX {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {A : Type*} [Ring A] [Algebra ℂ A] (aX₁ aX₂ : Fin L₁ × Fin L₂ → A) :
    (∑ α : Fin L₁, ∑ β : Fin L₂,
        fourierTransformPos aX₁ α β * fourierTransformPos aX₂ α β) =
      ∑ s : Fin L₁, ∑ t : Fin L₂, aX₁ (s, t) * aX₂ (finNeg s, finNeg t) := by
  let aO : Fin L₁ × Fin L₂ → A := fun p ↦ aX₂ (finNeg p.1, finNeg p.2)
  have hneg : ∀ α β, fourierTransformPos aX₂ α β = fourierTransformNeg aO α β := by
    intro α β
    simp only [fourierTransformPos, fourierTransformNeg, aO]
    congr 1
    let e₁ : Fin L₁ ≃ Fin L₁ := ⟨finNeg, finNeg, finNeg_involutive, finNeg_involutive⟩
    let e₂ : Fin L₂ ≃ Fin L₂ := ⟨finNeg, finNeg, finNeg_involutive, finNeg_involutive⟩
    rw [← Equiv.sum_comp e₁]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Equiv.sum_comp e₂]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hph : ∀ {L : ℕ} (hL : 1 ≤ L) (x k : Fin L),
        fourierPhase L ((x : ℤ) * (finNeg k : ℤ)) = fourierPhase L (-((x : ℤ) * (k : ℤ))) := by
      intro L hL x k
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk := k.isLt
      by_cases h0 : k.val = 0
      · simp [finNeg, h0]
      · have hfn : (finNeg k).val = L - k.val := Nat.mod_eq_of_lt (by omega)
        have hdiff : (x : ℤ) * (finNeg k : ℤ) = -((x : ℤ) * (k : ℤ)) + ((x : ℤ) * (L : ℤ)) := by
          have hfnZ : (finNeg k : ℤ) = (L : ℤ) - (k : ℤ) := by omega
          rw [hfnZ]; ring
        rw [hdiff, fourierPhase_add, fourierPhase_def L ((x : ℤ) * (L : ℤ))]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((x : ℤ) * (L : ℤ) : ℤ) : ℂ) / (L : ℂ) =
            ((x : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hLc]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [e₁, e₂, Equiv.coe_fn_mk, hph hL₁, hph hL₂]
  simp_rw [hneg]
  exact fourier_sameSite_opp hL₁ hL₂ aX₁ aO

/-- Exact 2D Fourier transform of the mixed $O$–$O$ corner term
$\sum_{\alpha,\beta} \eta^{v^O}_{\alpha,\beta}\eta^{h^O}_{\alpha,\beta} =
\sum_{s,t} a^{v^O}_{s,t} a^{h^O}_{-s,-t}$ (eqs. 3560–3565). -/
theorem fourier_mixed_OO {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {A : Type*} [Ring A] [Algebra ℂ A] (aO₁ aO₂ : Fin L₁ × Fin L₂ → A) :
    (∑ α : Fin L₁, ∑ β : Fin L₂,
        fourierTransformNeg aO₁ α β * fourierTransformNeg aO₂ α β) =
      ∑ s : Fin L₁, ∑ t : Fin L₂, aO₁ (s, t) * aO₂ (finNeg s, finNeg t) := by
  let aX : Fin L₁ × Fin L₂ → A := fun p ↦ aO₁ (finNeg p.1, finNeg p.2)
  have hpos : ∀ α β, fourierTransformNeg aO₁ α β = fourierTransformPos aX α β := by
    intro α β
    simp only [fourierTransformPos, fourierTransformNeg, aX]
    congr 1
    let e₁ : Fin L₁ ≃ Fin L₁ := ⟨finNeg, finNeg, finNeg_involutive, finNeg_involutive⟩
    let e₂ : Fin L₂ ≃ Fin L₂ := ⟨finNeg, finNeg, finNeg_involutive, finNeg_involutive⟩
    rw [← Equiv.sum_comp e₁]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Equiv.sum_comp e₂]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hph : ∀ {L : ℕ} (hL : 1 ≤ L) (x k : Fin L),
        fourierPhase L (-((x : ℤ) * (finNeg k : ℤ))) = fourierPhase L ((x : ℤ) * (k : ℤ)) := by
      intro L hL x k
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk := k.isLt
      by_cases h0 : k.val = 0
      · simp [finNeg, h0]
      · have hfn : (finNeg k).val = L - k.val := Nat.mod_eq_of_lt (by omega)
        have hdiff : -((x : ℤ) * (finNeg k : ℤ)) =
            ((x : ℤ) * (k : ℤ)) + ((-(x : ℤ)) * (L : ℤ)) := by
          have hfnZ : (finNeg k : ℤ) = (L : ℤ) - (k : ℤ) := by omega
          rw [hfnZ]; ring
        rw [hdiff, fourierPhase_add, fourierPhase_def L ((-(x : ℤ)) * (L : ℤ))]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((-(x : ℤ)) * (L : ℤ) : ℤ) : ℂ) / (L : ℂ) =
            ((-(x : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hLc]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [e₁, e₂, Equiv.coe_fn_mk, hph hL₁, hph hL₂]
  simp_rw [hpos]
  rw [fourier_sameSite_opp hL₁ hL₂ aX aO₂]
  let e₁ : Fin L₁ ≃ Fin L₁ := ⟨finNeg, finNeg, finNeg_involutive, finNeg_involutive⟩
  let e₂ : Fin L₂ ≃ Fin L₂ := ⟨finNeg, finNeg, finNeg_involutive, finNeg_involutive⟩
  rw [← Equiv.sum_comp e₁]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Equiv.sum_comp e₂]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [aX, e₁, e₂, finNeg_involutive]

/-! ### 2. Samuel 8-Mode Momentum Action, 4×4 Determinants & Ising Specializations -/

/-- Samuel's coupled 8-mode Grassmann momentum action $A_{s,t} + A_{-s,-t}$ on the canonical
generators $(a_{s,t}^{h^O}, a_{s,t}^{h^X}, a_{s,t}^{v^O}, a_{s,t}^{v^X},
a_{-s,-t}^{h^O}, a_{-s,-t}^{h^X}, a_{-s,-t}^{v^O}, a_{-s,-t}^{v^X}) = (\eta_0, \dots, \eta_7)$
(eqs. 3581–3587, with $h_s = b_h - z_h e^{i p_x}$ and $v_t = b_v - z_v e^{i p_y}$). -/
noncomputable def samuelMomentumAction (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) : GrassmannAlg 8 :=
  h_s • (grassmannGen 0 * grassmannGen 1) +
    v_t • (grassmannGen 2 * grassmannGen 3) +
    h_ms • (grassmannGen 4 * grassmannGen 5) +
    v_mt • (grassmannGen 6 * grassmannGen 7) +
    a₁ • (grassmannGen 1 * grassmannGen 2) +
    a₃ • (grassmannGen 3 * grassmannGen 0) +
    a₁ • (grassmannGen 5 * grassmannGen 6) +
    a₃ • (grassmannGen 7 * grassmannGen 4) +
    a₂ • (grassmannGen 3 * grassmannGen 5) +
    a₄ • (grassmannGen 2 * grassmannGen 4) +
    a₂ • (grassmannGen 7 * grassmannGen 1) +
    a₄ • (grassmannGen 6 * grassmannGen 0)

/-- Definitional formula for `samuelMomentumAction`. -/
theorem samuelMomentumAction_def (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) :
    samuelMomentumAction h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ =
      h_s • (grassmannGen 0 * grassmannGen 1) +
        v_t • (grassmannGen 2 * grassmannGen 3) +
        h_ms • (grassmannGen 4 * grassmannGen 5) +
        v_mt • (grassmannGen 6 * grassmannGen 7) +
        a₁ • (grassmannGen 1 * grassmannGen 2) +
        a₃ • (grassmannGen 3 * grassmannGen 0) +
        a₁ • (grassmannGen 5 * grassmannGen 6) +
        a₃ • (grassmannGen 7 * grassmannGen 4) +
        a₂ • (grassmannGen 3 * grassmannGen 5) +
        a₄ • (grassmannGen 2 * grassmannGen 4) +
        a₂ • (grassmannGen 7 * grassmannGen 1) +
        a₄ • (grassmannGen 6 * grassmannGen 0) := by
  rfl

/-- Exact $4 \times 4$ bipartite bilinear matrix obtained from `samuelMomentumAction` by the
unit-determinant Grassmann change of variables
$(a_{-s,-t}^{h^O}, a_{-s,-t}^{h^X}) \mapsto (y_2, -x_2)$ and
$(a_{-s,-t}^{v^O}, a_{-s,-t}^{v^X}) \mapsto (y_3, -x_3)$, matching eq. 3695 identically for all
corner parameters $a_1, a_2, a_3, a_4$. -/
def samuelBipartiteMat (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![h_s, -a₃, 0, -a₄;
     -a₁, v_t, a₄, 0;
     0, a₂, h_ms, -a₁;
     -a₂, 0, -a₃, v_mt]

/-- Exact determinant of `samuelBipartiteMat` (eq. 3695):
$$\det A_{\mathrm{bip}} = h_s v_t h_{-s} v_{-t} - a_1 a_3 (h_s v_t + h_{-s} v_{-t})
  - a_2 a_4 (h_s v_{-t} + h_{-s} v_t) + (a_1 a_3 + a_2 a_4)^2.$$ -/
theorem det_samuelBipartiteMat (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) :
    (samuelBipartiteMat h_s h_ms v_t v_mt a₁ a₂ a₃ a₄).det =
      h_s * v_t * h_ms * v_mt - a₁ * a₃ * (h_s * v_t + h_ms * v_mt) -
        a₂ * a₄ * (h_s * v_mt + h_ms * v_t) + (a₁ * a₃ + a₂ * a₄) ^ 2 := by
  rw [samuelBipartiteMat, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.succAbove]
  ring

private noncomputable def samuelSwapLinear : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) where
  toFun v k :=
    match k with
    | ⟨0, _⟩ => v 0
    | ⟨1, _⟩ => v 1
    | ⟨2, _⟩ => v 2
    | ⟨3, _⟩ => v 3
    | ⟨4, _⟩ => -v 5
    | ⟨5, _⟩ => v 4
    | ⟨6, _⟩ => -v 7
    | ⟨7, _⟩ => v 6
  map_add' u v := by
    funext k
    fin_cases k <;> first | rfl | (dsimp only [Pi.add_apply]; ring)
  map_smul' c v := by
    funext k
    fin_cases k <;> simp [Pi.smul_apply]

private lemma samuelSwapLinear_single :
    samuelSwapLinear (Pi.single 0 1) = Pi.single 0 1 ∧
      samuelSwapLinear (Pi.single 1 1) = Pi.single 1 1 ∧
      samuelSwapLinear (Pi.single 2 1) = Pi.single 2 1 ∧
      samuelSwapLinear (Pi.single 3 1) = Pi.single 3 1 ∧
      samuelSwapLinear (Pi.single 4 1) = Pi.single 5 1 ∧
      samuelSwapLinear (Pi.single 5 1) = -Pi.single 4 1 ∧
      samuelSwapLinear (Pi.single 6 1) = Pi.single 7 1 ∧
      samuelSwapLinear (Pi.single 7 1) = -Pi.single 6 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext k; fin_cases k <;> simp [samuelSwapLinear])

private lemma det_samuelSwapLinear : LinearMap.det samuelSwapLinear = 1 := by
  let b := Pi.basisFun ℂ (Fin 8)
  rw [← LinearMap.det_toMatrix b]
  let e : Fin 4 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 8 :=
    { toFun := fun
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr (Sum.inl i) => ⟨4 + i.val, by omega⟩
        | Sum.inr (Sum.inr i) => ⟨6 + i.val, by omega⟩
      invFun := fun i =>
        if h1 : i.val < 4 then Sum.inl ⟨i.val, h1⟩
        else if h2 : i.val < 6 then Sum.inr (Sum.inl ⟨i.val - 4, by omega⟩)
        else Sum.inr (Sum.inr ⟨i.val - 6, by omega⟩)
      left_inv := fun x => by rcases x with r | (r | r) <;> fin_cases r <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e.symm]
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
  have hblk : Matrix.reindex e.symm e.symm (LinearMap.toMatrix b b samuelSwapLinear) =
      Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 0 (Matrix.fromBlocks R 0 0 R) := by
    ext x y
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Pi.basisFun_repr]
    rcases x with r | (r | r) <;> rcases y with c | (c | c) <;>
      fin_cases r <;> fin_cases c <;>
      simp [e, R, samuelSwapLinear]
  have hdetR : R.det = 1 := by rw [Matrix.det_fin_two]; simp [R]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fromBlocks_zero₂₁,
    hdetR, one_mul]

/-- **Exact 8-mode Berezin reduction to the $4 \times 4$ Samuel determinant** (eqs. 3581–3695):
$$\int \prod_{r} da_{s,t}^r da_{-s,-t}^r\, \exp_4(A_{s,t} + A_{-s,-t})
  = \det(\mathrm{samuelBipartiteMat}(h_s, h_{-s}, v_t, v_{-t}, a_1, a_2, a_3, a_4)).$$ -/
theorem grassmannInt_samuelMomentumAction (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) :
    grassmannInt 8 (grassmannExp 4 (samuelMomentumAction h_s h_ms v_t v_mt a₁ a₂ a₃ a₄)) =
      (samuelBipartiteMat h_s h_ms v_t v_mt a₁ a₂ a₃ a₄).det := by
  have hmap_act :
      grassmannMap samuelSwapLinear (samuelMomentumAction h_s h_ms v_t v_mt a₁ a₂ a₃ a₄) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          samuelBipartiteMat h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ i j • (grassmannX i * grassmannY j) := by
    obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := samuelSwapLinear_single
    rw [samuelMomentumAction_def]
    simp only [map_add, map_smul, map_mul, grassmannMap_gen, hs0, hs1, hs2, hs3, hs4, hs5, hs6,
      hs7, map_neg, ← grassmannGen_def]
    simp only [Fin.sum_univ_four, samuelBipartiteMat, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero, zero_add, neg_smul, mul_neg,
      neg_mul]
    have hx0 : grassmannX (n := 4) 0 = grassmannGen 0 := rfl
    have hx1 : grassmannX (n := 4) 1 = grassmannGen 2 := rfl
    have hx2 : grassmannX (n := 4) 2 = grassmannGen 4 := rfl
    have hx3 : grassmannX (n := 4) 3 = grassmannGen 6 := rfl
    have hy0 : grassmannY (n := 4) 0 = grassmannGen 1 := rfl
    have hy1 : grassmannY (n := 4) 1 = grassmannGen 3 := rfl
    have hy2 : grassmannY (n := 4) 2 = grassmannGen 5 := rfl
    have hy3 : grassmannY (n := 4) 3 = grassmannGen 7 := rfl
    have h12 : grassmannGen (N := 8) 1 * grassmannGen 2 = -(grassmannGen 2 * grassmannGen 1) :=
      grassmannGen_anticomm 1 2
    have h30 : grassmannGen (N := 8) 3 * grassmannGen 0 = -(grassmannGen 0 * grassmannGen 3) :=
      grassmannGen_anticomm 3 0
    have h54 : grassmannGen (N := 8) 5 * grassmannGen 4 = -(grassmannGen 4 * grassmannGen 5) :=
      grassmannGen_anticomm 5 4
    have h76 : grassmannGen (N := 8) 7 * grassmannGen 6 = -(grassmannGen 6 * grassmannGen 7) :=
      grassmannGen_anticomm 7 6
    have h34 : grassmannGen (N := 8) 3 * grassmannGen 4 = -(grassmannGen 4 * grassmannGen 3) :=
      grassmannGen_anticomm 3 4
    have h70 : grassmannGen (N := 8) 7 * grassmannGen 0 = -(grassmannGen 0 * grassmannGen 7) :=
      grassmannGen_anticomm 7 0
    rw [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, h12, h30, h54, h76, h34, h70]
    simp only [smul_neg, neg_neg]
    abel
  have hmap_exp :
      grassmannMap samuelSwapLinear
          (grassmannExp 4 (samuelMomentumAction h_s h_ms v_t v_mt a₁ a₂ a₃ a₄)) =
        grassmannExp 4
          (∑ i : Fin 4, ∑ j : Fin 4,
            samuelBipartiteMat h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ i j •
              (grassmannX i * grassmannY j)) := by
    simp only [grassmannExp_def, map_sum, map_smul, map_pow, hmap_act]
  have hint := grassmannInt_grassmannMap samuelSwapLinear
    (grassmannExp 4 (samuelMomentumAction h_s h_ms v_t v_mt a₁ a₂ a₃ a₄))
  rw [det_samuelSwapLinear, one_mul, hmap_exp] at hint
  change grassmannInt (2 * 4) (grassmannExp 4 _) = _ at hint
  rw [grassmannInt_gaussian_eq_det] at hint
  exact hint.symm

/-- Repaired $4 \times 4$ momentum-space Samuel matrix (repaired sign in entries $(3, 2)$ and
$(4, 1)$ relative to eqs. 3686–3691). -/
def samuelMat (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![h_s, -a₃, 0, -a₄;
     -a₁, v_t, a₂, 0;
     0, a₄, h_ms, -a₃;
     -a₂, 0, -a₁, v_mt]

/-- Exact determinant of the repaired $4 \times 4$ Samuel matrix `samuelMat`:
$$\det A = h_s v_t h_{-s} v_{-t} - a_1 a_3 (h_s v_t + h_{-s} v_{-t})
  - a_2 a_4 (h_s v_{-t} + h_{-s} v_t) + (a_1^2 + a_2^2)(a_3^2 + a_4^2).$$ -/
theorem det_samuelMat (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) :
    (samuelMat h_s h_ms v_t v_mt a₁ a₂ a₃ a₄).det =
      h_s * v_t * h_ms * v_mt - a₁ * a₃ * (h_s * v_t + h_ms * v_mt) -
        a₂ * a₄ * (h_s * v_mt + h_ms * v_t) + (a₁ ^ 2 + a₂ ^ 2) * (a₃ ^ 2 + a₄ ^ 2) := by
  rw [samuelMat, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.succAbove]
  ring

/-- The fermionic determinant kernel of eq. 3701:
$$(1 + z_h^2)(1 + z_v^2) + 2(1 - z_v^2) z_h \cos p_x + 2(1 - z_h^2) z_v \cos p_y.$$ -/
noncomputable def fermionicDet (z_h z_v p_x p_y : ℝ) : ℝ :=
  (1 + z_h ^ 2) * (1 + z_v ^ 2) + 2 * (1 - z_v ^ 2) * z_h * Real.cos p_x +
    2 * (1 - z_h ^ 2) * z_v * Real.cos p_y

/-- Definitional formula for `fermionicDet`. -/
theorem fermionicDet_def (z_h z_v p_x p_y : ℝ) :
    fermionicDet z_h z_v p_x p_y =
      (1 + z_h ^ 2) * (1 + z_v ^ 2) + 2 * (1 - z_v ^ 2) * z_h * Real.cos p_x +
        2 * (1 - z_h ^ 2) * z_v * Real.cos p_y := by
  rfl

/-- Shifting both momenta by $\pi$ converts `fermionicDet` identically into
`onsagerIntegrandTanh`. -/
theorem fermionicDet_add_pi (z_h z_v p_x p_y : ℝ) :
    fermionicDet z_h z_v (p_x + Real.pi) (p_y + Real.pi) =
      onsagerIntegrandTanh z_h z_v p_x p_y := by
  rw [fermionicDet_def, onsagerIntegrandTanh_def, Real.cos_add_pi, Real.cos_add_pi]
  ring

private lemma exp_add_exp_neg_eq_two_cos (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  ring

/-- Ising specialization of `det_samuelMat` with $h_s = 1 - z_h e^{i p_x}$,
$v_t = 1 - z_v e^{i p_y}$, $a_i = -1$ (eq. 3701). -/
theorem det_samuelMat_ising (z_h z_v p_x p_y : ℝ) :
    (samuelMat
        (1 - (z_h : ℂ) * Complex.exp ((p_x : ℂ) * Complex.I))
        (1 - (z_h : ℂ) * Complex.exp (-(p_x : ℂ) * Complex.I))
        (1 - (z_v : ℂ) * Complex.exp ((p_y : ℂ) * Complex.I))
        (1 - (z_v : ℂ) * Complex.exp (-(p_y : ℂ) * Complex.I))
        (-1) (-1) (-1) (-1)).det =
      (fermionicDet z_h z_v p_x p_y : ℂ) := by
  rw [det_samuelMat, fermionicDet_def]
  set ex := Complex.exp ((p_x : ℂ) * Complex.I)
  set exm := Complex.exp (-(p_x : ℂ) * Complex.I)
  set ey := Complex.exp ((p_y : ℂ) * Complex.I)
  set eym := Complex.exp (-(p_y : ℂ) * Complex.I)
  have hxprod : ex * exm = 1 := by
    dsimp only [ex, exm]; rw [← Complex.exp_add]; simp
  have hyprod : ey * eym = 1 := by
    dsimp only [ey, eym]; rw [← Complex.exp_add]; simp
  have hxsum : ex + exm = 2 * (Real.cos p_x : ℂ) := exp_add_exp_neg_eq_two_cos p_x
  have hysum : ey + eym = 2 * (Real.cos p_y : ℂ) := exp_add_exp_neg_eq_two_cos p_y
  rw [Complex.ofReal_cos] at hxsum hysum
  push_cast
  linear_combination
    ((z_h : ℂ) ^ 2 * (z_v : ℂ) ^ 2 * (ey * eym) + (z_h : ℂ) ^ 2 -
      (z_h : ℂ) ^ 2 * (z_v : ℂ) * (ey + eym)) * hxprod +
    ((z_v : ℂ) ^ 2 + (z_h : ℂ) ^ 2 * (z_v : ℂ) ^ 2 -
      (z_h : ℂ) * (z_v : ℂ) ^ 2 * (ex + exm)) * hyprod +
    ((z_h : ℂ) * (1 - (z_v : ℂ) ^ 2)) * hxsum +
    ((z_v : ℂ) * (1 - (z_h : ℂ) ^ 2)) * hysum

/-- Ising specialization of `det_samuelMat` with Samuel's exact monomer values $b_h = b_v = -1$
($h_s = -1 - z_h e^{i p_x}$, $v_t = -1 - z_v e^{i p_y}$, $a_i = -1$), yielding
`onsagerIntegrandTanh` directly without momentum shift. -/
theorem det_samuelMat_ising_neg (z_h z_v p_x p_y : ℝ) :
    (samuelMat
        (-1 - (z_h : ℂ) * Complex.exp ((p_x : ℂ) * Complex.I))
        (-1 - (z_h : ℂ) * Complex.exp (-(p_x : ℂ) * Complex.I))
        (-1 - (z_v : ℂ) * Complex.exp ((p_y : ℂ) * Complex.I))
        (-1 - (z_v : ℂ) * Complex.exp (-(p_y : ℂ) * Complex.I))
        (-1) (-1) (-1) (-1)).det =
      (onsagerIntegrandTanh z_h z_v p_x p_y : ℂ) := by
  have h := det_samuelMat_ising z_h z_v (p_x + Real.pi) (p_y + Real.pi)
  rw [fermionicDet_add_pi] at h
  have hshift : ∀ θ : ℝ,
      Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp ((θ : ℂ) * Complex.I) ∧
      Complex.exp (-((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp (-(θ : ℂ) * Complex.I) := by
    intro θ
    constructor
    · rw [show ((θ + Real.pi : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + Real.pi * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    · rw [show -((θ + Real.pi : ℝ) : ℂ) * Complex.I =
        -(θ : ℂ) * Complex.I - Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hx := hshift p_x
  have hy := hshift p_y
  rw [hx.1, hx.2, hy.1, hy.2] at h
  rw [det_samuelMat] at h ⊢
  linear_combination h

/-- Ising specialization of `det_samuelBipartiteMat` (and hence of
`grassmannInt_samuelMomentumAction` at $b_h = b_v = a_i = -1$), yielding `onsagerIntegrandTanh`
directly. -/
theorem det_samuelBipartiteMat_ising_neg (z_h z_v p_x p_y : ℝ) :
    (samuelBipartiteMat
        (-1 - (z_h : ℂ) * Complex.exp ((p_x : ℂ) * Complex.I))
        (-1 - (z_h : ℂ) * Complex.exp (-(p_x : ℂ) * Complex.I))
        (-1 - (z_v : ℂ) * Complex.exp ((p_y : ℂ) * Complex.I))
        (-1 - (z_v : ℂ) * Complex.exp (-(p_y : ℂ) * Complex.I))
        (-1) (-1) (-1) (-1)).det =
      (onsagerIntegrandTanh z_h z_v p_x p_y : ℂ) := by
  rw [← det_samuelMat_ising_neg, det_samuelBipartiteMat, det_samuelMat]
  ring

/-! ### 3. Thermodynamic Limit & Recovery of Onsager's Free Energy -/

/-- Finite-lattice fermionic reduced free energy per site on an $M \times N$ momentum grid
(eqs. 3740–3744):
$$f_{\mathrm{red}}(z_h, z_v; M, N) = \frac{1}{2 M N} \sum_{s=0}^{M-1} \sum_{t=0}^{N-1}
  \ln\bigl(\mathrm{fermionicDet}(z_h, z_v, -\pi + 2\pi s / M, -\pi + 2\pi t / N)\bigr).$$ -/
noncomputable def fermionicReducedFreeEnergy (z_h z_v : ℝ) (M N : ℕ) : ℝ :=
  (1 / (2 * ((M : ℝ) * (N : ℝ)))) *
    ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range N,
      Real.log (fermionicDet z_h z_v
        (-Real.pi + (s : ℝ) * (2 * Real.pi / M))
        (-Real.pi + (t : ℝ) * (2 * Real.pi / N)))

/-- Definitional formula for `fermionicReducedFreeEnergy`. -/
theorem fermionicReducedFreeEnergy_def (z_h z_v : ℝ) (M N : ℕ) :
    fermionicReducedFreeEnergy z_h z_v M N =
      (1 / (2 * ((M : ℝ) * (N : ℝ)))) *
        ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range N,
          Real.log (fermionicDet z_h z_v
            (-Real.pi + (s : ℝ) * (2 * Real.pi / M))
            (-Real.pi + (t : ℝ) * (2 * Real.pi / N))) := by
  rfl

private lemma fermionicDet_tanh_pos {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) (p_x p_y : ℝ) :
    0 < fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x p_y := by
  have heq : fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x p_y =
      onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) (p_x - Real.pi) (p_y - Real.pi) := by
    simpa [sub_add_cancel] using
      fermionicDet_add_pi (Real.tanh K₁) (Real.tanh K₂) (p_x - Real.pi) (p_y - Real.pi)
  rw [heq]
  have hposH := onsagerIntegrandHyp_pos_of_ne_critical hcrit (p_x - Real.pi) (p_y - Real.pi)
  have hmul := onsagerIntegrandHyp_eq_tanh K₁ K₂ (p_x - Real.pi) (p_y - Real.pi)
  have hc : 0 < (Real.cosh K₁ * Real.cosh K₂) ^ 2 := by
    exact sq_pos_of_pos (mul_pos (Real.cosh_pos K₁) (Real.cosh_pos K₂))
  nlinarith

private lemma intervalIntegral_neg_pi_pi_periodic {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) :
    (∫ x in (-Real.pi)..Real.pi, f x) = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  have h1 := hf.intervalIntegral_add_eq (-Real.pi) 0
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h2, zero_add] at h1
  exact h1

/-- Exact identity between the continuum fermionic integral over $[-\pi, \pi]^2$ (eq. 3748) and
`onsagerFreeEnergy` at high-temperature couplings $z_h = \tanh K_1$, $z_v = \tanh K_2$. -/
theorem fermionicIntegral_neg_pi_pi_eq_onsager {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) :
    (1 / (8 * Real.pi ^ 2)) *
        ∫ p_x in (-Real.pi)..Real.pi, ∫ p_y in (-Real.pi)..Real.pi,
          Real.log (fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x p_y) =
      onsagerFreeEnergy K₁ K₂ - Real.log (2 * Real.cosh K₁ * Real.cosh K₂) := by
  rw [onsagerFreeEnergy_eq_tanh hcrit, add_sub_cancel_left]
  congr 1
  have hinner : ∀ p_x : ℝ,
      (∫ p_y in (-Real.pi)..Real.pi,
          Real.log (fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x p_y)) =
        ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) (p_x + Real.pi) w₂) := by
    intro p_x
    have hper : Function.Periodic
        (fun u ↦ Real.log (fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x u)) (2 * Real.pi) := by
      intro u; simp [fermionicDet_def, Real.cos_add_two_pi]
    have hshift :
        (∫ p_y in (-Real.pi)..Real.pi,
            Real.log (fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x p_y)) =
          ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
            Real.log (fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x (w₂ + Real.pi)) := by
      have h1 := intervalIntegral.integral_comp_add_right
        (fun u ↦ Real.log (fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x u)) Real.pi
        (a := 0) (b := 2 * Real.pi)
      have h2 := hper.intervalIntegral_add_eq (-Real.pi) Real.pi
      have h3 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h4 : Real.pi + 2 * Real.pi = 2 * Real.pi + Real.pi := by ring
      rw [h3, h4] at h2
      rw [zero_add] at h1
      exact h2.trans h1.symm
    rw [hshift]
    refine intervalIntegral.integral_congr fun w₂ _ ↦ ?_
    have hcos : Real.cos (p_x + Real.pi + Real.pi) = Real.cos p_x := by
      rw [add_assoc, show Real.pi + Real.pi = 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hdet : fermionicDet (Real.tanh K₁) (Real.tanh K₂) p_x (w₂ + Real.pi) =
        onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) (p_x + Real.pi) w₂ := by
      rw [← fermionicDet_add_pi, fermionicDet_def, fermionicDet_def, hcos]
    rw [hdet]
  simp_rw [hinner]
  have h1 := intervalIntegral.integral_comp_add_right
    (fun w₁ ↦ ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
      Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂))
    Real.pi (a := -Real.pi) (b := Real.pi)
  have hlo : -Real.pi + Real.pi = 0 := neg_add_cancel Real.pi
  have hhi : Real.pi + Real.pi = 2 * Real.pi := by ring
  rw [hlo, hhi] at h1
  exact h1

/-- **Thermodynamic limit of the fermionic reduced free energy** (eqs. 3744–3750, high-temperature
Plechko couplings $z_h = \tanh K_1$, $z_v = \tanh K_2$): away from criticality, the 2D momentum
Riemann sum converges along `atTop ×ˢ atTop` via
`ProbabilityTheory.tendsto_riemannSum_rect_of_shift` to
`onsagerFreeEnergy K₁ K₂ - Real.log (2 * Real.cosh K₁ * Real.cosh K₂)`. -/
theorem tendsto_fermionicFreeEnergy {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) :
    Tendsto
      (fun p : ℕ × ℕ ↦ fermionicReducedFreeEnergy (Real.tanh K₁) (Real.tanh K₂) p.1 p.2)
      (atTop ×ˢ atTop)
      (𝓝 (onsagerFreeEnergy K₁ K₂ - Real.log (2 * Real.cosh K₁ * Real.cosh K₂))) := by
  let g : ℝ × ℝ → ℝ := fun q ↦
    Real.log (fermionicDet (Real.tanh K₁) (Real.tanh K₂) q.2 q.1)
  have hg_cont : Continuous g := by
    refine Continuous.log ?_ fun q ↦ (fermionicDet_tanh_pos hcrit q.2 q.1).ne'
    unfold fermionicDet; fun_prop
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hR := ProbabilityTheory.tendsto_riemannSum_rect_of_shift
    (a := -Real.pi) (b := Real.pi) (c := -Real.pi) (d := Real.pi)
    (θ₁ := 0) (θ₂ := 0) hpi_le hpi_le
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ hg_cont.continuousOn
  have hR_swap := hR.comp (Filter.tendsto_snd.prodMk Filter.tendsto_fst)
  have hscaled := hR_swap.const_mul (1 / (8 * Real.pi ^ 2))
  have hlim : (1 / (8 * Real.pi ^ 2)) *
      ∫ p_x in (-Real.pi)..Real.pi, ∫ p_y in (-Real.pi)..Real.pi, g (p_y, p_x) =
      onsagerFreeEnergy K₁ K₂ - Real.log (2 * Real.cosh K₁ * Real.cosh K₂) :=
    fermionicIntegral_neg_pi_pi_eq_onsager hcrit
  rw [hlim] at hscaled
  refine hscaled.congr' ?_
  have hmem : Set.Ici (1 : ℕ) ×ˢ Set.Ici (1 : ℕ) ∈ (atTop ×ˢ atTop : Filter (ℕ × ℕ)) :=
    Filter.prod_mem_prod (Filter.Ici_mem_atTop 1) (Filter.Ici_mem_atTop 1)
  filter_upwards [hmem] with ⟨M, N⟩ ⟨hM, hN⟩
  simp only [Set.mem_Ici] at hM hN
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [fermionicReducedFreeEnergy_def]
  simp only [Function.comp_apply, g, add_zero, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  rw [← mul_assoc]
  congr 1
  field_simp [hM', hN', hpi]
  ring

private lemma fermionicDet_exp_eq_hyp (K₁ K₂ p_x p_y : ℝ) :
    fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) (p_x + Real.pi) (p_y + Real.pi) =
      4 * Real.exp (-2 * (K₁ + K₂)) * onsagerIntegrandHyp K₂ K₁ p_x p_y := by
  rw [fermionicDet_add_pi, onsagerIntegrandTanh_def, onsagerIntegrandHyp_def,
    Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
  have hp1 : Real.exp (2 * K₁) * Real.exp (-2 * K₁) = 1 := by
    rw [← Real.exp_add]; simp
  have hp2 : Real.exp (2 * K₂) * Real.exp (-2 * K₂) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp12 : Real.exp (-2 * (K₁ + K₂)) = Real.exp (-2 * K₁) * Real.exp (-2 * K₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg1 : -(2 * K₁) = -2 * K₁ := by ring
  have hneg2 : -(2 * K₂) = -2 * K₂ := by ring
  rw [hexp12, hneg1, hneg2]
  have h1 : 4 * (Real.exp (-2 * K₁) * Real.exp (-2 * K₂)) *
        ((Real.exp (2 * K₂) + Real.exp (-2 * K₂)) / 2 *
          ((Real.exp (2 * K₁) + Real.exp (-2 * K₁)) / 2) -
          (Real.exp (2 * K₂) - Real.exp (-2 * K₂)) / 2 * Real.cos p_x -
          (Real.exp (2 * K₁) - Real.exp (-2 * K₁)) / 2 * Real.cos p_y) =
      (Real.exp (2 * K₁) * Real.exp (-2 * K₁) + Real.exp (-2 * K₁) ^ 2) *
        (Real.exp (2 * K₂) * Real.exp (-2 * K₂) + Real.exp (-2 * K₂) ^ 2) -
        2 * Real.exp (-2 * K₁) *
          (Real.exp (2 * K₂) * Real.exp (-2 * K₂) - Real.exp (-2 * K₂) ^ 2) * Real.cos p_x -
        2 * Real.exp (-2 * K₂) *
          (Real.exp (2 * K₁) * Real.exp (-2 * K₁) - Real.exp (-2 * K₁) ^ 2) * Real.cos p_y := by
    ring
  rw [h1, hp1, hp2]

private lemma onsagerFreeEnergy_symm {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) :
    onsagerFreeEnergy K₂ K₁ = onsagerFreeEnergy K₁ K₂ := by
  rw [onsagerFreeEnergy_def, onsagerFreeEnergy_def]
  congr 1; congr 1
  have hcrit' : |Real.sinh (2 * K₂)| * |Real.sinh (2 * K₁)| ≠ 1 := by
    rwa [mul_comm]
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcont : Continuous fun p : ℝ × ℝ ↦ Real.log (onsagerIntegrandHyp K₂ K₁ p.1 p.2) := by
    refine Continuous.log ?_ fun p ↦ (onsagerIntegrandHyp_pos_of_ne_critical hcrit' p.1 p.2).ne'
    simp_rw [onsagerIntegrandHyp_def]; fun_prop
  simp_rw [intervalIntegral.integral_of_le hle]
  have hint : Integrable
      (Function.uncurry fun w₁ w₂ ↦ Real.log (onsagerIntegrandHyp K₂ K₁ w₁ w₂))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun w₁ _ ↦
    setIntegral_congr_fun measurableSet_Ioc fun w₂ _ ↦ ?_
  simp_rw [onsagerIntegrandHyp_def]; congr 1; ring

/-- **Low-temperature Samuel thermodynamic limit** (eqs. 3374, 3417, 3748): at Samuel's
domain-wall weights $z_h = e^{-2 K_1}$, $z_v = e^{-2 K_2}$, adding the ground-state energy density
$K_1 + K_2$ to the fermionic reduced free energy converges directly to `onsagerFreeEnergy K₁ K₂`
away from criticality. -/
theorem tendsto_fermionicFreeEnergy_lowTemp {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        K₁ + K₂ + fermionicReducedFreeEnergy (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p.1 p.2)
      (atTop ×ˢ atTop)
      (𝓝 (onsagerFreeEnergy K₁ K₂)) := by
  have hcrit' : |Real.sinh (2 * K₂)| * |Real.sinh (2 * K₁)| ≠ 1 := by rwa [mul_comm]
  have hpos_det : ∀ p_x p_y : ℝ,
      0 < fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p_x p_y := by
    intro p_x p_y
    have h := fermionicDet_exp_eq_hyp K₁ K₂ (p_x - Real.pi) (p_y - Real.pi)
    simp only [sub_add_cancel] at h
    rw [h]
    have hH := onsagerIntegrandHyp_pos_of_ne_critical hcrit' (p_x - Real.pi) (p_y - Real.pi)
    positivity
  let g : ℝ × ℝ → ℝ := fun q ↦
    Real.log (fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) q.2 q.1)
  have hg_cont : Continuous g := by
    refine Continuous.log ?_ fun q ↦ (hpos_det q.2 q.1).ne'
    unfold fermionicDet; fun_prop
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hR := ProbabilityTheory.tendsto_riemannSum_rect_of_shift
    (a := -Real.pi) (b := Real.pi) (c := -Real.pi) (d := Real.pi)
    (θ₁ := 0) (θ₂ := 0) hpi_le hpi_le
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ hg_cont.continuousOn
  have hR_swap := hR.comp (Filter.tendsto_snd.prodMk Filter.tendsto_fst)
  have hscaled := (hR_swap.const_mul (1 / (8 * Real.pi ^ 2))).const_add (K₁ + K₂)
  have hint_eq :
      K₁ + K₂ + (1 / (8 * Real.pi ^ 2)) *
          ∫ p_x in (-Real.pi)..Real.pi, ∫ p_y in (-Real.pi)..Real.pi, g (p_y, p_x) =
        onsagerFreeEnergy K₁ K₂ := by
    rw [← onsagerFreeEnergy_symm hcrit, onsagerFreeEnergy_def]
    have hinner : ∀ p_x : ℝ,
        (∫ p_y in (-Real.pi)..Real.pi,
            Real.log (fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p_x p_y)) =
          ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
            Real.log (4 * Real.exp (-2 * (K₁ + K₂)) *
              onsagerIntegrandHyp K₂ K₁ (p_x + Real.pi) w₂) := by
      intro p_x
      have hper : Function.Periodic
          (fun u ↦ Real.log (fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p_x u))
          (2 * Real.pi) := by
        intro u; simp [fermionicDet_def, Real.cos_add_two_pi]
      have hshift :
          (∫ p_y in (-Real.pi)..Real.pi,
              Real.log (fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p_x p_y)) =
            ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
              Real.log (fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p_x
                (w₂ + Real.pi)) := by
        have h1 := intervalIntegral.integral_comp_add_right
          (fun u ↦ Real.log (fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p_x u))
          Real.pi (a := 0) (b := 2 * Real.pi)
        have h2 := hper.intervalIntegral_add_eq (-Real.pi) Real.pi
        have h3 : -Real.pi + 2 * Real.pi = Real.pi := by ring
        have h4 : Real.pi + 2 * Real.pi = 2 * Real.pi + Real.pi := by ring
        rw [h3, h4] at h2
        rw [zero_add] at h1
        exact h2.trans h1.symm
      rw [hshift]
      refine intervalIntegral.integral_congr fun w₂ _ ↦ ?_
      have hcos : Real.cos (p_x + Real.pi + Real.pi) = Real.cos p_x := by
        rw [add_assoc, show Real.pi + Real.pi = 2 * Real.pi by ring, Real.cos_add_two_pi]
      have hdet : fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p_x (w₂ + Real.pi) =
          fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂))
            (p_x + Real.pi + Real.pi) (w₂ + Real.pi) := by
        rw [fermionicDet_def, fermionicDet_def, hcos]
      rw [hdet, fermionicDet_exp_eq_hyp]
    change K₁ + K₂ + (1 / (8 * Real.pi ^ 2)) *
        ∫ p_x in (-Real.pi)..Real.pi, ∫ p_y in (-Real.pi)..Real.pi,
          Real.log (fermionicDet (Real.exp (-2 * K₁)) (Real.exp (-2 * K₂)) p_x p_y) = _
    simp_rw [hinner]
    have houter := intervalIntegral.integral_comp_add_right
      (fun w₁ ↦ ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
        Real.log (4 * Real.exp (-2 * (K₁ + K₂)) * onsagerIntegrandHyp K₂ K₁ w₁ w₂))
      Real.pi (a := -Real.pi) (b := Real.pi)
    rw [neg_add_cancel, show Real.pi + Real.pi = 2 * Real.pi by ring] at houter
    rw [houter]
    have hpt : ∀ w₁ w₂ : ℝ,
        Real.log (4 * Real.exp (-2 * (K₁ + K₂)) * onsagerIntegrandHyp K₂ K₁ w₁ w₂) =
          (2 * Real.log 2 - 2 * (K₁ + K₂)) + Real.log (onsagerIntegrandHyp K₂ K₁ w₁ w₂) := by
      intro w₁ w₂
      have hc : (4 * Real.exp (-2 * (K₁ + K₂)) : ℝ) ≠ 0 := by positivity
      have hH : (onsagerIntegrandHyp K₂ K₁ w₁ w₂) ≠ 0 :=
        (onsagerIntegrandHyp_pos_of_ne_critical hcrit' w₁ w₂).ne'
      rw [Real.log_mul hc hH, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    simp_rw [hpt]
    have hcontH : ∀ w₁ : ℝ, Continuous fun w₂ ↦ Real.log (onsagerIntegrandHyp K₂ K₁ w₁ w₂) := by
      intro w₁
      refine Continuous.log ?_ fun w₂ ↦ (onsagerIntegrandHyp_pos_of_ne_critical hcrit' w₁ w₂).ne'
      change Continuous fun w₂ ↦ onsagerIntegrandHyp K₂ K₁ w₁ w₂
      simp_rw [onsagerIntegrandHyp_def]; fun_prop
    have hsplit_in : ∀ w₁ : ℝ,
        (∫ w₂ in (0 : ℝ)..(2 * Real.pi),
            ((2 * Real.log 2 - 2 * (K₁ + K₂)) + Real.log (onsagerIntegrandHyp K₂ K₁ w₁ w₂))) =
          2 * Real.pi * (2 * Real.log 2 - 2 * (K₁ + K₂)) +
            ∫ w₂ in (0 : ℝ)..(2 * Real.pi), Real.log (onsagerIntegrandHyp K₂ K₁ w₁ w₂) := by
      intro w₁
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hcontH w₁).intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    simp_rw [hsplit_in]
    have hcontOut : Continuous fun w₁ ↦
        ∫ w₂ in (0 : ℝ)..(2 * Real.pi), Real.log (onsagerIntegrandHyp K₂ K₁ w₁ w₂) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      refine Continuous.log ?_ fun p ↦ (onsagerIntegrandHyp_pos_of_ne_critical hcrit' p.1 p.2).ne'
      simp_rw [onsagerIntegrandHyp_def]; fun_prop
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcontOut.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hint_eq] at hscaled
  refine hscaled.congr' ?_
  have hmem : Set.Ici (1 : ℕ) ×ˢ Set.Ici (1 : ℕ) ∈ (atTop ×ˢ atTop : Filter (ℕ × ℕ)) :=
    Filter.prod_mem_prod (Filter.Ici_mem_atTop 1) (Filter.Ici_mem_atTop 1)
  filter_upwards [hmem] with ⟨M, N⟩ ⟨hM, hN⟩
  simp only [Set.mem_Ici] at hM hN
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [fermionicReducedFreeEnergy_def]
  simp only [Function.comp_apply, g, add_zero, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  congr 1
  rw [← mul_assoc]
  congr 1
  field_simp [hM', hN', hpi]
  ring

end Papers.arxiv_2504_09661
