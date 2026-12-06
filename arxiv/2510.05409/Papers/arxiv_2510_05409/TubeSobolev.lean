module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05409.TubeVectorFields

/-!
# Sobolev, Smooth, and Distributional Theory of Tube-Type Vector Fields on $\mathbb{T}^1 \times G$

This module develops the full untruncated Fourier-space operator theory on
`FourierSeq (tubeProductModel models)` for variable-coefficient tube-type vector fields
`Y = \partial_t + a(t) X` (`a \in C^\infty(\mathbb{T}^1, \mathbb{R})`) in Section 5
of Dattori da Silva and Pedroso Kowacs (`arXiv:2510.05409v1`), without any
finite-support truncation on `\widehat{G}`:

* `tubeFourierPsi`, `tubeFourierPsiInv`, `tubeFourierY`: global operators `\Psi`, `\Psi^{-1}`, and
  `Y = \partial_t + a(t) X` on `FourierSeq (tubeProductModel models)`.
* `memSmooth_tubeFourierPsi`, `memDistribution_tubeFourierPsi`, `tubeFourierPsiInv_psi`,
  `tubeFourierPsi_psiInv`, `tubeFourierY_psi`, `tubeFourierPsiInv_conj_Y`: mapping on
  `C^\infty(\mathbb{T}^1 \times G)` and `\mathcal{D}'(\mathbb{T}^1 \times G)` and exact conjugation
  `\Psi^{-1} Y \Psi = Y_0`.
* `memSobolev_tubeFourierPsi_of_shift`: unified Schur-kernel Sobolev mapping theorem establishing
  smoothness and distributional invariance under `\Psi` and `\Psi^{-1}` without finite-support
  spatial truncations.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped InnerProductSpace BigOperators ENNReal ContDiff Manifold

namespace Papers.arxiv_2510_05409

/-! ### 1. Global operators $\Psi$, $\Psi^{-1}$, and $Y$ on `FourierSeq (tubeProductModel models)`
-/

section TubeFourierDefs

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- Unitary phase conjugation `\Psi` acting on space-time Fourier sequences
`u : FourierSeq (tubeProductModel models)` by discrete circle convolution with
`e_{\mu_r(\xi)}(t) = \exp(-i \mu_r(\xi) A(t))` in the `\mathbb{T}^1` variable. -/
noncomputable def tubeFourierPsi (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) : FourierSeq (tubeProductModel models) :=
  fun p => Matrix.of fun r s =>
    circleConvSeq (tubePhaseExp a (μ p.2 r)) (fun m => u (m, p.2) r s) p.1

/-- Inverse unitary phase conjugation `\Psi^{-1}` acting on space-time Fourier sequences
`u : FourierSeq (tubeProductModel models)`, corresponding to phase `\exp(+i \mu_r(\xi) A(t))`. -/
noncomputable def tubeFourierPsiInv (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) : FourierSeq (tubeProductModel models) :=
  tubeFourierPsi (-a) μ u

theorem tubeFourierPsi_apply (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) (p : ℤ × ι)
    (r s : Fin (tubeProductModel models p).dim) :
    tubeFourierPsi a μ u p r s =
      circleConvSeq (tubePhaseExp a (μ p.2 r)) (fun m => u (m, p.2) r s) p.1 := (rfl)

theorem tubeFourierPsi_apply_mk (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) (k : ℤ) (i : ι)
    (r s : Fin (models i).dim) :
    tubeFourierPsi a μ u (k, i) r s =
      circleConvSeq (tubePhaseExp a (μ i r)) (fun m => u (m, i) r s) k := (rfl)

theorem tubeFourierPsiInv_eq_neg (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) :
    tubeFourierPsiInv a μ u = tubeFourierPsi (-a) μ u := (rfl)

theorem tubeFourierPsiInv_neg (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) :
    tubeFourierPsiInv (-a) μ u = tubeFourierPsi a μ u := by
  rw [tubeFourierPsiInv, _root_.neg_neg]

@[scoped simp]
theorem tubeFourierPsi_zero (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) :
    tubeFourierPsi (models := models) a μ 0 = 0 := by
  ext ⟨k, i⟩ r s
  change Fin (models i).dim at r s
  rw [tubeFourierPsi_apply_mk]
  have h0 : (fun m : ℤ => (0 : FourierSeq (tubeProductModel models)) (m, i) r s) = fun _ => 0 :=
    rfl
  have h0k : (0 : FourierSeq (tubeProductModel models)) (k, i) r s = 0 := rfl
  rw [h0, h0k, circleConvSeq_zero_right]

@[scoped simp]
theorem tubeFourierPsiInv_zero (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) :
    tubeFourierPsiInv (models := models) a μ 0 = 0 :=
  tubeFourierPsi_zero (-a) μ

/-- Variable-coefficient tube vector field `Y = \partial_t + a(t) X` acting on space-time Fourier
sequences `u : FourierSeq (tubeProductModel models)` (`\sigma_X(\xi) = \mathrm{diag}(i\mu_r(\xi))`).
-/
noncomputable def tubeFourierY (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) : FourierSeq (tubeProductModel models) :=
  fun p => Matrix.of fun r s =>
    Complex.I * (p.1 : ℂ) * u p r s +
      Complex.I * (μ p.2 r : ℂ) *
        circleConvSeq (fun t => (a t : ℂ)) (fun m => u (m, p.2) r s) p.1

theorem tubeFourierY_apply (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) (p : ℤ × ι)
    (r s : Fin (tubeProductModel models p).dim) :
    tubeFourierY a μ u p r s =
      Complex.I * (p.1 : ℂ) * u p r s +
        Complex.I * (μ p.2 r : ℂ) *
          circleConvSeq (fun t => (a t : ℂ)) (fun m => u (m, p.2) r s) p.1 := (rfl)

theorem tubeFourierY_apply_mk (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) (k : ℤ) (i : ι)
    (r s : Fin (models i).dim) :
    tubeFourierY a μ u (k, i) r s =
      Complex.I * (k : ℂ) * u (k, i) r s +
        Complex.I * (μ i r : ℂ) *
          circleConvSeq (fun t => (a t : ℂ)) (fun m => u (m, i) r s) k := (rfl)

@[scoped simp]
theorem tubeFourierY_zero (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ) :
    tubeFourierY (models := models) a μ 0 = 0 := by
  ext ⟨k, i⟩ r s
  change Fin (models i).dim at r s
  rw [tubeFourierY_apply_mk]
  have h0 : (fun m : ℤ => (0 : FourierSeq (tubeProductModel models)) (m, i) r s) = fun _ => 0 :=
    rfl
  have h0k : (0 : FourierSeq (tubeProductModel models)) (k, i) r s = 0 := rfl
  rw [h0, h0k, circleConvSeq_zero_right]
  ring

/-- When `a(t) \equiv a_0` is constant, `tubeFourierY` coincides with `multiplierApply` of
`tubeSymbolY0 a₀ μ`. -/
theorem tubeFourierY_const (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) :
    tubeFourierY (fun _ => a₀) μ u = multiplierApply (tubeSymbolY0 a₀ μ) u := by
  ext ⟨k, i⟩ r s
  change Fin (models i).dim at r s
  rw [tubeFourierY_apply_mk, multiplierApply_apply, tubeSymbolY0_def]
  have hdiag :
      ((Matrix.diagonal fun r' : Fin (tubeProductModel models (k, i)).dim =>
          Complex.I * ((k : ℂ) + (a₀ : ℂ) * (μ i ⟨r'.1, r'.2⟩ : ℂ))) * u (k, i)) r s =
        Complex.I * ((k : ℂ) + (a₀ : ℂ) * (μ i r : ℂ)) * u (k, i) r s := by
    let r0 : Fin (tubeProductModel models (k, i)).dim := r
    let s0 : Fin (tubeProductModel models (k, i)).dim := s
    simpa [r0, s0, Fin.eta] using Matrix.diagonal_mul
      (fun r' : Fin (tubeProductModel models (k, i)).dim =>
        Complex.I * ((k : ℂ) + (a₀ : ℂ) * (μ i ⟨r'.1, r'.2⟩ : ℂ))) (u (k, i)) r0 s0
  rw [hdiag, circleConvSeq_def]
  simp_rw [circleFourierCoeff_const, ite_mul, zero_mul, sub_eq_zero]
  rw [tsum_eq_single k (fun m hm => by simp [Ne.symm hm])]
  simp only [↓reduceIte]
  ring

/-- For a genuine left-invariant vector field `X` whose symbol in `models` is diagonalized as
`\sigma_X(i) = \mathrm{diag}(i\mu_r(i))`, `tubeFourierY (fun _ => a₀) μ` agrees with
`multiplierApply (lieVectorFieldSymbol (tubeProductModel models) (tubeLieVectorField0 a₀ X))`. -/
theorem tubeFourierY_const_eq_lieVectorFieldSymbol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space G] [CompactSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (a₀ : ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hX : ∀ i : ι, lieVectorFieldSymbol models X i =
      Matrix.diagonal fun r => Complex.I * (μ i r : ℂ))
    (u : FourierSeq (tubeProductModel models)) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    tubeFourierY (fun _ => a₀) μ u = multiplierApply (lieVectorFieldSymbol
      (tubeProductModel models) (tubeLieVectorField0 a₀ X)) u := by
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  rw [tubeFourierY_const]
  congr 1; ext ⟨k, i⟩ r s
  exact (congrFun (congrFun (lieVectorFieldSymbol_tubeLieVectorField0_eq_tubeSymbolY0
    models X a₀ μ hX k i) r) s).symm

/-- When `\mu_r(\xi) = 0`, `\Psi` acts as the identity along `(k, \xi)_{r, s}`
(Eq. (5.7)). -/
theorem tubeFourierPsi_apply_of_eig_eq_zero (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) (p : ℤ × ι)
    (r s : Fin (tubeProductModel models p).dim) (hμ0 : μ p.2 r = 0) :
    tubeFourierPsi a μ u p r s = u p r s := by
  rw [tubeFourierPsi_apply, hμ0]
  have hexp1 : tubePhaseExp a 0 = fun _ => (1 : ℂ) := funext (tubePhaseExp_zero_freq a)
  rw [hexp1, circleConvSeq_def]
  simp_rw [circleFourierCoeff_const, ite_mul, one_mul, zero_mul, sub_eq_zero]
  rw [tsum_eq_single p.1 (fun m hm => by simp [Ne.symm hm])]
  simp

theorem tubeFourierPsiInv_apply_of_eig_eq_zero (a : ℝ → ℝ) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (u : FourierSeq (tubeProductModel models)) (p : ℤ × ι)
    (r s : Fin (tubeProductModel models p).dim) (hμ0 : μ p.2 r = 0) :
    tubeFourierPsiInv a μ u p r s = u p r s :=
  tubeFourierPsi_apply_of_eig_eq_zero (-a) μ u p r s hμ0

end TubeFourierDefs

/-! ### 2. Polynomial-growth 1D convolution identities and exact operator conjugation -/

section TubeConjugationAlgebra

theorem periodic_neg {a : ℝ → ℝ} {T : ℝ} (h : Function.Periodic a T) :
    Function.Periodic (-a) T :=
  fun t => congrArg Neg.neg (h t)

theorem contDiff_neg_fn {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (-a) :=
  ha.neg

theorem entry_norm_sq_le_hsNorm_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (r s : Fin d) :
    ‖M r s‖ ^ 2 ≤ hsNorm M ^ 2 := by
  rw [hsNorm_sq]
  calc ‖M r s‖ ^ 2
      ≤ ∑ b : Fin d, ‖M r b‖ ^ 2 :=
        Finset.single_le_sum (f := fun b : Fin d => ‖M r b‖ ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ s)
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, ‖M a b‖ ^ 2 :=
        Finset.single_le_sum (f := fun a : Fin d => ∑ b : Fin d, ‖M a b‖ ^ 2)
          (fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r)

theorem one_add_abs_int_sub_le (a b : ℤ) :
    1 + |(b : ℝ)| ≤ (1 + |(a : ℝ)|) * (1 + |((a - b : ℤ) : ℝ)|) := by
  have htri : |(b : ℝ)| ≤ |(a : ℝ)| + |((a - b : ℤ) : ℝ)| := by
    have h1 := abs_sub_le (b : ℝ) (a : ℝ) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at h1
    push_cast; linarith
  nlinarith [abs_nonneg (a : ℝ), abs_nonneg ((a - b : ℤ) : ℝ)]

/-- Composition of discrete circle convolutions `(f \star (g \star c))_k = ((f g) \star c)_k`
for smooth `2\pi`-periodic `f, g` and any polynomially growing sequence
`c : \mathbb{Z} \to \mathbb{C}`.
-/
theorem circleConvSeq_comp_of_poly_growth {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg : ContDiff ℝ ∞ g) (hg_per : Function.Periodic g (2 * Real.pi))
    {c : ℤ → ℂ} {C : ℝ} (hC : 0 < C) {d : ℕ}
    (hc : ∀ m : ℤ, ‖c m‖ ≤ C * (1 + |(m : ℝ)|) ^ d) (k : ℤ) :
    circleConvSeq f (circleConvSeq g c) k = circleConvSeq (fun t => f t * g t) c k := by
  obtain ⟨Kf, hKf, hfb⟩ := circleFourierCoeff_rapid_decay hf hf_per (d + 2)
  obtain ⟨Kg, hKg, hgb⟩ := circleFourierCoeff_rapid_decay hg hg_per (d + 2)
  let term : ℤ × ℤ → ℂ := fun nm =>
    circleFourierCoeff f (k - nm.1) * (circleFourierCoeff g (nm.1 - nm.2) * c nm.2)
  have hdom_n : ∀ n : ℤ,
      ‖circleFourierCoeff f (k - n)‖ ≤
        Kf * (1 + |(k : ℝ)|) ^ d *
          ((1 + |((k - n : ℤ) : ℝ)|) ^ (-(2 : ℝ)) * (1 + |(n : ℝ)|) ^ (-(d : ℝ))) := by
    intro n
    have hpeetre : 1 + |(n : ℝ)| ≤ (1 + |(k : ℝ)|) * (1 + |((k - n : ℤ) : ℝ)|) :=
      one_add_abs_int_sub_le k n
    have hn_pos : 0 < 1 + |(n : ℝ)| := by positivity
    have hkn_pos : 0 < 1 + |((k - n : ℤ) : ℝ)| := by positivity
    have hpow_le : (1 + |((k - n : ℤ) : ℝ)|) ^ (-(d : ℝ)) ≤
        (1 + |(k : ℝ)|) ^ d * (1 + |(n : ℝ)|) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hkn_pos.le, Real.rpow_neg hn_pos.le, Real.rpow_natCast, Real.rpow_natCast,
        inv_le_iff_one_le_mul₀ (pow_pos hkn_pos d)]
      have hp := pow_le_pow_left₀ hn_pos.le hpeetre d
      rw [mul_pow] at hp
      calc (1 : ℝ) = (1 + |(n : ℝ)|) ^ d * ((1 + |(n : ℝ)|) ^ d)⁻¹ :=
            (mul_inv_cancel₀ (pow_pos hn_pos d).ne').symm
        _ ≤ ((1 + |(k : ℝ)|) ^ d * (1 + |((k - n : ℤ) : ℝ)|) ^ d) * ((1 + |(n : ℝ)|) ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (pow_nonneg hn_pos.le d))
        _ = ((1 + |(k : ℝ)|) ^ d * ((1 + |(n : ℝ)|) ^ d)⁻¹) *
              (1 + |((k - n : ℤ) : ℝ)|) ^ d := by ring
    have hsplit : (1 + |((k - n : ℤ) : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) =
        (1 + |((k - n : ℤ) : ℝ)|) ^ (-(2 : ℝ)) * (1 + |((k - n : ℤ) : ℝ)|) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add hkn_pos]; congr 1; push_cast; ring
    calc ‖circleFourierCoeff f (k - n)‖
        ≤ Kf * (1 + |((k - n : ℤ) : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) := hfb (k - n)
      _ = Kf * (1 + |((k - n : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
            (1 + |((k - n : ℤ) : ℝ)|) ^ (-(d : ℝ)) := by rw [hsplit]; ring
      _ ≤ Kf * (1 + |((k - n : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
            ((1 + |(k : ℝ)|) ^ d * (1 + |(n : ℝ)|) ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = Kf * (1 + |(k : ℝ)|) ^ d *
            ((1 + |((k - n : ℤ) : ℝ)|) ^ (-(2 : ℝ)) * (1 + |(n : ℝ)|) ^ (-(d : ℝ))) := by ring
  have hdom_m : ∀ n m : ℤ,
      ‖circleFourierCoeff g (n - m) * c m‖ ≤
        Kg * C * (1 + |(n : ℝ)|) ^ d * (1 + |((n - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
    intro n m
    have hpeetre : 1 + |(m : ℝ)| ≤ (1 + |(n : ℝ)|) * (1 + |((n - m : ℤ) : ℝ)|) :=
      one_add_abs_int_sub_le n m
    have hnm_pos : 0 < 1 + |((n - m : ℤ) : ℝ)| := by positivity
    have hcm : ‖c m‖ ≤ C * ((1 + |(n : ℝ)|) ^ d * (1 + |((n - m : ℤ) : ℝ)|) ^ d) :=
      (hc m).trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hpeetre d).trans_eq (mul_pow _ _ _)) hC.le)
    have hsplit : (1 + |((n - m : ℤ) : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) *
        (1 + |((n - m : ℤ) : ℝ)|) ^ d = (1 + |((n - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_add hnm_pos]
      congr 1; push_cast; ring
    calc ‖circleFourierCoeff g (n - m) * c m‖
        = ‖circleFourierCoeff g (n - m)‖ * ‖c m‖ := norm_mul _ _
      _ ≤ (Kg * (1 + |((n - m : ℤ) : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ))) *
            (C * ((1 + |(n : ℝ)|) ^ d * (1 + |((n - m : ℤ) : ℝ)|) ^ d)) :=
          mul_le_mul (hgb (n - m)) hcm (norm_nonneg _) (by positivity)
      _ = Kg * C * (1 + |(n : ℝ)|) ^ d *
            ((1 + |((n - m : ℤ) : ℝ)|) ^ (-((d + 2 : ℕ) : ℝ)) *
              (1 + |((n - m : ℤ) : ℝ)|) ^ d) := by ring
      _ = Kg * C * (1 + |(n : ℝ)|) ^ d * (1 + |((n - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
          rw [hsplit]
  have hs2 : Summable fun a : ℤ => (1 + |(a : ℝ)|) ^ (-(2 : ℝ)) :=
    summable_int_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)
  have hsumm_row : ∀ n : ℤ, Summable fun m : ℤ => circleFourierCoeff g (n - m) * c m := fun n => by
    have hshift : Summable fun m : ℤ => (1 + |((n - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) :=
      (Equiv.subLeft n).summable_iff.mpr hs2
    exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hdom_m n)
      (hshift.mul_left _))
  have hsumm_term : Summable term := by
    let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
      { toFun := fun nm => (k - nm.1, nm.1 - nm.2)
        invFun := fun ab => (k - ab.1, k - ab.1 - ab.2)
        left_inv := fun nm => by ext <;> dsimp <;> omega
        right_inv := fun ab => by ext <;> dsimp <;> omega }
    have hprod2 : Summable fun ab : ℤ × ℤ =>
        (1 + |(ab.1 : ℝ)|) ^ (-(2 : ℝ)) * (1 + |(ab.2 : ℝ)|) ^ (-(2 : ℝ)) :=
      hs2.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)
    have hdom_prod : Summable fun nm : ℤ × ℤ =>
        (Kf * Kg * C * (1 + |(k : ℝ)|) ^ d) *
          ((1 + |((k - nm.1 : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
            (1 + |((nm.1 - nm.2 : ℤ) : ℝ)|) ^ (-(2 : ℝ))) :=
      (e.summable_iff.mpr hprod2).mul_left _
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun nm => ?_)
      hdom_prod)
    dsimp only [term]
    have hn_pos : 0 < 1 + |(nm.1 : ℝ)| := by positivity
    have hcancel : (1 + |(nm.1 : ℝ)|) ^ (-(d : ℝ)) * (1 + |(nm.1 : ℝ)|) ^ d = 1 := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    calc ‖circleFourierCoeff f (k - nm.1) * (circleFourierCoeff g (nm.1 - nm.2) * c nm.2)‖
        = ‖circleFourierCoeff f (k - nm.1)‖ * ‖circleFourierCoeff g (nm.1 - nm.2) * c nm.2‖ :=
          norm_mul _ _
      _ ≤ (Kf * (1 + |(k : ℝ)|) ^ d *
              ((1 + |((k - nm.1 : ℤ) : ℝ)|) ^ (-(2 : ℝ)) * (1 + |(nm.1 : ℝ)|) ^ (-(d : ℝ)))) *
            (Kg * C * (1 + |(nm.1 : ℝ)|) ^ d *
              (1 + |((nm.1 - nm.2 : ℤ) : ℝ)|) ^ (-(2 : ℝ))) :=
          mul_le_mul (hdom_n nm.1) (hdom_m nm.1 nm.2) (norm_nonneg _) (by positivity)
      _ = (Kf * Kg * C * (1 + |(k : ℝ)|) ^ d) *
            ((1 + |(nm.1 : ℝ)|) ^ (-(d : ℝ)) * (1 + |(nm.1 : ℝ)|) ^ d) *
            ((1 + |((k - nm.1 : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
              (1 + |((nm.1 - nm.2 : ℤ) : ℝ)|) ^ (-(2 : ℝ))) := by ring
      _ = (Kf * Kg * C * (1 + |(k : ℝ)|) ^ d) *
            ((1 + |((k - nm.1 : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
              (1 + |((nm.1 - nm.2 : ℤ) : ℝ)|) ^ (-(2 : ℝ))) := by rw [hcancel, mul_one]
  simp_rw [circleConvSeq_def, ← tsum_mul_left]
  have hswap : Summable fun mn : ℤ × ℤ => term (mn.2, mn.1) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hsumm_term
  rw [← hsumm_term.tsum_prod, ← (Equiv.prodComm ℤ ℤ).tsum_eq term]
  change ∑' mn : ℤ × ℤ, term (mn.2, mn.1) = _
  rw [hswap.tsum_prod]
  refine tsum_congr fun m => ?_
  dsimp only [term]
  simp_rw [← mul_assoc, tsum_mul_right, circleFourierCoeff_mul_conv hf hf_per hg hg_per k m]

/-- Leibniz rule for discrete circle convolution on polynomially growing sequences:
`i k (g \star c)_k = (g' \star c)_k + (g \star (m \mapsto i m c_m))_k`. -/
theorem mul_freq_circleConvSeq_of_poly_growth {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hg_per : Function.Periodic g (2 * Real.pi))
    {c : ℤ → ℂ} {C : ℝ} (hC : 0 < C) {d : ℕ}
    (hc : ∀ m : ℤ, ‖c m‖ ≤ C * (1 + |(m : ℝ)|) ^ d) (k : ℤ) :
    Complex.I * (k : ℂ) * circleConvSeq g c k =
      circleConvSeq (deriv g) c k +
        circleConvSeq g (fun m => Complex.I * (m : ℂ) * c m) k := by
  obtain ⟨hdiff, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) := fun t => by
    have hcomp : (fun τ => g (τ + 2 * Real.pi)) = g := funext hg_per
    rw [← deriv_comp_add_const g (2 * Real.pi) t, hcomp]
  have hsumm_poly : ∀ {h : ℝ → ℂ}, ContDiff ℝ ∞ h → Function.Periodic h (2 * Real.pi) →
      ∀ {c' : ℤ → ℂ} {C' : ℝ}, 0 < C' → ∀ {d' : ℕ},
        (∀ m : ℤ, ‖c' m‖ ≤ C' * (1 + |(m : ℝ)|) ^ d') →
        Summable fun m : ℤ => circleFourierCoeff h (k - m) * c' m := by
    intro h hh hh_per c' C' hC' d' hc'
    obtain ⟨Kh, _, hhb⟩ := circleFourierCoeff_rapid_decay hh hh_per (d' + 2)
    have hs2 : Summable fun m : ℤ => (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) :=
      (Equiv.subLeft k).summable_iff.mpr (summable_int_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (hs2.mul_left (Kh * C' * (1 + |(k : ℝ)|) ^ d')))
    have hpeetre := one_add_abs_int_sub_le k m
    have hkm_pos : 0 < 1 + |((k - m : ℤ) : ℝ)| := by positivity
    have hcm : ‖c' m‖ ≤ C' * ((1 + |(k : ℝ)|) ^ d' * (1 + |((k - m : ℤ) : ℝ)|) ^ d') :=
      (hc' m).trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hpeetre d').trans_eq (mul_pow _ _ _)) hC'.le)
    have hsplit : (1 + |((k - m : ℤ) : ℝ)|) ^ (-((d' + 2 : ℕ) : ℝ)) *
        (1 + |((k - m : ℤ) : ℝ)|) ^ d' = (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast _ d', ← Real.rpow_add hkm_pos]
      congr 1; push_cast; ring
    calc ‖circleFourierCoeff h (k - m) * c' m‖
        = ‖circleFourierCoeff h (k - m)‖ * ‖c' m‖ := norm_mul _ _
      _ ≤ (Kh * (1 + |((k - m : ℤ) : ℝ)|) ^ (-((d' + 2 : ℕ) : ℝ))) *
            (C' * ((1 + |(k : ℝ)|) ^ d' * (1 + |((k - m : ℤ) : ℝ)|) ^ d')) :=
          mul_le_mul (hhb (k - m)) hcm (norm_nonneg _) (by positivity)
      _ = (Kh * C' * (1 + |(k : ℝ)|) ^ d') *
            ((1 + |((k - m : ℤ) : ℝ)|) ^ (-((d' + 2 : ℕ) : ℝ)) *
              (1 + |((k - m : ℤ) : ℝ)|) ^ d') := by ring
      _ = (Kh * C' * (1 + |(k : ℝ)|) ^ d') * (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
          rw [hsplit]
  have hs_g' := hsumm_poly hg' hg'_per hC hc
  have hc_m : ∀ m : ℤ, ‖Complex.I * (m : ℂ) * c m‖ ≤ C * (1 + |(m : ℝ)|) ^ (d + 1) := fun m => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, pow_succ]
    calc |(m : ℝ)| * ‖c m‖
        ≤ (1 + |(m : ℝ)|) * (C * (1 + |(m : ℝ)|) ^ d) :=
          mul_le_mul (by linarith) (hc m) (norm_nonneg _) (by positivity)
      _ = C * ((1 + |(m : ℝ)|) ^ d * (1 + |(m : ℝ)|)) := by ring
  have hs_gm := hsumm_poly hg hg_per hC hc_m
  simp_rw [circleConvSeq_def]
  rw [← tsum_mul_left, ← hs_g'.tsum_add hs_gm]
  refine tsum_congr fun m => ?_
  rw [circleFourierCoeff_deriv hdiff hg'.continuous hg_per (k - m)]
  push_cast; ring

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- Every distribution `u \in \mathcal{D}'(\mathbb{T}^1 \times G)` has polynomial growth in the
circle frequency `m \in \mathbb{Z}` along every spatial matrix entry `(i, r, s)`. -/
theorem poly_growth_mode_of_memDistribution {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {u : FourierSeq (tubeProductModel models)} (hu : MemDistribution (tubeLaplacianEig ν) u)
    (i : ι) (r s : Fin (models i).dim) :
    ∃ C > 0, ∃ d : ℕ, ∀ m : ℤ, ‖u (m, i) r s‖ ≤ C * (1 + |(m : ℝ)|) ^ d := by
  obtain ⟨t, ht⟩ := hu
  set S : ℝ := ∑' p : ℤ × ι,
    ((tubeProductModel models p).dim : ℝ) *
      laplacianWeight (tubeLaplacianEig ν p) ^ (2 * t) * hsNorm (u p) ^ 2
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun p => by
    have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν p); positivity
  let d : ℕ := Nat.ceil |t|
  let L : ℝ := laplacianWeight (ν i)
  have hL1 : 1 ≤ L := one_le_laplacianWeight (hν i)
  refine ⟨Real.sqrt (S + 1) * L ^ d, by positivity, d, fun m => ?_⟩
  have hterm : ((tubeProductModel models (m, i)).dim : ℝ) *
      laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * hsNorm (u (m, i)) ^ 2 ≤ S :=
    ht.le_tsum (m, i) fun p _ => by
      have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν p); positivity
  have hdim1 : (1 : ℝ) ≤ (tubeProductModel models (m, i)).dim := by
    exact_mod_cast (models i).dim_pos
  have hentry : ‖u (m, i) r s‖ ^ 2 ≤ hsNorm (u (m, i)) ^ 2 :=
    entry_norm_sq_le_hsNorm_sq (u (m, i)) r s
  have hw_pos : 0 < laplacianWeight (tubeLaplacianEig ν (m, i)) :=
    laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i))
  have hw1 : 1 ≤ laplacianWeight (tubeLaplacianEig ν (m, i)) :=
    one_le_laplacianWeight (tubeLaplacianEig_nonneg hν (m, i))
  have hbase :
      laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r s‖ ^ 2 ≤ S + 1 := by
    have h1 :
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * hsNorm (u (m, i)) ^ 2 ≤ S := by
      nlinarith [Real.rpow_pos_of_pos hw_pos (2 * t), sq_nonneg (hsNorm (u (m, i)))]
    have h2 : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r s‖ ^ 2 ≤
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * hsNorm (u (m, i)) ^ 2 :=
      mul_le_mul_of_nonneg_left hentry (Real.rpow_nonneg hw_pos.le _)
    linarith
  have hw_le : laplacianWeight (tubeLaplacianEig ν (m, i)) ≤ L * (1 + |(m : ℝ)|) := by
    have h1 := laplacianWeight_tube_le_add hν (m, i)
    dsimp only at h1
    nlinarith [abs_nonneg (m : ℝ)]
  have hexp : -t ≤ (d : ℝ) := (neg_le_abs t).trans (Nat.le_ceil |t|)
  have hw_inv : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (-(2 * t)) ≤
      (L * (1 + |(m : ℝ)|)) ^ (2 * d) := by
    have hle1 : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (-(2 * t)) ≤
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
    have h2 : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * (d : ℝ)) =
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * d) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [h2] at hle1
    exact hle1.trans (pow_le_pow_left₀ hw_pos.le hw_le (2 * d))
  have hsqrt : Real.sqrt (S + 1) ^ 2 = S + 1 := Real.sq_sqrt (by linarith)
  have hsq : ‖u (m, i) r s‖ ^ 2 ≤ (Real.sqrt (S + 1) * L ^ d * (1 + |(m : ℝ)|) ^ d) ^ 2 := by
    calc ‖u (m, i) r s‖ ^ 2
        = laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (-(2 * t)) *
            (laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r s‖ ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ (L * (1 + |(m : ℝ)|)) ^ (2 * d) * (S + 1) :=
          mul_le_mul hw_inv hbase (by positivity) (by positivity)
      _ = (Real.sqrt (S + 1) * L ^ d * (1 + |(m : ℝ)|) ^ d) ^ 2 := by
          conv_lhs => rw [mul_pow, mul_comm 2 d, pow_mul, pow_mul, ← hsqrt]
          ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact left-inverse identity `\Psi^{-1}(\Psi u) = u` for every distribution
`u \in \mathcal{D}'(\mathbb{T}^1 \times G)`. -/
theorem tubeFourierPsiInv_psi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {u : FourierSeq (tubeProductModel models)} (hu : MemDistribution (tubeLaplacianEig ν) u) :
    tubeFourierPsiInv a μ (tubeFourierPsi a μ u) = u := by
  ext ⟨k, i⟩ r s
  change Fin (models i).dim at r s
  obtain ⟨C, hC, d, hc⟩ := poly_growth_mode_of_memDistribution hν hu i r s
  rw [tubeFourierPsiInv_eq_neg, tubeFourierPsi_apply_mk]
  have hrow : (fun m : ℤ => tubeFourierPsi a μ u (m, i) r s) =
      circleConvSeq (tubePhaseExp a (μ i r)) (fun m => u (m, i) r s) := by
    ext m; exact tubeFourierPsi_apply_mk a μ u m i r s
  rw [hrow, circleConvSeq_comp_of_poly_growth
    (contDiff_tubePhaseExp (contDiff_neg_fn ha) (μ i r))
    (tubePhaseExp_periodic (contDiff_neg_fn ha).continuous (periodic_neg ha_per) (μ i r))
    (contDiff_tubePhaseExp ha (μ i r))
    (tubePhaseExp_periodic ha.continuous ha_per (μ i r)) hC hc k]
  have hmul1 : (fun t => tubePhaseExp (-a) (μ i r) t * tubePhaseExp a (μ i r) t) =
      fun _ => (1 : ℂ) := funext (tubePhaseExp_mul_neg a (μ i r))
  rw [hmul1, circleConvSeq_def]
  simp_rw [circleFourierCoeff_const, ite_mul, one_mul, zero_mul, sub_eq_zero]
  rw [tsum_eq_single k (fun m hm => by simp [Ne.symm hm])]
  simp

/-- Exact right-inverse identity `\Psi(\Psi^{-1} u) = u` for every distribution
`u \in \mathcal{D}'(\mathbb{T}^1 \times G)`. -/
theorem tubeFourierPsi_psiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {u : FourierSeq (tubeProductModel models)} (hu : MemDistribution (tubeLaplacianEig ν) u) :
    tubeFourierPsi a μ (tubeFourierPsiInv a μ u) = u := by
  rw [tubeFourierPsiInv_eq_neg, ← tubeFourierPsiInv_neg a μ]
  exact tubeFourierPsiInv_psi hν (contDiff_neg_fn ha) (periodic_neg ha_per) μ hu

/-- Intertwining identity `Y (\Psi u) = \Psi (Y_0 u)` (`Y_0 = \partial_t + a_0 X`) on all
distributions `u \in \mathcal{D}'(\mathbb{T}^1 \times G)`. -/
theorem tubeFourierY_psi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {u : FourierSeq (tubeProductModel models)} (hu : MemDistribution (tubeLaplacianEig ν) u) :
    tubeFourierY a μ (tubeFourierPsi a μ u) =
      tubeFourierPsi a μ (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) u) := by
  ext ⟨k, i⟩ r s
  change Fin (models i).dim at r s
  obtain ⟨C, hC, d, hc⟩ := poly_growth_mode_of_memDistribution hν hu i r s
  let w : ℝ := μ i r
  let g : ℝ → ℂ := tubePhaseExp a w
  have hg : ContDiff ℝ ∞ g := contDiff_tubePhaseExp ha w
  have hg_per : Function.Periodic g (2 * Real.pi) := tubePhaseExp_periodic ha.continuous ha_per w
  have ha_c : ContDiff ℝ ∞ fun t : ℝ => (a t : ℂ) := Complex.ofRealCLM.contDiff.comp ha
  have ha_c_per : Function.Periodic (fun t : ℝ => (a t : ℂ)) (2 * Real.pi) :=
    fun t => congrArg Complex.ofReal (ha_per t)
  rw [tubeFourierY_apply_mk, tubeFourierPsi_apply_mk, tubeFourierPsi_apply_mk]
  have hrow_psi : (fun m : ℤ => tubeFourierPsi a μ u (m, i) r s) =
      circleConvSeq g (fun m => u (m, i) r s) := by
    ext m; exact tubeFourierPsi_apply_mk a μ u m i r s
  have hrow_Y0 : (fun m : ℤ =>
      multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) u (m, i) r s) =
      fun m : ℤ => (Complex.I * (m : ℂ) +
        Complex.I * (tubeCircleMean a : ℂ) * (w : ℂ)) * u (m, i) r s := by
    ext m
    rw [multiplierApply_apply, tubeSymbolY0_def]
    let r0 : Fin (tubeProductModel models (m, i)).dim := r
    let s0 : Fin (tubeProductModel models (m, i)).dim := s
    have hdiag := Matrix.diagonal_mul
      (fun r' : Fin (tubeProductModel models (m, i)).dim =>
        Complex.I * ((m : ℂ) + (tubeCircleMean a : ℂ) * (μ i ⟨r'.1, r'.2⟩ : ℂ))) (u (m, i)) r0 s0
    simpa only [r0, s0, Fin.eta, w, mul_add, mul_assoc] using hdiag
  rw [hrow_psi, hrow_Y0, mul_freq_circleConvSeq_of_poly_growth hg hg_per hC hc k,
    circleConvSeq_comp_of_poly_growth ha_c ha_c_per hg hg_per hC hc k]
  have hderiv_g : deriv g = fun t =>
      -Complex.I * (w : ℂ) * ((a t - tubeCircleMean a : ℝ) : ℂ) * g t :=
    funext fun t => (hasDerivAt_tubePhaseExp ha.continuous w t).deriv
  rw [hderiv_g]
  -- Combine `circleConvSeq` sums termwise using absolute summability.
  have hsumm_conv : ∀ {h : ℝ → ℂ}, ContDiff ℝ ∞ h → Function.Periodic h (2 * Real.pi) →
      ∀ {c' : ℤ → ℂ} {C' : ℝ}, 0 < C' → ∀ {d' : ℕ},
        (∀ m : ℤ, ‖c' m‖ ≤ C' * (1 + |(m : ℝ)|) ^ d') →
        Summable fun m : ℤ => circleFourierCoeff h (k - m) * c' m := by
    intro h hh hh_per c' C' hC' d' hc'
    obtain ⟨Kh, _, hhb⟩ := circleFourierCoeff_rapid_decay hh hh_per (d' + 2)
    have hs2 : Summable fun m : ℤ => (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) :=
      (Equiv.subLeft k).summable_iff.mpr
        (summable_int_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (hs2.mul_left (Kh * C' * (1 + |(k : ℝ)|) ^ d')))
    have hpeetre := one_add_abs_int_sub_le k m
    have hkm_pos : 0 < 1 + |((k - m : ℤ) : ℝ)| := by positivity
    have hcm : ‖c' m‖ ≤ C' * ((1 + |(k : ℝ)|) ^ d' * (1 + |((k - m : ℤ) : ℝ)|) ^ d') :=
      (hc' m).trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hpeetre d').trans_eq (mul_pow _ _ _)) hC'.le)
    have hsplit : (1 + |((k - m : ℤ) : ℝ)|) ^ (-((d' + 2 : ℕ) : ℝ)) *
        (1 + |((k - m : ℤ) : ℝ)|) ^ d' = (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast _ d', ← Real.rpow_add hkm_pos]
      congr 1; push_cast; ring
    calc ‖circleFourierCoeff h (k - m) * c' m‖
        = ‖circleFourierCoeff h (k - m)‖ * ‖c' m‖ := norm_mul _ _
      _ ≤ (Kh * (1 + |((k - m : ℤ) : ℝ)|) ^ (-((d' + 2 : ℕ) : ℝ))) *
            (C' * ((1 + |(k : ℝ)|) ^ d' * (1 + |((k - m : ℤ) : ℝ)|) ^ d')) :=
          mul_le_mul (hhb (k - m)) hcm (norm_nonneg _) (by positivity)
      _ = (Kh * C' * (1 + |(k : ℝ)|) ^ d') *
            ((1 + |((k - m : ℤ) : ℝ)|) ^ (-((d' + 2 : ℕ) : ℝ)) *
              (1 + |((k - m : ℤ) : ℝ)|) ^ d') := by ring
      _ = (Kh * C' * (1 + |(k : ℝ)|) ^ d') * (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
          rw [hsplit]
  have hd_cd : ContDiff ℝ ∞ fun t : ℝ =>
      -Complex.I * (w : ℂ) * ((a t - tubeCircleMean a : ℝ) : ℂ) * g t :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (ha.sub contDiff_const))).mul hg)
  have hd_per : Function.Periodic
      (fun t : ℝ => -Complex.I * (w : ℂ) * ((a t - tubeCircleMean a : ℝ) : ℂ) * g t)
      (2 * Real.pi) := fun t => by simp [ha_per t, hg_per t]
  have hc_m : ∀ m : ℤ, ‖Complex.I * (m : ℂ) * u (m, i) r s‖ ≤ C * (1 + |(m : ℝ)|) ^ (d + 1) :=
    fun m => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, pow_succ]
      calc |(m : ℝ)| * ‖u (m, i) r s‖
          ≤ (1 + |(m : ℝ)|) * (C * (1 + |(m : ℝ)|) ^ d) :=
            mul_le_mul (by linarith) (hc m) (norm_nonneg _) (by positivity)
        _ = C * ((1 + |(m : ℝ)|) ^ d * (1 + |(m : ℝ)|)) := by ring
  have hs1 := hsumm_conv hd_cd hd_per hC hc
  have hs2 := hsumm_conv hg hg_per hC hc_m
  have hs3 := (hsumm_conv (ha_c.mul hg) (fun t => by simp [ha_c_per t, hg_per t]) hC hc).mul_left
    (Complex.I * (w : ℂ))
  dsimp only [w] at *
  simp_rw [circleConvSeq_def]
  rw [← tsum_mul_left, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
  refine tsum_congr fun m => ?_
  have hfc_lin :
      circleFourierCoeff (fun t =>
          -Complex.I * (μ i r : ℂ) * ((a t - tubeCircleMean a : ℝ) : ℂ) * g t) (k - m) +
        Complex.I * (μ i r : ℂ) *
          circleFourierCoeff (fun t => (a t : ℂ) * g t) (k - m) =
        Complex.I * (tubeCircleMean a : ℂ) * (μ i r : ℂ) *
          circleFourierCoeff g (k - m) := by
    simp only [circleFourierCoeff_eq_intervalIntegral]
    have hcont_four : Continuous fun t : ℝ =>
        (fourier (-(k - m)) (t : AddCircle (2 * Real.pi)) : ℂ) :=
      (map_continuous _).comp (AddCircle.continuous_mk' _)
    have hi1 : IntervalIntegrable (fun t : ℝ =>
        (fourier (-(k - m)) (t : AddCircle (2 * Real.pi)) : ℂ) *
          (-Complex.I * (μ i r : ℂ) * ((a t - tubeCircleMean a : ℝ) : ℂ) * g t))
        volume 0 (2 * Real.pi) :=
      (hcont_four.mul hd_cd.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ =>
        Complex.I * (μ i r : ℂ) *
          ((fourier (-(k - m)) (t : AddCircle (2 * Real.pi)) : ℂ) * ((a t : ℂ) * g t)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hcont_four.mul (ha_c.continuous.mul hg.continuous))).intervalIntegrable
        _ _
    rw [show ∀ (z A B : ℂ), z * A + Complex.I * (μ i r : ℂ) * (z * B) =
        z * (A + Complex.I * (μ i r : ℂ) * B) by intros; ring]
    rw [← intervalIntegral.integral_const_mul (Complex.I * (μ i r : ℂ)),
      ← intervalIntegral.integral_add hi1 hi2,
      show ∀ (z C D : ℂ), C * (z * D) = z * (C * D) by intros; ring,
      ← intervalIntegral.integral_const_mul (Complex.I * (tubeCircleMean a : ℂ) * (μ i r : ℂ))]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring
  linear_combination (u (m, i) r s) * hfc_lin

/-! ### 3. Mapping properties on Sobolev spaces, $C^\infty$, and $\mathcal{D}'$ -/

private lemma peetre_tube_weight_rpow {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (s : ℝ)
    (k m : ℤ) (i : ι) :
    laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s ≤
      (2 : ℝ) ^ |s| * (1 + |((k - m : ℤ) : ℝ)|) ^ |s| *
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s := by
  have hbase : ∀ a b : ℤ,
      laplacianWeight (tubeLaplacianEig ν (a, i)) ≤
        2 * (1 + |((a - b : ℤ) : ℝ)|) * laplacianWeight (tubeLaplacianEig ν (b, i)) := by
    intro a b
    have h1 := laplacianWeight_tube_le_add hν (a, i)
    have h2 := add_le_two_mul_laplacianWeight_tube hν (b, i)
    have hw1 : 1 ≤ laplacianWeight (tubeLaplacianEig ν (b, i)) :=
      one_le_laplacianWeight (tubeLaplacianEig_nonneg hν (b, i))
    have htri : |(a : ℝ)| ≤ |((a - b : ℤ) : ℝ)| + |(b : ℝ)| := by
      have ht := abs_add_le ((a : ℝ) - (b : ℝ)) (b : ℝ)
      rw [sub_add_cancel] at ht
      push_cast; exact ht
    dsimp only at h1 h2
    nlinarith [abs_nonneg ((a - b : ℤ) : ℝ)]
  have hwk : 0 < laplacianWeight (tubeLaplacianEig ν (k, i)) :=
    laplacianWeight_pos (tubeLaplacianEig_nonneg hν (k, i))
  have hwm : 0 < laplacianWeight (tubeLaplacianEig ν (m, i)) :=
    laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i))
  have hkm : 0 < 1 + |((k - m : ℤ) : ℝ)| := by positivity
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    calc laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s
        ≤ (2 * (1 + |((k - m : ℤ) : ℝ)|) * laplacianWeight (tubeLaplacianEig ν (m, i))) ^ s :=
          Real.rpow_le_rpow hwk.le (hbase k m) hs
      _ = (2 : ℝ) ^ s * (1 + |((k - m : ℤ) : ℝ)|) ^ s *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s := by
          rw [Real.mul_rpow (by positivity) hwm.le, Real.mul_rpow zero_le_two hkm.le]
  · have habs : |s| = -s := abs_of_neg hs
    rw [habs]
    have hswap : |((m - k : ℤ) : ℝ)| = |((k - m : ℤ) : ℝ)| := by
      push_cast; exact abs_sub_comm _ _
    have hm_le := Real.rpow_le_rpow hwm.le (hbase m k) (neg_pos.mpr hs).le
    rw [hswap, Real.mul_rpow (by positivity) hwk.le, Real.mul_rpow zero_le_two hkm.le,
      Real.rpow_neg hwm.le, Real.rpow_neg hwk.le] at hm_le
    rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hwm s)] at hm_le
    calc laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s
        = 1 * laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s := (one_mul _).symm
      _ ≤ (((2 : ℝ) ^ (-s) * (1 + |((k - m : ℤ) : ℝ)|) ^ (-s) *
              (laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s)⁻¹) *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s) *
            laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s :=
          mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hwk.le s)
      _ = (2 : ℝ) ^ (-s) * (1 + |((k - m : ℤ) : ℝ)|) ^ (-s) *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s *
            ((laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s)⁻¹ *
              laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s) := by ring
      _ = (2 : ℝ) ^ (-s) * (1 + |((k - m : ℤ) : ℝ)|) ^ (-s) *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s := by
          rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hwk s).ne', mul_one]

private lemma kernel_bound_tubeFourierPsi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} {M : ℕ} {K B : ℝ} (hK : 0 < K) (hB : 0 < B)
    (hdecay : ∀ (w : ℝ) (n : ℤ),
      ‖circleFourierCoeff (tubePhaseExp a w) n‖ ≤
        K * (1 + |w|) ^ M * (1 + |(n : ℝ)|) ^ (-(M : ℝ)))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ : ∀ (i : ι) (r : Fin (models i).dim), |μ i r| ≤ B * laplacianWeight (ν i))
    {s t : ℝ} (hst : s + (M : ℝ) = t) (hM : min |s| |t| + 2 ≤ (M : ℝ))
    (i : ι) (r : Fin (models i).dim) (k m : ℤ) :
    laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
        ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m)‖ ≤
      (K * (1 + B) ^ M * (2 : ℝ) ^ (max |s| |t|)) *
        (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t := by
  have h1mu : (1 + |μ i r|) ^ M ≤ (1 + B) ^ M * laplacianWeight (ν i) ^ M := by
    have hLi : 1 ≤ laplacianWeight (ν i) := one_le_laplacianWeight (hν i)
    have hle : 1 + |μ i r| ≤ (1 + B) * laplacianWeight (ν i) := by nlinarith [hμ i r]
    exact (pow_le_pow_left₀ (by positivity) hle M).trans_eq (mul_pow _ _ _)
  have hLi_le_k : laplacianWeight (ν i) ≤ laplacianWeight (tubeLaplacianEig ν (k, i)) := by
    rw [laplacianWeight_def, laplacianWeight_def, tubeLaplacianEig_def]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k : ℝ)])
  have hLi_le_m : laplacianWeight (ν i) ≤ laplacianWeight (tubeLaplacianEig ν (m, i)) := by
    rw [laplacianWeight_def, laplacianWeight_def, tubeLaplacianEig_def]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (m : ℝ)])
  have hkm_pos : 0 < 1 + |((k - m : ℤ) : ℝ)| := by positivity
  have hwk_pos : 0 < laplacianWeight (tubeLaplacianEig ν (k, i)) :=
    laplacianWeight_pos (tubeLaplacianEig_nonneg hν (k, i))
  have hwm_pos : 0 < laplacianWeight (tubeLaplacianEig ν (m, i)) :=
    laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i))
  have hLi_pos : 0 < laplacianWeight (ν i) := laplacianWeight_pos (hν i)
  rcases le_total |s| |t| with hst_min | hts_min
  · have hMs : |s| + 2 ≤ (M : ℝ) := by simpa [min_eq_left hst_min] using hM
    have hpeetre := peetre_tube_weight_rpow hν s k m i
    have h2le : (2 : ℝ) ^ |s| ≤ (2 : ℝ) ^ (max |s| |t|) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ _)
    have hkm_exp : (1 + |((k - m : ℤ) : ℝ)|) ^ |s| *
        (1 + |((k - m : ℤ) : ℝ)|) ^ (-(M : ℝ)) ≤
        (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hkm_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ((k - m : ℤ) : ℝ)])
        (by linarith)
    have hwm_merge : laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s *
        laplacianWeight (ν i) ^ M ≤ laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t := by
      calc laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s * laplacianWeight (ν i) ^ M
          ≤ laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s *
              laplacianWeight (tubeLaplacianEig ν (m, i)) ^ M :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLi_pos.le hLi_le_m M)
              (Real.rpow_nonneg hwm_pos.le s)
        _ = laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hwm_pos, hst]
    have hw_nn : 0 ≤ laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s * laplacianWeight (ν i) ^ M :=
      by positivity
    calc laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
            ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m)‖
        ≤ ((2 : ℝ) ^ |s| * (1 + |((k - m : ℤ) : ℝ)|) ^ |s| *
              laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s) *
            (K * ((1 + B) ^ M * laplacianWeight (ν i) ^ M) *
              (1 + |((k - m : ℤ) : ℝ)|) ^ (-(M : ℝ))) :=
          mul_le_mul hpeetre
            ((hdecay (μ i r) (k - m)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mu hK.le)
                (Real.rpow_nonneg hkm_pos.le _)))
            (norm_nonneg _) (by positivity)
      _ = K * (1 + B) ^ M * (2 : ℝ) ^ |s| *
            ((1 + |((k - m : ℤ) : ℝ)|) ^ |s| * (1 + |((k - m : ℤ) : ℝ)|) ^ (-(M : ℝ))) *
            (laplacianWeight (tubeLaplacianEig ν (m, i)) ^ s * laplacianWeight (ν i) ^ M) := by
          ring
      _ ≤ K * (1 + B) ^ M * (2 : ℝ) ^ (max |s| |t|) *
            (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t := by
          gcongr
  · have hMt : |t| + 2 ≤ (M : ℝ) := by simpa [min_eq_right hts_min] using hM
    have hs_eq : s = t + -(M : ℝ) := by linarith
    have hpeetre := peetre_tube_weight_rpow hν t k m i
    have h2le : (2 : ℝ) ^ |t| ≤ (2 : ℝ) ^ (max |s| |t|) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right _ _)
    have hkm_exp : (1 + |((k - m : ℤ) : ℝ)|) ^ |t| *
        (1 + |((k - m : ℤ) : ℝ)|) ^ (-(M : ℝ)) ≤
        (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hkm_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ((k - m : ℤ) : ℝ)])
        (by linarith)
    have hwk_cancel : laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-(M : ℝ)) *
        laplacianWeight (ν i) ^ M ≤ 1 := by
      rw [Real.rpow_neg hwk_pos.le, Real.rpow_natCast,
        inv_mul_le_iff₀ (pow_pos hwk_pos M), mul_one]
      exact pow_le_pow_left₀ hLi_pos.le hLi_le_k M
    have hw_nn : 0 ≤ laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-(M : ℝ)) *
        laplacianWeight (ν i) ^ M := by positivity
    conv_lhs => rw [hs_eq, Real.rpow_add hwk_pos]
    calc (laplacianWeight (tubeLaplacianEig ν (k, i)) ^ t *
            laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-(M : ℝ))) *
            ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m)‖
        ≤ (((2 : ℝ) ^ |t| * (1 + |((k - m : ℤ) : ℝ)|) ^ |t| *
              laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t) *
            laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-(M : ℝ))) *
            (K * ((1 + B) ^ M * laplacianWeight (ν i) ^ M) *
              (1 + |((k - m : ℤ) : ℝ)|) ^ (-(M : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpeetre (Real.rpow_nonneg hwk_pos.le _))
            ((hdecay (μ i r) (k - m)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mu hK.le)
                (Real.rpow_nonneg hkm_pos.le _)))
            (norm_nonneg _) (by positivity)
      _ = K * (1 + B) ^ M * (2 : ℝ) ^ |t| *
            ((1 + |((k - m : ℤ) : ℝ)|) ^ |t| * (1 + |((k - m : ℤ) : ℝ)|) ^ (-(M : ℝ))) *
            (laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-(M : ℝ)) *
              laplacianWeight (ν i) ^ M) *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t := by ring
      _ ≤ K * (1 + B) ^ M * (2 : ℝ) ^ (max |s| |t|) *
            (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) * 1 *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t := by
          gcongr
      _ = K * (1 + B) ^ M * (2 : ℝ) ^ (max |s| |t|) *
            (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t := by ring

private lemma schur_conv_l2_int {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {s t C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (u : FourierSeq (tubeProductModel models))
    (i : ι) (r c : Fin (models i).dim)
    (hkernel : ∀ k m : ℤ,
      laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
        ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m)‖ ≤
      C₀ * (1 + |((k - m : ℤ) : ℝ)|) ^ (-(2 : ℝ)) *
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t)
    (hu_rc : Summable fun m : ℤ =>
      laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2) :
    Summable (fun k : ℤ =>
      laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
        ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ∧
    (∑' k : ℤ,
      laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
        ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ≤
      (C₀ * ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-(2 : ℝ))) ^ 2 *
        ∑' m : ℤ,
          laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2 := by
  let γ : ℤ → ℝ := fun n => (1 + |(n : ℝ)|) ^ (-(2 : ℝ))
  have hγ_sum : Summable γ := summable_int_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)
  let Lγ : ℝ := ∑' n : ℤ, γ n
  let v : ℤ → ℝ := fun m => laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t * ‖u (m, i) r c‖
  have hv2_eq : ∀ m : ℤ, v m ^ 2 =
      laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2 := fun m => by
    dsimp only [v]
    have hwm := laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i))
    rw [mul_pow, ← Real.rpow_natCast (laplacianWeight _ ^ t) 2, ← Real.rpow_mul hwm.le]
    ring_nf
  have hv_l2 : Summable fun m : ℤ => v m ^ 2 := hu_rc.congr fun m => (hv2_eq m).symm
  let e_km : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun km => (km.2, km.1 - km.2)
      invFun := fun mn => (mn.1 + mn.2, mn.1)
      left_inv := fun km => Prod.ext (by dsimp; omega) rfl
      right_inv := fun mn => Prod.ext rfl (by dsimp; omega) }
  have hprod_mv : Summable fun km : ℤ × ℤ => v km.2 ^ 2 * γ (km.1 - km.2) :=
    e_km.summable_iff.mpr (hv_l2.mul_of_nonneg hγ_sum (fun _ => sq_nonneg _)
      (fun _ => by dsimp [γ]; positivity))
  have htsum_mv : (∑' km : ℤ × ℤ, v km.2 ^ 2 * γ (km.1 - km.2)) =
      (∑' m : ℤ, v m ^ 2) * Lγ := by
    exact (e_km.tsum_eq (fun mn : ℤ × ℤ => v mn.1 ^ 2 * γ mn.2)).trans
      ((hv_l2.mul_of_nonneg hγ_sum (fun _ => sq_nonneg _)
        (fun _ => by dsimp [γ]; positivity)).tsum_prod.trans
        (by simp_rw [tsum_mul_left]; exact tsum_mul_right))
  have hpt_k : ∀ k : ℤ,
      laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
        ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 ≤
      C₀ ^ 2 * Lγ * ∑' m : ℤ, v m ^ 2 * γ (k - m) := by
    intro k
    have hwk := laplacianWeight_pos (tubeLaplacianEig_nonneg hν (k, i))
    have h2s : laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) =
        (laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hwk.le]; ring_nf
    rw [h2s, ← mul_pow, tubeFourierPsi_apply_mk]
    have hM_v : ∀ m : ℤ, v m ≤ Real.sqrt (∑' j : ℤ, v j ^ 2) := fun m => by
      have hvm : 0 ≤ v m := by
        dsimp [v]; exact mul_nonneg (Real.rpow_nonneg
          (laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i))).le _) (norm_nonneg _)
      rw [← Real.sqrt_sq hvm]
      exact Real.sqrt_le_sqrt (hv_l2.le_tsum m fun _ _ => sq_nonneg _)
    have hs_conv : Summable fun m : ℤ =>
        ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m) * u (m, i) r c‖ := by
      have hγ_shift : Summable fun m : ℤ => γ (k - m) :=
        (Equiv.subLeft k).summable_iff.mpr hγ_sum
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (hγ_shift.mul_left (laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-s) * C₀ *
          Real.sqrt (∑' j : ℤ, v j ^ 2)))
      rw [norm_mul]
      have hk_b := hkernel k m
      calc ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m)‖ * ‖u (m, i) r c‖
          = laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-s) *
              (laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
                ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m)‖) * ‖u (m, i) r c‖ := by
            rw [← mul_assoc, ← Real.rpow_add hwk, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-s) *
              (C₀ * γ (k - m) * laplacianWeight (tubeLaplacianEig ν (m, i)) ^ t) *
              ‖u (m, i) r c‖ := by
            gcongr
        _ = laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-s) * C₀ * v m * γ (k - m) := by
            dsimp [v]; ring
        _ ≤ laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (-s) * C₀ *
              Real.sqrt (∑' j : ℤ, v j ^ 2) * γ (k - m) := by
            have : 0 ≤ γ (k - m) := by dsimp [γ]; positivity
            have := hM_v m
            gcongr
    have hγ_shift : Summable fun m : ℤ => γ (k - m) :=
      (Equiv.subLeft k).summable_iff.mpr hγ_sum
    have hγv : Summable fun m : ℤ => γ (k - m) * v m :=
      Summable.of_nonneg_of_le
        (fun m => by
          dsimp [γ, v]
          have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i)); positivity)
        (fun m => mul_le_mul_of_nonneg_left (hM_v m) (by dsimp [γ]; positivity))
        (hγ_shift.mul_right _)
    have h1 : laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
        ‖circleConvSeq (tubePhaseExp a (μ i r)) (fun m => u (m, i) r c) k‖ ≤
        C₀ * ∑' m : ℤ, γ (k - m) * v m := by
      calc laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
              ‖circleConvSeq (tubePhaseExp a (μ i r)) (fun m => u (m, i) r c) k‖
          ≤ laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
              ∑' m : ℤ, ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m) * u (m, i) r c‖ :=
            mul_le_mul_of_nonneg_left
              (by rw [circleConvSeq_def]; exact norm_tsum_le_tsum_norm hs_conv)
              (Real.rpow_nonneg hwk.le s)
        _ = ∑' m : ℤ, laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
              ‖circleFourierCoeff (tubePhaseExp a (μ i r)) (k - m) * u (m, i) r c‖ :=
            tsum_mul_left.symm
        _ ≤ ∑' m : ℤ, C₀ * (γ (k - m) * v m) := by
            refine (hs_conv.mul_left _).tsum_le_tsum (fun m => ?_) (hγv.mul_left C₀)
            rw [norm_mul, ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right (hkernel k m) (norm_nonneg _)).trans_eq
              (by dsimp [v, γ]; ring)
        _ = C₀ * ∑' m : ℤ, γ (k - m) * v m := tsum_mul_left
    have hcs : (∑' m : ℤ, γ (k - m) * v m) ^ 2 ≤ Lγ * ∑' m : ℤ, v m ^ 2 * γ (k - m) := by
      have htsum_γ : (∑' m : ℤ, γ (k - m)) = Lγ := (Equiv.subLeft k).tsum_eq γ
      have hv2γ : Summable fun m : ℤ => v m ^ 2 * γ (k - m) := by
        have hinj : Function.Injective (fun m : ℤ => (k, m)) :=
          fun m₁ m₂ h => (Prod.mk.inj h).2
        exact (hprod_mv.comp_injective hinj).congr fun _ => rfl
      have hprod1 : Summable fun mn : ℤ × ℤ =>
          (γ (k - mn.1) * v mn.1) * (γ (k - mn.2) * v mn.2) :=
        hγv.mul_of_nonneg hγv
          (fun m => by
            dsimp [γ, v]
            have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i)); positivity)
          (fun m => by
            dsimp [γ, v]
            have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i)); positivity)
      have hprod2a : Summable fun mn : ℤ × ℤ => γ (k - mn.1) * (v mn.2 ^ 2 * γ (k - mn.2)) :=
        hγ_shift.mul_of_nonneg hv2γ (fun _ => by dsimp [γ]; positivity)
          (fun _ => mul_nonneg (sq_nonneg _) (by dsimp [γ]; positivity))
      have hprod2b : Summable fun mn : ℤ × ℤ => (v mn.1 ^ 2 * γ (k - mn.1)) * γ (k - mn.2) :=
        hv2γ.mul_of_nonneg hγ_shift
          (fun _ => mul_nonneg (sq_nonneg _) (by dsimp [γ]; positivity))
          (fun _ => by dsimp [γ]; positivity)
      have hlhs_eq : (∑' m : ℤ, γ (k - m) * v m) ^ 2 =
          ∑' mn : ℤ × ℤ, (γ (k - mn.1) * v mn.1) * (γ (k - mn.2) * v mn.2) := by
        rw [sq, ← tsum_mul_right]
        simp_rw [← tsum_mul_left]
        exact hprod1.tsum_prod.symm
      have hrhs_a : (∑' mn : ℤ × ℤ, γ (k - mn.1) * (v mn.2 ^ 2 * γ (k - mn.2))) =
          Lγ * ∑' m : ℤ, v m ^ 2 * γ (k - m) := by
        rw [hprod2a.tsum_prod]; simp_rw [tsum_mul_left]; rw [tsum_mul_right, htsum_γ]
      have hrhs_b : (∑' mn : ℤ × ℤ, (v mn.1 ^ 2 * γ (k - mn.1)) * γ (k - mn.2)) =
          Lγ * ∑' m : ℤ, v m ^ 2 * γ (k - m) := by
        rw [hprod2b.tsum_prod]; simp_rw [tsum_mul_left]; rw [tsum_mul_right, htsum_γ, mul_comm]
      rw [hlhs_eq]
      calc (∑' mn : ℤ × ℤ, (γ (k - mn.1) * v mn.1) * (γ (k - mn.2) * v mn.2))
          ≤ ∑' mn : ℤ × ℤ, (1 / 2 : ℝ) *
              (γ (k - mn.1) * (v mn.2 ^ 2 * γ (k - mn.2)) +
                (v mn.1 ^ 2 * γ (k - mn.1)) * γ (k - mn.2)) := by
            refine hprod1.tsum_le_tsum (fun mn => ?_) ((hprod2a.add hprod2b).mul_left _)
            have hγ1 : 0 ≤ γ (k - mn.1) := by dsimp [γ]; positivity
            have hγ2 : 0 ≤ γ (k - mn.2) := by dsimp [γ]; positivity
            have ham : 2 * (v mn.1 * v mn.2) ≤ v mn.1 ^ 2 + v mn.2 ^ 2 := by
              nlinarith [sq_nonneg (v mn.1 - v mn.2)]
            have := mul_nonneg hγ1 hγ2
            nlinarith
        _ = (1 / 2 : ℝ) * (Lγ * ∑' m : ℤ, v m ^ 2 * γ (k - m) +
              Lγ * ∑' m : ℤ, v m ^ 2 * γ (k - m)) := by
            rw [tsum_mul_left, hprod2a.tsum_add hprod2b, hrhs_a, hrhs_b]
        _ = Lγ * ∑' m : ℤ, v m ^ 2 * γ (k - m) := by ring
    have hsq1 : (laplacianWeight (tubeLaplacianEig ν (k, i)) ^ s *
        ‖circleConvSeq (tubePhaseExp a (μ i r)) (fun m => u (m, i) r c) k‖) ^ 2 ≤
        C₀ ^ 2 * (∑' m : ℤ, γ (k - m) * v m) ^ 2 :=
      (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hwk.le s) (norm_nonneg _)) h1 2).trans_eq
        (mul_pow _ _ _)
    exact hsq1.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg C₀)).trans_eq (by ring))
  have hdom_k : Summable fun k : ℤ => C₀ ^ 2 * Lγ * ∑' m : ℤ, v m ^ 2 * γ (k - m) :=
    hprod_mv.prod.mul_left (C₀ ^ 2 * Lγ)
  have hs_lhs : Summable fun k : ℤ =>
      laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
        ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg
        (Real.rpow_nonneg (laplacianWeight_pos (tubeLaplacianEig_nonneg hν (k, i))).le _)
        (sq_nonneg _))
      hpt_k hdom_k
  refine ⟨hs_lhs, (hs_lhs.tsum_le_tsum hpt_k hdom_k).trans ?_⟩
  rw [tsum_mul_left, ← hprod_mv.tsum_prod, htsum_mv]
  simp_rw [← hv2_eq]
  exact le_of_eq (by dsimp [Lγ, γ]; ring)

/-- Unified Sobolev mapping bound for `\Psi`:
1. `u \in H^{s + M} \implies \Psi u \in H^s` (taking `t = s + M`), and
2. `u \in H^t \implies \Psi u \in H^{t - M}` (taking `s = t - M`). -/
theorem memSobolev_tubeFourierPsi_of_shift {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {s t : ℝ} {M : ℕ} (hst : s + (M : ℝ) = t) (hM : min |s| |t| + 2 ≤ (M : ℝ))
    {u : FourierSeq (tubeProductModel models)} (hu : MemSobolev (tubeLaplacianEig ν) t u) :
    MemSobolev (tubeLaplacianEig ν) s (tubeFourierPsi a μ u) := by
  obtain ⟨B, hB, hμ⟩ := hμ_bound
  obtain ⟨K, hK, hdecay⟩ := circleFourierCoeff_tubePhaseExp_rapid_decay ha ha_per M
  let C₀ : ℝ := K * (1 + B) ^ M * (2 : ℝ) ^ (max |s| |t|)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let Lγ : ℝ := ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-(2 : ℝ))
  rw [memSobolev_def] at hu ⊢
  have hu_swap : Summable fun q : ι × ℤ =>
      ((models q.1).dim : ℝ) *
        laplacianWeight (tubeLaplacianEig ν (q.2, q.1)) ^ (2 * t) * hsNorm (u (q.2, q.1)) ^ 2 :=
    ((Equiv.prodComm ι ℤ).summable_iff.mpr hu).congr fun _ => rfl
  have h_row_u : ∀ i : ι, Summable fun m : ℤ =>
      ((models i).dim : ℝ) *
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * hsNorm (u (m, i)) ^ 2 := fun i => by
    have hinj : Function.Injective (fun m : ℤ => (m, i)) :=
      fun m₁ m₂ h => (Prod.mk.inj h).1
    exact (hu.comp_injective hinj).congr fun _ => rfl
  have hu_rc : ∀ (i : ι) (r c : Fin (models i).dim),
      Summable fun m : ℤ =>
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2 := by
    intro i r c
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg
        (Real.rpow_nonneg (laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i))).le _)
        (sq_nonneg _))
      (fun m => ?_) (h_row_u i)
    have hdim1 : (1 : ℝ) ≤ (models i).dim := by exact_mod_cast (models i).dim_pos
    have hentry := entry_norm_sq_le_hsNorm_sq (u (m, i)) r c
    have hwt : 0 ≤ laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) :=
      Real.rpow_nonneg (laplacianWeight_pos (tubeLaplacianEig_nonneg hν (m, i))).le _
    calc laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2
        ≤ 1 * (laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * hsNorm (u (m, i)) ^ 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hentry hwt
      _ ≤ ((models i).dim : ℝ) *
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * hsNorm (u (m, i)) ^ 2 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hdim1 (mul_nonneg hwt (sq_nonneg _))
  have h_irs : ∀ (i : ι) (r c : Fin (models i).dim),
      Summable (fun k : ℤ =>
        laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
          ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ∧
      (∑' k : ℤ,
        laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
          ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2) ≤
        (C₀ * Lγ) ^ 2 *
          ∑' m : ℤ,
            laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2 :=
    fun i r c => schur_conv_l2_int hν μ hC₀_pos u i r c
      (kernel_bound_tubeFourierPsi hν hK hB hdecay μ hμ hst hM i r) (hu_rc i r c)
  have h_row_psi : ∀ i : ι,
      Summable (fun k : ℤ => ((models i).dim : ℝ) *
        laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
        hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2) ∧
      (∑' k : ℤ, ((models i).dim : ℝ) *
        laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
        hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2) ≤
      (C₀ * Lγ) ^ 2 * ∑' m : ℤ, ((models i).dim : ℝ) *
        laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * hsNorm (u (m, i)) ^ 2 := by
    intro i
    have hterm_eq : ∀ k : ℤ,
        ((models i).dim : ℝ) * laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
          hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2 =
        ((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
          laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
            ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 := fun k => by
      rw [hsNorm_sq, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    have hterm_u : ∀ m : ℤ,
        ((models i).dim : ℝ) * laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) *
          hsNorm (u (m, i)) ^ 2 =
        ((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
          laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2 := fun m => by
      rw [hsNorm_sq, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    have hs_sum : Summable fun k : ℤ =>
        ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
          laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
            ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 :=
      summable_sum fun r _ => summable_sum fun c _ => (h_irs i r c).1
    have hs_i : Summable fun k : ℤ =>
        ((models i).dim : ℝ) * laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
          hsNorm (tubeFourierPsi a μ u (k, i)) ^ 2 :=
      (hs_sum.mul_left _).congr fun k => (hterm_eq k).symm
    refine ⟨hs_i, ?_⟩
    simp_rw [hterm_eq, hterm_u, tsum_mul_left]
    rw [Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => (h_irs i r c).1,
      Summable.tsum_finsetSum fun r _ => summable_sum fun c _ => hu_rc i r c]
    calc ((models i).dim : ℝ) * ∑ r : Fin (models i).dim,
            ∑' k : ℤ, ∑ c : Fin (models i).dim,
              laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
                ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2
        = ((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
            ∑' k : ℤ, laplacianWeight (tubeLaplacianEig ν (k, i)) ^ (2 * s) *
              ‖tubeFourierPsi a μ u (k, i) r c‖ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun r _ =>
            Summable.tsum_finsetSum fun c _ => (h_irs i r c).1
      _ ≤ ((models i).dim : ℝ) * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
            (C₀ * Lγ) ^ 2 * ∑' m : ℤ,
              laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2 := by
          gcongr with r _ c _; exact (h_irs i r c).2
      _ = (C₀ * Lγ) ^ 2 * (((models i).dim : ℝ) * ∑ r : Fin (models i).dim,
            ∑' m : ℤ, ∑ c : Fin (models i).dim,
              laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2) := by
          have hinner_eq : ∀ r : Fin (models i).dim,
              (∑ c : Fin (models i).dim,
                ∑' m : ℤ, laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) *
                  ‖u (m, i) r c‖ ^ 2) =
              ∑' m : ℤ, ∑ c : Fin (models i).dim,
                laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2 :=
            fun r => (Summable.tsum_finsetSum fun c _ => hu_rc i r c).symm
          have hpull1 :
              (∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
                (C₀ * Lγ) ^ 2 * ∑' m : ℤ,
                  laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) * ‖u (m, i) r c‖ ^ 2) =
              (C₀ * Lγ) ^ 2 * ∑ r : Fin (models i).dim, ∑ c : Fin (models i).dim,
                ∑' m : ℤ, laplacianWeight (tubeLaplacianEig ν (m, i)) ^ (2 * t) *
                  ‖u (m, i) r c‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          rw [hpull1]
          simp_rw [hinner_eq]
          ring
  refine (Equiv.prodComm ι ℤ).summable_iff.mp (Summable.congr ?_ fun _ => rfl)
  change Summable fun q : ι × ℤ => ((models q.1).dim : ℝ) *
    laplacianWeight (tubeLaplacianEig ν (q.2, q.1)) ^ (2 * s) *
    hsNorm (tubeFourierPsi a μ u (q.2, q.1)) ^ 2
  rw [summable_prod_of_nonneg fun q => by
    have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν (q.2, q.1)); positivity]
  refine ⟨fun i => (h_row_psi i).1, Summable.of_nonneg_of_le (fun i => tsum_nonneg fun k => by
      have := laplacianWeight_pos (tubeLaplacianEig_nonneg hν (k, i)); positivity)
    (fun i => (h_row_psi i).2) (hu_swap.prod.mul_left _)⟩

/-- `\Psi` maps `C^\infty(\mathbb{T}^1 \times G)` into `C^\infty(\mathbb{T}^1 \times G)`. -/
theorem memSmooth_tubeFourierPsi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {u : FourierSeq (tubeProductModel models)} (hu : MemSmooth (tubeLaplacianEig ν) u) :
    MemSmooth (tubeLaplacianEig ν) (tubeFourierPsi a μ u) := fun s => by
  let M : ℕ := Nat.ceil |s| + 2
  refine memSobolev_tubeFourierPsi_of_shift hν ha ha_per μ hμ_bound (M := M) rfl ?_ (hu (s + M))
  calc min |s| |s + (M : ℝ)| + 2
      ≤ |s| + 2 := by linarith [min_le_left |s| |s + (M : ℝ)|]
    _ ≤ (Nat.ceil |s| : ℝ) + 2 := by linarith [Nat.le_ceil |s|]
    _ = (M : ℝ) := by dsimp [M]; push_cast; ring

/-- `\Psi^{-1}` maps `C^\infty(\mathbb{T}^1 \times G)` into `C^\infty(\mathbb{T}^1 \times G)`. -/
theorem memSmooth_tubeFourierPsiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {u : FourierSeq (tubeProductModel models)} (hu : MemSmooth (tubeLaplacianEig ν) u) :
    MemSmooth (tubeLaplacianEig ν) (tubeFourierPsiInv a μ u) :=
  memSmooth_tubeFourierPsi hν (contDiff_neg_fn ha) (periodic_neg ha_per) μ hμ_bound hu

/-- `\Psi` maps `\mathcal{D}'(\mathbb{T}^1 \times G)` into `\mathcal{D}'(\mathbb{T}^1 \times G)`.
-/
theorem memDistribution_tubeFourierPsi {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {u : FourierSeq (tubeProductModel models)} (hu : MemDistribution (tubeLaplacianEig ν) u) :
    MemDistribution (tubeLaplacianEig ν) (tubeFourierPsi a μ u) := by
  obtain ⟨t, ht⟩ := hu
  let M : ℕ := Nat.ceil |t| + 2
  refine ⟨t - M, memSobolev_tubeFourierPsi_of_shift hν ha ha_per μ hμ_bound (M := M)
    (sub_add_cancel t M) ?_ ht⟩
  calc min |t - (M : ℝ)| |t| + 2
      ≤ |t| + 2 := by linarith [min_le_right |t - (M : ℝ)| |t|]
    _ ≤ (Nat.ceil |t| : ℝ) + 2 := by linarith [Nat.le_ceil |t|]
    _ = (M : ℝ) := by dsimp [M]; push_cast; ring

/-- `\Psi^{-1}` maps `\mathcal{D}'(\mathbb{T}^1 \times G)` into
`\mathcal{D}'(\mathbb{T}^1 \times G)`. -/
theorem memDistribution_tubeFourierPsiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {u : FourierSeq (tubeProductModel models)} (hu : MemDistribution (tubeLaplacianEig ν) u) :
    MemDistribution (tubeLaplacianEig ν) (tubeFourierPsiInv a μ u) :=
  memDistribution_tubeFourierPsi hν (contDiff_neg_fn ha) (periodic_neg ha_per) μ hμ_bound hu

/-- Exact conjugation identity `\Psi^{-1}(Y(\Psi u)) = Y_0 u` on
`\mathcal{D}'(\mathbb{T}^1 \times G)`.
-/
theorem tubeFourierPsiInv_conj_Y {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {u : FourierSeq (tubeProductModel models)} (hu : MemDistribution (tubeLaplacianEig ν) u) :
    tubeFourierPsiInv a μ (tubeFourierY a μ (tubeFourierPsi a μ u)) =
      multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) u := by
  have ⟨t, ht⟩ := hu
  have hY0u : MemDistribution (tubeLaplacianEig ν)
      (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) u) :=
    ⟨t - 1, (tubeMultiplierY0 hν (tubeCircleMean a) μ hμ_bound).memSobolev_apply
      (tubeLaplacianEig_nonneg hν) (by simpa [add_sub_cancel] using ht)⟩
  rw [tubeFourierY_psi hν ha ha_per μ hu, tubeFourierPsiInv_psi hν ha ha_per μ hY0u]

/-- Conjugated action `Y f = \Psi(Y_0(\Psi^{-1} f))` on `\mathcal{D}'(\mathbb{T}^1 \times G)`. -/
theorem tubeFourierY_eq_psi_Y0_psiInv {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {f : FourierSeq (tubeProductModel models)} (hf : MemDistribution (tubeLaplacianEig ν) f) :
    tubeFourierY a μ f =
      tubeFourierPsi a μ
        (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) (tubeFourierPsiInv a μ f)) := by
  have hinv_dist := memDistribution_tubeFourierPsiInv hν ha ha_per μ hμ_bound hf
  conv_lhs => rw [← tubeFourierPsi_psiInv hν ha ha_per μ hf]
  exact tubeFourierY_psi hν ha ha_per μ hinv_dist

/-- `Y` maps `C^\infty(\mathbb{T}^1 \times G)` into `C^\infty(\mathbb{T}^1 \times G)`. -/
theorem memSmooth_tubeFourierY {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_bound : ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim),
      |μ i r| ≤ B * laplacianWeight (ν i))
    {f : FourierSeq (tubeProductModel models)} (hf : MemSmooth (tubeLaplacianEig ν) f) :
    MemSmooth (tubeLaplacianEig ν) (tubeFourierY a μ f) := by
  rw [tubeFourierY_eq_psi_Y0_psiInv hν ha ha_per μ hμ_bound hf.memDistribution]
  exact memSmooth_tubeFourierPsi hν ha ha_per μ hμ_bound
    ((tubeMultiplierY0 hν (tubeCircleMean a) μ hμ_bound).memSmooth_apply
      (tubeLaplacianEig_nonneg hν) (memSmooth_tubeFourierPsiInv hν ha ha_per μ hμ_bound hf))

end TubeConjugationAlgebra

section CircleParsevalHelpers

/-- Complex Parseval inner product on `L^2(\mathbb{T}^1)`: for `h₁, h₂ ∈ C^∞(\mathbb{T}^1)`,
`\sum_{k \in \mathbb{Z}} \overline{\widehat{h_1}(k)} \widehat{h_2}(k) =`
`\frac{1}{2\pi} \int_0^{2\pi} \overline{h_1(t)} h_2(t)\,dt`. -/
theorem circleFourierCoeff_inner_tsum {h₁ h₂ : ℝ → ℂ}
    (hh₁ : ContDiff ℝ ∞ h₁) (hp₁ : Function.Periodic h₁ (2 * Real.pi))
    (hh₂ : ContDiff ℝ ∞ h₂) (hp₂ : Function.Periodic h₂ (2 * Real.pi)) :
    (Summable fun k : ℤ => star (circleFourierCoeff h₁ k) * circleFourierCoeff h₂ k) ∧
    (∑' k : ℤ, star (circleFourierCoeff h₁ k) * circleFourierCoeff h₂ k) =
      circleFourierCoeff (fun t => star (h₁ t) * h₂ t) 0 := by
  have hs₁ := summable_norm_circleFourierCoeff hh₁ hp₁
  have hs₂ := summable_norm_circleFourierCoeff hh₂ hp₂
  have hs : Summable fun k : ℤ => star (circleFourierCoeff h₁ k) * circleFourierCoeff h₂ k := by
    refine Summable.of_norm ?_
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k : ℤ, ‖circleFourierCoeff h₂ k‖ ≤ B :=
      ⟨∑' m : ℤ, ‖circleFourierCoeff h₂ m‖, fun k => hs₂.le_tsum k fun _ _ => norm_nonneg _⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hs₁.mul_right B)
    rw [norm_mul, Complex.star_def, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
  refine ⟨hs, ?_⟩
  have hstar_cd : ContDiff ℝ ∞ (fun t => star (h₁ t)) := Complex.conjCLE.contDiff.comp hh₁
  have hstar_per : Function.Periodic (fun t => star (h₁ t)) (2 * Real.pi) :=
    fun t => congrArg star (hp₁ t)
  have hconv := circleFourierCoeff_mul_conv hstar_cd hstar_per hh₂ hp₂ 0 0
  simp only [zero_sub, sub_zero, circleFourierCoeff_star] at hconv
  exact hconv

/-- Parseval identity on `L^2(\mathbb{T}^1)` for `h \in C^\infty(\mathbb{T}^1)`. -/
theorem circleFourierCoeff_sq_tsum {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hper : Function.Periodic h (2 * Real.pi)) :
    (Summable fun k : ℤ => ‖circleFourierCoeff h k‖ ^ 2) ∧
    (∑' k : ℤ, ‖circleFourierCoeff h k‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖h t‖ ^ 2 := by
  obtain ⟨_, hconv⟩ := circleFourierCoeff_inner_tsum hh hper hh hper
  have hs1 := summable_norm_circleFourierCoeff hh hper
  have hsq : Summable fun k : ℤ => ‖circleFourierCoeff h k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hs1.le_tsum k fun _ _ => norm_nonneg _) (norm_nonneg _))
      (hs1.mul_left _)
  refine ⟨hsq, ?_⟩
  have hlhs : (∑' n : ℤ, star (circleFourierCoeff h n) * circleFourierCoeff h n) =
      ((∑' n : ℤ, ‖circleFourierCoeff h n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrhs : circleFourierCoeff (fun t => star (h t) * h t) 0 =
      (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖h t‖ ^ 2 : ℝ) : ℂ) := by
    rw [circleFourierCoeff_eq_intervalIntegral]
    simp only [neg_zero, fourier_zero, one_mul]
    have hfn : (fun t : ℝ => star (h t) * h t) = fun t => ((‖h t‖ ^ 2 : ℝ) : ℂ) :=
      funext fun t => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hfn, intervalIntegral.integral_ofReal]
    push_cast; rfl
  rw [hlhs, hrhs] at hconv
  exact Complex.ofReal_injective hconv

theorem fourier_coe_eq_cexp (n : ℤ) (t : ℝ) :
    (fourier n (t : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp [hpi]

theorem contDiff_fourier_coe (n : ℤ) :
    ContDiff ℝ ∞ fun t : ℝ => (fourier n (t : AddCircle (2 * Real.pi)) : ℂ) := by
  simp_rw [fourier_coe_eq_cexp n]
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul contDiff_const).mul Complex.ofRealCLM.contDiff)

theorem periodic_fourier_coe (n : ℤ) :
    Function.Periodic (fun t : ℝ => (fourier n (t : AddCircle (2 * Real.pi)) : ℂ))
      (2 * Real.pi) := fun t => by
  have hadd : ((t + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      (t : AddCircle (2 * Real.pi)) := by simp
  dsimp only
  rw [hadd]

theorem intervalIntegral_fourier_coe_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (fourier m (t : AddCircle (2 * Real.pi)) : ℂ) = 0 := by
  have h0 : circleFourierCoeff (fun _ => (1 : ℂ)) (-m) = 0 := by
    simp only [circleFourierCoeff_const, neg_eq_zero, hm, ↓reduceIte]
  rw [circleFourierCoeff_eq_intervalIntegral] at h0
  simp only [neg_neg, mul_one, mul_eq_zero, inv_eq_zero] at h0
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  exact h0.resolve_left hpi

theorem tubeFourierPsi_singleModeCol_oneDim_ne {G ι : Type*} [Group G] [TopologicalSpace G]
    [DecidableEq ι] {models : ι → TauCeti.IrrepModel ℂ G} (a : ℝ → ℝ)
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) (m₀ : ℤ) (ξ₁ : ι)
    (e : EuclideanSpace ℂ (Fin (tubeProductModel models (m₀, ξ₁)).dim))
    (j : Fin (tubeProductModel models (m₀, ξ₁)).dim)
    {k : ℤ} {ξ : ι} (hξ : ξ ≠ ξ₁) :
    tubeFourierPsi a μ (singleModeCol (m₀, ξ₁) e j) (k, ξ) = 0 := by
  ext r c
  change Fin (models ξ).dim at r c
  change tubeFourierPsi a μ (singleModeCol (m₀, ξ₁) e j) (k, ξ) r c = 0
  rw [tubeFourierPsi_apply_mk]
  have h0 : (fun m : ℤ => singleModeCol (m₀, ξ₁) e j (m, ξ) r c) = fun _ => 0 := funext fun m => by
    rw [singleModeCol_apply_ne (fun h => hξ (Prod.mk.inj h).2)]; rfl
  rw [h0, circleConvSeq_zero_right]

theorem tubeFourierPsi_singleModeCol_oneDim_self {G ι : Type*} [Group G] [TopologicalSpace G]
    [DecidableEq ι] {models : ι → TauCeti.IrrepModel ℂ G} (a : ℝ → ℝ)
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) (m₀ : ℤ) (ξ₁ : ι)
    (e : EuclideanSpace ℂ (Fin (tubeProductModel models (m₀, ξ₁)).dim))
    (j : Fin (tubeProductModel models (m₀, ξ₁)).dim)
    (r0 : Fin (models ξ₁).dim) (he : e r0 = 1)
    (hr0 : (r0 : Fin (tubeProductModel models (m₀, ξ₁)).dim) = j) (k : ℤ) :
    tubeFourierPsi a μ (singleModeCol (m₀, ξ₁) e j) (k, ξ₁) r0 r0 =
      circleFourierCoeff (tubePhaseExp a (μ ξ₁ r0)) (k - m₀) := by
  rw [tubeFourierPsi_apply_mk, circleConvSeq_def]
  have hfn : (fun m : ℤ => circleFourierCoeff (tubePhaseExp a (μ ξ₁ r0)) (k - m) *
      singleModeCol (m₀, ξ₁) e j (m, ξ₁) r0 r0) =
      fun m => if m = m₀ then circleFourierCoeff (tubePhaseExp a (μ ξ₁ r0)) (k - m) else 0 :=
    funext fun m => by
      by_cases hm : m = m₀
      · subst hm
        rw [singleModeCol_apply_self]
        have hej : e j = 1 := hr0 ▸ he
        simp only [Matrix.of_apply, hr0, ↓reduceIte, hej, mul_one]
      · have hne : (m, ξ₁) ≠ (m₀, ξ₁) := fun h => hm (Prod.mk.inj h).1
        rw [singleModeCol_apply_ne hne]
        change circleFourierCoeff (tubePhaseExp a (μ ξ₁ r0)) (k - m) * 0 = _
        simp only [mul_zero, hm, ↓reduceIte]
  rw [hfn, tsum_eq_single m₀ (fun m hm => by simp only [hm, ↓reduceIte])]
  simp only [↓reduceIte]

theorem sobolevInner_singleFreq_oneDim {G ι : Type*} [Group G] [TopologicalSpace G]
    {models : ι → TauCeti.IrrepModel ℂ G} (ν : ι → ℝ) (s : ℝ) (ξ₁ : ι)
    (hd1 : (models ξ₁).dim = 1) (f u : FourierSeq (tubeProductModel models))
    (hu_ne : ∀ (k : ℤ) (ξ : ι), ξ ≠ ξ₁ → u (k, ξ) = 0)
    (hs : Summable fun k : ℤ =>
      ‖(laplacianWeight (tubeLaplacianEig ν (k, ξ₁)) ^ (2 * s) : ℝ) *
        hsInner (f (k, ξ₁)) (u (k, ξ₁))‖) :
    sobolevInner (tubeLaplacianEig ν) s f u =
      ∑' k : ℤ, (laplacianWeight (tubeLaplacianEig ν (k, ξ₁)) ^ (2 * s) : ℝ) *
        (star (f (k, ξ₁) ⟨0, hd1 ▸ zero_lt_one⟩ ⟨0, hd1 ▸ zero_lt_one⟩) *
          u (k, ξ₁) ⟨0, hd1 ▸ zero_lt_one⟩ ⟨0, hd1 ▸ zero_lt_one⟩) := by
  have hzero : ∀ (k : ℤ) (ξ : ι), ξ ≠ ξ₁ → hsInner (f (k, ξ)) (u (k, ξ)) = 0 := by
    intro k ξ hξ
    rw [hu_ne k ξ hξ, hsInner_def]
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
  have hdim_ξ1 : ∀ k : ℤ, ((tubeProductModel models (k, ξ₁)).dim : ℂ) = 1 :=
    fun _ => by exact_mod_cast hd1
  have hswap_norm : Summable fun q : ι × ℤ =>
      ‖((tubeProductModel models (q.2, q.1)).dim : ℂ) *
        (laplacianWeight (tubeLaplacianEig ν (q.2, q.1)) ^ (2 * s) : ℝ) *
        hsInner (f (q.2, q.1)) (u (q.2, q.1))‖ := by
    rw [summable_prod_of_nonneg fun _ => norm_nonneg _]
    refine ⟨fun ξ => ?_, summable_of_ne_finset_zero (s := {ξ₁}) fun ξ hξ => ?_⟩
    · by_cases hξ : ξ = ξ₁
      · subst hξ
        exact hs.congr fun k => by
          dsimp only
          rw [hdim_ξ1 k, one_mul]
      · exact summable_zero.congr fun k => by
          dsimp only
          rw [hzero k ξ hξ, mul_zero, norm_zero]
    · rw [Finset.mem_singleton] at hξ
      have h0 : ∀ y : ℤ,
          ‖((tubeProductModel models (y, ξ)).dim : ℂ) *
            (laplacianWeight (tubeLaplacianEig ν (y, ξ)) ^ (2 * s) : ℝ) *
            hsInner (f (y, ξ)) (u (y, ξ))‖ = 0 := fun y => by
        rw [hzero y ξ hξ, mul_zero, norm_zero]
      simp_rw [h0, tsum_zero]
  have hswap := Summable.of_norm hswap_norm
  rw [sobolevInner_def,
    ← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
      ((tubeProductModel models p).dim : ℂ) *
        (laplacianWeight (tubeLaplacianEig ν p) ^ (2 * s) : ℝ) * hsInner (f p) (u p))]
  change (∑' q : ι × ℤ, ((tubeProductModel models (q.2, q.1)).dim : ℂ) *
      (laplacianWeight (tubeLaplacianEig ν (q.2, q.1)) ^ (2 * s) : ℝ) *
      hsInner (f (q.2, q.1)) (u (q.2, q.1))) = _
  rw [hswap.tsum_prod, tsum_eq_single ξ₁]
  · refine tsum_congr fun k => ?_
    have hd1_k : (tubeProductModel models (k, ξ₁)).dim = 1 := hd1
    have huniv : (Finset.univ : Finset (Fin (tubeProductModel models (k, ξ₁)).dim)) =
        {⟨0, hd1 ▸ zero_lt_one⟩} := by
      ext x
      have hx : (x : ℕ) < 1 := hd1_k ▸ x.isLt
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (Nat.lt_one_iff.mp hx)
    rw [hdim_ξ1 k, one_mul, hsInner_def, huniv, Finset.sum_singleton, Finset.sum_singleton]
  · intro ξ hξ
    have h0 : ∀ k : ℤ,
        ((tubeProductModel models (k, ξ)).dim : ℂ) *
          (laplacianWeight (tubeLaplacianEig ν (k, ξ)) ^ (2 * s) : ℝ) *
          hsInner (f (k, ξ)) (u (k, ξ)) = 0 := fun k => by
      rw [hzero k ξ hξ, mul_zero]
    simp_rw [h0, tsum_zero]

theorem gradientNormSq_singleFreq_oneDim {G ι : Type*} [Group G] [TopologicalSpace G]
    {models : ι → TauCeti.IrrepModel ℂ G} {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (ξ₁ : ι)
    (hd1 : (models ξ₁).dim = 1) (u : FourierSeq (tubeProductModel models))
    (hu_ne : ∀ (k : ℤ) (ξ : ι), ξ ≠ ξ₁ → u (k, ξ) = 0)
    (hs : Summable fun k : ℤ =>
      tubeLaplacianEig ν (k, ξ₁) *
        ‖u (k, ξ₁) ⟨0, hd1 ▸ zero_lt_one⟩ ⟨0, hd1 ▸ zero_lt_one⟩‖ ^ 2) :
    gradientNormSq (tubeLaplacianEig ν) u =
      ∑' k : ℤ, tubeLaplacianEig ν (k, ξ₁) *
        ‖u (k, ξ₁) ⟨0, hd1 ▸ zero_lt_one⟩ ⟨0, hd1 ▸ zero_lt_one⟩‖ ^ 2 := by
  have hhs_ξ1 : ∀ k : ℤ, hsNorm (u (k, ξ₁)) ^ 2 =
      ‖u (k, ξ₁) ⟨0, hd1 ▸ zero_lt_one⟩ ⟨0, hd1 ▸ zero_lt_one⟩‖ ^ 2 := fun k => by
    have hd1_k : (tubeProductModel models (k, ξ₁)).dim = 1 := hd1
    have huniv : (Finset.univ : Finset (Fin (tubeProductModel models (k, ξ₁)).dim)) =
        {⟨0, hd1 ▸ zero_lt_one⟩} := by
      ext x
      have hx : (x : ℕ) < 1 := hd1_k ▸ x.isLt
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (Nat.lt_one_iff.mp hx)
    rw [hsNorm_sq, huniv, Finset.sum_singleton, Finset.sum_singleton]
  have hzero : ∀ (k : ℤ) (ξ : ι), ξ ≠ ξ₁ → hsNorm (u (k, ξ)) ^ 2 = 0 := fun k ξ hξ => by
    rw [hu_ne k ξ hξ, hsNorm_zero, zero_pow two_ne_zero]
  have hdim_ξ1 : ∀ k : ℤ, ((tubeProductModel models (k, ξ₁)).dim : ℝ) = 1 :=
    fun _ => by exact_mod_cast hd1
  have hswap : Summable fun q : ι × ℤ =>
      ((tubeProductModel models (q.2, q.1)).dim : ℝ) *
        tubeLaplacianEig ν (q.2, q.1) * hsNorm (u (q.2, q.1)) ^ 2 := by
    rw [summable_prod_of_nonneg fun q => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (tubeLaplacianEig_nonneg hν (q.2, q.1))) (sq_nonneg _)]
    refine ⟨fun ξ => ?_, summable_of_ne_finset_zero (s := {ξ₁}) fun ξ hξ => ?_⟩
    · by_cases hξ : ξ = ξ₁
      · subst hξ
        exact hs.congr fun k => by
          dsimp only
          rw [hdim_ξ1 k, one_mul, hhs_ξ1 k]
      · exact summable_zero.congr fun k => by dsimp only; rw [hzero k ξ hξ, mul_zero]
    · rw [Finset.mem_singleton] at hξ
      have h0 : ∀ y : ℤ,
          ((tubeProductModel models (y, ξ)).dim : ℝ) *
            tubeLaplacianEig ν (y, ξ) * hsNorm (u (y, ξ)) ^ 2 = 0 := fun y => by
        rw [hzero y ξ hξ, mul_zero]
      simp_rw [h0, tsum_zero]
  rw [gradientNormSq_def,
    ← (Equiv.prodComm ι ℤ).tsum_eq (fun p : ℤ × ι =>
      ((tubeProductModel models p).dim : ℝ) * tubeLaplacianEig ν p * hsNorm (u p) ^ 2)]
  change (∑' q : ι × ℤ, ((tubeProductModel models (q.2, q.1)).dim : ℝ) *
      tubeLaplacianEig ν (q.2, q.1) * hsNorm (u (q.2, q.1)) ^ 2) = _
  rw [hswap.tsum_prod, tsum_eq_single ξ₁]
  · refine tsum_congr fun k => ?_
    rw [hdim_ξ1 k, one_mul, hhs_ξ1 k]
  · intro ξ hξ
    have h0 : ∀ k : ℤ,
        ((tubeProductModel models (k, ξ)).dim : ℝ) *
          tubeLaplacianEig ν (k, ξ) * hsNorm (u (k, ξ)) ^ 2 = 0 := fun k => by
      rw [hzero k ξ hξ, mul_zero]
    simp_rw [h0, tsum_zero]

end CircleParsevalHelpers

end Papers.arxiv_2510_05409
