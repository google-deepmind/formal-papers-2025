module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.ReflectedChristoffel

/-!
# Twisted Spin Connection, Vielbein Formula, and Repaired Dirac Operator

Formalization of the spin-connection, mixed-index vielbein, and twisted Dirac-operator portion of
Section 4.2 of Gaston Nieuviarts, *Emergence of Lorentz symmetry from an almost-commutative
twisted spectral triple* (`arXiv:2502.18105v3`):

1. **Twist-Dirac sign identity (Erratum 2, `L1890` & `L2010`)**:
   - Operator-level and spinor-field-level identities `dirac_twist_sign_repair` and
     `dirac_twist_apply_sign_repair` proving `K (i ∑ μ, γ^μ ∇_μ^S) = +i ∑ μ, (K γ^μ) ∇_μ^S`
     (retaining `+i` because `K` is `ℂ`-linear), together with `neg_dirac_twist_eq_iff_zero`.
2. **Algebraic spin-connection rewrite**:
   - Generator product identity `twistedGamma_prod_eq` (`γ̃^a γ̃^b = g^a g^b γ^a γ_b`),
     pseudo-Riemannian spinor covariant derivative `spinCovDeriv`, twisted spinor covariant
     derivative `twistedSpinCovDeriv`, and equivalence `spinCovDeriv_eq_twistedSpinCovDeriv`.
3. **Reflected coframe, mixed-index Christoffel symbols, and `\label{EqRewritTGamma}`**:
   - Reflected coframe vielbein identity `vielbein_reflected_basis_rel`
     (`dx^{r a} = e^a_μ dx^{r μ} = g^a dx^a`, `L1977` & `L1995`).
   - Mixed-index Christoffel symbols `mixedChristoffel` and
     `mixedChristoffel_reflected_eq_tilde_of_sigField` / `mixedChristoffel_reflected_eq_tilde`
     (`\label{EqRewritTGamma}`, using `partialDeriv_causalSign_eq_zero` to verify `∂_μ g_a = 0`).
4. **Repaired spin-connection decomposition**:
   - Remainder terms `repairedKTerm` (retaining all `∂ r` terms) and `paperKTerm`, unconditional
     decomposition `mixedChristoffel_reflected_eq_repaired_EqDefDir`, locally-constant
     specialization `repairedKTerm_eq_paperKTerm_of_deriv_r_eq_zero`, and full spinor-field
     identity `twistedSpinCovDeriv_eq_repaired_EqDefDir`.

## Main declarations

* `Papers.arxiv_2502_18105.dirac_twist_sign_repair`,
  `Papers.arxiv_2502_18105.dirac_twist_apply_sign_repair`,
  `Papers.arxiv_2502_18105.neg_dirac_twist_eq_iff_zero`
* `Papers.arxiv_2502_18105.twistedGamma_prod_eq`,
  `Papers.arxiv_2502_18105.spinCovDeriv`,
  `Papers.arxiv_2502_18105.twistedSpinCovDeriv`,
  `Papers.arxiv_2502_18105.spinCovDeriv_eq_twistedSpinCovDeriv`
* `Papers.arxiv_2502_18105.mixedChristoffel`,
  `Papers.arxiv_2502_18105.vielbein_reflected_basis_rel`,
  `Papers.arxiv_2502_18105.mixedChristoffel_reflected_eq_tilde_of_sigField`,
  `Papers.arxiv_2502_18105.mixedChristoffel_reflected_eq_tilde`
* `Papers.arxiv_2502_18105.repairedKTerm`,
  `Papers.arxiv_2502_18105.paperKTerm`,
  `Papers.arxiv_2502_18105.mixedChristoffel_reflected_eq_repaired_EqDefDir`,
  `Papers.arxiv_2502_18105.repairedKTerm_eq_paperKTerm_of_deriv_r_eq_zero`,
  `Papers.arxiv_2502_18105.twistedSpinCovDeriv_eq_repaired_EqDefDir`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.4 and §4.2 (`L1890–1902` and
  `L1969–2031`, `L1977`, `L1995`).

## Formalization Notes

* Erratum 2 (`L1890`, `L2010` of `arXiv:2502.18105v3`): starting from `D_K = i γ^μ ∇_μ^S`, the
  `ℂ`-linear product `D = K D_K` equals
  `+i γ̃^μ ∇̃_μ^{R,S}`, not `-i γ̃^μ ∇̃_μ^{R,S}` (`dirac_twist_sign_repair`,
  `neg_dirac_twist_eq_iff_zero`).
* Repaired `\label{EqDefDir}` (`L2013–2015` of `arXiv:2502.18105v3`): `repairedKTerm` retains the
  `∂ r` derivative terms from `repaired_relatChristos`; `∂_μ g_a = 0` holds identically for any
  differentiable `{±1}`-valued sign field by `partialDeriv_causalSign_eq_zero`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2502_18105

/-! ### 1. Twist-Dirac Sign Repair (`L1890`, `L2010`) and `\label{EqParticGamma}` -/

section SpinConnectionAndDirac

/-- Left-multiplying `+i ∑ μ, γ^μ ∇_μ` by a `ℂ`-linear twist operator `K` yields
`+i ∑ μ, (K γ^μ) ∇_μ`. -/
theorem dirac_twist_sign_repair {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℂ S₀]
    (K : S₀ →L[ℂ] S₀) (gammaCoord nablaOp : Fin d → S₀ →L[ℂ] S₀) :
    K * (Complex.I • ∑ mu : Fin d, gammaCoord mu * nablaOp mu) =
      Complex.I • ∑ mu : Fin d, (K * gammaCoord mu) * nablaOp mu := by
  rw [mul_smul_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun mu _ ↦ mul_assoc K (gammaCoord mu) (nablaOp mu)

/-- Pointwise spinor-field action of a `ℂ`-linear twist operator `K` on `i ∑ μ, γ^μ (∇_μ ψ)`:
`K (i ∑ μ, γ^μ (∇_μ ψ)) = +i ∑ μ, (K γ^μ) (∇_μ ψ)`. -/
theorem dirac_twist_apply_sign_repair {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [NormedSpace ℂ S₀] (K : S₀ →L[ℂ] S₀) (gammaCoord : Fin d → S₀ →L[ℂ] S₀)
    (nablaS : ((Fin d → ℝ) → S₀) → (Fin d → ℝ) → Fin d → S₀)
    (ψ : (Fin d → ℝ) → S₀) (x : Fin d → ℝ) :
    K (Complex.I • ∑ mu : Fin d, gammaCoord mu (nablaS ψ x mu)) =
      Complex.I • ∑ mu : Fin d, (K * gammaCoord mu) (nablaS ψ x mu) := by
  rw [map_smul, map_sum]
  rfl

/-- Equality `-i • T = i • T` in a complex normed space holds if and only if `T = 0`. -/
theorem neg_dirac_twist_eq_iff_zero {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℂ S₀]
    (T : S₀) : (-Complex.I) • T = Complex.I • T ↔ T = 0 := by
  constructor
  · intro h
    have h2 : (2 * Complex.I) • T = 0 := by
      have hsub : Complex.I • T - (-Complex.I) • T = 0 := sub_eq_zero.mpr h.symm
      rw [neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul] at hsub
      exact hsub
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · rintro rfl; simp

/-- Twisted generator product identity `(K γ^a) (K γ^b) = (sa * sb) • (γ^a (sb • γ^b))` whenever
`sb² = 1` and `K γ^a K = sa • γ^a`. -/
theorem twistedGamma_prod_eq {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℂ S₀]
    {K : S₀ →L[ℂ] S₀} {gamma : S₀ →L[ℂ] S₀} {gamma' : S₀ →L[ℂ] S₀} {sa sb : ℝ}
    (hsb : sb ^ 2 = 1) (hpar : K * gamma * K = sa • gamma) :
    (K * gamma) * (K * gamma') = (sa * sb) • (gamma * (sb • gamma')) := by
  have h1 : (K * gamma) * (K * gamma') = (K * gamma * K) * gamma' := by simp only [mul_assoc]
  rw [h1, hpar]
  have hsq : sb * sb = 1 := by simpa [sq] using hsb
  change (sa : ℂ) • gamma * gamma' = ((sa * sb : ℝ) : ℂ) • (gamma * ((sb : ℂ) • gamma'))
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul, mul_assoc,
    ← Complex.ofReal_mul, hsq, Complex.ofReal_one, mul_one]

/-- Pseudo-Riemannian spinor covariant derivative
`∇_μ^S ψ = ∂_μ ψ + (1/4) ∑ a b, Γ^b_{μ a} γ^a (sig b • γ^b) ψ`. -/
@[expose] def spinCovDeriv {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℂ S₀]
    (gamma : Fin d → S₀ →L[ℂ] S₀) (sig : Fin d → ℝ) (GammaMixed : Fin d → Fin d → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → S₀) (x : Fin d → ℝ) (mu : Fin d) : S₀ :=
  partialDeriv ψ x mu + (4 : ℂ)⁻¹ • ∑ a : Fin d, ∑ b : Fin d,
    (GammaMixed b mu a : ℂ) • (gamma a * (sig b • gamma b)) (ψ x)

/-- Definitional unfolding of `spinCovDeriv`. -/
theorem spinCovDeriv_def {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℂ S₀]
    (gamma : Fin d → S₀ →L[ℂ] S₀) (sig : Fin d → ℝ) (GammaMixed : Fin d → Fin d → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → S₀) (x : Fin d → ℝ) (mu : Fin d) :
    spinCovDeriv gamma sig GammaMixed ψ x mu =
      partialDeriv ψ x mu + (4 : ℂ)⁻¹ • ∑ a : Fin d, ∑ b : Fin d,
        (GammaMixed b mu a : ℂ) • (gamma a * (sig b • gamma b)) (ψ x) := rfl

/-- Pointwise evaluation of `spinCovDeriv`. -/
@[simp] theorem spinCovDeriv_apply {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [NormedSpace ℂ S₀] (gamma : Fin d → S₀ →L[ℂ] S₀) (sig : Fin d → ℝ)
    (GammaMixed : Fin d → Fin d → Fin d → ℝ) (ψ : (Fin d → ℝ) → S₀) (x : Fin d → ℝ)
    (mu : Fin d) :
    spinCovDeriv gamma sig GammaMixed ψ x mu =
      partialDeriv ψ x mu + (4 : ℂ)⁻¹ • ∑ a : Fin d, ∑ b : Fin d,
        (GammaMixed b mu a : ℂ) • (gamma a * (sig b • gamma b)) (ψ x) := rfl

/-- Twisted spinor covariant derivative
`∇̃_μ^{R,S} ψ = ∂_μ ψ + (1/4) ∑ a b, Γ̃^b_{μ a} (K γ^a) (K γ^b) ψ`. -/
@[expose] def twistedSpinCovDeriv {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [NormedSpace ℂ S₀] (K : S₀ →L[ℂ] S₀) (gamma : Fin d → S₀ →L[ℂ] S₀)
    (GammaTildeMixed : Fin d → Fin d → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → S₀) (x : Fin d → ℝ) (mu : Fin d) : S₀ :=
  partialDeriv ψ x mu + (4 : ℂ)⁻¹ • ∑ a : Fin d, ∑ b : Fin d,
    (GammaTildeMixed b mu a : ℂ) • ((K * gamma a) * (K * gamma b)) (ψ x)

/-- Definitional unfolding of `twistedSpinCovDeriv`. -/
theorem twistedSpinCovDeriv_def {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [NormedSpace ℂ S₀] (K : S₀ →L[ℂ] S₀) (gamma : Fin d → S₀ →L[ℂ] S₀)
    (GammaTildeMixed : Fin d → Fin d → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → S₀) (x : Fin d → ℝ) (mu : Fin d) :
    twistedSpinCovDeriv K gamma GammaTildeMixed ψ x mu =
      partialDeriv ψ x mu + (4 : ℂ)⁻¹ • ∑ a : Fin d, ∑ b : Fin d,
        (GammaTildeMixed b mu a : ℂ) • ((K * gamma a) * (K * gamma b)) (ψ x) := rfl

/-- Pointwise evaluation of `twistedSpinCovDeriv`. -/
@[simp] theorem twistedSpinCovDeriv_apply {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [NormedSpace ℂ S₀] (K : S₀ →L[ℂ] S₀) (gamma : Fin d → S₀ →L[ℂ] S₀)
    (GammaTildeMixed : Fin d → Fin d → Fin d → ℝ)
    (ψ : (Fin d → ℝ) → S₀) (x : Fin d → ℝ) (mu : Fin d) :
    twistedSpinCovDeriv K gamma GammaTildeMixed ψ x mu =
      partialDeriv ψ x mu + (4 : ℂ)⁻¹ • ∑ a : Fin d, ∑ b : Fin d,
        (GammaTildeMixed b mu a : ℂ) • ((K * gamma a) * (K * gamma b)) (ψ x) := rfl

/-- Equivalence of the twisted spinor covariant derivative `∇̃_μ^{R,S}` with `∇_μ^S` when
`Γ̃^b_{μ a} = sig a * sig b * Γ^b_{μ a}` and `(sig a)² = 1`. -/
theorem spinCovDeriv_eq_twistedSpinCovDeriv {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [NormedSpace ℂ S₀] {K : S₀ →L[ℂ] S₀}
    (gamma : Fin d → S₀ →L[ℂ] S₀) (sig : Fin d → ℝ) (hsig : ∀ a, sig a ^ 2 = 1)
    (hpar : ∀ a, K * gamma a * K = sig a • gamma a)
    (GammaMixed GammaTildeMixed : Fin d → Fin d → Fin d → ℝ)
    (htilde : ∀ b mu a, GammaTildeMixed b mu a = sig a * sig b * GammaMixed b mu a)
    (ψ : (Fin d → ℝ) → S₀) (x : Fin d → ℝ) (mu : Fin d) :
    twistedSpinCovDeriv K gamma GammaTildeMixed ψ x mu =
      spinCovDeriv gamma sig GammaMixed ψ x mu := by
  simp only [twistedSpinCovDeriv_apply, spinCovDeriv_apply]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [htilde b mu a, twistedGamma_prod_eq (hsig b) (hpar a), smul_apply,
    ← IsScalarTower.algebraMap_smul ℂ (sig a * sig b), smul_smul]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_mul]
  have ha : sig a * sig a = 1 := by simpa [sq] using hsig a
  have hb : sig b * sig b = 1 := by simpa [sq] using hsig b
  have hsq : sig a * sig b * GammaMixed b mu a * (sig a * sig b) = GammaMixed b mu a := by
    calc sig a * sig b * GammaMixed b mu a * (sig a * sig b)
        = (sig a * sig a) * (sig b * sig b) * GammaMixed b mu a := by ring
      _ = GammaMixed b mu a := by rw [ha, hb, one_mul, one_mul]
  rw [hsq]

/-! ### 2. Mixed-Index Christoffel Symbols -/

/-- Mixed-index Christoffel symbols `Γ^b_{μ a} = e_a^ν Γ^λ_{μ ν} e^b_λ - e_a^ν ∂_μ e^b_ν`. -/
@[expose] def mixedChristoffel {d : ℕ}
    (Gamma : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (b mu a : Fin d) : ℝ :=
  ∑ nu : Fin d, ∑ lam : Fin d, eVec x nu a * Gamma x lam mu nu * eInv x b lam -
    ∑ nu : Fin d, eVec x nu a * partialDeriv (fun y ↦ eInv y b nu) x mu

/-- Definitional unfolding of `mixedChristoffel`. -/
theorem mixedChristoffel_def {d : ℕ}
    (Gamma : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (b mu a : Fin d) :
    mixedChristoffel Gamma eVec eInv x b mu a =
      ∑ nu : Fin d, ∑ lam : Fin d, eVec x nu a * Gamma x lam mu nu * eInv x b lam -
        ∑ nu : Fin d, eVec x nu a * partialDeriv (fun y ↦ eInv y b nu) x mu := rfl

private theorem eInv_mul_r_of_comm {d : ℕ} {r eVec eInv : Matrix (Fin d) (Fin d) ℝ}
    {sig : Fin d → ℝ} (he : eInv * eVec = 1) (hr : r * eVec = eVec * Matrix.diagonal sig) :
    eInv * r = Matrix.diagonal sig * eInv := by
  calc eInv * r = eInv * r * (eVec * eInv) := by rw [mul_eq_one_comm.mp he, Matrix.mul_one]
    _ = (eInv * eVec) * Matrix.diagonal sig * eInv := by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc eInv r eVec, hr]
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal sig * eInv := by rw [he, Matrix.one_mul]

/-- Reflected coframe relation: when `eInv * eVec = 1` and `r * eVec = eVec * diagonal sig`,
expanding `dx^a = ∑ μ, e^a_μ dx^μ` in the reflected coordinate coframe `dx^{r μ}` yields
`∑ μ, e^a_μ dx^{r μ} = sig a • dx^a`, and in the diagonal orthonormal coframe
`reflectedDual (diagonal sig) dxOrtho a = sig a • dxOrtho a`. -/
theorem vielbein_reflected_basis_rel {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r eVec eInv : Matrix (Fin d) (Fin d) ℝ} {sig : Fin d → ℝ}
    (he : eInv * eVec = 1) (hr : r * eVec = eVec * Matrix.diagonal sig)
    (dx dxOrtho : Fin d → V) (a : Fin d) :
    vielbeinVector eInv (reflectedDual r dx) a = sig a • vielbeinVector eInv dx a ∧
      reflectedDual (Matrix.diagonal sig) dxOrtho a = sig a • dxOrtho a := by
  have heInv_r : eInv * r = Matrix.diagonal sig * eInv := eInv_mul_r_of_comm he hr
  constructor
  · simp only [vielbeinVector_apply, reflectedDual_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    rw [← Finset.sum_smul]
    have hentry : (∑ mu : Fin d, eInv a mu * r mu nu) = sig a * eInv a nu := by
      simpa [Matrix.mul_apply, Matrix.diagonal_apply] using congrFun (congrFun heInv_r a) nu
    rw [hentry]
  · simp [reflectedDual_apply, Matrix.diagonal_apply]

private lemma sum_comm_fin {d : ℕ} (f : Fin d → Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, f i j) = ∑ j : Fin d, ∑ i : Fin d, f i j :=
  Finset.sum_comm

private lemma sum_three_swap_23 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
      = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := Finset.sum_comm

private lemma sum_swap_mul_left {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (h : α → β → ℝ) :
    (∑ a : α, f a * ∑ b : β, h a b) = ∑ b : β, ∑ a : α, f a * h a b := by
  calc (∑ a : α, f a * ∑ b : β, h a b)
      = ∑ a : α, ∑ b : β, f a * h a b := Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    _ = ∑ b : β, ∑ a : α, f a * h a b := Finset.sum_comm

private lemma sum_four_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ e : δ, f a b c e) =
      ∑ c : γ, ∑ e : δ, ∑ a : α, ∑ b : β, f a b c e := by
  calc (∑ a : α, ∑ b : β, ∑ c : γ, ∑ e : δ, f a b c e)
      = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ e : δ, f a b c e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, ∑ e : δ, f a b c e := Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ e : δ, ∑ b : β, f a b c e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ e : δ, ∑ a : α, ∑ b : β, f a b c e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Mixed-index spin-connection identity for a differentiable `{±1}`-valued sign field `sigField`:
because `∂_μ (sigField · c) = 0` by `partialDeriv_causalSign_eq_zero`, the mixed-index reflected
Christoffel symbol `Γ^{rb}_{μ ra}` equals `sigField x a * sigField x b * Γ^b_{μ a}`. -/
theorem mixedChristoffel_reflected_eq_tilde_of_sigField {d : ℕ}
    {g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {sigField : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hr_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ r y i j) x)
    (heInv_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ eInv y i j) x)
    (hsig_diff : ∀ c, DifferentiableAt ℝ (fun y ↦ sigField y c) x)
    (hnear_viel : ∀ᶠ y in nhds x,
      eInv y * eVec y = 1 ∧ r y * eVec y = eVec y * Matrix.diagonal (sigField y))
    (hsig : ∀ y c, sigField y c ^ 2 = 1) (b mu a : Fin d) :
    mixedChristoffel (reflectedChristoffel g r) eVec eInv x b mu a =
      sigField x a * sigField x b *
        mixedChristoffel (coordChristoffel g) eVec eInv x b mu a := by
  obtain ⟨hex, hrx⟩ := hnear_viel.self_of_nhds
  have heInv_r_near : ∀ᶠ y in nhds x, eInv y * r y = Matrix.diagonal (sigField y) * eInv y :=
    hnear_viel.mono fun y ⟨hey, hry⟩ ↦ eInv_mul_r_of_comm hey hry
  have heInv_r_x : ∀ alpha,
      (∑ lam : Fin d, eInv x b lam * r x lam alpha) = sigField x b * eInv x b alpha :=
    fun alpha ↦ by
      simpa [Matrix.mul_apply, Matrix.diagonal_apply] using
        congrFun (congrFun (eInv_mul_r_of_comm hex hrx) b) alpha
  have hr_eVec_x : ∀ alpha,
      (∑ nu : Fin d, r x alpha nu * eVec x nu a) = sigField x a * eVec x alpha a :=
    fun alpha ↦ by
      simpa [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm (eVec x alpha a)] using
        congrFun (congrFun hrx alpha) a
  have heq_entry : ∀ nu,
      (fun y ↦ ∑ alpha : Fin d, eInv y b alpha * r y alpha nu) =ᶠ[nhds x]
        fun y ↦ sigField y b * eInv y b nu := fun nu ↦ by
    filter_upwards [heInv_r_near] with y hy
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using congrFun (congrFun hy b) nu
  have hsig_deriv_zero : partialDeriv (fun y ↦ sigField y b) x mu = 0 :=
    partialDeriv_causalSign_eq_zero (hsig_diff b) (fun y ↦ hsig y b) mu
  have hprod_deriv : ∀ nu,
      ∑ alpha : Fin d, partialDeriv (fun y ↦ eInv y b alpha) x mu * r x alpha nu +
        ∑ alpha : Fin d, eInv x b alpha * partialDeriv (fun y ↦ r y alpha nu) x mu =
          sigField x b * partialDeriv (fun y ↦ eInv y b nu) x mu := fun nu ↦ by
    have h1 : partialDeriv (fun y ↦ ∑ alpha : Fin d, eInv y b alpha * r y alpha nu) x mu =
        partialDeriv (fun y ↦ sigField y b * eInv y b nu) x mu := by
      simp only [partialDeriv_def, (heq_entry nu).fderiv_eq]
    have h2 : partialDeriv (fun y ↦ sigField y b * eInv y b nu) x mu =
        sigField x b * partialDeriv (fun y ↦ eInv y b nu) x mu := by
      rw [partialDeriv_mul (hsig_diff b) (heInv_diff b nu) mu, hsig_deriv_zero, zero_mul,
        zero_add]
    rw [h2] at h1
    rw [← h1, partialDeriv_sum Finset.univ (fun alpha y ↦ eInv y b alpha * r y alpha nu)
      (fun alpha _ ↦ (heInv_diff b alpha).mul (hr_diff alpha nu)) mu, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun alpha _ ↦
      (partialDeriv_mul (heInv_diff b alpha) (hr_diff alpha nu) mu).symm
  have hderiv_contract :
      (∑ nu : Fin d, ∑ lam : Fin d, eVec x nu a *
          (∑ alpha : Fin d, r x lam alpha * partialDeriv (fun y ↦ r y alpha nu) x mu) *
            eInv x b lam) =
        ∑ nu : Fin d, eVec x nu a * partialDeriv (fun y ↦ eInv y b nu) x mu -
          sigField x a * sigField x b * ∑ alpha : Fin d, eVec x alpha a *
            partialDeriv (fun y ↦ eInv y b alpha) x mu := by
    have hsb : sigField x b * sigField x b = 1 := by simpa [sq] using hsig x b
    calc _ = sigField x b * ∑ nu : Fin d, eVec x nu a *
            ∑ alpha : Fin d, eInv x b alpha * partialDeriv (fun y ↦ r y alpha nu) x mu := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun nu _ ↦ ?_
          calc _ = ∑ alpha : Fin d, (∑ lam : Fin d, eInv x b lam * r x lam alpha) *
                  (eVec x nu a * partialDeriv (fun y ↦ r y alpha nu) x mu) := by
                simp only [Finset.sum_mul]
                rw [sum_comm_fin]
                exact Finset.sum_congr rfl fun alpha _ ↦ Finset.sum_congr rfl fun lam _ ↦ by ring
            _ = _ := by
                simp only [heInv_r_x]
                exact Finset.sum_congr rfl fun alpha _ ↦ by ring
      _ = sigField x b *
            (sigField x b * ∑ nu : Fin d, eVec x nu a * partialDeriv (fun y ↦ eInv y b nu) x mu -
              sigField x a * ∑ alpha : Fin d, eVec x alpha a *
                partialDeriv (fun y ↦ eInv y b alpha) x mu) := by
          congr 1
          have hsub : ∀ nu,
              (∑ alpha : Fin d, eInv x b alpha * partialDeriv (fun y ↦ r y alpha nu) x mu) =
                sigField x b * partialDeriv (fun y ↦ eInv y b nu) x mu -
                  ∑ alpha : Fin d, partialDeriv (fun y ↦ eInv y b alpha) x mu * r x alpha nu :=
            fun nu ↦ eq_sub_of_add_eq' (hprod_deriv nu)
          simp only [hsub, mul_sub, Finset.sum_sub_distrib]
          congr 1
          · simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun nu _ ↦ by ring
          · rw [sum_swap_mul_left (fun nu ↦ eVec x nu a)]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun alpha _ ↦ ?_
            have hinner : (∑ nu : Fin d, eVec x nu a *
                (partialDeriv (fun y ↦ eInv y b alpha) x mu * r x alpha nu)) =
                partialDeriv (fun y ↦ eInv y b alpha) x mu * (sigField x a * eVec x alpha a) := by
              rw [← hr_eVec_x alpha]
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun nu _ ↦ by ring
            rw [hinner]
            ring
      _ = _ := by
          have hring : ∀ X Y : ℝ,
              sigField x b * (sigField x b * X - sigField x a * Y) =
                (sigField x b * sigField x b) * X - sigField x a * sigField x b * Y :=
            fun _ _ ↦ by ring
          rw [hring, hsb, one_mul]
  have hgamma_contract :
      (∑ nu : Fin d, ∑ lam : Fin d, eVec x nu a *
          (∑ beta : Fin d, ∑ alpha : Fin d,
            r x lam beta * r x alpha nu * coordChristoffel g x beta mu alpha) *
              eInv x b lam) =
        sigField x a * sigField x b * ∑ alpha : Fin d, ∑ beta : Fin d,
          eVec x alpha a * coordChristoffel g x beta mu alpha * eInv x b beta := by
    calc _ = ∑ nu : Fin d, ∑ lam : Fin d, ∑ beta : Fin d, ∑ alpha : Fin d,
            eVec x nu a * (r x lam beta * r x alpha nu * coordChristoffel g x beta mu alpha) *
              eInv x b lam := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ beta : Fin d, ∑ alpha : Fin d, ∑ nu : Fin d, ∑ lam : Fin d,
            eVec x nu a * (r x lam beta * r x alpha nu * coordChristoffel g x beta mu alpha) *
              eInv x b lam := sum_four_swap _
      _ = ∑ alpha : Fin d, ∑ beta : Fin d,
            (sigField x a * eVec x alpha a) * coordChristoffel g x beta mu alpha *
              (sigField x b * eInv x b beta) := by
          rw [sum_comm_fin]
          refine Finset.sum_congr rfl fun alpha _ ↦ Finset.sum_congr rfl fun beta _ ↦ ?_
          rw [← hr_eVec_x alpha, ← heInv_r_x beta, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun nu _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun lam _ ↦ by ring
      _ = _ := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun alpha _ ↦ Finset.sum_congr rfl fun beta _ ↦ by ring
  rw [mixedChristoffel_def, mixedChristoffel_def]
  simp only [reflectedChristoffel_def, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hderiv_contract, hgamma_contract]
  ring

/-- Mixed-index spin-connection relation `Γ^{rb}_{μ ra} = sig a * sig b * Γ^b_{μ a}` from the
vielbein expansion `Γ^{rb}_{μ ra} = e_a^ν Γ^{rλ}_{μ rν} e^b_λ - e_a^ν ∂_μ e^b_ν`. -/
theorem mixedChristoffel_reflected_eq_tilde {d : ℕ}
    {g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {sig : Fin d → ℝ} {x : Fin d → ℝ}
    (hr_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ r y i j) x)
    (heInv_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ eInv y i j) x)
    (hnear_viel : ∀ᶠ y in nhds x,
      eInv y * eVec y = 1 ∧ r y * eVec y = eVec y * Matrix.diagonal sig)
    (hsig : ∀ a, sig a ^ 2 = 1) (b mu a : Fin d) :
    mixedChristoffel (reflectedChristoffel g r) eVec eInv x b mu a =
      sig a * sig b * mixedChristoffel (coordChristoffel g) eVec eInv x b mu a :=
  mixedChristoffel_reflected_eq_tilde_of_sigField (sigField := fun _ ↦ sig)
    hr_diff heInv_diff (fun _ ↦ differentiableAt_const _) hnear_viel (fun _ ↦ hsig) b mu a

/-! ### 3. Repaired Spin-Connection Identity -/

/-- Spin-connection remainder term `K^{rep, b}_{μ a}` retaining all `∂ r` derivative terms. -/
@[expose] def repairedKTerm {d : ℕ}
    (g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (b mu a : Fin d) : ℝ :=
  let g_R : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ g y * r y
  (2 : ℝ)⁻¹ * ∑ kappa : Fin d, (∑ lam : Fin d, eInv x b lam * (g_R x)⁻¹ lam kappa) *
    (∑ nu : Fin d, eVec x nu a *
      (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
        partialDeriv (fun y ↦ g_R y mu kappa) x nu +
        ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha +
        ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha))

/-- Definitional unfolding of `repairedKTerm`. -/
theorem repairedKTerm_def {d : ℕ}
    (g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (b mu a : Fin d) :
    repairedKTerm g r eVec eInv x b mu a =
      (2 : ℝ)⁻¹ * ∑ kappa : Fin d,
        (∑ lam : Fin d, eInv x b lam * (g x * r x)⁻¹ lam kappa) *
          (∑ nu : Fin d, eVec x nu a *
            (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
              partialDeriv (fun y ↦ (g y * r y) mu kappa) x nu +
              ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha +
              ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha)) := rfl

/-- Locally-constant-reflection spin-connection remainder term `K^b_{μ a}` assuming `∂ r = 0` and
constant causal signs. -/
@[expose] def paperKTerm {d : ℕ}
    (g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (sig : Fin d → ℝ) (x : Fin d → ℝ) (b mu a : Fin d) : ℝ :=
  let g_R : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ g y * r y
  sig b * ((2 : ℝ)⁻¹ * ∑ kappa : Fin d, (∑ lam : Fin d, eInv x b lam * (g x)⁻¹ lam kappa) *
    (∑ nu : Fin d, eVec x nu a *
      (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
        partialDeriv (fun y ↦ g_R y mu kappa) x nu)))

/-- Definitional unfolding of `paperKTerm`. -/
theorem paperKTerm_def {d : ℕ}
    (g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (sig : Fin d → ℝ) (x : Fin d → ℝ) (b mu a : Fin d) :
    paperKTerm g r eVec eInv sig x b mu a =
      sig b * ((2 : ℝ)⁻¹ * ∑ kappa : Fin d, (∑ lam : Fin d, eInv x b lam * (g x)⁻¹ lam kappa) *
        (∑ nu : Fin d, eVec x nu a *
          (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
            partialDeriv (fun y ↦ (g y * r y) mu kappa) x nu))) := rfl

/-- Unconditional decomposition `Γ^{rb}_{μ ra} = Γ^b_{R, μ a} + K^{rep, b}_{μ a}` for any
entrywise differentiable `g, r` satisfying `r² = 1`, `gᵀ = g`, `rᵀ g r = g` near `x`, and
`IsUnit (g x)`. -/
theorem mixedChristoffel_reflected_eq_repaired_EqDefDir {d : ℕ}
    {g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {x : Fin d → ℝ}
    (hg_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) x)
    (hr_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ r y i j) x)
    (hnear : ∀ᶠ y in nhds x, r y * r y = 1 ∧ (g y)ᵀ = g y ∧ (r y)ᵀ * g y * r y = g y)
    (hgu : IsUnit (g x)) (b mu a : Fin d) :
    mixedChristoffel (reflectedChristoffel g r) eVec eInv x b mu a =
      mixedChristoffel (coordChristoffel (fun y ↦ g y * r y)) eVec eInv x b mu a +
        repairedKTerm g r eVec eInv x b mu a := by
  let g_R : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ g y * r y
  have hrep := fun lam p q ↦ repaired_relatChristos hg_diff hr_diff hnear hgu lam p q
  rw [mixedChristoffel_def, mixedChristoffel_def, repairedKTerm_def]
  have hsplit :
      (∑ nu : Fin d, ∑ lam : Fin d,
          eVec x nu a * reflectedChristoffel g r x lam mu nu * eInv x b lam) =
        ∑ nu : Fin d, ∑ lam : Fin d,
          eVec x nu a * coordChristoffel g_R x lam mu nu * eInv x b lam +
        ∑ nu : Fin d, ∑ lam : Fin d, ∑ kappa : Fin d,
          eVec x nu a * ((2 : ℝ)⁻¹ * ((g_R x)⁻¹ lam kappa *
            (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
              partialDeriv (fun y ↦ g_R y mu kappa) x nu +
              ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha +
              ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha))) *
            eInv x b lam := by
    dsimp only [g_R]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [hrep lam mu nu, mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hsplit, sum_three_swap_23]
  dsimp only [g_R]
  have hreord :
      (∑ kappa : Fin d, ∑ nu : Fin d, ∑ lam : Fin d,
          eVec x nu a * ((2 : ℝ)⁻¹ * (((g x * r x)⁻¹ lam kappa) *
            (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
              partialDeriv (fun y ↦ (g y * r y) mu kappa) x nu +
              ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha +
              ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha))) *
            eInv x b lam) =
        (2 : ℝ)⁻¹ * ∑ kappa : Fin d,
          (∑ lam : Fin d, eInv x b lam * (g x * r x)⁻¹ lam kappa) *
            (∑ nu : Fin d, eVec x nu a *
              (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
                partialDeriv (fun y ↦ (g y * r y) mu kappa) x nu +
                ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha +
                ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kappa _ ↦ Finset.sum_congr rfl fun nu _ ↦
      Finset.sum_congr rfl fun lam _ ↦ by ring
  rw [hreord]
  ring

/-- When `fderiv ℝ (fun y ↦ r y i j) x = 0` and `g_R⁻¹ = r g⁻¹` with `r e_a = sig a • e_a`,
`repairedKTerm` specializes to `paperKTerm`. -/
theorem repairedKTerm_eq_paperKTerm_of_deriv_r_eq_zero {d : ℕ}
    {g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {sig : Fin d → ℝ} {x : Fin d → ℝ}
    (hr_deriv : ∀ i j, fderiv ℝ (fun y ↦ r y i j) x = 0)
    (hrx : r x * r x = 1) (hgxT : (g x)ᵀ = g x) (hisox : (r x)ᵀ * g x * r x = g x)
    (hgu : IsUnit (g x)) (hex : eInv x * eVec x = 1)
    (hrv : r x * eVec x = eVec x * Matrix.diagonal sig) (b mu a : Fin d) :
    repairedKTerm g r eVec eInv x b mu a = paperKTerm g r eVec eInv sig x b mu a := by
  obtain ⟨_, _, _, hgR_inv, _, _⟩ := reflected_metric_identities hrx hgxT hisox hgu
  have heInv_r : eInv x * r x = Matrix.diagonal sig * eInv x := eInv_mul_r_of_comm hex hrv
  have hzero : ∀ i j dir, partialDeriv (fun y ↦ r y i j) x dir = 0 := fun i j dir ↦ by
    simp only [partialDeriv_def, hr_deriv i j, zero_apply]
  have hinv_entry : ∀ kappa : Fin d,
      (∑ lam : Fin d, eInv x b lam * (g x * r x)⁻¹ lam kappa) =
        sig b * ∑ lam : Fin d, eInv x b lam * (g x)⁻¹ lam kappa := fun kappa ↦ by
    calc _ = (Matrix.diagonal sig * (eInv x * (g x)⁻¹)) b kappa := by
          rw [← Matrix.mul_apply, hgR_inv, ← Matrix.mul_assoc, heInv_r, Matrix.mul_assoc]
      _ = _ := by simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [repairedKTerm_def, paperKTerm_def]
  simp only [hzero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kappa _ ↦ ?_
  rw [hinv_entry kappa]
  ring

/-- Spinor-field decomposition of the twisted spin connection:
`∇̃_μ^{R,S} ψ = ∇_μ^{R,S} ψ + (1/4) ∑ a b, K^{rep, b}_{μ a} (K γ^a) (K γ^b) ψ`. -/
theorem twistedSpinCovDeriv_eq_repaired_EqDefDir {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [NormedSpace ℂ S₀] (K : S₀ →L[ℂ] S₀) (gamma : Fin d → S₀ →L[ℂ] S₀)
    {g r eVec eInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {x : Fin d → ℝ}
    (hg_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) x)
    (hr_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ r y i j) x)
    (hnear : ∀ᶠ y in nhds x, r y * r y = 1 ∧ (g y)ᵀ = g y ∧ (r y)ᵀ * g y * r y = g y)
    (hgu : IsUnit (g x)) (ψ : (Fin d → ℝ) → S₀) (mu : Fin d) :
    twistedSpinCovDeriv K gamma
        (fun b m a ↦ mixedChristoffel (reflectedChristoffel g r) eVec eInv x b m a) ψ x mu =
      twistedSpinCovDeriv K gamma
          (fun b m a ↦ mixedChristoffel (coordChristoffel (fun y ↦ g y * r y)) eVec eInv x b m a)
          ψ x mu +
        (4 : ℂ)⁻¹ • ∑ a : Fin d, ∑ b : Fin d,
          (repairedKTerm g r eVec eInv x b mu a : ℂ) • ((K * gamma a) * (K * gamma b)) (ψ x) := by
  simp only [twistedSpinCovDeriv_apply,
    mixedChristoffel_reflected_eq_repaired_EqDefDir hg_diff hr_diff hnear hgu,
    Complex.ofReal_add, add_smul, Finset.sum_add_distrib, smul_add, add_assoc]

end SpinConnectionAndDirac

end Papers.arxiv_2502_18105
