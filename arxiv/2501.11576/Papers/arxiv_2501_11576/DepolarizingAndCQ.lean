module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Renfeng Peng, Bin Gao, Xin
   Wang, "Riemannian Optimization for Holevo Capacity", arXiv:2501.11576 (v1),
   https://arxiv.org/abs/2501.11576. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11576.PureStateReduction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Holevo Capacity of Depolarizing and Classical-Quantum Channels

Exact analytical evaluations of the Holevo capacity $\chi(\Phi)$ for the benchmark families
studied in Section IV of `arXiv:2501.11576v1`:

1. **$d$-dimensional depolarizing channel (`depolarizingChannel`, `depolarizingCapFormula`)**:
   construction of $\mathcal{D}_\lambda^{(d)}(\rho) = (1 - \lambda)\rho + (\lambda / d) I_d$ as a
   convex combination of the identity channel and the maximally mixed state-replacement channel,
   strict positive definiteness for $\lambda \in (0, 1]$ (`depolarizingChannel_posDef`), exact
   pure-state output entropy (`entropy2_depolarizingChannel_pureState`), and King's formula
   $\chi(\mathcal{D}_\lambda^{(d)}) = \log_2 d + \lambda' \log_2 \lambda'
   + \frac{\lambda(d - 1)}{d} \log_2(\lambda / d)$ where $\lambda' = 1 - \lambda + \lambda / d$
   (`holevoChi_depolarizingChannel`), together with the noiseless ($\lambda = 0$) and completely
   depolarizing ($\lambda = 1$) boundary cases.
2. **Classical-quantum (cq) channels (`cqChannel`, `holevoChi_cqChannel_eq`)**: construction of
   $\Phi(M) = \sum_{x \in \mathcal{X}} M_{xx} \sigma_x$ as a completely positive trace-preserving
   map, reduction of $\chi(\Phi)$ to optimization over classical input probability distributions
   on $\mathcal{X}$, and Holevo's closed-form formula
   $\chi(\Phi) = h_2((1 + |\langle \varphi_0 \mid \varphi_1 \rangle|) / 2)$ for binary-alphabet
   pure-state cq channels (`holevoChi_binaryPureCQChannel`).

## Main declarations

- `Papers.arxiv_2501_11576.depolarizingChannel`,
  `Papers.arxiv_2501_11576.depolarizingChannel_apply`,
  `Papers.arxiv_2501_11576.depolarizingChannel_apply_of_trace_eq_one`,
  `Papers.arxiv_2501_11576.depolarizingChannel_apply_density`,
  `Papers.arxiv_2501_11576.depolarizingChannel_posDef`.
- `Papers.arxiv_2501_11576.depolarizingCapFormula`,
  `Papers.arxiv_2501_11576.depolarizingCapFormula_def`,
  `Papers.arxiv_2501_11576.depolarizingCapFormula_zero`,
  `Papers.arxiv_2501_11576.depolarizingCapFormula_one`,
  `Papers.arxiv_2501_11576.entropy2_depolarizingChannel_pureState`,
  `Papers.arxiv_2501_11576.holevoChi_depolarizingChannel`,
  `Papers.arxiv_2501_11576.holevoChi_depolarizingChannel_zero`,
  `Papers.arxiv_2501_11576.holevoChi_depolarizingChannel_one`.
- `Papers.arxiv_2501_11576.cqChannel`,
  `Papers.arxiv_2501_11576.cqChannel_apply`,
  `Papers.arxiv_2501_11576.cqChannel_stdBasis_diag`,
  `Papers.arxiv_2501_11576.holevoChi_cqChannel_eq`,
  `Papers.arxiv_2501_11576.entropy2_convex_comb_pureState`,
  `Papers.arxiv_2501_11576.antitoneOn_binEntropy2_Icc_half_one`,
  `Papers.arxiv_2501_11576.holevoChi_binaryPureCQChannel`.

## Source correspondence

- `arxiv_v1.tex` (`arXiv:2501.11576v1`), Section IV:
  - Depolarizing channel $\mathcal{D}_\lambda^{(d)}$ and King's formula (Eq. (9),
    lines 287–292): `depolarizingChannel`, `depolarizingCapFormula`,
    `holevoChi_depolarizingChannel`.
  - Classical-quantum channels and binary pure-state Holevo capacity formula
    $h_2((1 + \epsilon) / 2)$ (lines 319–322): `cqChannel`, `holevoChi_cqChannel_eq`,
    `holevoChi_binaryPureCQChannel`.

-/

public section

namespace Papers.arxiv_2501_11576

noncomputable section

open Matrix QuantumInformation
open scoped CStarAlgebra ComplexOrder InnerProductSpace MatrixOrder

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma isDensityMatrix_sum_smul {ι n : Type*} [Fintype ι] [Fintype n]
    {p : ι → ℝ} {ρ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hρ : ∀ i, CStarMatrix.IsDensityMatrix (ρ i)) :
    CStarMatrix.IsDensityMatrix (∑ i, p i • ρ i) := by
  rw [CStarMatrix.isDensityMatrix_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ CStarMatrix.nonneg_iff_posSemidef.mpr
    ((hρ i).posSemidef.smul (hp i)), ?_⟩
  rw [CStarMatrix.trace_sum]
  simp only [CStarMatrix.trace_smul, fun i ↦ (hρ i).trace_eq_one, Complex.real_smul, mul_one,
    ← Complex.ofReal_sum, hp₁, Complex.ofReal_one]

private lemma map_real_smul {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (r : ℝ) (x : CStarMatrix n n ℂ) :
    Φ (r • x) = r • Φ x := by
  rw [← algebraMap_smul ℂ r x, map_smul, algebraMap_smul]

private lemma toDensityMatrix_eq_pureState {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    ψ.toDensityMatrix = CStarMatrix.pureState (WithLp.ofLp ψ.1) :=
  PureStateSphere.toDensityMatrix_def ψ

private lemma basis_val_eq {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    (PureStateSphere.basis n i).1 = EuclideanSpace.single i 1 :=
  PureStateSphere.basis_val n i

/-! ### 1. $d$-Dimensional Depolarizing Channel and King's Formula (`Eq:holevocap_depo`) -/

section DepolarizingChannel

/-- The $d$-dimensional depolarizing channel
$\mathcal{D}_\lambda^{(d)}(\rho) = (1 - \lambda)\rho + \lambda \mathbb{I}_d / d$
for noise parameter $\lambda \in [0, 1]$ on a nonempty finite-dimensional system `n`. -/
def depolarizingChannel (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) : QuantumChannel n n :=
  ⟨CompletelyPositiveMap.addCP
    (CompletelyPositiveMap.smulNonneg (1 - lam) (sub_nonneg.mpr hlam1)
      (QuantumChannel.id n).toCP)
    (CompletelyPositiveMap.smulNonneg lam hlam0
      (QuantumChannel.replace ((Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ))
        CStarMatrix.isDensityMatrix_inv_card_smul_one).toCP),
   fun X ↦ by
     change CStarMatrix.trace (((1 - lam : ℝ) : ℂ) • X +
       ((lam : ℝ) : ℂ) • (CStarMatrix.trace X •
         ((Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)))) = CStarMatrix.trace X
     have hcard : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
     simp only [CStarMatrix.trace_add, CStarMatrix.trace_smul, CStarMatrix.trace_one,
       Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
       Complex.ofReal_natCast, smul_eq_mul]
     calc (1 - (lam : ℂ)) * CStarMatrix.trace X +
             (lam : ℂ) * (CStarMatrix.trace X *
               ((Fintype.card n : ℂ)⁻¹ * (Fintype.card n : ℂ)))
         = (1 - (lam : ℂ)) * CStarMatrix.trace X + (lam : ℂ) * (CStarMatrix.trace X * 1) := by
           rw [inv_mul_cancel₀ hcard]
       _ = CStarMatrix.trace X := by ring⟩

/-- Pointwise evaluation of `depolarizingChannel` on an arbitrary matrix `X`. -/
@[simp, grind =] theorem depolarizingChannel_apply (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (X : CStarMatrix n n ℂ) :
    depolarizingChannel n lam hlam0 hlam1 X =
      ((1 - lam : ℝ) : ℂ) • X +
        ((lam : ℝ) : ℂ) • (CStarMatrix.trace X •
          ((Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ))) := by rfl

/-- On any matrix `X` of trace `1`, the depolarizing channel acts by
$\mathcal{D}_\lambda^{(d)}(X) = (1 - \lambda) X + (\lambda / d) I_d$. -/
theorem depolarizingChannel_apply_of_trace_eq_one (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {X : CStarMatrix n n ℂ}
    (htr : CStarMatrix.trace X = 1) :
    depolarizingChannel n lam hlam0 hlam1 X =
      ((1 - lam : ℝ) : ℂ) • X +
        ((lam / (Fintype.card n : ℝ) : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ) := by
  rw [depolarizingChannel_apply, htr, one_smul]
  ext i j
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_inv, CStarMatrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, div_eq_mul_inv]
    ring
  · simp [hij]

/-- On any density matrix $\rho$,
$\mathcal{D}_\lambda^{(d)}(\rho) = (1 - \lambda)\rho + (\lambda / d) I_d$. -/
theorem depolarizingChannel_apply_density (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {ρ : CStarMatrix n n ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    depolarizingChannel n lam hlam0 hlam1 ρ =
      ((1 - lam : ℝ) : ℂ) • ρ +
        ((lam / (Fintype.card n : ℝ) : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ) :=
  depolarizingChannel_apply_of_trace_eq_one n lam hlam0 hlam1 hρ.trace_eq_one

private lemma posSemidef_add_posDef {n : Type*} {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine ⟨hA.1.add hB.1, fun x hx ↦ ?_⟩
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A + B) i j * xj) =
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) +
          (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * B i j * xj) := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
  rw [hsum]
  exact add_pos_of_nonneg_of_pos (hA.2 x) (hB.2 hx)

/-- For $\lambda \in (0, 1]$, the depolarizing channel maps every density matrix $\rho$ to a
strictly positive definite output state. -/
theorem depolarizingChannel_posDef (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {ρ : CStarMatrix n n ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (CStarMatrix.ofMatrix.symm (depolarizingChannel n lam hlam0.le hlam1 ρ)).PosDef := by
  have heq :
      CStarMatrix.ofMatrix.symm (depolarizingChannel n lam hlam0.le hlam1 ρ) =
        (1 - lam) • CStarMatrix.ofMatrix.symm ρ +
          (lam / (Fintype.card n : ℝ)) • (1 : Matrix n n ℂ) := by
    rw [depolarizingChannel_apply_density n lam hlam0.le hlam1 hρ]
    ext i j
    simp [CStarMatrix.ofMatrix_symm_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, CStarMatrix.one_apply, Matrix.one_apply]
  rw [heq]
  exact posSemidef_add_posDef (hρ.posSemidef.smul (sub_nonneg.mpr hlam1))
    (Matrix.PosDef.one.smul (div_pos hlam0 (Nat.cast_pos.mpr Fintype.card_pos)))

/-- King's analytical formula (`Eq:holevocap_depo`) for the Holevo capacity of the $d$-dimensional
depolarizing channel:
$\chi(\mathcal{D}_\lambda^{(d)}) = \log_2 d + \lambda' \log_2 \lambda' +
\frac{\lambda(d - 1)}{d} \log_2(\lambda / d)$, where $\lambda' = 1 - \lambda + \lambda / d$. -/
def depolarizingCapFormula (d : ℕ) (lam : ℝ) : ℝ :=
  Real.logb 2 d +
    (-Real.negMulLog (1 - lam + lam / d) - Real.negMulLog (lam / d) * (d - 1)) / Real.log 2

/-- Definitional unfolding of `depolarizingCapFormula`. -/
theorem depolarizingCapFormula_def (d : ℕ) (lam : ℝ) :
    depolarizingCapFormula d lam =
      Real.logb 2 d +
        (-Real.negMulLog (1 - lam + lam / d) - Real.negMulLog (lam / d) * (d - 1)) /
          Real.log 2 := by rfl

/-- At $\lambda = 0$ (noiseless channel), `depolarizingCapFormula d 0` equals $\log_2 d$. -/
@[simp] theorem depolarizingCapFormula_zero (d : ℕ) :
    depolarizingCapFormula d 0 = Real.logb 2 d := by
  simp [depolarizingCapFormula]

/-- At $\lambda = 1$ (completely depolarizing channel) for $d \ge 1$,
`depolarizingCapFormula d 1` vanishes. -/
@[simp] theorem depolarizingCapFormula_one (d : ℕ) [NeZero d] :
    depolarizingCapFormula d 1 = 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hlog2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  rw [depolarizingCapFormula_def, Real.logb]
  have h1 : 1 - (1 : ℝ) + 1 / (d : ℝ) = 1 / (d : ℝ) := by ring
  rw [h1]
  have hnum :
      -Real.negMulLog (1 / (d : ℝ)) - Real.negMulLog (1 / (d : ℝ)) * ((d : ℝ) - 1) =
        -Real.log d := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    field_simp [hd]
    ring
  rw [hnum]
  field_simp [hlog2]
  ring

private lemma pureState_hermitian_eigenvalues_zero_or_one {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : PureStateSphere n) :
    ∀ i : n, (ψ.isDensityMatrix_toDensityMatrix.isHermitian.eigenvalues i = 0) ∨
      (ψ.isDensityMatrix_toDensityMatrix.isHermitian.eigenvalues i = 1) := by
  let P : Matrix n n ℂ := CStarMatrix.ofMatrix.symm ψ.toDensityMatrix
  have hP : P.IsHermitian := ψ.isDensityMatrix_toDensityMatrix.isHermitian
  have hv : ∑ k : n, WithLp.ofLp ψ.1 k * star (WithLp.ofLp ψ.1 k) = 1 := by
    have htr := ψ.isDensityMatrix_toDensityMatrix.trace
    rw [toDensityMatrix_eq_pureState] at htr
    simpa [P, Matrix.trace] using htr
  have hP_idem : P * P = P := by
    ext i j
    simp only [P, toDensityMatrix_eq_pureState, Matrix.mul_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.pureState_apply]
    calc ∑ k : n, WithLp.ofLp ψ.1 i * star (WithLp.ofLp ψ.1 k) *
            (WithLp.ofLp ψ.1 k * star (WithLp.ofLp ψ.1 j))
        = WithLp.ofLp ψ.1 i * (∑ k : n, WithLp.ofLp ψ.1 k * star (WithLp.ofLp ψ.1 k)) *
            star (WithLp.ofLp ψ.1 j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = WithLp.ofLp ψ.1 i * 1 * star (WithLp.ofLp ψ.1 j) := by rw [hv]
      _ = WithLp.ofLp ψ.1 i * star (WithLp.ofLp ψ.1 j) := by ring
  intro i
  let u : n → ℂ := ⇑(hP.eigenvectorBasis i)
  have hu_eq : P *ᵥ u = hP.eigenvalues i • u := hP.mulVec_eigenvectorBasis i
  have hu2 : P *ᵥ (P *ᵥ u) = P *ᵥ u := by rw [Matrix.mulVec_mulVec, hP_idem]
  rw [hu_eq, Matrix.mulVec_smul, hu_eq, smul_smul] at hu2
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hP.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h0 j
  have hlam : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i :=
    smul_left_injective ℝ hu_ne hu2
  have hfac : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma vonNeumannEntropy_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℝ) :
    (Matrix.diagonal (fun i ↦ (μ i : ℂ))).vonNeumannEntropy = ∑ i, Real.negMulLog (μ i) := by
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (μ i : ℂ))
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · have hji : j ≠ i := Ne.symm hij
      simp [D, hij, hji]
  have heig (i : n) :
      D.toEuclideanLin (EuclideanSpace.single i 1) = (μ i : ℂ) • EuclideanSpace.single i 1 := by
    ext j
    simp only [D, toLpLin_apply, Matrix.mulVec_diagonal, PiLp.ofLp_single, PiLp.smul_apply,
      smul_eq_mul, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hcfc_diag (i : n) : cfc Real.negMulLog D i i = (Real.negMulLog (μ i) : ℂ) := by
    have h1 := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog (heig i)
    have h2 := congrArg (fun v : EuclideanSpace ℂ n ↦ v i) h1
    simpa [toLpLin_apply, Matrix.mulVec_single, PiLp.ofLp_single] using h2
  simp only [Matrix.vonNeumannEntropy_def, Matrix.trace, Matrix.diag_apply, map_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  change (cfc Real.negMulLog D i i).re = Real.negMulLog (μ i)
  rw [hcfc_diag i, Complex.ofReal_re]

/-- Exact base-2 von Neumann entropy of the depolarized output
$\mathcal{D}_\lambda^{(d)}(|\psi\rangle\langle\psi|)$ for any pure state
`ψ : PureStateSphere n`. -/
theorem entropy2_depolarizingChannel_pureState (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ψ : PureStateSphere n) :
    entropy2 (depolarizingChannel n lam hlam0 hlam1 ψ.toDensityMatrix) =
      (Real.negMulLog (1 - lam + lam / (Fintype.card n : ℝ)) +
        Real.negMulLog (lam / (Fintype.card n : ℝ)) * ((Fintype.card n : ℝ) - 1)) /
        Real.log 2 := by
  let d : ℕ := Fintype.card n
  let c : ℝ := lam / (d : ℝ)
  let P : Matrix n n ℂ := CStarMatrix.ofMatrix.symm ψ.toDensityMatrix
  have hP : P.IsHermitian := ψ.isDensityMatrix_toDensityMatrix.isHermitian
  let U : Matrix n n ℂ := (hP.eigenvectorUnitary : Matrix n n ℂ)
  have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hU_mul_star : U * Uᴴ = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
  have hP_spec : P = U * Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hP.spectral_theorem]
    rfl
  let μ : n → ℝ := fun i ↦ (1 - lam) * hP.eigenvalues i + c
  let M : Matrix n n ℂ :=
    CStarMatrix.ofMatrix.symm (depolarizingChannel n lam hlam0 hlam1 ψ.toDensityMatrix)
  have hM_eq : M = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
    have hM0 : M = (1 - lam) • P + c • (1 : Matrix n n ℂ) := by
      dsimp only [M]
      rw [depolarizingChannel_apply_density n lam hlam0 hlam1 ψ.isDensityMatrix_toDensityMatrix]
      ext i j
      simp [P, c, d, CStarMatrix.ofMatrix_symm_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, CStarMatrix.one_apply, Matrix.one_apply]
    have hterm1 :
        (1 - lam) • P =
          U * ((1 - lam) • Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ))) * Uᴴ := by
      conv_lhs => rw [hP_spec]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    have hterm2 :
        c • (1 : Matrix n n ℂ) = U * (c • (1 : Matrix n n ℂ)) * Uᴴ := by
      calc c • (1 : Matrix n n ℂ) = c • (U * Uᴴ) := by rw [hU_mul_star]
        _ = c • (U * (1 : Matrix n n ℂ) * Uᴴ) := by rw [Matrix.mul_one]
        _ = U * (c • (1 : Matrix n n ℂ)) * Uᴴ := by simp only [Matrix.smul_mul, Matrix.mul_smul]
    have hdiag_eq :
        ((1 - lam) • Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) +
          c • (1 : Matrix n n ℂ)) = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [μ, Complex.real_smul]
      · simp [hij]
    calc M = (1 - lam) • P + c • (1 : Matrix n n ℂ) := hM0
      _ = U * ((1 - lam) • Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ))) * Uᴴ +
            U * (c • (1 : Matrix n n ℂ)) * Uᴴ := by conv_lhs => rw [hterm1, hterm2]
      _ = (U * ((1 - lam) • Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ))) +
            U * (c • (1 : Matrix n n ℂ))) * Uᴴ := by rw [← Matrix.add_mul]
      _ = U * (((1 - lam) • Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ))) +
            c • (1 : Matrix n n ℂ)) * Uᴴ := by rw [← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by rw [hdiag_eq]
  have hM_ent : M.vonNeumannEntropy = ∑ i : n, Real.negMulLog (μ i) := by
    rw [hM_eq, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hU_unit,
      vonNeumannEntropy_diagonal_ofReal μ]
  let s1 : Finset n := Finset.univ.filter (fun i : n ↦ hP.eigenvalues i = 1)
  let s0 : Finset n := Finset.univ.filter (fun i : n ↦ hP.eigenvalues i = 0)
  have heig01 := pureState_hermitian_eigenvalues_zero_or_one ψ
  have hs0_eq : s0 = Finset.univ \ s1 := by
    ext i
    simp only [s0, s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    rcases heig01 i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum_eig : ∑ i : n, hP.eigenvalues i = 1 := by
    have htr := hP.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one] at htr
    rw [ψ.isDensityMatrix_toDensityMatrix.trace] at htr
    have htr_re := congrArg RCLike.re htr
    simpa using htr_re.symm
  have hs1_card : s1.card = 1 := by
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ s1) (f := hP.eigenvalues)).symm
    rw [← hs0_eq] at hsplit
    have hsum1 : ∑ i ∈ s1, hP.eigenvalues i = (s1.card : ℝ) := by
      have hcongr : ∑ i ∈ s1, hP.eigenvalues i = ∑ _ ∈ s1, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum0 : ∑ i ∈ s0, hP.eigenvalues i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [hsum_eig, hsum1, hsum0, zero_add] at hsplit
    simpa using hsplit.symm
  have hs0_card : s0.card = d - 1 := by
    rw [hs0_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hs1_card]
  have hsum_negMulLog :
      ∑ i : n, Real.negMulLog (μ i) =
        Real.negMulLog (1 - lam + c) + Real.negMulLog c * ((d : ℝ) - 1) := by
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ s1)
      (f := fun i ↦ Real.negMulLog (μ i))).symm
    rw [← hs0_eq] at hsplit
    have h1 : ∑ i ∈ s1, Real.negMulLog (μ i) = Real.negMulLog (1 - lam + c) := by
      have hcongr :
          ∑ i ∈ s1, Real.negMulLog (μ i) = ∑ _ ∈ s1, Real.negMulLog (1 - lam + c) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hei : hP.eigenvalues i = 1 := (Finset.mem_filter.mp hi).2
        simp [μ, hei]
      rw [hcongr, Finset.sum_const, hs1_card, one_smul]
    have h0 : ∑ i ∈ s0, Real.negMulLog (μ i) = Real.negMulLog c * ((d : ℝ) - 1) := by
      have hcongr : ∑ i ∈ s0, Real.negMulLog (μ i) = ∑ _ ∈ s0, Real.negMulLog c := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hei : hP.eigenvalues i = 0 := (Finset.mem_filter.mp hi).2
        simp [μ, hei]
      have hd1 : 1 ≤ d := Fintype.card_pos
      rw [hcongr, Finset.sum_const, hs0_card, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one,
        mul_comm]
    rw [h1, h0, add_comm] at hsplit
    exact hsplit
  rw [entropy2_def]
  change M.vonNeumannEntropy / Real.log 2 = _
  rw [hM_ent, hsum_negMulLog]

/-- **King's formula (`Eq:holevocap_depo`)**: the Holevo capacity of the $d$-dimensional
depolarizing channel $\mathcal{D}_\lambda^{(d)}$ equals
$\log_2 d + \lambda' \log_2 \lambda' + \frac{\lambda(d - 1)}{d} \log_2(\lambda / d)$,
where $\lambda' = 1 - \lambda + \lambda / d$. -/
theorem holevoChi_depolarizingChannel (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    holevoChi (depolarizingChannel n lam hlam0 hlam1) =
      depolarizingCapFormula (Fintype.card n) lam := by
  let Φ := depolarizingChannel n lam hlam0 hlam1
  let d : ℕ := Fintype.card n
  let hPure : ℝ :=
    (Real.negMulLog (1 - lam + lam / (d : ℝ)) +
      Real.negMulLog (lam / (d : ℝ)) * ((d : ℝ) - 1)) / Real.log 2
  have h_upper : holevoChi Φ ≤ depolarizingCapFormula d lam := by
    rw [holevoChi_def]
    refine csSup_le ?_ ?_
    · obtain ⟨i₀⟩ := ‹Nonempty n›
      exact ⟨_, 1, fun _ ↦ 1, fun _ ↦ (PureStateSphere.basis n i₀).toDensityMatrix,
        fun _ ↦ zero_le_one, by simp,
        fun _ ↦ (PureStateSphere.basis n i₀).isDensityMatrix_toDensityMatrix, rfl⟩
    · rintro _ ⟨M, p, ρ, hp0, hp1, hρ, rfl⟩
      obtain ⟨L, q, ψ, hq0, hq1, hpure⟩ := exists_pure_ensemble_ge Φ hp0 hp1 hρ
      have havg_dens : CStarMatrix.IsDensityMatrix (∑ j, q j • Φ ((ψ j).toDensityMatrix)) :=
        isDensityMatrix_sum_smul hq0 hq1 fun j ↦
          Φ.map_isDensityMatrix (ψ j).isDensityMatrix_toDensityMatrix
      have havg_le : entropy2 (∑ j, q j • Φ ((ψ j).toDensityMatrix)) ≤ Real.logb 2 d :=
        entropy2_le_logb_card havg_dens
      have hcond_eq : ∑ j, q j * entropy2 (Φ ((ψ j).toDensityMatrix)) = hPure := by
        have hterm (j : Fin L) : entropy2 (Φ ((ψ j).toDensityMatrix)) = hPure :=
          entropy2_depolarizingChannel_pureState n lam hlam0 hlam1 (ψ j)
        simp_rw [hterm, ← Finset.sum_mul, hq1, one_mul]
      have hsub :
          holevoChiEnsemble Φ q (fun j ↦ (ψ j).toDensityMatrix) ≤
            depolarizingCapFormula d lam := by
        rw [holevoChiEnsemble_def, hcond_eq, depolarizingCapFormula_def]
        dsimp only [hPure]
        have hdiff :
            Real.logb 2 d -
                (Real.negMulLog (1 - lam + lam / (d : ℝ)) +
                  Real.negMulLog (lam / (d : ℝ)) * ((d : ℝ) - 1)) / Real.log 2 =
              Real.logb 2 d +
                (-Real.negMulLog (1 - lam + lam / (d : ℝ)) -
                  Real.negMulLog (lam / (d : ℝ)) * ((d : ℝ) - 1)) / Real.log 2 := by
          ring
        linarith
      exact hpure.trans hsub
  have h_lower : depolarizingCapFormula d lam ≤ holevoChi Φ := by
    let pUnif : n → ℝ := fun _ ↦ (d : ℝ)⁻¹
    let ρBasis : n → CStarMatrix n n ℂ := fun i ↦ (PureStateSphere.basis n i).toDensityMatrix
    have hp0 : ∀ i, 0 ≤ pUnif i := fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d)
    have hp1 : ∑ i : n, pUnif i = 1 := by
      have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [pUnif, d, hd]
    have hρ : ∀ i, CStarMatrix.IsDensityMatrix (ρBasis i) :=
      fun i ↦ (PureStateSphere.basis n i).isDensityMatrix_toDensityMatrix
    have hsum_basis : ∑ i : n, ρBasis i = (1 : CStarMatrix n n ℂ) := by
      ext a b
      simp only [ρBasis, toDensityMatrix_eq_pureState, basis_val_eq,
        CStarMatrix.sum_apply, CStarMatrix.pureState_apply, PiLp.ofLp_single,
        CStarMatrix.one_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [hia]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hia : a = i
        · subst hia; simp [hab]
        · simp [hia]
    have havg_in : ∑ i : n, pUnif i • ρBasis i = (d : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ) := by
      simp_rw [pUnif, ← Finset.smul_sum, hsum_basis]
    have havg_out : ∑ i : n, pUnif i • Φ (ρBasis i) = (d : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ) := by
      have hlin : ∑ i : n, pUnif i • Φ (ρBasis i) = Φ (∑ i : n, pUnif i • ρBasis i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (map_real_smul Φ (pUnif i) (ρBasis i)).symm
      rw [hlin, havg_in]
      dsimp only [Φ]
      rw [depolarizingChannel_apply_density n lam hlam0 hlam1
        CStarMatrix.isDensityMatrix_inv_card_smul_one]
      ext a b
      simp only [d, CStarMatrix.add_apply, CStarMatrix.smul_apply, Complex.real_smul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_inv, CStarMatrix.one_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, mul_one]
        calc (1 - (lam : ℂ)) * (Fintype.card n : ℂ)⁻¹ + (lam : ℂ) / (Fintype.card n : ℂ)
            = ((1 - (lam : ℂ)) + (lam : ℂ)) * (Fintype.card n : ℂ)⁻¹ := by
              rw [div_eq_mul_inv]; ring
          _ = 1 * (Fintype.card n : ℂ)⁻¹ := by ring
          _ = (Fintype.card n : ℂ)⁻¹ := one_mul _
      · simp [hab]
    have havg_ent : entropy2 (∑ i : n, pUnif i • Φ (ρBasis i)) = Real.logb 2 d := by
      rw [havg_out, entropy2_def, Real.logb]
      have hsymm :
          CStarMatrix.ofMatrix.symm ((d : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)) =
            (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
        ext a b
        simp [d, CStarMatrix.ofMatrix_symm_apply, Matrix.smul_apply, Complex.real_smul,
          CStarMatrix.one_apply, Matrix.one_apply]
      rw [hsymm, Matrix.vonNeumannEntropy_inv_card_smul_one]
    have hcond_ent : ∑ i : n, pUnif i * entropy2 (Φ (ρBasis i)) = hPure := by
      have hterm (i : n) : entropy2 (Φ (ρBasis i)) = hPure :=
        entropy2_depolarizingChannel_pureState n lam hlam0 hlam1 (PureStateSphere.basis n i)
      simp_rw [hterm, ← Finset.sum_mul, hp1, one_mul]
    have heval : holevoChiEnsemble Φ pUnif ρBasis = depolarizingCapFormula d lam := by
      rw [holevoChiEnsemble_def, havg_ent, hcond_ent, depolarizingCapFormula_def]
      dsimp only [hPure]
      ring
    exact heval ▸ holevoChiEnsemble_le_holevoChi Φ hp0 hp1 hρ
  exact le_antisymm h_upper h_lower

/-- The noiseless depolarizing channel ($\lambda = 0$) achieves the maximal Holevo capacity
$\log_2(\mathrm{card}\, n)$. -/
theorem holevoChi_depolarizingChannel_zero (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    holevoChi (depolarizingChannel n 0 le_rfl zero_le_one) = Real.logb 2 (Fintype.card n) := by
  rw [holevoChi_depolarizingChannel, depolarizingCapFormula_zero]

/-- The completely depolarizing channel ($\lambda = 1$) has zero Holevo capacity. -/
theorem holevoChi_depolarizingChannel_one (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    holevoChi (depolarizingChannel n 1 zero_le_one le_rfl) = 0 := by
  rw [holevoChi_depolarizingChannel, depolarizingCapFormula_one]

end DepolarizingChannel

/-! ### 2. Classical-Quantum (cq) Channels and Binary Pure-State Capacity -/

section ClassicalQuantumChannel

/-- The completely positive rank-one measurement-and-preparation map
$M \mapsto M_{xx} \sigma$ for a fixed classical symbol `x : X` and density matrix `σ`. -/
def cqSymbolCP {X k : Type*} [Fintype X] [Fintype k]
    (σ : CStarMatrix k k ℂ) (hσ : CStarMatrix.IsDensityMatrix σ) (x : X) :
    CStarMatrix X X ℂ →CP CStarMatrix k k ℂ where
  toFun M := M x x • σ
  map_add' M N := by simp [add_smul]
  map_smul' c M := by simp [smul_smul]
  map_cstarMatrix_nonneg' l M hM := by
    classical
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
    let K : k → CStarMatrix k X ℂ := fun b ↦
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if j = x then (star R) i b else 0)
    have hkraus (A : CStarMatrix X X ℂ) :
        A x x • σ = CStarMatrix.schrodingerKrausMap K A := by
      ext i j
      simp only [CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.schrodingerKrausMap_apply,
        CStarMatrix.sum_apply]
      have hterm (b : k) :
          (K b * A * (K b).conjTranspose) i j = A x x * ((star R) i b * R b j) := by
        have hL (m : X) : (K b * A) i m = (star R) i b * A x m := by
          rw [CStarMatrix.mul_apply, Finset.sum_eq_single x]
          · simp [K]
          · intro r _ hr; simp [K, hr]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        rw [CStarMatrix.mul_apply]
        simp_rw [hL, CStarMatrix.conjTranspose_apply]
        rw [Finset.sum_eq_single x]
        · simp [K, CStarMatrix.star_apply]
          ring
        · intro m _ hm; simp [K, hm]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      simp_rw [hterm, ← Finset.mul_sum]
      rw [show (∑ b : k, (star R) i b * R b j) = (star R * R) i j from rfl, ← hR]
    have hmap : M.map (fun A ↦ A x x • σ) = M.map (CStarMatrix.schrodingerKrausMap K) := by
      ext p q i j
      exact congrArg (fun Z : CStarMatrix k k ℂ ↦ Z i j) (hkraus (M p q))
    change 0 ≤ M.map (fun A ↦ A x x • σ)
    rw [hmap]
    exact (CStarMatrix.schrodingerKrausMap K).map_cstarMatrix_nonneg' l M hM

/-- A classical-quantum (cq) channel $\Phi(M) = \sum_{x \in \mathcal{X}} M_{xx} \sigma_x$
mapping diagonal entries of an input state on `X` to a family of output density matrices
`σ : X → CStarMatrix k k ℂ`. -/
def cqChannel {X k : Type*} [Fintype X] [Fintype k]
    (σ : X → CStarMatrix k k ℂ) (hσ : ∀ x, CStarMatrix.IsDensityMatrix (σ x)) :
    QuantumChannel X k :=
  ⟨CompletelyPositiveMap.sumCP (A := CStarMatrix X X ℂ) (B := CStarMatrix k k ℂ)
    Finset.univ (fun x ↦ cqSymbolCP (σ x) (hσ x) x),
   fun M ↦ by
     change CStarMatrix.trace
       (CompletelyPositiveMap.sumCP (A := CStarMatrix X X ℂ) (B := CStarMatrix k k ℂ)
         Finset.univ (fun x ↦ cqSymbolCP (σ x) (hσ x) x) M) = CStarMatrix.trace M
     rw [CompletelyPositiveMap.sumCP_apply]
     change CStarMatrix.trace (∑ x : X, M x x • σ x) = CStarMatrix.trace M
     simp only [CStarMatrix.trace_sum, CStarMatrix.trace_smul, fun x ↦ (hσ x).trace_eq_one,
       smul_eq_mul, mul_one]
     rfl⟩

/-- Pointwise evaluation of `cqChannel` as $\Phi(M) = \sum_{x \in \mathcal{X}} M_{xx} \sigma_x$. -/
@[simp, grind =] theorem cqChannel_apply {X k : Type*} [Fintype X] [Fintype k]
    (σ : X → CStarMatrix k k ℂ) (hσ : ∀ x, CStarMatrix.IsDensityMatrix (σ x))
    (M : CStarMatrix X X ℂ) :
    cqChannel σ hσ M = ∑ x : X, M x x • σ x := by
  change CompletelyPositiveMap.sumCP (A := CStarMatrix X X ℂ) (B := CStarMatrix k k ℂ)
    Finset.univ (fun x ↦ cqSymbolCP (σ x) (hσ x) x) M = _
  rw [CompletelyPositiveMap.sumCP_apply]
  rfl

/-- Evaluating `cqChannel σ hσ` on the classical basis state $|x\rangle\langle x|$ yields
$\sigma_x$. -/
theorem cqChannel_stdBasis_diag {X k : Type*} [Fintype X] [DecidableEq X] [Fintype k]
    (σ : X → CStarMatrix k k ℂ) (hσ : ∀ x, CStarMatrix.IsDensityMatrix (σ x)) (x : X) :
    cqChannel σ hσ (CStarMatrix.stdBasis x x) = σ x := by
  rw [cqChannel_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hxy : x ≠ y := hyx.symm
    simp [hxy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- **Holevo capacity of a classical-quantum channel**: $\chi(\Phi)$ equals the supremum over
classical probability distributions $p$ on $\mathcal{X}$ of
$H(\sum_x p_x \sigma_x) - \sum_x p_x H(\sigma_x)$. -/
theorem holevoChi_cqChannel_eq {X k : Type*} [Fintype X] [Fintype k]
    [DecidableEq k] (σ : X → CStarMatrix k k ℂ)
    (hσ : ∀ x, CStarMatrix.IsDensityMatrix (σ x)) :
    holevoChi (cqChannel σ hσ) =
      sSup { v : ℝ | ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
        v = entropy2 (∑ x, p x • σ x) - ∑ x, p x * entropy2 (σ x) } := by
  classical
  let S : Set ℝ := { v : ℝ | ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    v = entropy2 (∑ x, p x • σ x) - ∑ x, p x * entropy2 (σ x) }
  have hS_bdd : BddAbove S := by
    refine ⟨Real.logb 2 (Fintype.card k), ?_⟩
    rintro v ⟨p, hp0, hp1, rfl⟩
    have havg := isDensityMatrix_sum_smul hp0 hp1 hσ
    have hsum : 0 ≤ ∑ x, p x * entropy2 (σ x) :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp0 x) (entropy2_nonneg (hσ x))
    linarith [entropy2_le_logb_card havg]
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · have hemp : S = ∅ := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p _ hp1 _
      simp at hp1
    have hchi0 : holevoChi (cqChannel σ hσ) = 0 := by
      have hset : { x : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → CStarMatrix X X ℂ),
          (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
          (∀ i, CStarMatrix.IsDensityMatrix (ρ i)) ∧
          x = holevoChiEnsemble (cqChannel σ hσ) p ρ } = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro m p ρ _ hp1 hρ _
        rcases m with _ | m
        · simp at hp1
        · exact isEmptyElim (CStarMatrix.IsDensityMatrix.nonempty (hρ 0)).some
      rw [holevoChi_def, hset, Real.sSup_empty]
    rw [hchi0]
    change 0 = sSup S
    rw [hemp, Real.sSup_empty]
  · refine le_antisymm ?_ ?_
    · rw [holevoChi_def]
      refine csSup_le ?_ ?_
      · obtain ⟨x₀⟩ := hNonempty
        exact ⟨_, 1, fun _ ↦ 1, fun _ ↦ CStarMatrix.stdBasis x₀ x₀,
          fun _ ↦ zero_le_one, by simp,
          fun _ ↦ CStarMatrix.isDensityMatrix_pure_stdBasis x₀, rfl⟩
      · rintro _ ⟨M, q, ρ, hq0, hq1, hρ, rfl⟩
        let w : Fin M → X → ℝ := fun i x ↦ RCLike.re ((ρ i) x x)
        have hw_coe (i : Fin M) (x : X) : ((w i x : ℝ) : ℂ) = (ρ i) x x := by
          have hdiag : (0 : ℂ) ≤ (ρ i) x x := (hρ i).posSemidef.diag_nonneg
          rw [Complex.nonneg_iff] at hdiag
          exact Complex.ext rfl (by simpa using hdiag.2)
        have hw0 (i : Fin M) (x : X) : 0 ≤ w i x := by
          have hdiag : (0 : ℂ) ≤ (ρ i) x x := (hρ i).posSemidef.diag_nonneg
          rw [Complex.nonneg_iff] at hdiag
          exact hdiag.1
        have hw1 (i : Fin M) : ∑ x : X, w i x = 1 := by
          have htr := congrArg RCLike.re (hρ i).trace_eq_one
          simpa [w, CStarMatrix.trace_def, Matrix.trace] using htr
        have hmap (i : Fin M) : cqChannel σ hσ (ρ i) = ∑ x : X, w i x • σ x := by
          rw [cqChannel_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← hw_coe i x]
          rfl
        let p : X → ℝ := fun x ↦ ∑ i : Fin M, q i * w i x
        have hp0 : ∀ x, 0 ≤ p x := fun x ↦
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq0 i) (hw0 i x)
        have hp1 : ∑ x : X, p x = 1 := by
          dsimp only [p]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hw1, mul_one, hq1]
        have havg_eq : ∑ i : Fin M, q i • cqChannel σ hσ (ρ i) = ∑ x : X, p x • σ x := by
          simp_rw [hmap, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [p, Finset.sum_smul]
        have hcond_le :
            ∑ x : X, p x * entropy2 (σ x) ≤ ∑ i : Fin M, q i * entropy2 (cqChannel σ hσ (ρ i)) := by
          dsimp only [p]
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.mul_sum, hmap i]
          exact mul_le_mul_of_nonneg_left
            (sum_mul_entropy2_le Finset.univ (fun x _ ↦ hw0 i x) (hw1 i) (fun x _ ↦ hσ x))
            (hq0 i)
        have hle_val :
            holevoChiEnsemble (cqChannel σ hσ) q ρ ≤
              entropy2 (∑ x, p x • σ x) - ∑ x, p x * entropy2 (σ x) := by
          rw [holevoChiEnsemble_def, havg_eq]
          linarith
        exact hle_val.trans (le_csSup hS_bdd ⟨p, hp0, hp1, rfl⟩)
    · refine csSup_le ?_ ?_
      · obtain ⟨x₀⟩ := hNonempty
        exact ⟨_, fun x ↦ if x = x₀ then 1 else 0,
          fun x ↦ by dsimp only; split_ifs <;> norm_num, by simp, rfl⟩
      · rintro _ ⟨p, hp0, hp1, rfl⟩
        have heval :
            holevoChiEnsemble (cqChannel σ hσ) p (fun x ↦ CStarMatrix.stdBasis x x) =
              entropy2 (∑ x, p x • σ x) - ∑ x, p x * entropy2 (σ x) := by
          simp [holevoChiEnsemble_def]
        rw [← heval]
        exact holevoChiEnsemble_le_holevoChi (cqChannel σ hσ) hp0 hp1
          fun x ↦ CStarMatrix.isDensityMatrix_pure_stdBasis x

/-- Antitonicity of the base-2 binary entropy $h_2$ on $[1/2, 1]$. -/
theorem antitoneOn_binEntropy2_Icc_half_one :
    AntitoneOn binEntropy2 (Set.Icc (1 / 2 : ℝ) 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (show (1 / 2 : ℝ) ≤ b from hb.1) with hhalf | hgt
  · have ha_eq : a = 1 / 2 := le_antisymm (hab.trans hhalf.symm.le) ha.1
    rw [ha_eq, ← hhalf]
  · have hden : 0 < b - 1 / 2 := sub_pos.mpr hgt
    let t : ℝ := (a - 1 / 2) / (b - 1 / 2)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hab _)
    have hcomb : (1 - t) • (1 / 2 : ℝ) + t • b = a := by
      dsimp only [t]
      simp only [smul_eq_mul]
      have h1 :
          (1 - (a - 1 / 2) / (b - 1 / 2)) * (1 / 2) + (a - 1 / 2) / (b - 1 / 2) * b =
            1 / 2 + ((a - 1 / 2) / (b - 1 / 2)) * (b - 1 / 2) := by ring
      rw [h1, div_mul_cancel₀ _ hden.ne']
      ring
    have hconc := concaveOn_binEntropy2.2 (x := 1 / 2) (y := b) ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hb.1], hb.2⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hcomb, binEntropy2_half] at hconc
    simp only [smul_eq_mul] at hconc
    have hle1 : binEntropy2 b ≤ 1 := binEntropy2_le_one (by linarith [hb.1]) hb.2
    nlinarith

private lemma pureStateSphere_sum_mul_star {k : Type*} [Fintype k] (ψ : PureStateSphere k) :
    ∑ i : k, WithLp.ofLp ψ.1 i * star (WithLp.ofLp ψ.1 i) = 1 := by
  have htr := ψ.isDensityMatrix_toDensityMatrix.trace
  rw [toDensityMatrix_eq_pureState] at htr
  simpa [Matrix.trace] using htr

private lemma pureStateSphere_inner_eq_sum {k : Type*} [Fintype k]
    (φ₀ φ₁ : PureStateSphere k) :
    ∑ i : k, star (WithLp.ofLp φ₀.1 i) * WithLp.ofLp φ₁.1 i = ⟪φ₀.1, φ₁.1⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- Base-2 von Neumann entropy of a binary convex combination $p |\varphi_0\rangle\langle\varphi_0|
+ (1 - p) |\varphi_1\rangle\langle\varphi_1|$ of two pure states in terms of their overlap
$\epsilon = |\langle \varphi_0 \mid \varphi_1 \rangle|$. -/
theorem entropy2_convex_comb_pureState {k : Type*} [Fintype k] [DecidableEq k]
    (φ₀ φ₁ : PureStateSphere k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    entropy2 (p • φ₀.toDensityMatrix + (1 - p) • φ₁.toDensityMatrix) =
      binEntropy2 ((1 + Real.sqrt
        (1 - 4 * p * (1 - p) * (1 - ‖⟪φ₀.1, φ₁.1⟫_ℂ‖ ^ 2))) / 2) := by
  let ε : ℝ := ‖⟪φ₀.1, φ₁.1⟫_ℂ‖
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hε1 : ε ≤ 1 := by
    calc ε ≤ ‖φ₀.1‖ * ‖φ₁.1‖ := norm_inner_le_norm φ₀.1 φ₁.1
      _ = 1 := by simp
  let D : ℝ := 1 - 4 * p * (1 - p) * (1 - ε ^ 2)
  have hD0 : 0 ≤ D := by
    dsimp only [D]
    have h1 : 0 ≤ (2 * p - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * p * (1 - p) := by nlinarith
    have h3 : 0 ≤ 1 - ε ^ 2 := by nlinarith
    have h4 : 1 - ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  let r : ℝ := Real.sqrt D
  have hr_sq : r ^ 2 = D := Real.sq_sqrt hD0
  let v₀ : k → ℂ := WithLp.ofLp φ₀.1
  let v₁ : k → ℂ := WithLp.ofLp φ₁.1
  have hv₀ : ∑ i : k, star (v₀ i) * v₀ i = 1 := by
    simp_rw [mul_comm (star (v₀ _))]
    exact pureStateSphere_sum_mul_star φ₀
  have hv₁ : ∑ i : k, star (v₁ i) * v₁ i = 1 := by
    simp_rw [mul_comm (star (v₁ _))]
    exact pureStateSphere_sum_mul_star φ₁
  have hv₀₁ : ∑ i : k, star (v₀ i) * v₁ i = ⟪φ₀.1, φ₁.1⟫_ℂ :=
    pureStateSphere_inner_eq_sum φ₀ φ₁
  let A : Matrix k (Fin 2) ℂ := Matrix.of fun i j ↦
    if j = 0 then (Real.sqrt p : ℂ) * v₀ i else (Real.sqrt (1 - p) : ℂ) * v₁ i
  let M : Matrix k k ℂ :=
    CStarMatrix.ofMatrix.symm (p • φ₀.toDensityMatrix + (1 - p) • φ₁.toDensityMatrix)
  have hM_eq : M = A * Aᴴ := by
    ext i j
    simp only [M, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
      toDensityMatrix_eq_pureState, CStarMatrix.pureState_apply, Complex.real_smul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, A, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, RCLike.star_def]
    have hsp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hp0
    have hsq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
    calc (p : ℂ) * (v₀ i * (starRingEnd ℂ) (v₀ j)) +
            ((1 - p : ℝ) : ℂ) * (v₁ i * (starRingEnd ℂ) (v₁ j))
        = (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) * (v₀ i * (starRingEnd ℂ) (v₀ j)) +
            (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) *
              (v₁ i * (starRingEnd ℂ) (v₁ j)) := by
          rw [hsp, hsq]
      _ = (Real.sqrt p : ℂ) * v₀ i * (starRingEnd ℂ) ((Real.sqrt p : ℂ) * v₀ j) +
            (Real.sqrt (1 - p) : ℂ) * v₁ i *
              (starRingEnd ℂ) ((Real.sqrt (1 - p) : ℂ) * v₁ j) := by
          simp only [map_mul, Complex.conj_ofReal]
          ring
  let G : Matrix (Fin 2) (Fin 2) ℂ := Aᴴ * A
  have hM_ent : M.vonNeumannEntropy = G.vonNeumannEntropy := by
    have hA_herm : (A * Aᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
    have hG_herm : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
    rw [hM_eq, hA_herm.vonNeumannEntropy_eq_sum_negMulLog,
      hG_herm.vonNeumannEntropy_eq_sum_negMulLog]
    let suppA := Finset.univ.filter (fun i : k ↦ hA_herm.eigenvalues i ≠ 0)
    let suppG := Finset.univ.filter (fun j : Fin 2 ↦ hG_herm.eigenvalues j ≠ 0)
    have hsum_A :
        ∑ i : k, Real.negMulLog (hA_herm.eigenvalues i) =
          ((Finset.univ.val.map hA_herm.eigenvalues).filter (· ≠ 0) |>.map
            Real.negMulLog).sum := by
      have h1 :
          ∑ i : k, Real.negMulLog (hA_herm.eigenvalues i) =
            ∑ i ∈ suppA, Real.negMulLog (hA_herm.eigenvalues i) :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
          have h0 : hA_herm.eigenvalues i = 0 := by simpa [suppA] using hi
          simp [h0]).symm
      rw [h1, Finset.sum_eq_multiset_sum]
      simp [suppA, Multiset.filter_map, Multiset.map_map]
    have hsum_G :
        ∑ j : Fin 2, Real.negMulLog (hG_herm.eigenvalues j) =
          ((Finset.univ.val.map hG_herm.eigenvalues).filter (· ≠ 0) |>.map
            Real.negMulLog).sum := by
      have h1 :
          ∑ j : Fin 2, Real.negMulLog (hG_herm.eigenvalues j) =
            ∑ j ∈ suppG, Real.negMulLog (hG_herm.eigenvalues j) :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
          have h0 : hG_herm.eigenvalues j = 0 := by simpa [suppG] using hj
          simp [h0]).symm
      rw [h1, Finset.sum_eq_multiset_sum]
      simp [suppG, Multiset.filter_map, Multiset.map_map]
    rw [hsum_A, hsum_G, ← Matrix.filter_map_eigenvalues_conjTranspose_mul_self A]
  have hG00 : G 0 0 = (p : ℂ) := by
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply,
      ↓reduceIte, star_mul, RCLike.star_def, Complex.conj_ofReal]
    have hsp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hp0
    calc ∑ x : k, star (v₀ x) * (Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ) * v₀ x)
        = (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) * ∑ x : k, star (v₀ x) * v₀ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (p : ℂ) * 1 := by rw [hsp, hv₀]
      _ = (p : ℂ) := mul_one _
  have hG11 : G 1 1 = ((1 - p : ℝ) : ℂ) := by
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply,
      one_ne_zero, ↓reduceIte, star_mul, RCLike.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
    calc ∑ x : k, star (v₁ x) * (Real.sqrt (1 - p) : ℂ) * ((Real.sqrt (1 - p) : ℂ) * v₁ x)
        = (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) * ∑ x : k, star (v₁ x) * v₁ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ((1 - p : ℝ) : ℂ) * 1 := by rw [hsq, hv₁]
      _ = ((1 - p : ℝ) : ℂ) := mul_one _
  have hG01 : G 0 1 =
      (Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * ⟪φ₀.1, φ₁.1⟫_ℂ := by
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, star_mul, RCLike.star_def, Complex.conj_ofReal]
    calc ∑ x : k, star (v₀ x) * (Real.sqrt p : ℂ) * ((Real.sqrt (1 - p) : ℂ) * v₁ x)
        = (Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * ∑ x : k, star (v₀ x) * v₁ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * ⟪φ₀.1, φ₁.1⟫_ℂ := by rw [hv₀₁]
  have hG_herm : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hG10 : G 1 0 = star (G 0 1) := by
    have h := congrFun (congrFun hG_herm.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  let lam0 : ℝ := hG_herm.eigenvalues 0
  let lam1 : ℝ := hG_herm.eigenvalues 1
  have hsum_lam : lam0 + lam1 = 1 := by
    have htr := hG_herm.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, hG00, hG11] at htr
    have htr_re := congrArg RCLike.re htr
    simpa [lam0, lam1] using htr_re.symm
  have hsum_sq : lam0 ^ 2 + lam1 ^ 2 = 1 - 2 * p * (1 - p) * (1 - ε ^ 2) := by
    have htr := hG_herm.trace_pow_eq_sum_eigenvalues_pow 2
    simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply,
      hG00, hG11, hG10] at htr
    have h01_mul :
        G 0 1 * star (G 0 1) = ((p * (1 - p) * ε ^ 2 : ℝ) : ℂ) := by
      rw [hG01]
      have hsp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hp0
      have hsq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
      have hinner : ⟪φ₀.1, φ₁.1⟫_ℂ * star ⟪φ₀.1, φ₁.1⟫_ℂ = ((ε ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * ⟪φ₀.1, φ₁.1⟫_ℂ *
              star ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * ⟪φ₀.1, φ₁.1⟫_ℂ)
          = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
              ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
              (⟪φ₀.1, φ₁.1⟫_ℂ * star ⟪φ₀.1, φ₁.1⟫_ℂ) := by
            simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
            ring
        _ = (p : ℂ) * ((1 - p : ℝ) : ℂ) * ((ε ^ 2 : ℝ) : ℂ) := by rw [hsp, hsq, hinner]
        _ = ((p * (1 - p) * ε ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [mul_comm (star (G 0 1)) (G 0 1), h01_mul] at htr
    have htr_re :
        p * p + p * (1 - p) * ε ^ 2 + (p * (1 - p) * ε ^ 2 + (1 - p) * (1 - p)) =
          lam0 * lam0 + lam1 * lam1 := by
      norm_cast at htr
      exact Complex.ofReal_injective htr
    linarith
  let mu0 : ℝ := (1 + r) / 2
  let mu1 : ℝ := (1 - r) / 2
  have hsum_mu : mu0 + mu1 = 1 := by dsimp only [mu0, mu1]; ring
  have hsq_mu : mu0 ^ 2 + mu1 ^ 2 = 1 - 2 * p * (1 - p) * (1 - ε ^ 2) := by
    dsimp only [mu0, mu1]
    have h1 : ((1 + r) / 2) ^ 2 + ((1 - r) / 2) ^ 2 = (1 + r ^ 2) / 2 := by ring
    rw [h1, hr_sq]
    dsimp only [D]
    ring
  have hsq1 : (lam0 + lam1) ^ 2 = 1 := by rw [hsum_lam]; norm_num
  have hsq2 : (mu0 + mu1) ^ 2 = 1 := by rw [hsum_mu]; norm_num
  have hprod_eq : lam0 * lam1 = mu0 * mu1 := by linarith
  have hmu_lam : mu0 + mu1 = lam0 + lam1 := hsum_mu.trans hsum_lam.symm
  have hfac : (lam0 - mu0) * (lam0 - mu1) = 0 := by
    calc (lam0 - mu0) * (lam0 - mu1)
        = lam0 ^ 2 - (mu0 + mu1) * lam0 + mu0 * mu1 := by ring
      _ = lam0 ^ 2 - (lam0 + lam1) * lam0 + lam0 * lam1 := by rw [hmu_lam, hprod_eq]
      _ = 0 := by ring
  have hG_ent : G.vonNeumannEntropy = Real.negMulLog mu0 + Real.negMulLog mu1 := by
    rw [hG_herm.vonNeumannEntropy_eq_sum_negMulLog, Fin.sum_univ_two]
    change Real.negMulLog lam0 + Real.negMulLog lam1 = _
    rcases mul_eq_zero.mp hfac with h0 | h1
    · have hlam0 : lam0 = mu0 := sub_eq_zero.mp h0
      have hlam1 : lam1 = mu1 := by linarith
      rw [hlam0, hlam1]
    · have hlam0 : lam0 = mu1 := sub_eq_zero.mp h1
      have hlam1 : lam1 = mu0 := by linarith
      rw [hlam0, hlam1, add_comm]
  have h1sub : 1 - (1 + r) / 2 = mu1 := by dsimp only [mu1]; ring
  rw [entropy2_def]
  change M.vonNeumannEntropy / Real.log 2 = _
  rw [hM_ent, hG_ent, binEntropy2_def, h1sub]

/-- **Holevo's binary pure-state cq capacity formula**: for a classical-quantum channel on a
binary alphabet `Fin 2` with pure output states $\sigma_0 = |\varphi_0\rangle\langle\varphi_0|$
and $\sigma_1 = |\varphi_1\rangle\langle\varphi_1|$, the Holevo capacity equals
$h_2((1 + |\langle \varphi_0 \mid \varphi_1 \rangle|) / 2)$. -/
theorem holevoChi_binaryPureCQChannel {k : Type*} [Fintype k] [DecidableEq k]
    (φ₀ φ₁ : PureStateSphere k) (σ : Fin 2 → CStarMatrix k k ℂ)
    (hσ0 : σ 0 = φ₀.toDensityMatrix) (hσ1 : σ 1 = φ₁.toDensityMatrix)
    (hσ : ∀ x, CStarMatrix.IsDensityMatrix (σ x)) :
    holevoChi (cqChannel σ hσ) = binEntropy2 ((1 + ‖⟪φ₀.1, φ₁.1⟫_ℂ‖) / 2) := by
  let ε : ℝ := ‖⟪φ₀.1, φ₁.1⟫_ℂ‖
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hε1 : ε ≤ 1 := by
    calc ε ≤ ‖φ₀.1‖ * ‖φ₁.1‖ := norm_inner_le_norm φ₀.1 φ₁.1
      _ = 1 := by simp
  have hent0 : entropy2 (σ 0) = 0 := by
    rw [hσ0, PureStateSphere.toDensityMatrix_def]
    exact entropy2_pureState (pureStateSphere_sum_mul_star φ₀)
  have hent1 : entropy2 (σ 1) = 0 := by
    rw [hσ1, PureStateSphere.toDensityMatrix_def]
    exact entropy2_pureState (pureStateSphere_sum_mul_star φ₁)
  rw [holevoChi_cqChannel_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact ⟨_, ![1 / 2, 1 / 2], fun i ↦ by fin_cases i <;> norm_num,
        by simp [Fin.sum_univ_two]; norm_num, rfl⟩
    · rintro _ ⟨p, hp0, hp1, rfl⟩
      have hp0_0 : 0 ≤ p 0 := hp0 0
      have hp1_eq : p 1 = 1 - p 0 := by
        rw [Fin.sum_univ_two] at hp1
        linarith
      have hp0_1 : p 0 ≤ 1 := by linarith [hp0 1]
      have hsum_ent : ∑ x : Fin 2, p x * entropy2 (σ x) = 0 := by
        simp [Fin.sum_univ_two, hent0, hent1]
      have hsum_dens :
          ∑ x : Fin 2, p x • σ x =
            p 0 • φ₀.toDensityMatrix + (1 - p 0) • φ₁.toDensityMatrix := by
        rw [Fin.sum_univ_two, hσ0, hσ1, hp1_eq]
      rw [hsum_dens, hsum_ent, sub_zero, entropy2_convex_comb_pureState φ₀ φ₁ hp0_0 hp0_1]
      let D : ℝ := 1 - 4 * p 0 * (1 - p 0) * (1 - ε ^ 2)
      have hD0 : 0 ≤ D := by
        dsimp only [D]
        have h1 : 0 ≤ (2 * p 0 - 1) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 4 * p 0 * (1 - p 0) := by nlinarith
        have h3 : 0 ≤ 1 - ε ^ 2 := by nlinarith
        have h4 : 1 - ε ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hD1 : D ≤ 1 := by
        dsimp only [D]
        have h2 : 0 ≤ 4 * p 0 * (1 - p 0) := by nlinarith
        have h3 : 0 ≤ 1 - ε ^ 2 := by nlinarith
        nlinarith
      have hε_le_D : ε ^ 2 ≤ D := by
        dsimp only [D]
        have h1 : 0 ≤ (2 * p 0 - 1) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ 1 - ε ^ 2 := by nlinarith
        nlinarith
      have hε_le_r : ε ≤ Real.sqrt D := by
        rw [← Real.sqrt_sq hε0]
        exact Real.sqrt_le_sqrt hε_le_D
      have hr_le_1 : Real.sqrt D ≤ 1 := Real.sqrt_le_one.mpr hD1
      exact antitoneOn_binEntropy2_Icc_half_one
        ⟨by linarith, by linarith⟩
        ⟨by linarith [Real.sqrt_nonneg D], by linarith⟩
        (by linarith)
  · refine le_csSup ?_ ?_
    · refine ⟨Real.logb 2 (Fintype.card k), ?_⟩
      rintro _ ⟨p, hp0, hp1, rfl⟩
      have havg := isDensityMatrix_sum_smul hp0 hp1 hσ
      have hsum : 0 ≤ ∑ x, p x * entropy2 (σ x) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp0 x) (entropy2_nonneg (hσ x))
      linarith [entropy2_le_logb_card havg]
    · refine ⟨![1 / 2, 1 / 2], fun i ↦ by fin_cases i <;> norm_num,
        by simp [Fin.sum_univ_two]; norm_num, ?_⟩
      have hsum_ent : ∑ x : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) x * entropy2 (σ x) = 0 := by
        simp [Fin.sum_univ_two, hent0, hent1]
      have hsum_dens :
          ∑ x : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) x • σ x =
            (1 / 2 : ℝ) • φ₀.toDensityMatrix + (1 - 1 / 2 : ℝ) • φ₁.toDensityMatrix := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hσ0, hσ1]
        norm_num
      rw [hsum_dens, hsum_ent, sub_zero,
        entropy2_convex_comb_pureState φ₀ φ₁ (by norm_num) (by norm_num)]
      have hD_half :
          1 - 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - ε ^ 2) = ε ^ 2 := by ring
      rw [hD_half, Real.sqrt_sq hε0]

end ClassicalQuantumChannel

end

end Papers.arxiv_2501_11576
