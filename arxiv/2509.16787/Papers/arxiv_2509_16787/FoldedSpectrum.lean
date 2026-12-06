module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.DiscriminantBounds

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.FieldTheory.KummerExtension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Folded Floquet Spectrum, Perturbation Distance, and Non-Crossing Branches

Section 3 of Rui Han and Moises Gomez Solis, *On the Ballistic Transport for limit-periodic Jacobi
Matrices* (`arXiv:2509.16787v1`), proved under standard Lean axioms:
- The exponential-class perturbation scale $\gamma_{n+1} = e^{-\eta q_n} / q_{n+1}^3$ and the
  telescoping eigenvalue perturbation bound.
- Periodicity and unimodularity of the $q$-step Jacobi transfer matrix $M^{(q)}(z)$, together with
  the $2 \times 2$ $\mathrm{SL}(2, \mathbb{C})$ trace-power product factorization.
- The folded Floquet polynomial and eigenvalue set identities (Theorem 3.2, line 537) relating
  period $\ell q$ to period $q$.
- Injectivity of the folded branches $(\theta + r)/\ell$ on $(0, 1/2)$ and the global non-crossing
  branch theorem equating $\lambda_{\ell q, k}(\theta)$ to a fixed branch
  $\lambda_{q, m}((\theta + r)/\ell)$ uniformly on $[0, 1/2]$.

## Main declarations

- `gammaSeq`, `gammaSeq_def`, `gammaSeq_pos`: exponential-class perturbation scale
  $\gamma_{n+1} = e^{-\eta q_n} / q_{n+1}^3$.
- `abs_floquetEigenvalue_sub_le_of_telescoping`, `eventually_abs_floquetEigenvalue_sub_le_gamma`:
  stepwise and asymptotic $\mathrm{EC}(\eta)$ eigenvalue distance estimates.
- `floquetEigenvalue_folded_prod_eq`, `iUnion_floquetEigenvalue_mul_eq`: folded characteristic
  polynomial factorization and Floquet spectrum set identity (line 537).
- `foldedBranch_injOn_Ioo`, `exists_folded_branch_eq_on_Icc`: injectivity of folded branches on
  $(0, 1/2)$ and global non-crossing branch correspondence on $[0, 1/2]$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 3:
  `gammaSeq`, `abs_floquetEigenvalue_sub_le_of_telescoping`,
  `eventually_abs_floquetEigenvalue_sub_le_gamma` under standard Lean axioms.
- Section 3 (line 537 and non-crossing branch correspondence in Theorem 3.2):
  `floquetEigenvalue_folded_prod_eq`, `iUnion_floquetEigenvalue_mul_eq`, `foldedBranch_injOn_Ioo`,
  `exists_folded_branch_eq_on_Icc` under standard Lean axioms.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open Filter Topology Complex Polynomial
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Exponential-Class Perturbation Scale and Proposition 3.1 -/

/-- Perturbation scale $\gamma_{n+1} = e^{-\eta q_n} / q_{n+1}^3$ for consecutive periodic
approximants in Section 3. -/
@[nolint defsWithUnderscore]
def gammaSeq (η : ℝ) (q : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3

/-- Definitional formula for `gammaSeq`. -/
lemma gammaSeq_def (η : ℝ) (q : ℕ → ℕ) (n : ℕ) :
    gammaSeq η q n = Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 := by rfl

/-- Positivity of `gammaSeq η q n` whenever `0 < q (n + 1)`. -/
lemma gammaSeq_pos (η : ℝ) (q : ℕ → ℕ) (n : ℕ) (hq : 0 < q (n + 1)) :
    0 < gammaSeq η q n := by
  rw [gammaSeq_def]
  have hq_pos : (0 : ℝ) < (q (n + 1) : ℝ) := Nat.cast_pos.mpr hq
  positivity

/-- Stepwise Weyl perturbation bound: viewing a
`q₁`-periodic Jacobi matrix as `q₂`-periodic when `q₁ ∣ q₂`, each ascending `q₂`-Floquet
eigenvalue differs by at most the operator-norm distance `γ`. -/
theorem abs_floquetEigenvalue_sub_le_of_telescoping {q₁ q₂ : ℕ}
    {a₁ b₁ a₂ b₂ : LInftyReal} (hp₁ : isPeriodic q₁ a₁ b₁) (hp₂ : isPeriodic q₂ a₂ b₂)
    (hdvd : q₁ ∣ q₂) {γ : ℝ}
    (hnorm : ‖JacobiOperator.jacobiOperator a₂ b₂ - JacobiOperator.jacobiOperator a₁ b₁‖ ≤ γ)
    (θ : ℝ) (k : Fin q₂) :
    |floquetEigenvalue q₂ a₁ b₁ θ k - floquetEigenvalue q₂ a₂ b₂ θ k| ≤ γ := by
  have hp₁' : isPeriodic q₂ a₁ b₁ := isPeriodic_of_dvd hp₁ hdvd hp₂.1
  calc |floquetEigenvalue q₂ a₁ b₁ θ k - floquetEigenvalue q₂ a₂ b₂ θ k|
      ≤ ‖JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂‖ :=
        abs_floquetEigenvalue_sub_le_jacobi_norm hp₂.1 hp₁' hp₂ θ k
    _ = ‖JacobiOperator.jacobiOperator a₂ b₂ - JacobiOperator.jacobiOperator a₁ b₁‖ :=
        norm_sub_rev _ _
    _ ≤ γ := hnorm

/-- Asymptotic $\mathrm{EC}(\eta)$ perturbation bound: for sufficiently large `n`,
$|\tilde{\lambda}_{q_{n+1},k}(\theta) - \lambda_{q_{n+1},k}(\theta)| \le \gamma_{n+1}$
uniformly in $\theta \in \mathbb{R}$ and $k \in \mathrm{Fin}\, q_{n+1}$. -/
theorem eventually_abs_floquetEigenvalue_sub_le_gamma {η : ℝ} {a b : LInftyReal}
    {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal} (hη : 0 < η)
    (hq : ∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n) ∧ q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hlim : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
      ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)‖)
      atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ (θ : ℝ) (k : Fin (q (n + 1))),
      |floquetEigenvalue (q (n + 1)) (aPer n) (bPer n) θ k -
        floquetEigenvalue (q (n + 1)) (aPer (n + 1)) (bPer (n + 1)) θ k| ≤ gammaSeq η q n := by
  filter_upwards [norm_telescopingJacobiTerm_le hη hq hlim] with n hn θ k
  rw [telescopingJacobiTerm_succ] at hn
  rw [gammaSeq_def]
  exact abs_floquetEigenvalue_sub_le_of_telescoping (hq n).1 (hq (n + 1)).1 (hq n).2.1 hn θ k

/-! ### Transfer Matrix Periodicity and Unimodular Trace-Power Factorization -/

private lemma transferStep_add_nat_mul {q : ℕ} {a b : LInftyReal} (hp : isPeriodic q a b)
    (z : ℂ) (m : ℕ) (n : ℤ) :
    JacobiOperator.transferStep a b z (n + (m : ℤ) * (q : ℤ)) =
      JacobiOperator.transferStep a b z n := by
  obtain ⟨ha, hb⟩ := isPeriodic_add_nat_mul hp m n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb]

private lemma transferProd_add_eq {a b : ℤ → ℝ} (z : ℂ) (m n : ℕ) :
    JacobiOperator.transferProd a b z (m + n) =
      (Nat.rec 1 (fun k acc ↦ JacobiOperator.transferStep a b z ((m : ℤ) + (k : ℤ)) * acc) n) *
        JacobiOperator.transferProd a b z m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, JacobiOperator.transferProd_succ, ih, Matrix.mul_assoc]
    rfl

private lemma transferProd_mul_eq_pow {q : ℕ} {a b : LInftyReal} (hp : isPeriodic q a b)
    (z : ℂ) (ℓ : ℕ) :
    JacobiOperator.transferProd a b z (ℓ * q) = (JacobiOperator.transferProd a b z q) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hmul : (ℓ + 1) * q = ℓ * q + q := by ring
    rw [hmul, transferProd_add_eq, ih, pow_succ']
    congr 1
    have hrec : ∀ k : ℕ,
        (Nat.rec (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (fun j acc ↦ JacobiOperator.transferStep a b z (((ℓ * q : ℕ) : ℤ) + (j : ℤ)) * acc)
          k) = JacobiOperator.transferProd a b z k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [JacobiOperator.transferProd_succ]
        dsimp only
        rw [ihk]
        congr 1
        have hidx : ((ℓ * q : ℕ) : ℤ) + (k : ℤ) = (k : ℤ) + (ℓ : ℤ) * (q : ℤ) := by
          push_cast; ring
        rw [hidx, transferStep_add_nat_mul hp]
    exact hrec q

private lemma det_transferProd_eq_one {a b : LInftyReal} (ha : ∀ n : ℤ, a n ≠ 0) (z : ℂ)
    (N : ℕ) : (JacobiOperator.transferProd a b z N).det = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [JacobiOperator.transferProd_succ, Matrix.det_mul, ih,
      JacobiOperator.det_transferStep b (ha (N : ℤ)) z, mul_one]

private lemma trace_pow_eq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det = 1)
    {ζ : ℂ} (hζ : ζ ^ 2 - M.trace * ζ + 1 = 0) :
    ∀ k : ℕ, (M ^ k).trace = ζ ^ k + ζ⁻¹ ^ k := by
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0] at hζ
    norm_num at hζ
  have htr : ζ + ζ⁻¹ = M.trace := by
    have h1 : ζ * (ζ + ζ⁻¹ - M.trace) = 0 := by
      calc ζ * (ζ + ζ⁻¹ - M.trace)
          = ζ ^ 2 + ζ * ζ⁻¹ - M.trace * ζ := by ring
        _ = ζ ^ 2 - M.trace * ζ + 1 := by rw [mul_inv_cancel₀ hζ_ne]; ring
        _ = 0 := hζ
    rcases mul_eq_zero.mp h1 with h0 | hdiff
    · exact absurd h0 hζ_ne
    · exact sub_eq_zero.mp hdiff
  have hch : M ^ 2 = M.trace • M - 1 := by
    have h0 := Matrix.aeval_self_charpoly M
    rw [Matrix.charpoly_fin_two, hdet] at h0
    simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, one_smul] at h0
    have h1 : M ^ 2 - (M.trace • M - 1) = 0 := by
      calc M ^ 2 - (M.trace • M - 1) = M ^ 2 - M.trace • M + 1 := by abel
        _ = 0 := h0
    exact sub_eq_zero.mp h1
  intro n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k'
    · simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
      norm_num
    · rcases k' with _ | k
      · simp [htr]
      · have hpow : M ^ (k + 2) = M.trace • M ^ (k + 1) - M ^ k := by
          calc M ^ (k + 2) = M ^ k * M ^ 2 := by rw [pow_add]
            _ = M ^ k * (M.trace • M - 1) := by rw [hch]
            _ = M.trace • (M ^ k * M) - M ^ k := by
                rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
            _ = M.trace • M ^ (k + 1) - M ^ k := by rw [← pow_succ]
        rw [hpow, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
          ih (k + 1) (by omega), ih k (by omega), ← htr]
        have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne
        calc (ζ + ζ⁻¹) * (ζ ^ (k + 1) + ζ⁻¹ ^ (k + 1)) - (ζ ^ k + ζ⁻¹ ^ k)
            = ζ ^ (k + 2) + ζ⁻¹ ^ (k + 2) + (ζ * ζ⁻¹) * (ζ⁻¹ ^ k + ζ ^ k) -
                (ζ ^ k + ζ⁻¹ ^ k) := by ring
          _ = ζ ^ (k + 2) + ζ⁻¹ ^ (k + 2) := by rw [h1]; ring

private lemma two_cos_eq_exp_add_inv (φ : ℂ) :
    2 * Complex.cos φ = Complex.exp (φ * Complex.I) + (Complex.exp (φ * Complex.I))⁻¹ := by
  rw [Complex.cos, ← Complex.exp_neg]
  have hneg : -(φ * Complex.I) = -φ * Complex.I := by ring
  rw [hneg]
  ring

private lemma poly_X_pow_sub_C_eq_prod {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ℂ) :
    (Polynomial.X ^ ℓ - Polynomial.C (α ^ ℓ) : ℂ[X]) =
      ∏ r : Fin ℓ, (Polynomial.X -
        Polynomial.C (α * Complex.exp (2 * Real.pi * (r.1 : ℂ) / (ℓ : ℂ) * Complex.I))) := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))) ℓ :=
    Complex.isPrimitiveRoot_exp ℓ hℓ.ne'
  have hprod := X_pow_sub_C_eq_prod (α := α) (a := α ^ ℓ) hprim hℓ rfl
  rw [hprod, ← Fin.prod_univ_eq_prod_range
    (fun r : ℕ ↦ Polynomial.X -
      Polynomial.C ((Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))) ^ r * α)) ℓ]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← Complex.exp_nat_mul]
  congr 2
  rw [mul_comm _ α]
  congr 2
  ring

private lemma poly_X_pow_sub_inv_C_eq_prod {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ℂ) :
    (Polynomial.X ^ ℓ - Polynomial.C (α⁻¹ ^ ℓ) : ℂ[X]) =
      ∏ r : Fin ℓ, (Polynomial.X -
        Polynomial.C ((α * Complex.exp (2 * Real.pi * (r.1 : ℂ) / (ℓ : ℂ) * Complex.I))⁻¹)) := by
  have hprim : IsPrimitiveRoot ((Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ)))⁻¹) ℓ :=
    (Complex.isPrimitiveRoot_exp ℓ hℓ.ne').inv
  have hprod := X_pow_sub_C_eq_prod (α := α⁻¹) (a := α⁻¹ ^ ℓ) hprim hℓ rfl
  rw [hprod, ← Fin.prod_univ_eq_prod_range
    (fun r : ℕ ↦ Polynomial.X -
      Polynomial.C (((Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ)))⁻¹) ^ r * α⁻¹)) ℓ]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 2
  rw [inv_pow, ← Complex.exp_nat_mul, mul_inv, mul_comm (α⁻¹)]
  congr 2
  have harg : (r.1 : ℂ) * (2 * Real.pi * Complex.I / (ℓ : ℂ)) =
      2 * Real.pi * (r.1 : ℂ) / (ℓ : ℂ) * Complex.I := by ring
  rw [harg]

private lemma trace_pow_sub_two_cos_eq_prod {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det = 1)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (θ : ℝ) :
    (M ^ ℓ).trace - 2 * Complex.cos (2 * Real.pi * (θ : ℂ)) =
      ∏ r : Fin ℓ,
        (M.trace - 2 * Complex.cos (2 * Real.pi * (((θ + (r.1 : ℝ)) / (ℓ : ℝ) : ℝ) : ℂ))) := by
  let t : ℂ := M.trace
  let d : ℂ := Complex.sqrt (t ^ 2 - 4)
  let ζ : ℂ := (t + d) / 2
  have hd2 : d ^ 2 = t ^ 2 - 4 := Complex.sq_sqrt _
  have hζ : ζ ^ 2 - M.trace * ζ + 1 = 0 := by
    change ((t + d) / 2) ^ 2 - t * ((t + d) / 2) + 1 = 0
    linear_combination (1 / 4 : ℂ) * hd2
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0] at hζ
    norm_num at hζ
  have htr1 : M.trace = ζ + ζ⁻¹ := by
    have h1 : ζ * (M.trace - (ζ + ζ⁻¹)) = 0 := by
      calc ζ * (M.trace - (ζ + ζ⁻¹))
          = M.trace * ζ - ζ ^ 2 - ζ * ζ⁻¹ := by ring
        _ = -(ζ ^ 2 - M.trace * ζ + 1) := by rw [mul_inv_cancel₀ hζ_ne]; ring
        _ = 0 := by rw [hζ, neg_zero]
    rcases mul_eq_zero.mp h1 with h0 | hdiff
    · exact absurd h0 hζ_ne
    · exact sub_eq_zero.mp hdiff
  have htrℓ : (M ^ ℓ).trace = ζ ^ ℓ + ζ⁻¹ ^ ℓ := trace_pow_eq_of_det_eq_one hdet hζ ℓ
  let w : ℂ := Complex.exp (2 * Real.pi * (θ : ℂ) / (ℓ : ℂ) * Complex.I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_pow : w ^ ℓ = Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hℓc : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    field_simp [hℓc]
  have hcos_lhs : 2 * Complex.cos (2 * Real.pi * (θ : ℂ)) = w ^ ℓ + w⁻¹ ^ ℓ := by
    rw [two_cos_eq_exp_add_inv, ← hw_pow, inv_pow]
  have hLHS : (M ^ ℓ).trace - 2 * Complex.cos (2 * Real.pi * (θ : ℂ)) =
      ζ⁻¹ ^ ℓ * (ζ ^ ℓ - w ^ ℓ) * (ζ ^ ℓ - w⁻¹ ^ ℓ) := by
    rw [htrℓ, hcos_lhs]
    have h2 : ζ⁻¹ ^ ℓ * ζ ^ ℓ = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow]
    have hw1 : w ^ ℓ * w⁻¹ ^ ℓ = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hw_ne, one_pow]
    have hzw : ζ⁻¹ ^ ℓ * (ζ ^ ℓ * ζ ^ ℓ) = ζ ^ ℓ := by
      rw [← mul_assoc, h2, one_mul]
    have hzw2 : ζ⁻¹ ^ ℓ * (w ^ ℓ * w⁻¹ ^ ℓ) = ζ⁻¹ ^ ℓ := by rw [hw1, mul_one]
    have hzw3 : (w ^ ℓ + w⁻¹ ^ ℓ) * (ζ⁻¹ ^ ℓ * ζ ^ ℓ) = w ^ ℓ + w⁻¹ ^ ℓ := by rw [h2, mul_one]
    calc ζ ^ ℓ + ζ⁻¹ ^ ℓ - (w ^ ℓ + w⁻¹ ^ ℓ)
        = ζ⁻¹ ^ ℓ * (ζ ^ ℓ * ζ ^ ℓ) + ζ⁻¹ ^ ℓ * (w ^ ℓ * w⁻¹ ^ ℓ) -
            (w ^ ℓ + w⁻¹ ^ ℓ) * (ζ⁻¹ ^ ℓ * ζ ^ ℓ) := by rw [hzw, hzw2, hzw3]
      _ = ζ⁻¹ ^ ℓ * (ζ ^ ℓ - w ^ ℓ) * (ζ ^ ℓ - w⁻¹ ^ ℓ) := by ring
  have hprod1 : ζ ^ ℓ - w ^ ℓ =
      ∏ r : Fin ℓ, (ζ - w * Complex.exp (2 * Real.pi * (r.1 : ℂ) / (ℓ : ℂ) * Complex.I)) := by
    have he := congrArg (Polynomial.eval ζ) (poly_X_pow_sub_C_eq_prod hℓ w)
    simpa [Polynomial.eval_prod] using he
  have hprod2 : ζ ^ ℓ - w⁻¹ ^ ℓ =
      ∏ r : Fin ℓ,
        (ζ - (w * Complex.exp (2 * Real.pi * (r.1 : ℂ) / (ℓ : ℂ) * Complex.I))⁻¹) := by
    have he := congrArg (Polynomial.eval ζ) (poly_X_pow_sub_inv_C_eq_prod hℓ w)
    simpa [Polynomial.eval_prod] using he
  have hinv_pow : ζ⁻¹ ^ ℓ = ∏ _ : Fin ℓ, ζ⁻¹ := by simp
  rw [hLHS, hprod1, hprod2, hinv_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  let ω : ℂ := Complex.exp (2 * Real.pi * (((θ + (r.1 : ℝ)) / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω_eq : ω = w * Complex.exp (2 * Real.pi * (r.1 : ℂ) / (ℓ : ℂ) * Complex.I) := by
    dsimp only [ω, w]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcos_r : 2 * Complex.cos (2 * Real.pi * (((θ + (r.1 : ℝ)) / (ℓ : ℝ) : ℝ) : ℂ)) =
      ω + ω⁻¹ := two_cos_eq_exp_add_inv _
  rw [htr1, hcos_r, hω_eq]
  have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne
  have h2 : (w * Complex.exp (2 * Real.pi * (r.1 : ℂ) / (ℓ : ℂ) * Complex.I)) *
      (w * Complex.exp (2 * Real.pi * (r.1 : ℂ) / (ℓ : ℂ) * Complex.I))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero hw_ne (Complex.exp_ne_zero _))
  calc ζ⁻¹ * (ζ - w * Complex.exp (2 * ↑π * ↑↑r / ↑ℓ * I)) *
          (ζ - (w * Complex.exp (2 * ↑π * ↑↑r / ↑ℓ * I))⁻¹)
      = (ζ * ζ⁻¹) * (ζ - w * Complex.exp (2 * ↑π * ↑↑r / ↑ℓ * I) -
          (w * Complex.exp (2 * ↑π * ↑↑r / ↑ℓ * I))⁻¹) +
        ζ⁻¹ * ((w * Complex.exp (2 * ↑π * ↑↑r / ↑ℓ * I)) *
          (w * Complex.exp (2 * ↑π * ↑↑r / ↑ℓ * I))⁻¹) := by ring
    _ = ζ + ζ⁻¹ - (w * Complex.exp (2 * ↑π * ↑↑r / ↑ℓ * I) +
          (w * Complex.exp (2 * ↑π * ↑↑r / ↑ℓ * I))⁻¹) := by rw [h1, h2]; ring

/-! ### Folded Polynomial Factorization and Set Equality `(3.6)` -/

private lemma transferProd_im_eq_zero (a b : ℤ → ℝ) (x : ℝ) (N : ℕ) (i j : Fin 2) :
    (JacobiOperator.transferProd a b (x : ℂ) N i j).im = 0 := by
  induction N generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [JacobiOperator.transferProd_zero]
  | succ N ih =>
    rw [JacobiOperator.transferProd_succ, Matrix.mul_apply, Fin.sum_univ_two]
    have hstep (r s : Fin 2) : (JacobiOperator.transferStep a b (x : ℂ) N r s).im = 0 := by
      fin_cases r <;> fin_cases s <;>
        simp [div_eq_mul_inv, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    simp [Complex.add_im, Complex.mul_im, hstep, ih]

private lemma prod_a_mul_eq_pow {q : ℕ} {a b : LInftyReal} (hp : isPeriodic q a b) (ℓ : ℕ) :
    (∏ j ∈ Finset.range (ℓ * q), a j) = (∏ j ∈ Finset.range q, a j) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hidx : ((k * q + j : ℕ) : ℤ) = (j : ℤ) + (k : ℤ) * (q : ℤ) := by push_cast; ring
    rw [hidx, (isPeriodic_add_nat_mul hp k (j : ℤ)).1]

/-- Folded characteristic polynomial factorization relating Floquet eigenvalues at period `ℓ * q`
to folded branches at period `q`:
$\prod_{k=0}^{\ell q - 1} (X - \lambda_{\ell q, k}(\theta)) =
\prod_{r=0}^{\ell - 1} \prod_{m=0}^{q - 1} (X - \lambda_{q, m}((\theta + r)/\ell))$. -/
theorem floquetEigenvalue_folded_prod_eq {q ℓ : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) (ha : ∀ n : ℤ, 0 < a n) (hℓ : 0 < ℓ) (θ : ℝ) :
    (∏ k : Fin (ℓ * q), (Polynomial.X - Polynomial.C (floquetEigenvalue (ℓ * q) a b θ k))) =
      ∏ r : Fin ℓ, ∏ m : Fin q,
        (Polynomial.X -
          Polynomial.C (floquetEigenvalue q a b ((θ + (r.1 : ℝ)) / (ℓ : ℝ)) m)) := by
  have hq : 0 < q := hp.1
  have hℓq : 0 < ℓ * q := Nat.mul_pos hℓ hq
  have ha_ne : ∀ n : ℤ, a n ≠ 0 := fun n ↦ (ha n).ne'
  apply Polynomial.funext
  intro x
  have hLHS_real := congrArg (Polynomial.eval x)
    (floquetDiscriminantPoly_sub_two_cos_eq_prod (b := b) hℓq ha θ)
  have hRHS_real (r : Fin ℓ) := congrArg (Polynomial.eval x)
    (floquetDiscriminantPoly_sub_two_cos_eq_prod (b := b) hq ha ((θ + (r.1 : ℝ)) / (ℓ : ℝ)))
  have hdisc_rel :
      floquetDiscriminant (ℓ * q) a b (x : ℂ) - 2 * Complex.cos (2 * Real.pi * (θ : ℂ)) =
        ∏ r : Fin ℓ,
          (floquetDiscriminant q a b (x : ℂ) -
            2 * Complex.cos (2 * Real.pi * (((θ + (r.1 : ℝ)) / (ℓ : ℝ) : ℝ) : ℂ))) := by
    rw [floquetDiscriminant_def, floquetDiscriminant_def, transferProd_mul_eq_pow hp]
    exact trace_pow_sub_two_cos_eq_prod (det_transferProd_eq_one ha_ne (x : ℂ) q) hℓ θ
  have him_q : (floquetDiscriminant q a b (x : ℂ)).im = 0 := by
    rw [floquetDiscriminant_def, Matrix.trace, Fin.sum_univ_two, Complex.add_im]
    simp [transferProd_im_eq_zero]
  have him_ℓq : (floquetDiscriminant (ℓ * q) a b (x : ℂ)).im = 0 := by
    rw [floquetDiscriminant_def, Matrix.trace, Fin.sum_univ_two, Complex.add_im]
    simp [transferProd_im_eq_zero]
  have hcos_real (φ : ℝ) :
      2 * Complex.cos (2 * Real.pi * (φ : ℂ)) = ((2 * Real.cos (2 * Real.pi * φ) : ℝ) : ℂ) := by
    have harg : 2 * Real.pi * (φ : ℂ) = ((2 * Real.pi * φ : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_cos]; push_cast; rfl
  have hlhs_coe :
      floquetDiscriminant (ℓ * q) a b (x : ℂ) - 2 * Complex.cos (2 * Real.pi * (θ : ℂ)) =
        (((floquetDiscriminantPoly (ℓ * q) a b).eval x -
          2 * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, hcos_real, Complex.ofReal_re, Complex.ofReal_re,
        floquetDiscriminantPoly_eval hℓq a b ha_ne x]
    · rw [Complex.sub_im, hcos_real, Complex.ofReal_im, Complex.ofReal_im, him_ℓq, sub_zero]
  have hrhs_coe (r : Fin ℓ) :
      floquetDiscriminant q a b (x : ℂ) -
          2 * Complex.cos (2 * Real.pi * (((θ + (r.1 : ℝ)) / (ℓ : ℝ) : ℝ) : ℂ)) =
        (((floquetDiscriminantPoly q a b).eval x -
          2 * Real.cos (2 * Real.pi * ((θ + (r.1 : ℝ)) / (ℓ : ℝ))) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, hcos_real, Complex.ofReal_re, Complex.ofReal_re,
        floquetDiscriminantPoly_eval hq a b ha_ne x]
    · rw [Complex.sub_im, hcos_real, Complex.ofReal_im, Complex.ofReal_im, him_q, sub_zero]
  rw [hlhs_coe] at hdisc_rel
  have hrhs_prod :
      (∏ r : Fin ℓ, (floquetDiscriminant q a b (x : ℂ) -
        2 * Complex.cos (2 * Real.pi * (((θ + (r.1 : ℝ)) / (ℓ : ℝ) : ℝ) : ℂ)))) =
      ((∏ r : Fin ℓ, ((floquetDiscriminantPoly q a b).eval x -
        2 * Real.cos (2 * Real.pi * ((θ + (r.1 : ℝ)) / (ℓ : ℝ)))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast] using hrhs_coe r
  rw [hrhs_prod] at hdisc_rel
  have hdisc_real :
      (floquetDiscriminantPoly (ℓ * q) a b).eval x - 2 * Real.cos (2 * Real.pi * θ) =
        ∏ r : Fin ℓ,
          ((floquetDiscriminantPoly q a b).eval x -
            2 * Real.cos (2 * Real.pi * ((θ + (r.1 : ℝ)) / (ℓ : ℝ)))) :=
    Complex.ofReal_injective hdisc_rel
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_X] at hLHS_real hRHS_real ⊢
  rw [← hLHS_real, prod_a_mul_eq_pow hp ℓ, hdisc_real]
  have hconst_pow : (∏ j ∈ Finset.range q, a j) ^ ℓ = ∏ _ : Fin ℓ, (∏ j ∈ Finset.range q, a j) := by
    simp
  rw [hconst_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ hRHS_real r

/-- Folded Floquet eigenvalue set identity `(3.6)`:
$\bigcup_{k=0}^{\ell q - 1} \{\lambda_{\ell q, k}(\theta)\} =
\bigcup_{m=0}^{q - 1} \bigcup_{r=0}^{\ell - 1} \{\lambda_{q, m}((\theta + r)/\ell)\}$. -/
theorem iUnion_floquetEigenvalue_mul_eq {q ℓ : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) (ha : ∀ n : ℤ, 0 < a n) (hℓ : 0 < ℓ) (θ : ℝ) :
    (⋃ k : Fin (ℓ * q), {floquetEigenvalue (ℓ * q) a b θ k}) =
      ⋃ m : Fin q, ⋃ r : Fin ℓ, {floquetEigenvalue q a b ((θ + (r.1 : ℝ)) / (ℓ : ℝ)) m} := by
  have hroots := congrArg Polynomial.roots (floquetEigenvalue_folded_prod_eq hp ha hℓ θ)
  have hlhs : (∏ k : Fin (ℓ * q),
      (Polynomial.X - Polynomial.C (floquetEigenvalue (ℓ * q) a b θ k))).roots =
      Finset.univ.val.map (fun k : Fin (ℓ * q) ↦ floquetEigenvalue (ℓ * q) a b θ k) := by
    have hprod_ne : (∏ k : Fin (ℓ * q),
        (Polynomial.X - Polynomial.C (floquetEigenvalue (ℓ * q) a b θ k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ _ hprod_ne]
    simp [Polynomial.roots_X_sub_C]
  have hrhs_prod : (∏ r : Fin ℓ, ∏ m : Fin q,
      (Polynomial.X -
        Polynomial.C (floquetEigenvalue q a b ((θ + (r.1 : ℝ)) / (ℓ : ℝ)) m))) =
      ∏ rm : Fin ℓ × Fin q,
        (Polynomial.X -
          Polynomial.C (floquetEigenvalue q a b ((θ + (rm.1.1 : ℝ)) / (ℓ : ℝ)) rm.2)) :=
    (Fintype.prod_prod_type (fun rm : Fin ℓ × Fin q ↦
      Polynomial.X -
        Polynomial.C (floquetEigenvalue q a b ((θ + (rm.1.1 : ℝ)) / (ℓ : ℝ)) rm.2))).symm
  have hrhs : (∏ r : Fin ℓ, ∏ m : Fin q,
      (Polynomial.X -
        Polynomial.C (floquetEigenvalue q a b ((θ + (r.1 : ℝ)) / (ℓ : ℝ)) m))).roots =
      (Finset.univ : Finset (Fin ℓ × Fin q)).val.map
        (fun rm ↦ floquetEigenvalue q a b ((θ + (rm.1.1 : ℝ)) / (ℓ : ℝ)) rm.2) := by
    rw [hrhs_prod]
    have hprod_ne : (∏ rm : Fin ℓ × Fin q,
        (Polynomial.X -
          Polynomial.C (floquetEigenvalue q a b ((θ + (rm.1.1 : ℝ)) / (ℓ : ℝ)) rm.2))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ _ hprod_ne]
    simp [Polynomial.roots_X_sub_C]
  ext x
  have hmem := congrArg (x ∈ ·) (hlhs.symm.trans (hroots.trans hrhs))
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Set.mem_iUnion,
    Set.mem_singleton_iff, eq_iff_iff] at hmem ⊢
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨⟨r, m⟩, hrm⟩ := hmem.mp ⟨k, rfl⟩
    exact ⟨m, r, hrm.symm⟩
  · rintro ⟨m, r, rfl⟩
    obtain ⟨k, hk⟩ := hmem.mpr ⟨(r, m), rfl⟩
    exact ⟨k, hk.symm⟩

/-! ### Global Non-Crossing Branch Theorem on $[0, 1/2]$ -/

private lemma sin_two_pi_folded_ne_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {ℓ : ℕ} (hℓ : 0 < ℓ) (r : Fin ℓ) :
    Real.sin (2 * Real.pi * ((θ + (r.1 : ℝ)) / (ℓ : ℝ))) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨k, hk⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : 2 * Real.pi * ((θ + (r.1 : ℝ)) / (ℓ : ℝ)) = 2 * Real.pi * ((k : ℝ) / 2) := by
    rw [← hk]; ring
  have h2 : (θ + (r.1 : ℝ)) / (ℓ : ℝ) = (k : ℝ) / 2 := mul_left_cancel₀ hpi h1
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have h3 : 2 * θ + 2 * (r.1 : ℝ) = (k : ℝ) * (ℓ : ℝ) := by
    field_simp [hℓ_ne] at h2 ⊢
    linarith
  have h2θ : 2 * θ = ((k * (ℓ : ℤ) - 2 * (r.1 : ℤ) : ℤ) : ℝ) := by
    push_cast; linarith
  have hgt : (0 : ℝ) < ((k * (ℓ : ℤ) - 2 * (r.1 : ℤ) : ℤ) : ℝ) := by linarith [hθ.1]
  have hlt : ((k * (ℓ : ℤ) - 2 * (r.1 : ℤ) : ℤ) : ℝ) < 1 := by linarith [hθ.2]
  have hz_gt : (0 : ℤ) < k * (ℓ : ℤ) - 2 * (r.1 : ℤ) := by exact_mod_cast hgt
  have hz_lt : k * (ℓ : ℤ) - 2 * (r.1 : ℤ) < 1 := by exact_mod_cast hlt
  omega

/-- For every $\theta \in (0, 1/2)$, the folded branch map
$(r, m) \mapsto \lambda_{q, m}((\theta + r)/\ell)$ is injective on `Fin ℓ × Fin q`. -/
theorem foldedBranch_injOn_Ioo {q ℓ : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) (ha : ∀ n : ℤ, 0 < a n) (hℓ : 0 < ℓ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Function.Injective
      (fun rm : Fin ℓ × Fin q ↦ floquetEigenvalue q a b ((θ + (rm.1.1 : ℝ)) / (ℓ : ℝ)) rm.2) := by
  rintro ⟨r₁, m₁⟩ ⟨r₂, m₂⟩ heq
  have hq : 0 < q := hp.1
  have hcos : Real.cos (2 * Real.pi * ((θ + (r₁.1 : ℝ)) / (ℓ : ℝ))) =
      Real.cos (2 * Real.pi * ((θ + (r₂.1 : ℝ)) / (ℓ : ℝ))) := by
    have h1 := floquetDiscriminantPoly_eval_floquetEigenvalue (b := b) hq ha
      ((θ + (r₁.1 : ℝ)) / (ℓ : ℝ)) m₁
    have h2 := floquetDiscriminantPoly_eval_floquetEigenvalue (b := b) hq ha
      ((θ + (r₂.1 : ℝ)) / (ℓ : ℝ)) m₂
    dsimp only at heq
    rw [heq] at h1
    linarith [h1, h2]
  rw [Real.cos_eq_cos_iff] at hcos
  rcases hcos with ⟨k, hk | hk⟩
  · have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hdiv : (θ + (r₂.1 : ℝ)) / (ℓ : ℝ) = (k : ℝ) + (θ + (r₁.1 : ℝ)) / (ℓ : ℝ) := by
      apply mul_left_cancel₀ hpi
      calc 2 * Real.pi * ((θ + (r₂.1 : ℝ)) / (ℓ : ℝ))
          = 2 * ↑k * Real.pi + 2 * Real.pi * ((θ + (r₁.1 : ℝ)) / (ℓ : ℝ)) := hk
        _ = 2 * Real.pi * ((k : ℝ) + (θ + (r₁.1 : ℝ)) / (ℓ : ℝ)) := by ring
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    have hz : (r₂.1 : ℤ) - (r₁.1 : ℤ) = k * (ℓ : ℤ) := by
      have hr : (r₂.1 : ℝ) - (r₁.1 : ℝ) = (k : ℝ) * (ℓ : ℝ) := by
        field_simp [hℓ_ne] at hdiv
        linarith
      exact_mod_cast hr
    have hr_eq : r₁ = r₂ := by
      have hr1_lt : (r₁.1 : ℤ) < (ℓ : ℤ) := Int.ofNat_lt.mpr r₁.2
      have hr2_lt : (r₂.1 : ℤ) < (ℓ : ℤ) := Int.ofNat_lt.mpr r₂.2
      have hk0 : k = 0 := by nlinarith
      subst hk0
      ext; omega
    subst hr_eq
    have hsin : Real.sin (2 * Real.pi * ((θ + (r₁.1 : ℝ)) / (ℓ : ℝ))) ≠ 0 :=
      sin_two_pi_folded_ne_zero hθ hℓ r₁
    have hm : m₁ = m₂ := (floquetEigenvalue_strictMono hq ha hsin).injective heq
    subst hm
    rfl
  · exfalso
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hdiv : (θ + (r₂.1 : ℝ)) / (ℓ : ℝ) = (k : ℝ) - (θ + (r₁.1 : ℝ)) / (ℓ : ℝ) := by
      apply mul_left_cancel₀ hpi
      calc 2 * Real.pi * ((θ + (r₂.1 : ℝ)) / (ℓ : ℝ))
          = 2 * ↑k * Real.pi - 2 * Real.pi * ((θ + (r₁.1 : ℝ)) / (ℓ : ℝ)) := hk
        _ = 2 * Real.pi * ((k : ℝ) - (θ + (r₁.1 : ℝ)) / (ℓ : ℝ)) := by ring
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    have hsum : 2 * θ = ((k * (ℓ : ℤ) - (r₁.1 : ℤ) - (r₂.1 : ℤ) : ℤ) : ℝ) := by
      have h1 : (θ + (r₂.1 : ℝ)) + (θ + (r₁.1 : ℝ)) = (k : ℝ) * (ℓ : ℝ) := by
        field_simp [hℓ_ne] at hdiv
        linarith
      push_cast; linarith
    have hgt : (0 : ℝ) < ((k * (ℓ : ℤ) - (r₁.1 : ℤ) - (r₂.1 : ℤ) : ℤ) : ℝ) := by
      linarith [hθ.1]
    have hlt : ((k * (ℓ : ℤ) - (r₁.1 : ℤ) - (r₂.1 : ℤ) : ℤ) : ℝ) < 1 := by
      linarith [hθ.2]
    have hz_gt : (0 : ℤ) < k * (ℓ : ℤ) - (r₁.1 : ℤ) - (r₂.1 : ℤ) := by exact_mod_cast hgt
    have hz_lt : k * (ℓ : ℤ) - (r₁.1 : ℤ) - (r₂.1 : ℤ) < 1 := by exact_mod_cast hlt
    omega

private lemma continuous_floquetMatrix_local (q : ℕ) (a b : LInftyReal) :
    Continuous (fun θ : ℝ ↦ floquetMatrix q a b θ) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun θ : ℝ ↦ floquetMatrix q a b θ i j) = fun θ : ℝ ↦
      (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
      (if (i.1 + 1) % q = j.1 then
        (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0) +
      (if (j.1 + 1) % q = i.1 then
        (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0) := by
    ext θ; simp [floquetMatrix_apply]
  rw [heq]
  have hph : Continuous floquetPhase := by
    have h : floquetPhase = fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) :=
      funext floquetPhase_def
    rw [h]
    exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)
  refine (continuous_const.add ?_).add ?_
  · have h1 : Continuous fun θ : ℝ ↦
        (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) := by
      by_cases h2 : i.1 + 1 = q
      · simp only [h2, ↓reduceIte]; exact continuous_const.mul hph
      · simp only [h2, ↓reduceIte]; exact continuous_const
    by_cases h3 : (i.1 + 1) % q = j.1
    · simp only [h3, ↓reduceIte]; exact h1
    · simp only [h3, ↓reduceIte]; exact continuous_const
  · have h1 : Continuous fun θ : ℝ ↦
        (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) := by
      by_cases h2 : j.1 + 1 = q
      · simp only [h2, ↓reduceIte]; exact continuous_const.mul (hph.comp continuous_neg)
      · simp only [h2, ↓reduceIte]; exact continuous_const
    by_cases h3 : (j.1 + 1) % q = i.1
    · simp only [h3, ↓reduceIte]; exact h1
    · simp only [h3, ↓reduceIte]; exact continuous_const

private lemma continuous_floquetEigenvalue_local (q : ℕ) (a b : LInftyReal) (k : Fin q) :
    Continuous (fun θ : ℝ ↦ floquetEigenvalue q a b θ k) := by
  have hsub : Continuous (fun θ : ℝ ↦
      (⟨floquetMatrix q a b θ, isHermitian_floquetMatrix q a b θ⟩ :
        {A : Matrix (Fin q) (Fin q) ℂ // A.IsHermitian})) :=
    (continuous_floquetMatrix_local q a b).subtype_mk _
  have heig := (continuous_apply ((Fin.cast (Fintype.card_fin q).symm k).rev)).comp
    (Matrix.continuous_eigenvalues₀.comp hsub)
  simpa only [Function.comp_def, floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
    using heig

/-- Global non-crossing branch correspondence on `[0, 1/2]`: for every `k : Fin (ℓ * q)`,
there exists a fixed folded branch `(r, m) : Fin ℓ × Fin q` such that
$\lambda_{\ell q, k}(\theta) = \lambda_{q, m}((\theta + r)/\ell)$ for all $\theta \in [0, 1/2]$. -/
theorem exists_folded_branch_eq_on_Icc {q ℓ : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) (ha : ∀ n : ℤ, 0 < a n) (hℓ : 0 < ℓ) (k : Fin (ℓ * q)) :
    ∃ (r : Fin ℓ) (m : Fin q), ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2),
      floquetEigenvalue (ℓ * q) a b θ k =
        floquetEigenvalue q a b ((θ + (r.1 : ℝ)) / (ℓ : ℝ)) m := by
  have hq : 0 < q := hp.1
  have hθ₀ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  let f : Fin ℓ × Fin q → ℝ → ℝ := fun rm θ ↦
    floquetEigenvalue q a b ((θ + (rm.1.1 : ℝ)) / (ℓ : ℝ)) rm.2
  have hinj₀ : Function.Injective (fun rm ↦ f rm (1 / 4)) :=
    foldedBranch_injOn_Ioo hp ha hℓ hθ₀
  let S : Finset ℝ := Finset.univ.image (fun rm : Fin ℓ × Fin q ↦ f rm (1 / 4))
  have hScard : S.card = ℓ * q := by
    rw [Finset.card_image_of_injective _ hinj₀, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  let oS : Fin (ℓ * q) ≃o S := S.orderIsoOfFin hScard
  have hoS_strict : StrictMono (fun j : Fin (ℓ * q) ↦ (oS j : ℝ)) := by
    intro i j hij
    exact oS.strictMono hij
  have heq_on_Ioo : ∀ (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (j₁ j₂ : Fin (ℓ * q)),
      j₁ < j₂ → ∃ rm₁ rm₂ : Fin ℓ × Fin q,
        f rm₁ (1 / 4) = (oS j₁ : ℝ) ∧ f rm₂ (1 / 4) = (oS j₂ : ℝ) ∧ f rm₁ θ < f rm₂ θ := by
    intro θ hθ j₁ j₂ hj
    obtain ⟨rm₁, _, hrm₁⟩ := Finset.mem_image.mp (oS j₁).2
    obtain ⟨rm₂, _, hrm₂⟩ := Finset.mem_image.mp (oS j₂).2
    refine ⟨rm₁, rm₂, hrm₁, hrm₂, ?_⟩
    let g : ℝ → ℝ := fun t ↦ f rm₂ t - f rm₁ t
    have hg_cont : Continuous g := by
      refine Continuous.sub ?_ ?_
      · exact (continuous_floquetEigenvalue_local q a b rm₂.2).comp
          ((continuous_id.add continuous_const).div_const _)
      · exact (continuous_floquetEigenvalue_local q a b rm₁.2).comp
          ((continuous_id.add continuous_const).div_const _)
    have hg₀ : 0 < g (1 / 4) := by
      dsimp only [g]
      rw [hrm₁, hrm₂]
      exact sub_pos.mpr (hoS_strict hj)
    have hne : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), g t ≠ 0 := by
      intro t ht hgt
      have hrm_eq : rm₂ = rm₁ := foldedBranch_injOn_Ioo hp ha hℓ ht (sub_eq_zero.mp hgt)
      have h0 : (oS j₂ : ℝ) = (oS j₁ : ℝ) := by rw [← hrm₂, hrm_eq, hrm₁]
      exact hj.ne' (oS.injective (Subtype.ext h0))
    by_contra hnot
    push Not at hnot
    have hgθ : g θ ≤ 0 := sub_nonpos.mpr hnot
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g θ) (g (1 / 4)) := ⟨hgθ, hg₀.le⟩
    rcases le_total θ (1 / 4) with hθ_le | hθ_ge
    · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hθ_le hg_cont.continuousOn h0_mem
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
        ⟨lt_of_lt_of_le hθ.1 ht.1, lt_of_le_of_lt ht.2 hθ₀.2⟩
      exact hne t ht_oo hgt
    · have h0_mem' : (0 : ℝ) ∈ Set.Icc (g θ) (g (1 / 4)) := h0_mem
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hθ_ge hg_cont.continuousOn h0_mem'
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
        ⟨lt_of_lt_of_le hθ₀.1 ht.1, lt_of_le_of_lt ht.2 hθ.2⟩
      exact hne t ht_oo hgt
  obtain ⟨rmk, _, hrmk⟩ := Finset.mem_image.mp (oS k).2
  refine ⟨rmk.1, rmk.2, ?_⟩
  have heq_Ioo : ∀ θ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      floquetEigenvalue (ℓ * q) a b θ k = f rmk θ := by
    intro θ hθ
    have hchoice : ∀ j : Fin (ℓ * q), ∃ rm : Fin ℓ × Fin q, f rm (1 / 4) = (oS j : ℝ) := by
      intro j
      obtain ⟨rm, _, hrm⟩ := Finset.mem_image.mp (oS j).2
      exact ⟨rm, hrm⟩
    choose φ hφ using hchoice
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have h1 : (oS i : ℝ) = (oS j : ℝ) := by rw [← hφ i, ← hφ j, hij]
      exact oS.injective (Subtype.ext h1)
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp⟩
    let b' : Fin (ℓ * q) → ℝ := fun j ↦ f (φ j) θ
    have hb_strict : StrictMono b' := by
      intro j₁ j₂ hj
      obtain ⟨rm₁, rm₂, hrm₁, hrm₂, hlt⟩ := heq_on_Ioo θ hθ j₁ j₂ hj
      have h1 : φ j₁ = rm₁ := hinj₀ (show f (φ j₁) (1 / 4) = f rm₁ (1 / 4) by rw [hφ j₁, hrm₁])
      have h2 : φ j₂ = rm₂ := hinj₀ (show f (φ j₂) (1 / 4) = f rm₂ (1 / 4) by rw [hφ j₂, hrm₂])
      dsimp only [b']
      rwa [h1, h2]
    have hprod_b : (∏ j : Fin (ℓ * q), (Polynomial.X - Polynomial.C (b' j))) =
        ∏ r : Fin ℓ, ∏ m : Fin q,
          (Polynomial.X -
            Polynomial.C (floquetEigenvalue q a b ((θ + (r.1 : ℝ)) / (ℓ : ℝ)) m)) := by
      calc ∏ j : Fin (ℓ * q), (Polynomial.X - Polynomial.C (b' j))
          = ∏ rm : Fin ℓ × Fin q, (Polynomial.X - Polynomial.C (f rm θ)) :=
            Fintype.prod_bijective φ hφ_bij _ _ fun j ↦ rfl
        _ = ∏ r : Fin ℓ, ∏ m : Fin q, (Polynomial.X - Polynomial.C (f (r, m) θ)) :=
            Fintype.prod_prod_type _
    have hroots := congrArg Polynomial.roots
      ((floquetEigenvalue_folded_prod_eq hp ha hℓ θ).trans hprod_b.symm)
    have hlhs_roots : (∏ j : Fin (ℓ * q),
        (Polynomial.X - Polynomial.C (floquetEigenvalue (ℓ * q) a b θ j))).roots =
        Finset.univ.val.map (fun j : Fin (ℓ * q) ↦ floquetEigenvalue (ℓ * q) a b θ j) := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    have hrhs_roots : (∏ j : Fin (ℓ * q), (Polynomial.X - Polynomial.C (b' j))).roots =
        Finset.univ.val.map b' := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    rw [hlhs_roots, hrhs_roots] at hroots
    have hsin_θ : Real.sin (2 * Real.pi * θ) ≠ 0 := by
      have hpos : 0 < Real.sin (2 * Real.pi * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hθ.1])
          (by nlinarith [Real.pi_pos, hθ.2])
      exact hpos.ne'
    have hmono_lhs : StrictMono (floquetEigenvalue (ℓ * q) a b θ) :=
      floquetEigenvalue_strictMono (Nat.mul_pos hℓ hq) ha hsin_θ
    have hset : Set.range (floquetEigenvalue (ℓ * q) a b θ) = Set.range b' := by
      ext y
      have hmem := congrArg (y ∈ ·) hroots
      simpa [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range]
        using hmem
    have hfun : floquetEigenvalue (ℓ * q) a b θ = b' :=
      (StrictMono.range_inj_of_wellFoundedLT hmono_lhs hb_strict).mp hset
    have hφk : φ k = rmk := hinj₀ (show f (φ k) (1 / 4) = f rmk (1 / 4) by rw [hφ k, hrmk])
    have hk_eq := congrFun hfun k
    dsimp only [b'] at hk_eq
    rwa [hφk] at hk_eq
  intro θ hθ
  have hcont_lhs : Continuous (fun t : ℝ ↦ floquetEigenvalue (ℓ * q) a b t k) :=
    continuous_floquetEigenvalue_local (ℓ * q) a b k
  have hcont_rhs : Continuous (fun t : ℝ ↦ f rmk t) :=
    (continuous_floquetEigenvalue_local q a b rmk.2).comp
      ((continuous_id.add continuous_const).div_const _)
  have hclosure : θ ∈ closure (Set.Ioo (0 : ℝ) (1 / 2)) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
    exact hθ
  have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆
      {t : ℝ | floquetEigenvalue (ℓ * q) a b t k = f rmk t} := heq_Ioo
  have hclosed : IsClosed {t : ℝ | floquetEigenvalue (ℓ * q) a b t k = f rmk t} :=
    isClosed_eq hcont_lhs hcont_rhs
  exact hclosed.closure_subset (closure_mono hsub hclosure)

end Papers.arxiv_2509_16787
