module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Papers.arxiv_2505_05199.HermitianSpectrum
public import Papers.arxiv_2505_05199.KroneckerWeyl
public import Papers.arxiv_2505_05199.Commutativity
public import Papers.arxiv_2505_05199.GaussianCLT
public import Papers.arxiv_2505_05199.GaussianConsequences
public import Papers.arxiv_2505_05199.NonDegeneracyMoments
public import Papers.arxiv_2505_05199.WienerProcess
public import Papers.arxiv_2505_05199.FreeFermions
public import Papers.arxiv_2505_05199.FreeFermionsThermal
public import Papers.arxiv_2505_05199.FiniteNBessel
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses

Constructs concrete non-degenerate intended-domain models instantiating all main theorems of
Campos Venuti, Odavić, and Hamma (`arXiv:2505.05199v3`):

- `Papers.arxiv_2505_05199.primeLogSpectrum` and
  `Papers.arxiv_2505_05199.linearIndependent_primeLogSpectrum`: strictly ascending
  `ℚ`-linearly independent eigenenergies `E_j = log(p_j)` from distinct primes `p_j`.
- `Papers.arxiv_2505_05199.witness_thm_commutativity_hamiltonian` and
  `Papers.arxiv_2505_05199.witness_thm_commutativity_hamiltonian_infTemp`: degenerate `3×3`
  random Hamiltonian on `(0, 1] × (1, 2]` with `x`-dependent non-commuting rotating projectors
  (block degeneracies `(1, 2)`) and non-scalar density operator `ρ = diag(1, 1, 3)` satisfying all
  hypotheses of Theorem 1.
- `Papers.arxiv_2505_05199.witness_hermitianSpectrum`: canonical block spectral resolution of a
  degenerate `3×3` Hermitian matrix with eigenvalues `log 2, log 3, log 3`.
- `Papers.arxiv_2505_05199.witness_thm_CLT_and_consequences` and
  `Papers.arxiv_2505_05199.witness_thm_wiener`: non-constant alternating positive weights `(2, 1)`
  with prime-logarithm energies jointly satisfying Theorems 2 and 3 and Consequences (i)–(iii).
- `Papers.arxiv_2505_05199.witness_kluyverBessel`: non-constant four-weight walk `![1, 2, 1, 3]`
  with `primeLogSpectrum 4` jointly satisfying the Appendix B finite-`n` Kluyver–Bessel CDF and
  PDF theorems (`tendsto_timeWindowLaw_sff_lt_kluyverBesselCDF` and
  `map_norm_sq_torusLaw_torusWalk_eq_withDensity`).
- `Papers.arxiv_2505_05199.witness_thm_moments` and
  `Papers.arxiv_2505_05199.witness_thm_moments_affineOnly`: non-degenerate exact moments and
  generating function (Theorem 4) both for `primeLogSpectrum 3` and for the affine-independent
  spectrum `![1, 2]`.
- `Papers.arxiv_2505_05199.witness_thm_free_fermion`: genuinely non-diagonal Hermitian doubly
  degenerate free-fermion Hamiltonian (`g_j = 2`, `L = 2 (n + 2)`) with prime-logarithm
  one-particle energies jointly satisfying Theorems 5 and 6 (see also
  `Papers.arxiv_2505_05199.witness_thm_free_fermion_finite_temp` for `β ≠ 0`).

## Source correspondence

- `SFF_v5.tex` §§II–IV (Theorems 1–6) and Appendices A–G.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators NNReal Nat
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Explicit `ℚ`-linearly independent prime-logarithm spectrum -/

/-- Prime-logarithm energy spectrum `E_j = log (p_j)` where `p_j` is the `j`-th prime (`j < N`). -/
@[expose] noncomputable def primeLogSpectrum (N : ℕ) : Fin N → ℝ :=
  fun j ↦ Real.log ((Nat.nth Nat.Prime j : ℕ) : ℝ)

lemma primeLogSpectrum_def (N : ℕ) (j : Fin N) :
    primeLogSpectrum N j = Real.log ((Nat.nth Nat.Prime j : ℕ) : ℝ) :=
  rfl

/-- `primeLogSpectrum N` is strictly increasing and strictly positive. -/
theorem strictMono_primeLogSpectrum (N : ℕ) : StrictMono (primeLogSpectrum N) := by
  intro j k hjk
  have hpj : (Nat.nth Nat.Prime j).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hlt : (Nat.nth Nat.Prime j : ℝ) < (Nat.nth Nat.Prime k : ℝ) := by
    exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime hjk
  exact Real.log_lt_log (by exact_mod_cast hpj.pos) hlt

/-- Distinct prime logarithms `E_j = log(p_j)` are linearly independent over `ℚ` for every `N`. -/
theorem linearIndependent_primeLogSpectrum (N : ℕ) :
    LinearIndependent ℚ (primeLogSpectrum N) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  let L : ℕ := ∏ j : Fin N, (w j).den
  have hL_ne : (L : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (w j).den_pos).ne'
  let m : Fin N → ℤ := fun j ↦ (w j).num * ((L / (w j).den : ℕ) : ℤ)
  have hm_rat : ∀ j : Fin N, (m j : ℚ) = (L : ℚ) * w j := fun j ↦ by
    have hdvd : (w j).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (w j).den_pos.ne' : ((w j).den : ℚ) ≠ 0)
    calc
      (m j : ℚ) * ((w j).den : ℚ)
          = ((w j).num : ℚ) * (((L / (w j).den * (w j).den : ℕ) : ℚ)) := by
            simp only [m, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]; ring
      _ = ((w j).num : ℚ) * (L : ℚ) := by rw [Nat.div_mul_cancel hdvd]
      _ = (L : ℚ) * w j * ((w j).den : ℚ) := by rw [← Rat.mul_den_eq_num (w j)]; ring
  let pos : Fin N → ℕ := fun j ↦ (m j).toNat
  let neg : Fin N → ℕ := fun j ↦ (-m j).toNat
  have hsplit : ∀ j : Fin N, (pos j : ℤ) - (neg j : ℤ) = m j := fun j ↦ by
    simp only [pos, neg]; omega
  have hm_sum : ∑ j : Fin N, (m j : ℝ) * primeLogSpectrum N j = 0 := by
    have hrew : ∀ j : Fin N, (m j : ℝ) * primeLogSpectrum N j =
        (L : ℝ) * (w j • primeLogSpectrum N j) := fun j ↦ by
      rw [show (m j : ℝ) = ((m j : ℚ) : ℝ) by norm_cast, hm_rat j,
        Rat.cast_mul, Rat.cast_natCast, Rat.smul_def]
      ring
    simp_rw [hrew, ← Finset.mul_sum, hw, mul_zero]
  have hlog_eq : ∑ j : Fin N, (pos j : ℝ) * primeLogSpectrum N j =
      ∑ j : Fin N, (neg j : ℝ) * primeLogSpectrum N j := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hm_sum
    rw [← sub_mul]
    congr 1
    exact_mod_cast hsplit j
  let p : Fin N → ℕ := fun j ↦ Nat.nth Nat.Prime j
  have hp_prime : ∀ j : Fin N, (p j).Prime := fun j ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hp_inj : Function.Injective p := fun j k h ↦
    Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  have hexp_prod : ∀ e : Fin N → ℕ,
      Real.exp (∑ j : Fin N, (e j : ℝ) * primeLogSpectrum N j) =
        ((∏ j : Fin N, p j ^ e j : ℕ) : ℝ) := fun e ↦ by
    rw [Real.exp_sum, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hp_pos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (hp_prime j).pos
    rw [primeLogSpectrum_def, mul_comm, Real.exp_mul, Real.exp_log hp_pos, Real.rpow_natCast,
      Nat.cast_pow]
  have hnat_eq : ∏ j : Fin N, p j ^ pos j = ∏ j : Fin N, p j ^ neg j := by
    exact_mod_cast (hexp_prod pos).symm.trans ((congrArg Real.exp hlog_eq).trans (hexp_prod neg))
  intro i
  have hfac_eq := congrArg (fun n : ℕ ↦ n.factorization (p i)) hnat_eq
  rw [Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero _ (hp_prime j).ne_zero,
    Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero _ (hp_prime j).ne_zero] at hfac_eq
  have hsum_val : ∀ e : Fin N → ℕ,
      (∑ j : Fin N, (p j ^ e j).factorization (p i)) = e i := fun e ↦ by
    rw [Finset.sum_eq_single i]
    · exact Nat.factorization_pow_self (hp_prime i)
    · intro j _ hji
      rw [(hp_prime j).factorization_pow, Finsupp.single_apply, ite_eq_right_iff]
      intro heq; exact absurd (hp_inj heq) hji
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hsum_val pos, hsum_val neg] at hfac_eq
  have hmi : m i = 0 := by have := hsplit i; omega
  exact (mul_eq_zero.mp (by rw [← hm_rat i, hmi, Int.cast_zero])).resolve_left hL_ne

/-- `primeLogSpectrum N` satisfies non-degeneracy at every order `p : ℕ`. -/
theorem isNonDegenerateAtOrder_primeLogSpectrum (N p : ℕ) :
    IsNonDegenerateAtOrder (primeLogSpectrum N) p :=
  isNonDegenerateAtOrder_of_linearIndependent (linearIndependent_primeLogSpectrum N) p

/-! ### Theorem 1 and Hermitian spectral resolution witnesses -/

/-- Uniform probability measure on the shifted cube `∏_{j < N} (j, j + 1]` in `Fin N → ℝ`. -/
@[expose] noncomputable def uniformBlockCubeMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  (volume : Measure (Fin N → ℝ)).restrict
    (Set.univ.pi fun j : Fin N ↦ Set.Ioc (j : ℝ) ((j : ℝ) + 1))

lemma uniformBlockCubeMeasure_def (N : ℕ) :
    uniformBlockCubeMeasure N =
      (volume : Measure (Fin N → ℝ)).restrict
        (Set.univ.pi fun j : Fin N ↦ Set.Ioc (j : ℝ) ((j : ℝ) + 1)) :=
  rfl

lemma isProbabilityMeasure_uniformBlockCubeMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformBlockCubeMeasure N) := by
  refine ⟨?_⟩
  rw [uniformBlockCubeMeasure_def, Measure.restrict_apply_univ,
    Real.volume_pi_Ioc (a := fun j : Fin N ↦ (j : ℝ)) (b := fun j : Fin N ↦ (j : ℝ) + 1)]
  simp

lemma uniformBlockCubeMeasure_absolutelyContinuous (N : ℕ) :
    (uniformBlockCubeMeasure N).map id ≪ volume := by
  rw [Measure.map_id, uniformBlockCubeMeasure_def]
  exact Measure.restrict_le_self.absolutelyContinuous

/-- Unit vector `v(θ) = (cos θ, sin θ, 0)` in `ℂ³` spanning the rotating rank-1 block. -/
@[expose] noncomputable def unitProjVec (θ : ℝ) : Fin 3 → ℂ :=
  ![(Real.cos θ : ℂ), (Real.sin θ : ℂ), 0]

/-- `x`-dependent orthogonal block projectors on `ℂ³` rotating in `{0, 1}` with block
degeneracies `(1, 2)`. -/
@[expose] noncomputable def sampleRotatingProjectors (x : Fin 2 → ℝ) :
    Fin 2 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => Matrix.of fun a b ↦ unitProjVec (x 0) a * unitProjVec (x 0) b
  | 1 => 1 - Matrix.of fun a b ↦ unitProjVec (x 0) a * unitProjVec (x 0) b

/-- Non-scalar positive diagonal density operator `ρ = diag(1, 1, 3)` on `ℂ³`. -/
@[expose] def sampleDensityOp : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 1, 3]

/-- Spectral weights `d_0 = tr(ρ Π_0(x)) = 1` and `d_1 = tr(ρ Π_1(x)) = 4`. -/
@[expose] def sampleWeights : Fin 2 → ℝ := ![1, 4]

/-- Block degeneracies `deg_0 = 1` and `deg_1 = 2`. -/
@[expose] def sampleDeg : Fin 2 → ℕ := ![1, 2]

private lemma sampleRotatingProjectors_zero_mul_self (x : Fin 2 → ℝ) :
    sampleRotatingProjectors x 0 * sampleRotatingProjectors x 0 =
      sampleRotatingProjectors x 0 := by
  ext a b
  rw [sampleRotatingProjectors, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
  have hcs : unitProjVec (x 0) 0 * unitProjVec (x 0) 0 +
      unitProjVec (x 0) 1 * unitProjVec (x 0) 1 +
      unitProjVec (x 0) 2 * unitProjVec (x 0) 2 = 1 := by
    simp only [unitProjVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← sq, zero_pow two_ne_zero, add_zero]
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.cos_sq_add_sin_sq (x 0))
  calc
    (unitProjVec (x 0) a * unitProjVec (x 0) 0) *
          (unitProjVec (x 0) 0 * unitProjVec (x 0) b) +
        (unitProjVec (x 0) a * unitProjVec (x 0) 1) *
          (unitProjVec (x 0) 1 * unitProjVec (x 0) b) +
        (unitProjVec (x 0) a * unitProjVec (x 0) 2) *
          (unitProjVec (x 0) 2 * unitProjVec (x 0) b)
        = (unitProjVec (x 0) a * unitProjVec (x 0) b) *
            (unitProjVec (x 0) 0 * unitProjVec (x 0) 0 +
              unitProjVec (x 0) 1 * unitProjVec (x 0) 1 +
              unitProjVec (x 0) 2 * unitProjVec (x 0) 2) := by ring
    _ = unitProjVec (x 0) a * unitProjVec (x 0) b := by rw [hcs, mul_one]

private lemma sampleRotatingProjectors_idem (x : Fin 2 → ℝ) (j : Fin 2) :
    sampleRotatingProjectors x j * sampleRotatingProjectors x j =
      sampleRotatingProjectors x j := by
  fin_cases j
  · exact sampleRotatingProjectors_zero_mul_self x
  · change (1 - sampleRotatingProjectors x 0) * (1 - sampleRotatingProjectors x 0) =
      1 - sampleRotatingProjectors x 0
    rw [sub_mul, one_mul, mul_sub, mul_one, sampleRotatingProjectors_zero_mul_self x]
    abel

private lemma sampleRotatingProjectors_orth (x : Fin 2 → ℝ) {j k : Fin 2} (hjk : j ≠ k) :
    sampleRotatingProjectors x j * sampleRotatingProjectors x k = 0 := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · change sampleRotatingProjectors x 0 * (1 - sampleRotatingProjectors x 0) = 0
    rw [mul_sub, mul_one, sampleRotatingProjectors_zero_mul_self x, sub_self]
  · change (1 - sampleRotatingProjectors x 0) * sampleRotatingProjectors x 0 = 0
    rw [sub_mul, one_mul, sampleRotatingProjectors_zero_mul_self x, sub_self]
  · exact absurd rfl hjk

private lemma sum_sampleRotatingProjectors (x : Fin 2 → ℝ) :
    ∑ j : Fin 2, sampleRotatingProjectors x j = 1 := by
  rw [Fin.sum_univ_two]
  exact add_sub_cancel _ _

private lemma sampleRotatingProjectors_isHermitian (x : Fin 2 → ℝ) (j : Fin 2) :
    (sampleRotatingProjectors x j).IsHermitian := by
  have h0 : (sampleRotatingProjectors x 0).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    have hstar : ∀ k, star (unitProjVec (x 0) k) = unitProjVec (x 0) k := fun k ↦ by
      fin_cases k
      · exact Complex.conj_ofReal _
      · exact Complex.conj_ofReal _
      · exact star_zero ℂ
    rw [Matrix.conjTranspose_apply, sampleRotatingProjectors, Matrix.of_apply,
      star_mul, hstar a, hstar b]
    rfl
  fin_cases j
  · exact h0
  · change (1 - sampleRotatingProjectors x 0).IsHermitian
    exact Matrix.isHermitian_one.sub h0

/-- The rotating eigenprojectors `sampleRotatingProjectors x 0` do not commute across `x`. -/
theorem sampleRotatingProjectors_noncomm :
    sampleRotatingProjectors ![0, 0] 0 * sampleRotatingProjectors ![Real.pi / 4, 0] 0 ≠
      sampleRotatingProjectors ![Real.pi / 4, 0] 0 * sampleRotatingProjectors ![0, 0] 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h01
  simp only [sampleRotatingProjectors, Matrix.of_apply, unitProjVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.ofReal_one, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, one_mul, mul_one] at h01
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 by
      nlinarith [Real.sq_sqrt zero_le_two]]
    push_cast
    rfl
  rw [hsq] at h01
  norm_num at h01

private lemma trace_sampleRotatingProjectors_zero (x : Fin 2 → ℝ) :
    (sampleRotatingProjectors x 0).trace = 1 := by
  change (∑ i : Fin 3, sampleRotatingProjectors x 0 i i) = 1
  rw [Fin.sum_univ_three]
  simp only [sampleRotatingProjectors, Matrix.of_apply, unitProjVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← sq, zero_pow two_ne_zero, add_zero]
  simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
    congrArg Complex.ofReal (Real.cos_sq_add_sin_sq (x 0))

/-- Joint intended-domain witness for `thm_commutativity_hamiltonian` using `x`-dependent
non-commuting rotating projectors `sampleRotatingProjectors` over `uniformBlockCubeMeasure 2`
and non-scalar density operator `sampleDensityOp`. -/
theorem witness_thm_commutativity_hamiltonian (m : ℕ) :
    (∀ x j, (sampleRotatingProjectors x j).IsHermitian) ∧
    sampleRotatingProjectors ![0, 0] 0 * sampleRotatingProjectors ![Real.pi / 4, 0] 0 ≠
      sampleRotatingProjectors ![Real.pi / 4, 0] 0 * sampleRotatingProjectors ![0, 0] 0 ∧
    Tendsto
      (fun t : ℝ ↦
        ∫ x : Fin 2 → ℝ,
          ‖(sampleDensityOp * NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) •
              ∑ j : Fin 2, (x j : ℂ) • sampleRotatingProjectors x j)).trace‖ ^ (2 * m)
          ∂(uniformBlockCubeMeasure 2))
      atTop (𝓝 (diagSffMoment sampleWeights m)) ∧
    HasTimeAvg
      (fun t : ℝ ↦
        ∫ x : Fin 2 → ℝ,
          ‖(sampleDensityOp * NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) •
              ∑ j : Fin 2, (x j : ℂ) • sampleRotatingProjectors x j)).trace‖ ^ (2 * m)
          ∂(uniformBlockCubeMeasure 2))
      (diagSffMoment sampleWeights m) ∧
    (∀ᵐ x ∂(uniformBlockCubeMeasure 2),
      HasTimeAvg
        (fun t : ℝ ↦
          ‖(sampleDensityOp * NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) •
              ∑ j : Fin 2, (x j : ℂ) • sampleRotatingProjectors x j)).trace‖ ^ (2 * m))
        (diagSffMoment sampleWeights m)) ∧
    ∫ x : Fin 2 → ℝ,
      timeAvg
        (fun t : ℝ ↦
          ‖(sampleDensityOp * NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) •
              ∑ j : Fin 2, (x j : ℂ) • sampleRotatingProjectors x j)).trace‖ ^ (2 * m))
      ∂(uniformBlockCubeMeasure 2) = diagSffMoment sampleWeights m := by
  have : IsProbabilityMeasure (uniformBlockCubeMeasure 2) :=
    isProbabilityMeasure_uniformBlockCubeMeasure 2
  have hd0 : ∀ x : Fin 2 → ℝ,
      (sampleDensityOp * sampleRotatingProjectors x 0).trace = (sampleWeights 0 : ℂ) := fun x ↦ by
    change (∑ i : Fin 3, (sampleDensityOp * sampleRotatingProjectors x 0) i i) =
      (sampleWeights 0 : ℂ)
    rw [Fin.sum_univ_three, sampleDensityOp]
    simp_rw [Matrix.diagonal_mul]
    simp only [sampleRotatingProjectors, Matrix.of_apply, unitProjVec, sampleWeights,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, ← sq,
      zero_pow two_ne_zero, mul_zero, add_zero, Complex.ofReal_one]
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.cos_sq_add_sin_sq (x 0))
  have hd : ∀ (x : Fin 2 → ℝ) (j : Fin 2),
      (sampleDensityOp * sampleRotatingProjectors x j).trace = (sampleWeights j : ℂ) := fun x j ↦ by
    fin_cases j
    · exact hd0 x
    · change (sampleDensityOp * (1 - sampleRotatingProjectors x 0)).trace = (sampleWeights 1 : ℂ)
      rw [mul_sub, mul_one, Matrix.trace_sub, hd0 x]
      simp [sampleDensityOp, sampleWeights, Matrix.trace_diagonal, Fin.sum_univ_three]
      norm_num
  have hmain := thm_commutativity_hamiltonian sampleDensityOp (id : (Fin 2 → ℝ) → Fin 2 → ℝ)
    measurable_id (uniformBlockCubeMeasure_absolutelyContinuous 2) sampleWeights
    sampleRotatingProjectors sampleRotatingProjectors_idem sampleRotatingProjectors_orth
    sum_sampleRotatingProjectors hd m
  exact ⟨sampleRotatingProjectors_isHermitian, sampleRotatingProjectors_noncomm, hmain⟩

/-- Joint intended-domain witness for `thm_commutativity_hamiltonian_infTemp` with `x`-dependent
non-commuting rotating projectors `sampleRotatingProjectors` and block degeneracies
`sampleDeg = ![1, 2]`. -/
theorem witness_thm_commutativity_hamiltonian_infTemp (m : ℕ) :
    Tendsto
      (fun t : ℝ ↦
        ∫ x : Fin 2 → ℝ,
          ‖(NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) •
              ∑ j : Fin 2, (x j : ℂ) • sampleRotatingProjectors x j)).trace‖ ^ (2 * m)
          ∂(uniformBlockCubeMeasure 2))
      atTop (𝓝 (diagSffMoment (fun j ↦ (sampleDeg j : ℝ)) m)) ∧
    HasTimeAvg
      (fun t : ℝ ↦
        ∫ x : Fin 2 → ℝ,
          ‖(NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) •
              ∑ j : Fin 2, (x j : ℂ) • sampleRotatingProjectors x j)).trace‖ ^ (2 * m)
          ∂(uniformBlockCubeMeasure 2))
      (diagSffMoment (fun j ↦ (sampleDeg j : ℝ)) m) ∧
    (∀ᵐ x ∂(uniformBlockCubeMeasure 2),
      HasTimeAvg
        (fun t : ℝ ↦
          ‖(NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) •
              ∑ j : Fin 2, (x j : ℂ) • sampleRotatingProjectors x j)).trace‖ ^ (2 * m))
        (diagSffMoment (fun j ↦ (sampleDeg j : ℝ)) m)) ∧
    ∫ x : Fin 2 → ℝ,
      timeAvg
        (fun t : ℝ ↦
          ‖(NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) •
              ∑ j : Fin 2, (x j : ℂ) • sampleRotatingProjectors x j)).trace‖ ^ (2 * m))
      ∂(uniformBlockCubeMeasure 2) = diagSffMoment (fun j ↦ (sampleDeg j : ℝ)) m := by
  have : IsProbabilityMeasure (uniformBlockCubeMeasure 2) :=
    isProbabilityMeasure_uniformBlockCubeMeasure 2
  have hdeg : ∀ (x : Fin 2 → ℝ) (j : Fin 2),
      (sampleRotatingProjectors x j).trace = (sampleDeg j : ℂ) := fun x j ↦ by
    fin_cases j
    · simp [trace_sampleRotatingProjectors_zero x, sampleDeg]
    · change (1 - sampleRotatingProjectors x 0).trace = (sampleDeg 1 : ℂ)
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        trace_sampleRotatingProjectors_zero x]
      simp [sampleDeg]; norm_num
  exact thm_commutativity_hamiltonian_infTemp (id : (Fin 2 → ℝ) → Fin 2 → ℝ)
    measurable_id (uniformBlockCubeMeasure_absolutelyContinuous 2) sampleDeg
    sampleRotatingProjectors sampleRotatingProjectors_idem sampleRotatingProjectors_orth
    sum_sampleRotatingProjectors hdeg m

/-- Concrete degenerate `3×3` Hermitian Hamiltonian with eigenvalues `log 2, log 3, log 3`. -/
@[expose] noncomputable def sampleHermitianHamiltonian : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(Real.log 2 : ℂ), (Real.log 3 : ℂ), (Real.log 3 : ℂ)]

/-- `sampleHermitianHamiltonian` is Hermitian and instantiates the canonical block spectral
resolution and trace-amplitude bridge. -/
theorem witness_hermitianSpectrum (t : ℝ) :
    ∃ hH : sampleHermitianHamiltonian.IsHermitian,
      sampleHermitianHamiltonian =
        ∑ j : Fin (hermitianBlockCount hH),
          (hermitianAscendingEigenvalues hH j : ℂ) • hermitianBlockProjector hH j ∧
      (NormedSpace.exp (-(Complex.I * (t : ℂ)) • sampleHermitianHamiltonian)).trace =
        sffAmplitude (fun j ↦ (hermitianBlockDegeneracy hH j : ℝ))
          (hermitianAscendingEigenvalues hH) t := by
  have hH : sampleHermitianHamiltonian.IsHermitian := by
    rw [Matrix.IsHermitian, sampleHermitianHamiltonian, Matrix.diagonal_conjTranspose]
    congr 1; funext i; fin_cases i <;> exact Complex.conj_ofReal _
  exact ⟨hH, eq_sum_hermitianBlockProjector hH, trace_exp_of_isHermitian_eq_sffAmplitude hH t⟩

/-! ### Theorems 2 and 3 witness: non-constant alternating positive weights -/

/-- Non-constant alternating weight family `d_j = 2` (even `j`) and `d_j = 1` (odd `j`) on
`2 (n + 1)` spectral blocks. -/
@[expose] def alternatingWeights (n : ℕ) : Fin (2 * (n + 1)) → ℝ :=
  fun j ↦ if Even (j : ℕ) then 2 else 1

lemma alternatingWeights_def (n : ℕ) (j : Fin (2 * (n + 1))) :
    alternatingWeights n j = if Even (j : ℕ) then 2 else 1 :=
  rfl

private lemma sum_range_two_mul_ite_even (a b : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), (if Even j then a else b) = (a + b) * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul k) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)]
    push_cast; ring

private lemma sum_range_alternatingSq (m : ℕ) :
    |∑ j ∈ Finset.range m, (if Even j then (4 : ℝ) else 1) - (5 / 2 : ℝ) * m| ≤ 3 / 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hsum : ∑ j ∈ Finset.range m, (if Even j then (4 : ℝ) else 1) =
        5 * ((m / 2 : ℕ) : ℝ) := by
      conv_lhs => rw [show m = 2 * (m / 2) by omega]
      simpa [show (4 : ℝ) + 1 = 5 by norm_num] using sum_range_two_mul_ite_even 4 1 (m / 2)
    have hm_cast : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
      exact_mod_cast show m = 2 * (m / 2) by omega
    rw [hsum, hm_cast, show (5 : ℝ) * ((m / 2 : ℕ) : ℝ) - 5 / 2 * (2 * ((m / 2 : ℕ) : ℝ)) = 0
      by ring, abs_zero]
    norm_num
  · have hsum : ∑ j ∈ Finset.range m, (if Even j then (4 : ℝ) else 1) =
        5 * ((m / 2 : ℕ) : ℝ) + 4 := by
      conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega, Finset.sum_range_succ]
      rw [sum_range_two_mul_ite_even 4 1 (m / 2),
        ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul (m / 2)) h]
      norm_num
    have hm_cast : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast show m = 2 * (m / 2) + 1 by omega
    rw [hsum, hm_cast,
      show 5 * ((m / 2 : ℕ) : ℝ) + 4 - 5 / 2 * (2 * ((m / 2 : ℕ) : ℝ) + 1) = 3 / 2 by ring,
      abs_of_nonneg (by norm_num)]

private lemma sum_sq_alternatingWeights (n : ℕ) :
    ∑ j : Fin (2 * (n + 1)), alternatingWeights n j ^ 2 = 5 * ((n : ℝ) + 1) := by
  have heq : (∑ j : Fin (2 * (n + 1)), alternatingWeights n j ^ 2) =
      ∑ j ∈ Finset.range (2 * (n + 1)), (if Even j then (4 : ℝ) else 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [alternatingWeights_def]; split_ifs <;> norm_num
  rw [heq, sum_range_two_mul_ite_even 4 1 (n + 1)]
  push_cast; ring

private lemma sum_pow_four_alternatingWeights (n : ℕ) :
    ∑ j : Fin (2 * (n + 1)), (alternatingWeights n j ^ 2) ^ (2 : ℝ) = 17 * ((n : ℝ) + 1) := by
  have heq : (∑ j : Fin (2 * (n + 1)), (alternatingWeights n j ^ 2) ^ (2 : ℝ)) =
      ∑ j ∈ Finset.range (2 * (n + 1)), (if Even j then (16 : ℝ) else 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [alternatingWeights_def]; split_ifs <;> norm_num
  rw [heq, sum_range_two_mul_ite_even 16 1 (n + 1)]
  push_cast; ring

private lemma tendsto_lyapunovRatio_alternatingWeights :
    Tendsto (fun n ↦ lyapunovRatio (alternatingWeights n) 2) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ lyapunovRatio (alternatingWeights n) 2) =
      fun n : ℕ ↦ (17 / 25 : ℝ) * (((n : ℝ) + 1)⁻¹) := funext fun n ↦ by
    rw [lyapunovRatio_def, sum_pow_four_alternatingWeights, sum_sq_alternatingWeights,
      show (5 * ((n : ℝ) + 1)) ^ (2 : ℝ) = (25 * ((n : ℝ) + 1) ^ 2) by
        norm_cast; ring]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [heq]
  have hlim :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  simpa using (tendsto_inv_atTop_zero.comp hlim).const_mul (17 / 25 : ℝ)

private lemma tendsto_lyapunovIncrementRatio_alternatingWeights
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hsh : s + h ≤ 1) :
    Tendsto (fun n ↦ lyapunovIncrementRatio (alternatingWeights n) 1 h s) atTop (𝓝 h) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_inv_atTop_zero.comp hlim).const_mul (8 / 5 : ℝ))
  set N : ℕ := 2 * (n + 1)
  have hN_pos : (0 : ℝ) < N := by positivity
  set a : ℕ := ⌊(N : ℝ) * s⌋₊
  set b : ℕ := ⌊(N : ℝ) * (s + h)⌋₊
  have ha_le_b : a ≤ b := Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hN_pos.le)
  have hb_le_N : b ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_right hN_pos.le hsh)
  have heven : ∀ k : Fin N, (alternatingWeights n k ^ 2) ^ (1 : ℝ) =
      if Even (k : ℕ) then (4 : ℝ) else 1 := fun k ↦ by
    rw [Real.rpow_one, alternatingWeights_def]; split_ifs <;> norm_num
  have hnum : (∑ k : Fin N, if a ≤ (k : ℕ) ∧ (k : ℕ) < b then (alternatingWeights n k ^ 2) ^ (1 : ℝ)
      else 0) =
      (∑ j ∈ Finset.range b, (if Even j then (4 : ℝ) else 1)) -
        ∑ j ∈ Finset.range a, (if Even j then (4 : ℝ) else 1) := by
    have hIco : Finset.filter (fun k : ℕ ↦ a ≤ k ∧ k < b) (Finset.range N) = Finset.Ico a b := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    simp_rw [heven]
    rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ if a ≤ k ∧ k < b then (if Even k then (4 : ℝ) else 1) else 0) N,
      ← Finset.sum_filter, hIco, Finset.sum_Ico_eq_sub _ ha_le_b]
  have hden : (∑ k : Fin N, alternatingWeights n k ^ 2) ^ (1 : ℝ) = 5 * ((n : ℝ) + 1) := by
    rw [Real.rpow_one, sum_sq_alternatingWeights]
  rw [lyapunovIncrementRatio_def, hnum, hden, Real.norm_eq_abs]
  have hSa := abs_le.mp (sum_range_alternatingSq a)
  have hSb := abs_le.mp (sum_range_alternatingSq b)
  have ha_fl := Nat.floor_le (mul_nonneg hN_pos.le hs)
  have ha_lt := Nat.lt_floor_add_one ((N : ℝ) * s)
  have hb_fl := Nat.floor_le (mul_nonneg hN_pos.le (add_nonneg hs hh))
  have hb_lt := Nat.lt_floor_add_one ((N : ℝ) * (s + h))
  have hN_eq : (N : ℝ) = 2 * ((n : ℝ) + 1) := by push_cast [N]; ring
  have hden_pos : (0 : ℝ) < 5 * ((n : ℝ) + 1) := by positivity
  calc
    |((∑ j ∈ Finset.range b, if Even j then (4 : ℝ) else 1) -
        ∑ j ∈ Finset.range a, if Even j then (4 : ℝ) else 1) / (5 * ((n : ℝ) + 1)) - h|
        = |((∑ j ∈ Finset.range b, if Even j then (4 : ℝ) else 1) -
            ∑ j ∈ Finset.range a, if Even j then (4 : ℝ) else 1) -
            5 * ((n : ℝ) + 1) * h| / (5 * ((n : ℝ) + 1)) := by
          rw [show ((∑ j ∈ Finset.range b, if Even j then (4 : ℝ) else 1) -
                ∑ j ∈ Finset.range a, if Even j then (4 : ℝ) else 1) / (5 * ((n : ℝ) + 1)) - h =
              (((∑ j ∈ Finset.range b, if Even j then (4 : ℝ) else 1) -
                ∑ j ∈ Finset.range a, if Even j then (4 : ℝ) else 1) -
                5 * ((n : ℝ) + 1) * h) / (5 * ((n : ℝ) + 1)) by field_simp,
            abs_div, abs_of_pos hden_pos]
    _ ≤ 8 / (5 * ((n : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hden_pos.le
    _ = 8 / 5 * ((n : ℝ) + 1)⁻¹ := by field_simp

/-- Joint intended-domain witness for Theorem 2 (`thm_CLT_lyapunovplus_of_linearIndependent`)
and its Consequences (i)–(iii) using non-constant weights `alternatingWeights` and
`primeLogSpectrum`. -/
theorem witness_thm_CLT_and_consequences (q : ℕ) :
    (∀ (n : ℕ) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto
        (fun k ↦
          timeWindowLaw (rescaledWalk (alternatingWeights n) (primeLogSpectrum (2 * (n + 1))))
            (continuous_rescaledWalk _ _).measurable (hτ_pos k))
        atTop (𝓝 (torusLaw (torusRescaledWalk (alternatingWeights n))
          (continuous_torusRescaledWalk _).measurable))) ∧
    Tendsto (fun n ↦ torusLaw (torusRescaledWalk (alternatingWeights n))
      (continuous_torusRescaledWalk _).measurable) atTop (𝓝 stdComplexGaussian) ∧
    Tendsto (fun n ↦ torusLaw (fun θ ↦ ‖torusRescaledWalk (alternatingWeights n) θ‖ ^ 2)
      ((continuous_torusRescaledWalk _).norm.pow 2).measurable) atTop (𝓝 expOneProbMeasure) ∧
    Tendsto (fun n ↦ timeAvg (fun t : ℝ ↦
      ‖rescaledWalk (alternatingWeights n) (primeLogSpectrum (2 * (n + 1))) t‖ ^ (2 * q)))
      atTop (𝓝 (q ! : ℝ)) ∧
    Tendsto (fun n ↦ torusLaw (fun θ ↦ ‖torusRescaledWalk (alternatingWeights n) θ‖)
      (continuous_torusRescaledWalk _).norm.measurable) atTop
      (𝓝 (rayleighProbabilityMeasure (1 / Real.sqrt 2)
        (one_div_pos.mpr (Real.sqrt_pos.mpr two_pos)))) := by
  have hd : ∀ n, 0 < ∑ j : Fin (2 * (n + 1)), alternatingWeights n j ^ 2 := fun n ↦ by
    rw [sum_sq_alternatingWeights]; positivity
  have hlyap : ∃ r > 1, Tendsto (fun n ↦ lyapunovRatio (alternatingWeights n) r) atTop (𝓝 0) :=
    ⟨2, by norm_num, tendsto_lyapunovRatio_alternatingWeights⟩
  have hclt := thm_CLT_lyapunovplus_of_linearIndependent alternatingWeights
    (fun n ↦ primeLogSpectrum (2 * (n + 1)))
    (fun n ↦ linearIndependent_primeLogSpectrum (2 * (n + 1))) hd hlyap
  have hmom := tendsto_timeAvg_rescaledWalk_norm_pow_two_mul alternatingWeights
    (fun n ↦ primeLogSpectrum (2 * (n + 1))) (q := q)
    (fun n ↦ isNonDegenerateAtOrder_primeLogSpectrum (2 * (n + 1)) q) hd hlyap
  exact ⟨hclt.1, hclt.2, tendsto_torusLaw_norm_sq_expOne alternatingWeights hd hlyap,
    hmom.2, tendsto_torusLaw_norm_rayleigh alternatingWeights hd hlyap⟩

/-- Joint intended-domain witness for Theorem 3 (`thm_wiener_of_linearIndependent`) using
non-constant weights `alternatingWeights` and `primeLogSpectrum`. -/
theorem witness_thm_wiener :
    (∀ (n : ℕ) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto (fun k ↦ timeWindowLaw
          (torusBrokenWalk (alternatingWeights n) ∘ torusFlow (primeLogSpectrum (2 * (n + 1))))
          ((continuous_torusBrokenWalk _).comp (continuous_torusFlow _)).measurable (hτ_pos k))
        atTop (𝓝 (torusLaw (torusBrokenWalk (alternatingWeights n))
          (continuous_torusBrokenWalk _).measurable))) ∧
    Tendsto (fun n ↦ torusLaw (torusBrokenWalk (alternatingWeights n))
      (continuous_torusBrokenWalk _).measurable) atTop (𝓝 (planarWienerMeasure (1 / 2))) ∧
    Tendsto (fun n ↦ torusLaw (fun θ ↦ (Real.sqrt 2 : ℝ) • torusBrokenWalk (alternatingWeights n) θ)
      ((continuous_const_smul (Real.sqrt 2 : ℝ)).comp
        (continuous_torusBrokenWalk _)).measurable) atTop (𝓝 (planarWienerMeasure 1)) := by
  have hd : ∀ n, 0 < ∑ j : Fin (2 * (n + 1)), alternatingWeights n j ^ 2 := fun n ↦ by
    rw [sum_sq_alternatingWeights]; positivity
  have hlyap : ∃ r > 1, Tendsto (fun n ↦ lyapunovRatio (alternatingWeights n) r) atTop (𝓝 0) :=
    ⟨2, by norm_num, tendsto_lyapunovRatio_alternatingWeights⟩
  have hw := thm_wiener_of_linearIndependent alternatingWeights
    (fun n ↦ primeLogSpectrum (2 * (n + 1)))
    (fun n ↦ linearIndependent_primeLogSpectrum (2 * (n + 1))) hd hlyap
    (fun _ _ hs hh hsh ↦ tendsto_lyapunovIncrementRatio_alternatingWeights hs hh hsh)
  exact ⟨hw.1, hw.2.2.1, hw.2.2.2⟩

/-! ### Theorem 4 witness: exact moments and generating function -/

/-- Joint intended-domain witness for Theorem 4 (`thm_moments`, `hasTimeAvg_besselI_sffAmplitude`,
and `tendsto_exactSffMoment_div_pow_factorial`) on non-constant weights `(1, 2, 3)` and
`primeLogSpectrum 3`. -/
theorem witness_thm_moments {p m : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 ≤ z) :
    (∀ k ≤ p, HasTimeAvg (fun t : ℝ ↦ sff (![1, 2, 3] : Fin 3 → ℝ) (primeLogSpectrum 3) t ^ k)
      (exactSffMoment (![1, 2, 3] : Fin 3 → ℝ) k)) ∧
    HasTimeAvg (fun t : ℝ ↦ Real.besselI 0
        (2 * ‖sffAmplitude (![1, 2, 3] : Fin 3 → ℝ) (primeLogSpectrum 3) t‖ * Real.sqrt z))
      (momentGenFn (![1, 2, 3] : Fin 3 → ℝ) z) ∧
    Tendsto (fun n ↦ exactSffMoment (alternatingWeights n) m /
      (weightPowerSum (alternatingWeights n) 1) ^ m) atTop (𝓝 (m ! : ℝ)) := by
  have hd : ∀ n, 0 < weightPowerSum (alternatingWeights n) 1 := fun n ↦ by
    rw [weightPowerSum_one, sum_sq_alternatingWeights]; positivity
  have hlyap : ∃ r > 1, Tendsto (fun n ↦ lyapunovRatio (alternatingWeights n) r) atTop (𝓝 0) :=
    ⟨2, by norm_num, tendsto_lyapunovRatio_alternatingWeights⟩
  exact ⟨(thm_moments (isNonDegenerateAtOrder_primeLogSpectrum 3 p) hp).1,
    hasTimeAvg_besselI_sffAmplitude_eq_momentGenFn (![1, 2, 3] : Fin 3 → ℝ)
      (isNonDegenerateAtOrder_primeLogSpectrum 3) hz,
    tendsto_exactSffMoment_div_pow_factorial alternatingWeights hd hlyap m⟩

/-- Intended-domain witness showing Theorem 4 (`thm_moments`) also applies to the strictly positive
affine-independent (but `ℚ`-linearly dependent) spectrum `![1, 2]`. -/
theorem witness_thm_moments_affineOnly {p : ℕ} (hp : 1 ≤ p) :
    ∀ k ≤ p, HasTimeAvg (fun t : ℝ ↦ sff (![1, 3] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ) t ^ k)
      (exactSffMoment (![1, 3] : Fin 2 → ℝ) k) :=
  (thm_moments (counterexample_appendix_D_lemma.2.2.1 p) hp).1

/-! ### Appendix B finite-`n` Kluyver–Bessel witness -/

/-- Joint intended-domain witness for the Appendix B finite-`n` Kluyver–Bessel CDF and PDF
theorems (`tendsto_timeWindowLaw_sff_lt_kluyverBesselCDF` and
`map_norm_sq_torusLaw_torusWalk_eq_withDensity`) on non-constant weights `![1, 2, 1, 3]` and
`primeLogSpectrum 4`. -/
theorem witness_kluyverBessel {r : ℝ} (hr : 0 ≤ r) :
    (∀ {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto
        (fun k ↦ (timeWindowLaw (fun t ↦ ‖sffAmplitude (![1, 2, 1, 3] : Fin 4 → ℝ)
            (primeLogSpectrum 4) t‖ ^ 2)
          ((continuous_sffAmplitude _ _).norm.pow 2).measurable (hτ_pos k) : Measure ℝ)
          (Set.Iio (r ^ 2)))
        atTop (𝓝 (ENNReal.ofReal (kluyverBesselCDF (![1, 2, 1, 3] : Fin 4 → ℝ) r)))) ∧
    ((torusLaw (torusWalk (![1, 2, 1, 3] : Fin 4 → ℝ))
        (continuous_torusWalk _).measurable : Measure ℂ).map (fun z : ℂ ↦ ‖z‖ ^ 2)) =
      volume.withDensity (fun s : ℝ ↦ ENNReal.ofReal
        (if 0 < s then kluyverBesselPDF (![1, 2, 1, 3] : Fin 4 → ℝ) s else 0)) := by
  have hd :
      4 ≤ (Finset.univ.filter fun j : Fin 4 ↦ (![1, 2, 1, 3] : Fin 4 → ℝ) j ≠ 0).card := by
    rw [Finset.filter_true_of_mem fun j _ ↦ by fin_cases j <;> norm_num, Finset.card_fin]
  exact ⟨fun hτ_pos hτ_top ↦ tendsto_timeWindowLaw_sff_lt_kluyverBesselCDF
      (![1, 2, 1, 3] : Fin 4 → ℝ) (primeLogSpectrum 4) (linearIndependent_primeLogSpectrum 4)
      (le_trans (by norm_num : 2 ≤ 4) hd) hr hτ_pos hτ_top,
    map_norm_sq_torusLaw_torusWalk_eq_withDensity (![1, 2, 1, 3] : Fin 4 → ℝ) hd⟩

/-! ### Theorems 5 and 6 witness: non-diagonal doubly degenerate free-fermion model -/

/-- Two-to-one mode-grouping map `Fin (2 (n + 2)) → Fin (n + 2)` matching doubly degenerate
one-particle levels `g_j = 2` (`L = 2 L_B`). -/
@[expose] def doublyDegenerateMap (n : ℕ) (k : Fin (2 * (n + 2))) : Fin (n + 2) :=
  ⟨k.1 / 2, by omega⟩

/-- One-particle energies `Λ_k = log(p_{⌊k/2⌋})` for the doubly degenerate free-fermion model. -/
@[expose] noncomputable def doublyDegenerateEnergies (n : ℕ) : Fin (2 * (n + 2)) → ℝ :=
  fun k ↦ primeLogSpectrum (n + 2) (doublyDegenerateMap n k)

private lemma card_filter_doublyDegenerateMap (n : ℕ) (j : Fin (n + 2)) :
    (Finset.univ.filter fun k : Fin (2 * (n + 2)) ↦ doublyDegenerateMap n k = j).card = 2 := by
  have hj := j.isLt
  have heq : (Finset.univ.filter fun k : Fin (2 * (n + 2)) ↦ doublyDegenerateMap n k = j) =
      ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩} : Finset (Fin (2 * (n + 2)))) := by
    ext k
    have hk := k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, doublyDegenerateMap]
    omega
  rw [heq, Finset.card_pair]
  intro h
  have h' := congrArg Fin.val h
  dsimp at h'
  omega

private lemma ff_m₀_ne_m₁ (n : ℕ) :
    (fun _ : Fin (2 * (n + 2)) ↦ false) ≠ (fun _ : Fin (2 * (n + 2)) ↦ true) := fun h ↦ by
  simpa using congrFun h ⟨0, by omega⟩

private noncomputable def ffHouseholderVec (n : ℕ) (k : Fin (2 * (n + 2)) → Bool) : ℂ :=
  if k = (fun _ ↦ false) then (3 / 5 : ℂ) else if k = (fun _ ↦ true) then (4 / 5 : ℂ) else 0

private lemma ff_sum_two_pivot {α : Type*} [Fintype α] {a b : α} (hab : a ≠ b) (f : α → ℂ)
    (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) : ∑ k : α, f k = f a + f b := by
  classical
  have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f hmem, Finset.sum_eq_zero fun k hk ↦
      hf k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1,
    add_zero]

private noncomputable def ffUnitary (n : ℕ) :
    Matrix (Fin (2 * (n + 2)) → Bool) (Fin (2 * (n + 2)) → Bool) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then (1 : ℂ) else 0) - 2 * ffHouseholderVec n i * ffHouseholderVec n j

private lemma ffUnitary_star (n : ℕ) : star (ffUnitary n) = ffUnitary n := by
  ext i j
  have hstar : ∀ k, star (ffHouseholderVec n k) = ffHouseholderVec n k := fun k ↦ by
    dsimp only [ffHouseholderVec]; split_ifs <;> norm_num
  simp only [Matrix.star_apply, ffUnitary, Matrix.of_apply, star_sub, star_mul, hstar, star_ofNat]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij, Ne.symm hij]; ring

private lemma ffUnitary_mem_unitaryGroup (n : ℕ) :
    ffUnitary n ∈ Matrix.unitaryGroup (Fin (2 * (n + 2)) → Bool) ℂ := by
  classical
  have hv_sum : ∑ k : Fin (2 * (n + 2)) → Bool,
      ffHouseholderVec n k * ffHouseholderVec n k = 1 := by
    rw [ff_sum_two_pivot (ff_m₀_ne_m₁ n) _ fun k hk0 hk1 ↦ by simp [ffHouseholderVec, hk0, hk1]]
    simp [ffHouseholderVec, (ff_m₀_ne_m₁ n).symm]; norm_num
  have hU2 : ffUnitary n * ffUnitary n = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin (2 * (n + 2)) → Bool,
        ffUnitary n i k * ffUnitary n k j =
          (if i = k then (if k = j then (1 : ℂ) else 0) else 0) -
            2 * ffHouseholderVec n j * (if i = k then ffHouseholderVec n k else 0) -
            2 * ffHouseholderVec n i * (if k = j then ffHouseholderVec n k else 0) +
            4 * ffHouseholderVec n i * ffHouseholderVec n j *
              (ffHouseholderVec n k * ffHouseholderVec n k) := fun k ↦ by
      simp only [ffUnitary, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.sum_ite_eq', hv_sum]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  refine ⟨?_, ?_⟩ <;> rw [ffUnitary_star] <;> exact hU2

/-- Genuinely non-diagonal Hermitian free-fermion Hamiltonian family with doubly degenerate
one-particle levels `doublyDegenerateEnergies n`. -/
noncomputable def witnessFreeFermionHamiltonian (n : ℕ) :
    Matrix (Fin (2 * (n + 2)) → Bool) (Fin (2 * (n + 2)) → Bool) ℂ :=
  ffUnitary n * Matrix.diagonal (fun m ↦ (freeFermionEnergy 0 (doublyDegenerateEnergies n) m : ℂ)) *
    star (ffUnitary n)

lemma witnessFreeFermionHamiltonian_isHermitian (n : ℕ) :
    (witnessFreeFermionHamiltonian n).IsHermitian :=
  isHermitian_unitary_conj_diagonal (Equiv.refl _)
    (freeFermionEnergy 0 (doublyDegenerateEnergies n))
    ⟨ffUnitary n, ffUnitary_mem_unitaryGroup n⟩

private lemma witnessFreeFermionHamiltonian_spec (n : ℕ) :
    ∃ e : (Fin (2 * (n + 2)) → Bool) ≃ (Fin (2 * (n + 2)) → Bool),
      ∀ m, (witnessFreeFermionHamiltonian_isHermitian n).eigenvalues (e m) =
        freeFermionEnergy 0 (doublyDegenerateEnergies n) m :=
  exists_equiv_eigenvalues_eq_of_unitary_conj (Equiv.refl _)
    (freeFermionEnergy 0 (doublyDegenerateEnergies n))
    ⟨ffUnitary n, ffUnitary_mem_unitaryGroup n⟩
    (witnessFreeFermionHamiltonian_isHermitian n)

private lemma witnessFreeFermionHamiltonian_nondiag (n : ℕ) :
    ∃ a b, a ≠ b ∧ witnessFreeFermionHamiltonian n a b ≠ 0 := by
  classical
  let m₀ : Fin (2 * (n + 2)) → Bool := fun _ ↦ false
  let m₁ : Fin (2 * (n + 2)) → Bool := fun _ ↦ true
  have hm := ff_m₀_ne_m₁ n
  refine ⟨m₀, m₁, hm, ?_⟩
  let d : (Fin (2 * (n + 2)) → Bool) → ℝ := freeFermionEnergy 0 (doublyDegenerateEnergies n)
  have hd0 : d m₀ = 0 := by simp [d, freeFermionEnergy_def, m₀]
  have hd1_pos : 0 < d m₁ := by
    rw [show d m₁ = ∑ k : Fin (2 * (n + 2)), doublyDegenerateEnergies n k by
      simp [d, freeFermionEnergy_def, m₁]]
    refine Finset.sum_pos' (fun k _ ↦ Real.log_nonneg (by exact_mod_cast
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
        (doublyDegenerateMap n k)).one_lt.le))
      ⟨⟨2, by omega⟩, Finset.mem_univ _, Real.log_pos (by exact_mod_cast
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
          (doublyDegenerateMap n ⟨2, by omega⟩)).one_lt)⟩
  have hentry : witnessFreeFermionHamiltonian n m₀ m₁ = (168 / 625 : ℂ) * (d m₁ : ℂ) := by
    dsimp only [witnessFreeFermionHamiltonian]
    rw [ffUnitary_star, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    rw [ff_sum_two_pivot hm _ fun k hk0 hk1 ↦ by
      have h0 : ffUnitary n m₀ k = 0 := by
        simp [ffUnitary, ffHouseholderVec, m₀, hk0, hk0.symm, hk1]
      rw [h0, zero_mul, zero_mul]]
    rw [show (freeFermionEnergy 0 (doublyDegenerateEnergies n) m₀ : ℂ) = (d m₀ : ℂ) from rfl,
      hd0, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
      show (freeFermionEnergy 0 (doublyDegenerateEnergies n) m₁ : ℂ) = (d m₁ : ℂ) from rfl]
    simp [ffUnitary, ffHouseholderVec, m₀, m₁, hm, hm.symm]
    ring
  rw [hentry]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd1_pos.ne')

/-- Joint intended-domain witness for Theorems 5 and 6 (`thm_free_fermion_hamiltonian` and
`thm_moments_free_hamiltonian`) on the genuinely non-diagonal Hermitian free-fermion Hamiltonian
`witnessFreeFermionHamiltonian` with `g_j = 2` (`L = 2 (n + 2)`) and `primeLogSpectrum` energies. -/
theorem witness_thm_free_fermion (n M : ℕ) :
    (witnessFreeFermionHamiltonian n).IsHermitian ∧
    (∃ a b, a ≠ b ∧ witnessFreeFermionHamiltonian n a b ≠ 0) ∧
    (∀ {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto
        (fun k ↦ timeWindowLaw
          (fun t : ℝ ↦ Real.log (‖(NormedSpace.exp
            (-(Complex.I * (t : ℂ)) • witnessFreeFermionHamiltonian n)).trace‖ ^ 2) /
            Real.sqrt (∑ _j : Fin (n + 2), (2 : ℝ) ^ 2))
          (by
            have heq : (fun t : ℝ ↦ Real.log (‖(NormedSpace.exp
                (-(Complex.I * (t : ℂ)) • witnessFreeFermionHamiltonian n)).trace‖ ^ 2) /
                Real.sqrt (∑ _j : Fin (n + 2), (2 : ℝ) ^ 2)) =
                freeFermionLogNorm (fun _ : Fin (n + 2) ↦ 2) (primeLogSpectrum (n + 2)) :=
              funext fun t ↦ by
                rw [trace_exp_freeFermionHamiltonian (witnessFreeFermionHamiltonian_isHermitian n)
                    0 (doublyDegenerateEnergies n) (witnessFreeFermionHamiltonian_spec n),
                  norm_freeFermionPartition_sq_eq_freeFermionSff 0 (doublyDegenerateEnergies n)
                    (fun _ ↦ 2) (primeLogSpectrum (n + 2)) (doublyDegenerateMap n)
                    (fun _ ↦ rfl) (card_filter_doublyDegenerateMap n) t,
                  freeFermionLogNorm_def]
                simp only [Nat.cast_ofNat]
            rw [heq]; exact measurable_freeFermionLogNorm _ _)
          (hτ_pos k))
        atTop (𝓝 (torusLaw (torusFreeFermionLogNorm (fun _ : Fin (n + 2) ↦ 2))
          (measurable_torusFreeFermionLogNorm _)))) ∧
    Tendsto
      (fun m ↦ torusLaw (torusFreeFermionLogNorm (fun _ : Fin (m + 2) ↦ 2))
        (measurable_torusFreeFermionLogNorm _))
      atTop (𝓝 freeFermionLimitGaussian) ∧
    (∀ {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto
        (fun k ↦ timeWindowLaw
          (fun t : ℝ ↦ (‖(NormedSpace.exp
            (-(Complex.I * (t : ℂ)) • witnessFreeFermionHamiltonian n)).trace‖ ^ 2) ^
            ((Real.sqrt (∑ _j : Fin (n + 2), (2 : ℝ) ^ 2))⁻¹))
          (by
            have heq : (fun t : ℝ ↦ (‖(NormedSpace.exp
                (-(Complex.I * (t : ℂ)) • witnessFreeFermionHamiltonian n)).trace‖ ^ 2) ^
                ((Real.sqrt (∑ _j : Fin (n + 2), (2 : ℝ) ^ 2))⁻¹)) =
                fun t : ℝ ↦ (freeFermionSff (fun _ : Fin (n + 2) ↦ 2)
                  (primeLogSpectrum (n + 2)) t) ^
                  ((Real.sqrt (∑ _j : Fin (n + 2), (2 : ℝ) ^ 2))⁻¹) := funext fun t ↦ by
                rw [trace_exp_freeFermionHamiltonian (witnessFreeFermionHamiltonian_isHermitian n)
                    0 (doublyDegenerateEnergies n) (witnessFreeFermionHamiltonian_spec n),
                  norm_freeFermionPartition_sq_eq_freeFermionSff 0 (doublyDegenerateEnergies n)
                    (fun _ ↦ 2) (primeLogSpectrum (n + 2)) (doublyDegenerateMap n)
                    (fun _ ↦ rfl) (card_filter_doublyDegenerateMap n) t]
            rw [heq]; exact (continuous_freeFermionSff_rpow _ _).measurable)
          (hτ_pos k))
        atTop
        (𝓝 (torusLaw
          (fun θ : UnitAddTorus (Fin (n + 2)) ↦
            (torusFreeFermionSff (fun _ : Fin (n + 2) ↦ 2) θ) ^
              ((Real.sqrt (∑ _j : Fin (n + 2), (2 : ℝ) ^ 2))⁻¹))
          (continuous_torusFreeFermionSff_rpow _).measurable))) ∧
    Tendsto
      (fun m ↦ torusLaw
        (fun θ : UnitAddTorus (Fin (m + 2)) ↦
          (torusFreeFermionSff (fun _ : Fin (m + 2) ↦ 2) θ) ^
            ((Real.sqrt (∑ _j : Fin (m + 2), (2 : ℝ) ^ 2))⁻¹))
        (continuous_torusFreeFermionSff_rpow _).measurable)
      atTop (𝓝 freeFermionLimitLogNormal) ∧
    HasTimeAvg
      (fun t : ℝ ↦ ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) •
        witnessFreeFermionHamiltonian n)).trace‖ ^ (2 * M))
      (∏ _j : Fin (n + 2), (Nat.choose (4 * M) (2 * M) : ℝ)) := by
  let g : ∀ m, Fin (m + 2) → ℕ := fun m _ ↦ 2
  have hg_pos : ∀ m, 0 < ∑ j : Fin (m + 2), (g m j : ℝ) ^ 2 := fun m ↦ by
    simp only [g, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    positivity
  have hlyap : ∃ q > 2, Tendsto (fun m ↦ integrableLyapunovRatio (g m) q) atTop (𝓝 0) := by
    refine ⟨4, by norm_num, ?_⟩
    have heq : (fun m : ℕ ↦ integrableLyapunovRatio (g m) 4) =
        fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹ := funext fun m ↦ by
      rw [integrableLyapunovRatio_def]
      simp only [g, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp [hm]; ring
    rw [heq]
    have hlim :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    exact tendsto_inv_atTop_zero.comp hlim
  have hff := thm_free_fermion_hamiltonian witnessFreeFermionHamiltonian
    witnessFreeFermionHamiltonian_isHermitian (fun _ ↦ 0) doublyDegenerateEnergies g
    (fun m ↦ primeLogSpectrum (m + 2)) doublyDegenerateMap
    witnessFreeFermionHamiltonian_spec (fun _ _ ↦ rfl)
    card_filter_doublyDegenerateMap (fun m ↦ linearIndependent_primeLogSpectrum (m + 2))
    hg_pos hlyap
  have hmom := thm_moments_free_hamiltonian (witnessFreeFermionHamiltonian_isHermitian n) 0
    (doublyDegenerateEnergies n) (g n) (doublyDegenerateMap n)
    (witnessFreeFermionHamiltonian_spec n) (fun _ ↦ rfl) (card_filter_doublyDegenerateMap n)
    (linearIndependent_primeLogSpectrum (n + 2)) M
  refine ⟨witnessFreeFermionHamiltonian_isHermitian n, witnessFreeFermionHamiltonian_nondiag n,
    ?_, hff.2.1, ?_, hff.2.2.2, hmom⟩
  · intro τ hτ_pos hτ_top
    simpa only [g, Nat.cast_ofNat] using hff.1 n hτ_pos hτ_top
  · intro τ hτ_pos hτ_top
    simpa only [g, Nat.cast_ofNat] using hff.2.2.1 n hτ_pos hτ_top

end Papers.arxiv_2505_05199
