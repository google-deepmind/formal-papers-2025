module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Chokri Manai, Simone
   Warzel, "The Quantum Random Energy Model is the Limit of Quantum $ p $-Spin Glasses",
   arXiv:2505.02458 (v2), https://arxiv.org/abs/2505.02458. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02458.Defs
public import Papers.arxiv_2505_02458.ExtremeDeviations
public import Papers.arxiv_2505_02458.GaussianConcentration
public import Papers.arxiv_2505_02458.TransverseField

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2505_02458.ClassicalLimit
import Papers.arxiv_2505_02458.ClusterProbability
import Papers.arxiv_2505_02458.LowerBound

/-!
# Main Theorem: Convergence of the Quantum $p$-Spin Glass Pressure to the QREM

Complete formalization of Section 2.3 and Theorem 1.2 (`\label{thm:main}`, Equation (1.11)) of
Kouraich, Manai, and Warzel, *The Quantum Random Energy Model is the Limit of Quantum $p$-Spin
Glasses* (`arXiv:2505.02458v2`), under standard Lean axioms:

1. **Trace-exponential decoupling and deterministic cluster upper bound (Section 2.3,
   Equations (2.11)–(2.13))**:
   - `re_trace_exp_neg_hamiltonian_le`: Loewner perturbation bound
     $\mathrm{Re}\,\mathrm{Tr} e^{-\beta H_{p,N}} \le
     e^{\beta\Gamma \|T_{\mathcal{L}_\varepsilon^+}\|}
     (\mathrm{Re}\,\mathrm{Tr} e^{-\beta U_p \mathbf{1}_{\mathcal{L}_\varepsilon}} +
     \mathrm{Re}\,\mathrm{Tr} e^{-\beta H_{\mathcal{L}_\varepsilon^c}})$.
   - `re_trace_exp_neg_restrictedHamiltonian_compl_le`: complement partition bound
     $\mathrm{Re}\,\mathrm{Tr} e^{-\beta H_{\mathcal{L}_\varepsilon^c}} \le e^{\beta\varepsilon N}
     \mathrm{Re}\,\mathrm{Tr} e^{\beta\Gamma T}$.
   - `quantumPressure_le_of_cluster_diam_le`: deterministic finite-volume pressure upper bound
     when every maximal $r$-connected component of $\mathcal{L}_\varepsilon^+$ has Hamming
     diameter at most $N r L$.
2. **Borel–Cantelli asymptotic upper bound and Theorem 1.2 (`thm:main`, Equation (1.11))**:
   - `quantumPressure_limsup_le_qremPressure`: combining cluster-diameter tail decay, Gaussian
     pressure self-averaging, and the first Borel–Cantelli lemma to establish
     $\limsup_{p\to\infty} \limsup_{N\to\infty} \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] \le
     \Phi_\infty(\beta, \Gamma)$.
   - `quantumPSpin_pressure_limit_eq_qremPressure`: Theorem 1.2,
     $\lim_{p\to\infty} \liminf_{N\to\infty} \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] =
     \lim_{p\to\infty} \limsup_{N\to\infty} \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] =
     \Phi_\infty(\beta, \Gamma)$.
   - `quantumPSpin_pressure_even_limit_eq_qremPressure`: Remark 1 specialization when the
     thermodynamic limit $\lim_{N\to\infty} \mathbb{E}[\Phi_{2p,N}(\beta, \Gamma)]$ exists for
     all even $2p$.
   - `purePSpinEnergy_pressure_limit_eq_qremPressure`: instantiation of Theorem 1.2 on the pure
     $p$-spin Hamiltonian of Equation (1.4) with i.i.d. standard Gaussian couplings.

## Source correspondence

`PSpinLimit_v2.tex`:
- Section 1.1 (`\label{eq:pspin}`, Equation (1.4)):
  `purePSpinEnergy_pressure_limit_eq_qremPressure`.
- Section 1.2 (`\label{thm:main}`, `\label{eq:main}`, Remark 1):
  `quantumPSpin_pressure_limit_eq_qremPressure`,
  `quantumPSpin_pressure_even_limit_eq_qremPressure`.
- Section 2.3 (`\label{eq:proof2}`, Equations (2.11)–(2.13)):
  `re_trace_exp_neg_hamiltonian_le`, `re_trace_exp_neg_restrictedHamiltonian_compl_le`,
  `quantumPressure_le_of_cluster_diam_le`, `quantumPressure_limsup_le_qremPressure`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02458

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator NNReal ENNReal

noncomputable section

/-! ### Private Matrix, Trace-Exponential, and Filter Helpers -/

private lemma restrictedTransverseField_eq_mat (N : ℕ) (S : Set (SpinConfig N)) :
    restrictedTransverseField N S = restrictedTransverseFieldMat N S := by
  classical
  ext σ σ'
  simp [restrictedTransverseField_apply, Set.indicator_apply]

private lemma exp_real_smul_one {m : Type*} [Fintype m] [DecidableEq m] (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix m m ℂ)) = Real.exp r • (1 : Matrix m m ℂ) := by
  let A : Matrix m m ℂ := r • (1 : Matrix m m ℂ)
  have hA : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← hA.cfc_exp, show A = algebraMap ℝ (Matrix m m ℂ) r by rw [Algebra.algebraMap_eq_smul_one],
    cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma l2_opNorm_smul_one_sub_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {T : Matrix m m ℂ} (hT : T.IsHermitian) :
    ((‖T‖ : ℝ) • (1 : Matrix m m ℂ) - T).PosSemidef := by
  let M : ℝ := ‖T‖
  let B : Matrix m m ℂ := M • (1 : Matrix m m ℂ) - T
  have hB : B.IsHermitian := (Matrix.isHermitian_one.smul (IsSelfAdjoint.all M)).sub hT
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hB, fun x ↦ ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  swap
  · have hstar : star (star x ⬝ᵥ (B *ᵥ x)) = star x ⬝ᵥ (B *ᵥ x) := by
      simp only [dotProduct, mulVec, star_sum, star_mul', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hBij : star (B j i) = B i j := congr_fun (congr_fun hB.eq i) j
      simp only [Pi.star_apply, star_star, hBij]
      ring
    exact (Complex.conj_eq_iff_im.mp hstar).symm
  let op (A : Matrix m m ℂ) := Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) A
  let v : EuclideanSpace ℂ m := WithLp.toLp 2 x
  have hv_sq : ‖v‖ ^ 2 = (star x ⬝ᵥ x).re := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ i : m, ‖x i‖ ^ 2 = Complex.reCLM (∑ i : m, star (x i) * x i)
    rw [map_sum Complex.reCLM]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.conj_mul', ← Complex.ofReal_pow]
  have hinner : ⟪v, op T v⟫_ℂ = star x ⬝ᵥ (T *ᵥ x) := by
    rw [show op T v = WithLp.toLp 2 (T *ᵥ x) from Matrix.toEuclideanCLM_toLp T x]
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcs : (star x ⬝ᵥ (T *ᵥ x)).re ≤ M * (star x ⬝ᵥ x).re := by
    calc (star x ⬝ᵥ (T *ᵥ x)).re
        ≤ ‖star x ⬝ᵥ (T *ᵥ x)‖ := Complex.re_le_norm _
      _ = ‖⟪v, op T v⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖v‖ * ‖op T v‖ := norm_inner_le_norm v _
      _ ≤ ‖v‖ * (‖op T‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((op T).le_opNorm v) (norm_nonneg v)
      _ = M * ‖v‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; dsimp [M]; ring
      _ = M * (star x ⬝ᵥ x).re := by rw [hv_sq]
  have hquad : star x ⬝ᵥ (B *ᵥ x) = (M : ℂ) * (star x ⬝ᵥ x) - star x ⬝ᵥ (T *ᵥ x) := by
    have hmul : B *ᵥ x = (M : ℂ) • x - T *ᵥ x := by
      ext i
      simp [B, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul, sub_mul, Finset.sum_sub_distrib]
    rw [hmul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hquad, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  linarith

private lemma exp_add_eq_add_sub_one_of_mul_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {X Y : Matrix m m ℂ} (hXY : X * Y = 0) (hYX : Y * X = 0) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X + NormedSpace.exp Y - 1 := by
  have hcomm : Commute X Y := hXY.trans hYX.symm
  have hpowX : ∀ k : ℕ, 1 ≤ k → X ^ k * Y = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_succ, Matrix.mul_assoc, hXY, mul_zero]
  let mulR : Matrix m m ℂ →L[ℝ] Matrix m m ℂ :=
    { toLinearMap :=
        { toFun := fun Z ↦ Z * Y
          map_add' := fun _ _ ↦ add_mul _ _ _
          map_smul' := fun r Z ↦ smul_mul_assoc r Z Y }
      cont := continuous_id.mul continuous_const }
  have hsumX := mulR.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X)
  have hsumX_eq : HasSum (fun k : ℕ ↦ mulR (NormedSpace.expSeries ℝ _ k fun _ ↦ X)) Y := by
    have h0 : Y = ∑ k ∈ Finset.range 1, mulR (NormedSpace.expSeries ℝ _ k fun _ ↦ X) := by
      simp [mulR, NormedSpace.expSeries_apply_eq]
    rw [h0]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    dsimp [mulR]
    rw [NormedSpace.expSeries_apply_eq, smul_mul_assoc, hpowX k hk, smul_zero]
  have hexpXY : NormedSpace.exp X * Y = Y := hsumX.unique hsumX_eq
  have hpowY : ∀ k : ℕ, 1 ≤ k → NormedSpace.exp X * Y ^ k = Y ^ k := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_succ', ← Matrix.mul_assoc, hexpXY]
  let mulL : Matrix m m ℂ →L[ℝ] Matrix m m ℂ :=
    { toLinearMap :=
        { toFun := fun Z ↦ NormedSpace.exp X * Z
          map_add' := fun _ _ ↦ mul_add _ _ _
          map_smul' := fun r Z ↦ mul_smul_comm r (NormedSpace.exp X) Z }
      cont := continuous_const.mul continuous_id }
  have hsumY := mulL.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) Y)
  have hsumY_eq : HasSum (fun k : ℕ ↦ mulL (NormedSpace.expSeries ℝ _ k fun _ ↦ Y))
      (NormedSpace.exp X + NormedSpace.exp Y - 1) := by
    have hsplit := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) Y
    have hterm : ∀ k : ℕ,
        mulL (NormedSpace.expSeries ℝ _ k fun _ ↦ Y) =
          (NormedSpace.expSeries ℝ _ k fun _ ↦ Y) +
            (if k = 0 then NormedSpace.exp X - 1 else 0) := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [mulL, NormedSpace.expSeries_apply_eq]
      · simp only [hk, ↓reduceIte, add_zero]
        dsimp [mulL]
        rw [NormedSpace.expSeries_apply_eq, mul_smul_comm,
          hpowY k (Nat.one_le_iff_ne_zero.mpr hk)]
    simp_rw [hterm]
    have hfin : HasSum (fun k : ℕ ↦ if k = 0 then NormedSpace.exp X - 1 else 0)
        (NormedSpace.exp X - 1) := hasSum_ite_eq 0 (NormedSpace.exp X - 1)
    convert hsplit.add hfin using 1
    abel
  rw [Matrix.exp_add_of_commute _ _ hcomm]
  exact hsumY.unique hsumY_eq

private lemma pow_entry_mono_of_nonneg_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ}
    (hPQ : ∀ i j : ι,
      0 ≤ (P i j).re ∧ (P i j).re ≤ (Q i j).re ∧ (P i j).im = 0 ∧ (Q i j).im = 0)
    (k : ℕ) (i j : ι) :
    0 ≤ ((P ^ k) i j).re ∧ ((P ^ k) i j).re ≤ ((Q ^ k) i j).re ∧
      ((P ^ k) i j).im = 0 ∧ ((Q ^ k) i j).im = 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
    have hsum_re : ∀ f : ι → ℂ, (∑ l, f l).re = ∑ l, (f l).re := fun f ↦ by
      change Complex.reCLM (∑ l, f l) = _
      rw [map_sum Complex.reCLM]; rfl
    have hsum_im : ∀ f : ι → ℂ, (∑ l, f l).im = ∑ l, (f l).im := fun f ↦ by
      change Complex.imCLM (∑ l, f l) = _
      rw [map_sum Complex.imCLM]; rfl
    rw [hsum_re, hsum_re, hsum_im, hsum_im]
    refine ⟨Finset.sum_nonneg fun l _ ↦ ?_, Finset.sum_le_sum fun l _ ↦ ?_,
      Finset.sum_eq_zero fun l _ ↦ ?_, Finset.sum_eq_zero fun l _ ↦ ?_⟩
    · obtain ⟨h1, _, him1, _⟩ := ih i l
      obtain ⟨h2, _, him2, _⟩ := hPQ l j
      rw [Complex.mul_re, him1, him2, mul_zero, sub_zero]
      exact mul_nonneg h1 h2
    · obtain ⟨h1, hle1, him1, him1'⟩ := ih i l
      obtain ⟨h2, hle2, him2, him2'⟩ := hPQ l j
      rw [Complex.mul_re, Complex.mul_re, him1, him2, him1', him2', mul_zero, sub_zero, sub_zero]
      exact mul_le_mul hle1 hle2 h2 (h1.trans hle1)
    · obtain ⟨_, _, him1, _⟩ := ih i l
      obtain ⟨_, _, him2, _⟩ := hPQ l j
      rw [Complex.mul_im, him1, him2, mul_zero, zero_mul, add_zero]
    · obtain ⟨_, _, _, him1'⟩ := ih i l
      obtain ⟨_, _, _, him2'⟩ := hPQ l j
      rw [Complex.mul_im, him1', him2', mul_zero, zero_mul, add_zero]

private lemma re_trace_exp_mono_of_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ}
    (hPQ : ∀ i j : ι,
      0 ≤ (P i j).re ∧ (P i j).re ≤ (Q i j).re ∧ (P i j).im = 0 ∧ (Q i j).im = 0) :
    Complex.re (NormedSpace.exp P).trace ≤ Complex.re (NormedSpace.exp Q).trace := by
  let L : Matrix ι ι ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  have hL_P := L.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) P)
  have hL_Q := L.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) Q)
  refine hasSum_mono hL_P hL_Q fun k ↦ ?_
  dsimp only [Function.comp_apply, L]
  rw [NormedSpace.expSeries_apply_eq, NormedSpace.expSeries_apply_eq]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
    Matrix.traceLinearMap_apply, Matrix.trace_smul, Complex.reCLM_apply, Complex.real_smul,
    Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg k.factorial))
  have hsum : ∀ M : Matrix ι ι ℂ, (Matrix.trace M).re = ∑ i : ι, (M i i).re := fun M ↦ by
    change Complex.reCLM (∑ i, M i i) = _
    rw [map_sum Complex.reCLM]; rfl
  rw [hsum, hsum]
  exact Finset.sum_le_sum fun i _ ↦ (pow_entry_mono_of_nonneg_real hPQ k i i).2.1

private lemma exp_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    NormedSpace.exp (Matrix.diagonal (fun i ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i ↦ (Real.exp (d i) : ℂ)) := by
  let A : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hA : A.IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; exact Complex.conj_ofReal (d i)
  rw [← hA.cfc_exp]
  ext i j
  let B : Matrix Unit Unit ℂ := algebraMap ℝ (Matrix Unit Unit ℂ) (d j)
  have hB : B.IsHermitian := by ext ⟨⟩ ⟨⟩; exact Complex.conj_ofReal (d j)
  let V : Matrix ι Unit ℂ := Matrix.of fun k _ ↦ if k = j then 1 else 0
  have hAV : A * V = V * B := by
    ext k ⟨⟩
    simp only [A, B, V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fintype.univ_punit, Finset.sum_singleton]
    have hB0 : (algebraMap ℝ (Matrix Unit Unit ℂ)) (d j) () () = (d j : ℂ) := rfl
    rw [hB0]
    by_cases hkj : k = j <;> simp [hkj]
  have hcfc := congrFun (congrFun (hA.cfc_mul_eq_mul_cfc hB hAV Real.exp) i) ()
  have hcfcB : cfc Real.exp B = algebraMap ℝ (Matrix Unit Unit ℂ) (Real.exp (d j)) :=
    cfc_algebraMap ..
  rw [hcfcB] at hcfc
  have hB1 : (algebraMap ℝ (Matrix Unit Unit ℂ) (Real.exp (d j))) () () = (Real.exp (d j) : ℂ) :=
    rfl
  simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, V, Matrix.of_apply,
    hB1] at hcfc
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ite_mul, one_mul, zero_mul] at hcfc
  rw [hcfc, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

/-! ### Section 1: Trace-Exponential Decoupling & Deterministic Cluster Upper Bound -/

private lemma re_trace_exp_neg_hamiltonian_sub_two_pow_le {N : ℕ} {β Γ ε : ℝ}
    (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (U : SpinConfig N → ℝ) :
    Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N U Γ))).trace ≤
      Real.exp (β * Γ * ‖restrictedTransverseField N (extremeNegNbhd N U ε)‖) *
        (Complex.re (NormedSpace.exp (-(β • diagRestricted N U (extremeNegSet N U ε)))).trace +
          Complex.re
            (NormedSpace.exp
              (-(β • restrictedHamiltonian N U Γ (extremeNegSet N U ε)ᶜ))).trace -
          (2 : ℝ) ^ N) := by
  classical
  let L := extremeNegSet N U ε
  let Lplus := extremeNegNbhd N U ε
  let D := diagRestricted N U L
  let Hc := restrictedHamiltonian N U Γ Lᶜ
  let T := restrictedTransverseField N Lplus
  let M : ℝ := ‖T‖
  let A : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • quantumPSpinHamiltonian N U Γ)
  let B : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
    -(β • (D + Hc)) + (β * Γ * M) • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)
  have hA : A.IsHermitian :=
    ((isHermitian_quantumPSpinHamiltonian N U Γ).smul (IsSelfAdjoint.all β)).neg
  have hdecomp : quantumPSpinHamiltonian N U Γ = D + Hc - Γ • T := by
    dsimp only [D, Hc, T]
    rw [restrictedTransverseField_eq_mat]
    exact quantumPSpinHamiltonian_decomp N U Γ ε
  have hdiff : B - A = (β * Γ) • (M • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ) - T) := by
    dsimp only [A, B]
    rw [hdecomp]
    ext σ σ'
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, Complex.real_smul]
    push_cast
    ring
  have hpsd : (B - A).PosSemidef := by
    rw [hdiff]
    exact (l2_opNorm_smul_one_sub_posSemidef
      (isHermitian_restrictedTransverseField N Lplus)).smul (mul_nonneg hβ hΓ)
  have hmono := hA.re_trace_exp_mono hpsd
  simp only [RCLike.re_to_complex] at hmono
  let X : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • D)
  let Y : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • Hc)
  have hcomm : Commute (X + Y)
      ((β * Γ * M) • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)) :=
    (Commute.one_right (X + Y)).smul_right (β * Γ * M)
  have hXY : X * Y = 0 := by
    ext σ σ'
    simp only [X, Y, D, Hc, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply,
      diagRestricted_apply, restrictedHamiltonian_def, Matrix.sub_apply, Matrix.of_apply,
      Set.indicator_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hστ : σ = τ
    · subst hστ
      by_cases hσL : σ ∈ L
      · have hnot : σ ∉ Lᶜ := fun h ↦ h hσL
        simp [hσL, hnot]
      · simp [hσL]
    · simp [hστ]
  have hYX : Y * X = 0 := by
    ext σ σ'
    simp only [X, Y, D, Hc, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply,
      diagRestricted_apply, restrictedHamiltonian_def, Matrix.sub_apply, Matrix.of_apply,
      Set.indicator_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτσ' : τ = σ'
    · subst τ
      by_cases hσ'L : σ' ∈ L
      · have hnot : σ' ∉ Lᶜ := fun h ↦ h hσ'L
        by_cases hσσ' : σ = σ'
        · subst hσσ'; simp [hσ'L, hnot]
        · simp [hσσ', hσ'L]
      · simp [hσ'L]
    · simp [hτσ']
  have hB_eq : B = (X + Y) + (β * Γ * M) • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ) := by
    dsimp only [B, X, Y]
    rw [smul_add, neg_add]
  have hexpB : NormedSpace.exp B =
      Real.exp (β * Γ * M) • (NormedSpace.exp X + NormedSpace.exp Y - 1) := by
    rw [hB_eq, Matrix.exp_add_of_commute _ _ hcomm, exp_real_smul_one, Algebra.mul_smul_comm,
      mul_one, exp_add_eq_add_sub_one_of_mul_eq_zero hXY hYX]
  have hcard : (Fintype.card (SpinConfig N) : ℝ) = (2 : ℝ) ^ N := by simp
  have htrB : Complex.re (NormedSpace.exp B).trace =
      Real.exp (β * Γ * M) *
        (Complex.re (NormedSpace.exp X).trace + Complex.re (NormedSpace.exp Y).trace -
          (2 : ℝ) ^ N) := by
    rw [hexpB, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, trace_sub, trace_add,
      trace_one, Complex.sub_re, Complex.add_re, Complex.natCast_re, hcard]
  exact hmono.trans_eq htrB

/-- **Hamiltonian trace-exponential decoupling (Equation 2.11)**: for $N \ge 1$,
$\beta, \Gamma \ge 0$, and $\varepsilon > 0$,
$$\mathrm{Re}\,\mathrm{Tr} \exp(-\beta H_{p,N}) \le
  \exp\!\left(\beta \Gamma \|T_{\mathcal{L}_\varepsilon^+}\|\right)
  \left(\mathrm{Re}\,\mathrm{Tr} \exp(-\beta U_p \mathbf{1}_{\mathcal{L}_\varepsilon}) +
    \mathrm{Re}\,\mathrm{Tr} \exp(-\beta H_{\mathcal{L}_\varepsilon^c})\right).$$ -/
theorem re_trace_exp_neg_hamiltonian_le {N : ℕ} (_hN : 1 ≤ N) {β Γ ε : ℝ}
    (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (_hε : 0 < ε) (U : SpinConfig N → ℝ) :
    Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N U Γ))).trace ≤
      Real.exp (β * Γ * ‖restrictedTransverseField N (extremeNegNbhd N U ε)‖) *
        (Complex.re (NormedSpace.exp (-(β • diagRestricted N U (extremeNegSet N U ε)))).trace +
          Complex.re
            (NormedSpace.exp
              (-(β • restrictedHamiltonian N U Γ (extremeNegSet N U ε)ᶜ))).trace) := by
  refine (re_trace_exp_neg_hamiltonian_sub_two_pow_le (ε := ε) hβ hΓ U).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h2N : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
  linarith

/-- **Complement Hamiltonian trace-exponential bound (Equation 2.12)**: for $N \ge 1$,
$\beta, \Gamma \ge 0$, and $\varepsilon > 0$,
$$\mathrm{Re}\,\mathrm{Tr} \exp(-\beta H_{\mathcal{L}_\varepsilon^c}) \le
  e^{\beta \varepsilon N} \mathrm{Re}\,\mathrm{Tr} \exp(\beta \Gamma T).$$ -/
theorem re_trace_exp_neg_restrictedHamiltonian_compl_le {N : ℕ} (_hN : 1 ≤ N) {β Γ ε : ℝ}
    (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hε : 0 < ε) (U : SpinConfig N → ℝ) :
    Complex.re
        (NormedSpace.exp
          (-(β • restrictedHamiltonian N U Γ (extremeNegSet N U ε)ᶜ))).trace ≤
      Real.exp (β * ε * (N : ℝ)) *
        Complex.re (NormedSpace.exp ((β * Γ) • transverseField N)).trace := by
  classical
  let L := extremeNegSet N U ε
  let S := Lᶜ
  let A : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • restrictedHamiltonian N U Γ S)
  let C : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
    (β * Γ) • restrictedTransverseField N S +
      (β * ε * (N : ℝ)) • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)
  let M_diag : ℝ := ∑ σ : SpinConfig N, β * |U σ|
  have hM_nonneg : 0 ≤ M_diag := Finset.sum_nonneg fun σ _ ↦ mul_nonneg hβ (abs_nonneg _)
  let P : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
    A + M_diag • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)
  let Q : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
    C + M_diag • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)
  have hPQ : ∀ σ σ' : SpinConfig N,
      0 ≤ (P σ σ').re ∧ (P σ σ').re ≤ (Q σ σ').re ∧ (P σ σ').im = 0 ∧ (Q σ σ').im = 0 := by
    intro σ σ'
    simp only [P, Q, A, C, restrictedHamiltonian_def, diagRestricted_apply,
      restrictedTransverseField_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Complex.real_smul,
      Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hσ : σ = σ'
    · subst hσ
      have hdist0 : ¬(hammingDist σ σ = 1) := by simp
      simp only [↓reduceIte, hdist0, and_false]
      by_cases hσS : σ ∈ S
      · have hU_ge : -ε * (N : ℝ) ≤ U σ := by
          have hnot : ¬(U σ < -ε * (N : ℝ)) := fun hlt ↦ hσS hlt
          linarith
        have hM_ge : β * |U σ| ≤ M_diag :=
          Finset.single_le_sum (f := fun τ : SpinConfig N ↦ β * |U τ|)
            (fun τ _ ↦ mul_nonneg hβ (abs_nonneg _)) (Finset.mem_univ σ)
        have hneg_le : -U σ ≤ |U σ| := neg_le_abs _
        have hpos_le : U σ ≤ |U σ| := le_abs_self _
        simp only [hσS, ↓reduceIte]
        have h1 : -(β * U σ) ≤ β * |U σ| := by nlinarith [mul_le_mul_of_nonneg_left hneg_le hβ]
        have h2 : -(β * U σ) ≤ β * ε * (N : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hU_ge hβ]
        have h3 : β * U σ ≤ β * |U σ| := by nlinarith [mul_le_mul_of_nonneg_left hpos_le hβ]
        exact ⟨by simp; linarith, by simp; linarith, by simp, by simp⟩
      · simp only [hσS, ↓reduceIte]
        have h1 : 0 ≤ β * ε * (N : ℝ) := by positivity
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hM_nonneg] ; linarith
    · simp only [hσ, ↓reduceIte, zero_sub]
      split_ifs with h1 h2
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul_nonneg hβ hΓ]
      · exact absurd ⟨h1.1, h1.2.1, h1.2.2.2⟩ h2
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul_nonneg hβ hΓ]
      · simp
  have htrace_PQ := re_trace_exp_mono_of_entry_nonneg hPQ
  have hcommA : Commute A (M_diag • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)) :=
    (Commute.one_right A).smul_right M_diag
  have hcommC : Commute C (M_diag • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)) :=
    (Commute.one_right C).smul_right M_diag
  have hexpP : NormedSpace.exp P = Real.exp M_diag • NormedSpace.exp A := by
    dsimp only [P]
    rw [Matrix.exp_add_of_commute _ _ hcommA, exp_real_smul_one, Algebra.mul_smul_comm, mul_one]
  have hexpQ : NormedSpace.exp Q = Real.exp M_diag • NormedSpace.exp C := by
    dsimp only [Q]
    rw [Matrix.exp_add_of_commute _ _ hcommC, exp_real_smul_one, Algebra.mul_smul_comm, mul_one]
  rw [hexpP, hexpQ, Matrix.trace_smul, Matrix.trace_smul, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at htrace_PQ
  have htrace_AC : Complex.re (NormedSpace.exp A).trace ≤ Complex.re (NormedSpace.exp C).trace :=
    le_of_mul_le_mul_left htrace_PQ (Real.exp_pos M_diag)
  have hcommC' : Commute ((β * Γ) • restrictedTransverseField N S)
      ((β * ε * (N : ℝ)) • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)) :=
    (Commute.one_right _).smul_right _
  have hexpC : NormedSpace.exp C =
      Real.exp (β * ε * (N : ℝ)) • NormedSpace.exp ((β * Γ) • restrictedTransverseField N S) := by
    dsimp only [C]
    rw [Matrix.exp_add_of_commute _ _ hcommC', exp_real_smul_one, Algebra.mul_smul_comm, mul_one]
  rw [hexpC, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at htrace_AC
  exact htrace_AC.trans (mul_le_mul_of_nonneg_left
    (re_trace_exp_restrictedTransverseField_le (mul_nonneg hβ hΓ) S) (Real.exp_pos _).le)

/-- **Deterministic cluster pressure upper bound (Equation 2.13)**: when every maximal
$r$-connected component of $\mathcal{L}_\varepsilon^+$ has Hamming diameter at most $N r L$
(with $N r > 2$, $0 < r L < 1/2$, and $N > (r L)^{-1}$),
$$\Phi_{p,N}(\beta, \Gamma) \le 2\beta\Gamma\sqrt{r L} +
  \max\left\{\Phi_{p,N}(\beta, 0),\, \beta\varepsilon + \ln\cosh(\beta\Gamma)\right\} +
  \frac{\ln 2}{N}.$$ -/
theorem quantumPressure_le_of_cluster_diam_le {N : ℕ} (hN : 1 ≤ N) {β Γ ε r : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hε : 0 < ε) (hr : 0 < r) (_hL : 2 ≤ L)
    (hNr : 2 < (N : ℝ) * r)
    (hrL : r * (L : ℝ) < 1 / 2) (hN_inv : (r * (L : ℝ))⁻¹ < (N : ℝ))
    (U : SpinConfig N → ℝ)
    (hdiam : ∀ C ∈ maximalRConnectedComponents (extremeNegNbhd N U ε) r,
      ∀ σ ∈ C, ∀ σ' ∈ C, (hammingDist σ σ' : ℝ) ≤ (N : ℝ) * r * (L : ℝ)) :
    quantumPressure N U β Γ ≤
      2 * β * Γ * Real.sqrt (r * (L : ℝ)) +
        max (classicalPressure N U β) (β * ε + Real.log (Real.cosh (β * Γ))) +
        (N : ℝ)⁻¹ * Real.log 2 := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hrL_pos : 0 < r * (L : ℝ) := mul_pos hr hL_pos
  let Lset := extremeNegSet N U ε
  let Lplus := extremeNegNbhd N U ε
  let ℱ := maximalRConnectedComponents Lplus r
  have hcov : Lplus ⊆ ⋃ C ∈ ℱ, C := (biUnion_maximalRConnectedComponents Lplus r).ge
  have hsep : (ℱ : Set (Set (SpinConfig N))).Pairwise fun C₁ C₂ ↦
      ∀ σ ∈ C₁, ∀ σ' ∈ C₂, 2 ≤ hammingDist σ σ' := by
    intro C₁ hC₁ C₂ hC₂ hne σ hσ σ' hσ'
    have hdist := hammingDist_ge_of_ne_maximalRConnectedComponents hC₁ hC₂ hne hσ hσ'
    have hgt1 : (1 : ℝ) < (hammingDist σ σ' : ℝ) := by linarith
    exact_mod_cast hgt1
  have hopnorm : ‖restrictedTransverseField N Lplus‖ ≤ 2 * (N : ℝ) * Real.sqrt (r * (L : ℝ)) :=
    opNorm_restrictedTransverseField_le_of_diam hcov hsep hdiam hrL_pos hrL hN_inv
  have hdec := re_trace_exp_neg_hamiltonian_sub_two_pow_le (ε := ε) hβ hΓ U
  have hcompl := re_trace_exp_neg_restrictedHamiltonian_compl_le hN hβ hΓ hε U
  have hdiag_le :
      Complex.re (NormedSpace.exp (-(β • diagRestricted N U Lset))).trace - (2 : ℝ) ^ N ≤
        (2 : ℝ) ^ N * classicalPartition N U β := by
    have hmat : -(β • diagRestricted N U Lset) =
        Matrix.diagonal fun σ : SpinConfig N ↦ ((if σ ∈ Lset then -β * U σ else 0 : ℝ) : ℂ) := by
      ext σ σ'
      simp only [diagRestricted_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Complex.real_smul, Set.indicator_apply]
      split_ifs with h1 h2
      · subst h1; push_cast; ring
      · subst h1; simp
      · simp
    rw [hmat, exp_diagonal_real, Matrix.trace_diagonal, classicalPartition_def]
    have hre : Complex.re (∑ σ : SpinConfig N,
        (Real.exp (if σ ∈ Lset then -β * U σ else 0) : ℂ)) =
        ∑ σ : SpinConfig N, Real.exp (if σ ∈ Lset then -β * U σ else 0) := by
      change Complex.reCLM (∑ σ : SpinConfig N, _) = _
      rw [map_sum Complex.reCLM]
      exact Finset.sum_congr rfl fun σ _ ↦ Complex.ofReal_re _
    have h2N_sum : (2 : ℝ) ^ N = ∑ _σ : SpinConfig N, (1 : ℝ) := by
      simp [Finset.sum_const]
    rw [hre, ← mul_assoc, mul_inv_cancel₀ h2N_pos.ne', one_mul, h2N_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    by_cases hσ : σ ∈ Lset
    · simp only [hσ, ↓reduceIte]; linarith
    · simp only [hσ, ↓reduceIte, Real.exp_zero, sub_self]
      exact (Real.exp_pos _).le
  have hpara_eq : Complex.re (NormedSpace.exp ((β * Γ) • transverseField N)).trace =
      (2 : ℝ) ^ N * (Real.cosh (β * Γ)) ^ N := by
    rw [re_trace_exp_transverseField, mul_pow]
  have hcompl_scaled :
      Real.exp (β * ε * (N : ℝ)) *
        Complex.re (NormedSpace.exp ((β * Γ) • transverseField N)).trace =
      (2 : ℝ) ^ N * Real.exp ((N : ℝ) * (β * ε + Real.log (Real.cosh (β * Γ)))) := by
    rw [hpara_eq]
    have hcosh_pow : (Real.cosh (β * Γ)) ^ N =
        Real.exp ((N : ℝ) * Real.log (Real.cosh (β * Γ))) := by
      rw [Real.exp_nat_mul, Real.exp_log (Real.cosh_pos _)]
    rw [hcosh_pow, ← mul_assoc, mul_comm (Real.exp (β * ε * (N : ℝ))) ((2 : ℝ) ^ N),
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  let A_cl : ℝ := classicalPartition N U β
  let B_qu : ℝ := Real.exp ((N : ℝ) * (β * ε + Real.log (Real.cosh (β * Γ))))
  have hpart_le : quantumPartition N U β Γ ≤
      Real.exp (2 * β * Γ * (N : ℝ) * Real.sqrt (r * (L : ℝ))) * (2 * max A_cl B_qu) := by
    rw [quantumPartition_def]
    have hexp_op : Real.exp (β * Γ * ‖restrictedTransverseField N Lplus‖) ≤
        Real.exp (2 * β * Γ * (N : ℝ) * Real.sqrt (r * (L : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left hopnorm (mul_nonneg hβ hΓ)
      linarith [show β * Γ * (2 * (N : ℝ) * Real.sqrt (r * (L : ℝ))) =
        2 * β * Γ * (N : ℝ) * Real.sqrt (r * (L : ℝ)) by ring]
    have hsum_le :
        Complex.re (NormedSpace.exp (-(β • diagRestricted N U Lset))).trace +
          Complex.re (NormedSpace.exp (-(β • restrictedHamiltonian N U Γ Lsetᶜ))).trace -
          (2 : ℝ) ^ N ≤
        (2 : ℝ) ^ N * (2 * max A_cl B_qu) := by
      have h1 : A_cl + B_qu ≤ 2 * max A_cl B_qu := by
        linarith [le_max_left A_cl B_qu, le_max_right A_cl B_qu]
      calc Complex.re (NormedSpace.exp (-(β • diagRestricted N U Lset))).trace +
              Complex.re (NormedSpace.exp (-(β • restrictedHamiltonian N U Γ Lsetᶜ))).trace -
              (2 : ℝ) ^ N
          = (Complex.re (NormedSpace.exp (-(β • diagRestricted N U Lset))).trace - (2 : ℝ) ^ N) +
              Complex.re (NormedSpace.exp (-(β • restrictedHamiltonian N U Γ Lsetᶜ))).trace := by
            ring
        _ ≤ (2 : ℝ) ^ N * A_cl + (2 : ℝ) ^ N * B_qu := by linarith [hcompl_scaled]
        _ = (2 : ℝ) ^ N * (A_cl + B_qu) := by ring
        _ ≤ (2 : ℝ) ^ N * (2 * max A_cl B_qu) :=
            mul_le_mul_of_nonneg_left h1 h2N_pos.le
    have hsum_nonneg :
        0 ≤ Complex.re (NormedSpace.exp (-(β • diagRestricted N U Lset))).trace +
          Complex.re (NormedSpace.exp (-(β • restrictedHamiltonian N U Γ Lsetᶜ))).trace -
          (2 : ℝ) ^ N := by
      have h0 : 0 ≤ Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N U Γ))).trace :=
        (((isHermitian_quantumPSpinHamiltonian N U Γ).smul
          (IsSelfAdjoint.all β)).neg).re_trace_exp_nonneg
      exact nonneg_of_mul_nonneg_right (h0.trans hdec) (Real.exp_pos _)
    calc ((2 : ℝ) ^ N)⁻¹ *
            Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N U Γ))).trace
        ≤ ((2 : ℝ) ^ N)⁻¹ *
            (Real.exp (β * Γ * ‖restrictedTransverseField N Lplus‖) *
              (Complex.re (NormedSpace.exp (-(β • diagRestricted N U Lset))).trace +
                Complex.re
                  (NormedSpace.exp (-(β • restrictedHamiltonian N U Γ Lsetᶜ))).trace -
                (2 : ℝ) ^ N)) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ ≤ ((2 : ℝ) ^ N)⁻¹ *
            (Real.exp (2 * β * Γ * (N : ℝ) * Real.sqrt (r * (L : ℝ))) *
              ((2 : ℝ) ^ N * (2 * max A_cl B_qu))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_op hsum_le hsum_nonneg (Real.exp_pos _).le) (by positivity)
      _ = (((2 : ℝ) ^ N)⁻¹ * (2 : ℝ) ^ N) *
            (Real.exp (2 * β * Γ * (N : ℝ) * Real.sqrt (r * (L : ℝ))) * (2 * max A_cl B_qu)) := by
          ring
      _ = Real.exp (2 * β * Γ * (N : ℝ) * Real.sqrt (r * (L : ℝ))) * (2 * max A_cl B_qu) := by
          rw [inv_mul_cancel₀ h2N_pos.ne', one_mul]
  have hmax_pos : 0 < max A_cl B_qu :=
    lt_of_lt_of_le (classicalPartition_pos N U β) (le_max_left _ _)
  have hlog := Real.log_le_log (quantumPartition_pos N U β Γ) hpart_le
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_ne_zero (by norm_num) hmax_pos.ne'),
    Real.log_mul (by norm_num) hmax_pos.ne', Real.log_exp] at hlog
  have hlog_max : Real.log (max A_cl B_qu) =
      max (Real.log A_cl) (Real.log B_qu) := by
    rcases le_total A_cl B_qu with hAB | hBA
    · rw [max_eq_right hAB, max_eq_right (Real.log_le_log (classicalPartition_pos N U β) hAB)]
    · rw [max_eq_left hBA, max_eq_left (Real.log_le_log (Real.exp_pos _) hBA)]
  rw [hlog_max, Real.log_exp] at hlog
  rw [quantumPressure_def, classicalPressure_def]
  have hscaled : (N : ℝ)⁻¹ * Real.log (quantumPartition N U β Γ) ≤
      (N : ℝ)⁻¹ * (2 * β * Γ * (N : ℝ) * Real.sqrt (r * (L : ℝ)) +
        (Real.log 2 + max (Real.log A_cl) ((N : ℝ) * (β * ε + Real.log (Real.cosh (β * Γ)))))) :=
    mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hN_pos.le)
  have hmax_scaled : (N : ℝ)⁻¹ *
      max (Real.log A_cl) ((N : ℝ) * (β * ε + Real.log (Real.cosh (β * Γ)))) =
      max ((N : ℝ)⁻¹ * Real.log A_cl) (β * ε + Real.log (Real.cosh (β * Γ))) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hN_pos.le)]
    congr 1
    exact inv_mul_cancel_left₀ hN_pos.ne' _
  have hterm1 : (N : ℝ)⁻¹ * (2 * β * Γ * (N : ℝ) * Real.sqrt (r * (L : ℝ))) =
      2 * β * Γ * Real.sqrt (r * (L : ℝ)) := by
    field_simp [hN_pos.ne']
  rw [mul_add, mul_add, hterm1, hmax_scaled] at hscaled
  linarith

/-! ### Section 2: Borel–Cantelli Upper Bound and Theorem 1.2 (`thm:main`, Equation 1.11) -/

private lemma quantumPressure_le_classical_add_cosh {N : ℕ} (hN : 1 ≤ N) {β Γ : ℝ}
    (hβ : 0 ≤ β) (_hΓ : 0 ≤ Γ) (U : SpinConfig N → ℝ) :
    quantumPressure N U β Γ ≤
      Real.log (Real.cosh (β * Γ)) +
        β * (N : ℝ)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun σ ↦ -U σ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun σ : SpinConfig N ↦ -U σ
  let A : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • quantumPSpinHamiltonian N U Γ)
  let T₀ : Matrix (SpinConfig N) (SpinConfig N) ℂ := (β * Γ) • transverseField N
  let B : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
    T₀ + (β * M) • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)
  have hA : A.IsHermitian :=
    ((isHermitian_quantumPSpinHamiltonian N U Γ).smul (IsSelfAdjoint.all β)).neg
  have hdiff : B - A =
      Matrix.diagonal fun σ : SpinConfig N ↦ ((β * (M - (-U σ)) : ℝ) : ℂ) := by
    ext σ σ'
    simp only [B, T₀, A, quantumPSpinHamiltonian_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Complex.real_smul]
    split_ifs with h
    · subst h; push_cast; ring
    · push_cast; ring
  have hpsd : (B - A).PosSemidef := by
    rw [hdiff]
    refine Matrix.PosSemidef.diagonal fun σ ↦ ?_
    dsimp only [Pi.zero_apply]
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    have hle : -U σ ≤ M := Finset.le_sup' (fun τ ↦ -U τ) (Finset.mem_univ σ)
    simp only [Complex.ofReal_re]
    exact mul_nonneg hβ (sub_nonneg.mpr hle)
  have hmono := hA.re_trace_exp_mono hpsd
  simp only [RCLike.re_to_complex] at hmono
  have hcomm : Commute T₀ ((β * M) • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)) :=
    (Commute.one_right T₀).smul_right (β * M)
  have hexpB : NormedSpace.exp B = Real.exp (β * M) • NormedSpace.exp T₀ := by
    dsimp [B]
    rw [Matrix.exp_add_of_commute _ _ hcomm, exp_real_smul_one, Algebra.mul_smul_comm, mul_one]
  have htrB : Complex.re (NormedSpace.exp B).trace =
      Real.exp (β * M) * (2 * Real.cosh (β * Γ)) ^ N := by
    rw [hexpB, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      re_trace_exp_transverseField]
  rw [htrB] at hmono
  have hpart_le : quantumPartition N U β Γ ≤ Real.exp (β * M) * (Real.cosh (β * Γ)) ^ N := by
    rw [quantumPartition_def]
    calc ((2 : ℝ) ^ N)⁻¹ * Complex.re (NormedSpace.exp A).trace
        ≤ ((2 : ℝ) ^ N)⁻¹ * (Real.exp (β * M) * (2 * Real.cosh (β * Γ)) ^ N) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Real.exp (β * M) * (((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (Real.cosh (β * Γ)) ^ N)) := by
          rw [mul_pow]; ring
      _ = Real.exp (β * M) * (Real.cosh (β * Γ)) ^ N := by
          rw [inv_mul_cancel_left₀ h2N_pos.ne']
  have hlog := Real.log_le_log (quantumPartition_pos N U β Γ) hpart_le
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero N (Real.cosh_pos _).ne'),
    Real.log_exp, Real.log_pow] at hlog
  rw [quantumPressure_def]
  calc (N : ℝ)⁻¹ * Real.log (quantumPartition N U β Γ)
      ≤ (N : ℝ)⁻¹ * (β * M + (N : ℝ) * Real.log (Real.cosh (β * Γ))) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hN_pos.le)
    _ = Real.log (Real.cosh (β * Γ)) + β * (N : ℝ)⁻¹ * M := by
        field_simp [hN_pos.ne']; ring

private lemma expected_quantumPressure_le_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N)
    {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P ≤
      Real.log (Real.cosh (β * Γ)) + β * betaCrit := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun σ : SpinConfig N ↦ -U p N σ ω
  have hcard : 2 ≤ Fintype.card (SpinConfig N) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hN)
  have hvar_neg : ∀ σ : SpinConfig N, ∫ ω, (-U p N σ ω) ^ 2 ∂P ≤ (N : ℝ) := fun σ ↦ by
    have hcov := hU.cov_eq p hp N hN σ σ
    simp_rw [← sq] at hcov
    rw [ProbabilityTheory.PSpin.overlap_self (Nat.zero_lt_of_lt hN) σ] at hcov
    have hc1 : c p N 1 ≤ 1 := (hU.mapsTo_Icc p hp N hN ⟨by norm_num, le_rfl⟩).2
    have hsq : ∫ ω, (-U p N σ ω) ^ 2 ∂P = (N : ℝ) * c p N 1 := by simpa using hcov
    rw [hsq]; nlinarith
  have hM_sup := integral_sup'_gaussian_le hcard
    (fun σ ↦ ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).fun_neg)
    (fun σ ↦ by rw [integral_neg, hU.mean_zero p hp N hN σ, neg_zero])
    hN_pos.le hvar_neg
  have hsqrt_eq : Real.sqrt (2 * Real.log (Fintype.card (SpinConfig N) : ℝ) * (N : ℝ)) =
      (N : ℝ) * betaCrit := by
    have hcard_eq : (Fintype.card (SpinConfig N) : ℝ) = (2 : ℝ) ^ N := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hcard_eq, Real.log_pow]
    have hrad : 2 * ((N : ℝ) * Real.log 2) * (N : ℝ) = ((N : ℝ) * betaCrit) ^ 2 := by
      calc 2 * ((N : ℝ) * Real.log 2) * (N : ℝ) = (N : ℝ) ^ 2 * (2 * Real.log 2) := by ring
        _ = (N : ℝ) ^ 2 * betaCrit ^ 2 := by rw [betaCrit_sq]
        _ = ((N : ℝ) * betaCrit) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (mul_nonneg hN_pos.le betaCrit_pos.le)]
  rw [hsqrt_eq] at hM_sup
  have hM_int : Integrable M P := by
    have hM_meas : AEMeasurable M P := by
      classical
      have hsup : ∀ (s : Finset (SpinConfig N)) (hs : s.Nonempty),
          AEMeasurable (fun ω ↦ s.sup' hs fun σ ↦ -U p N σ ω) P := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a =>
          simpa using ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval a).fun_neg.aemeasurable
        | cons a s ha hs ih =>
          have h1 : (fun ω ↦ (Finset.cons a s ha).sup' (by simp) fun σ ↦ -U p N σ ω) =
              fun ω ↦ (-U p N a ω) ⊔ s.sup' hs fun σ ↦ -U p N σ ω := by
            ext ω; exact Finset.sup'_cons hs _
          rw [h1]
          exact ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval a).fun_neg.aemeasurable.sup ih
      exact hsup Finset.univ Finset.univ_nonempty
    have hdom : Integrable (fun ω ↦ ∑ σ : SpinConfig N, |U p N σ ω|) P := by
      classical
      generalize hs : (Finset.univ : Finset (SpinConfig N)) = s
      clear hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h1 : (fun ω ↦ ∑ σ ∈ insert a s, |U p N σ ω|) =
            fun ω ↦ |U p N a ω| + ∑ σ ∈ s, |U p N σ ω| := by
          ext ω; exact Finset.sum_insert ha
        rw [h1]
        exact ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval a).integrable.norm.add ih
    refine hdom.mono' hM_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, Finset.sup'_le _ _ fun σ _ ↦ (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun τ : SpinConfig N ↦ |U p N τ ω|)
        (fun τ _ ↦ abs_nonneg _) (Finset.mem_univ σ))⟩
    obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun σ ↦ -U p N σ ω)
    have h2 : |U p N σ₀ ω| ≤ ∑ σ : SpinConfig N, |U p N σ ω| :=
      Finset.single_le_sum (f := fun σ : SpinConfig N ↦ |U p N σ ω|)
        (fun σ _ ↦ abs_nonneg _) (Finset.mem_univ σ₀)
    calc -∑ σ : SpinConfig N, |U p N σ ω|
        ≤ -|U p N σ₀ ω| := neg_le_neg h2
      _ ≤ -U p N σ₀ ω := neg_le_neg (le_abs_self _)
      _ = M ω := hσ₀.symm
  have hint_qu := integrable_quantumPressure (hU.isGaussianProcess p hp N hN) β Γ
  have hint_rhs : Integrable (fun ω ↦ Real.log (Real.cosh (β * Γ)) + β * (N : ℝ)⁻¹ * M ω) P :=
    (integrable_const _).add (hM_int.const_mul _)
  have hmono := integral_mono hint_qu hint_rhs fun ω ↦
    quantumPressure_le_classical_add_cosh hN hβ hΓ (U p N · ω)
  rw [integral_add (integrable_const _) (hM_int.const_mul _), integral_const_mul] at hmono
  simp only [integral_const, probReal_univ, one_smul] at hmono
  have h1 : (N : ℝ)⁻¹ * ∫ ω, M ω ∂P ≤ betaCrit :=
    (mul_le_mul_of_nonneg_left hM_sup (inv_nonneg.mpr hN_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hN_pos.ne' _)
  have hscaled : β * ((N : ℝ)⁻¹ * ∫ ω, M ω ∂P) ≤ β * betaCrit :=
    mul_le_mul_of_nonneg_left h1 hβ
  linarith

private lemma integral_quantumPressure_bdd_below
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p : ℕ} (hp : 2 ≤ p) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N ↦ ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P) :=
  ⟨Real.log (Real.cosh (β * Γ)), Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
    (le_max_right _ _).trans (expected_quantumPressure_ge_max hN hβ hΓ
      (hU.isGaussianProcess p hp _ hN) (hU.mean_zero p hp _ hN))⟩⟩

private lemma integral_quantumPressure_bdd_above
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p : ℕ} (hp : 2 ≤ p) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N ↦ ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P) :=
  ⟨Real.log (Real.cosh (β * Γ)) + β * betaCrit, Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
    expected_quantumPressure_le_const hU hp hN hβ hΓ⟩⟩

/-- **Borel–Cantelli asymptotic upper bound (Section 2.3)**: for any Gaussian $p$-spin process and
$\beta, \Gamma \ge 0$,
$$\limsup_{p \to \infty} \limsup_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] \le
  \Phi_\infty(\beta, \Gamma).$$ -/
theorem quantumPressure_limsup_le_qremPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Filter.limsup (fun p ↦ Filter.limsup (fun N ↦
      ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P) Filter.atTop) Filter.atTop ≤
      qremPressure β Γ := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp [qremPressure_def, Filter.limsup_const]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε₀ : ℝ := ε / (β + 3)
    have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
    obtain ⟨P₀, r, L, c_rate, hLr_tendsto, hcluster⟩ := exists_cluster_scale_prob_bound hU hε₀
    let g : ℕ → ℕ → ℝ := fun p N ↦ ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P
    let f : ℕ → ℕ → ℝ := fun p N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P
    let G_sup : ℕ → ℝ := fun p ↦ Filter.limsup (g p) Filter.atTop
    let F_sup : ℕ → ℝ := fun p ↦ Filter.limsup (f p) Filter.atTop
    have hG_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop G_sup := by
      refine ⟨Real.log (Real.cosh (β * Γ)), Filter.eventually_atTop.mpr ⟨2, fun p hp ↦ ?_⟩⟩
      refine Filter.le_limsup_of_le (integral_quantumPressure_bdd_above hU hp hβ_pos.le hΓ)
        fun b hb ↦ ?_
      obtain ⟨N, hN1, hNb⟩ := ((Filter.eventually_ge_atTop 1).and hb).exists
      exact ((le_max_right _ _).trans (expected_quantumPressure_ge_max hN1 hβ_pos.le hΓ
        (hU.isGaussianProcess p hp N hN1) (hU.mean_zero p hp N hN1))).trans hNb
    have hG_p : ∀ p : ℕ, max 2 P₀ ≤ p →
        G_sup p ≤ 2 * β * Γ * Real.sqrt (r p * (L p : ℝ)) +
          max (F_sup p) (β * ε₀ + Real.log (Real.cosh (β * Γ))) + 3 * ε₀ := by
      intro p hp
      have hp2 : 2 ≤ p := (le_max_left 2 P₀).trans hp
      obtain ⟨hr0, _hr1, hL2, hc_pos, hLr_lt, N₀, hN₀_pos, hN_bound⟩ :=
        hcluster p ((le_max_right 2 P₀).trans hp)
      let N_step : ℕ := Nat.ceil (12 / r p)
      let N_log : ℕ := Nat.ceil (Real.log 2 / ε₀) + 1
      let N₁ : ℕ := max N₀ (max N_step N_log)
      let B₁ : ℕ → Set Ω := fun N ↦
        {ω | ∃ C ∈ maximalRConnectedComponents (extremeNegNbhd N (U p N · ω) ε₀) (r p),
          ∃ τ₀ ∈ C, ∃ τ₁ ∈ C, (N : ℝ) * r p * (L p : ℝ) < (hammingDist τ₀ τ₁ : ℝ)}
      let B₂ : ℕ → Set Ω := fun N ↦ {ω | ε₀ < |classicalPressure N (U p N · ω) β - f p N|}
      let B₃ : ℕ → Set Ω := fun N ↦ {ω | ε₀ < |quantumPressure N (U p N · ω) β Γ - g p N|}
      let B : ℕ → Set Ω := fun N ↦ if N₁ ≤ N then B₁ N ∪ B₂ N ∪ B₃ N else ∅
      have hB_summable : Summable (fun N ↦ P.real (B N)) := by
        rw [← summable_nat_add_iff N₁]
        let q₁ : ℝ := Real.exp (-c_rate p)
        let q₂ : ℝ := Real.exp (-(ε₀ ^ 2 / (4 * β ^ 2)))
        have hq₁_nonneg : 0 ≤ q₁ := (Real.exp_pos _).le
        have hq₁_lt : q₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hq₂_nonneg : 0 ≤ q₂ := (Real.exp_pos _).le
        have hq₂_lt : q₂ < 1 := Real.exp_lt_one_iff.mpr (by
          have : 0 < ε₀ ^ 2 / (4 * β ^ 2) := by positivity
          linarith)
        refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
          (((summable_geometric_of_lt_one hq₁_nonneg hq₁_lt).mul_left (q₁ ^ N₁)).add
            (((summable_geometric_of_lt_one hq₂_nonneg hq₂_lt).mul_left (q₂ ^ N₁)).mul_left 4))
        have hkN : N₁ ≤ k + N₁ := Nat.le_add_left N₁ k
        have hN1 : 1 ≤ k + N₁ := hN₀_pos.trans ((le_max_left _ _).trans hkN)
        have hN_pos : (0 : ℝ) < ((k + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN1)
        have hB_eq : B (k + N₁) = B₁ (k + N₁) ∪ B₂ (k + N₁) ∪ B₃ (k + N₁) := ite_eq_left hkN
        rw [hB_eq]
        have hB1_le : P.real (B₁ (k + N₁)) ≤ q₁ ^ (k + N₁) := by
          have hb := (hN_bound (k + N₁) ((le_max_left _ _).trans hkN)).2
          have hexp : Real.exp (-((k + N₁ : ℕ) : ℝ) * c_rate p) = q₁ ^ (k + N₁) := by
            dsimp [q₁]
            rw [← Real.exp_nat_mul]
            congr 1; ring
          exact hb.trans_eq hexp
        let t_conc : ℝ := ε₀ * Real.sqrt (((k + N₁ : ℕ) : ℝ)) / β
        have ht_pos : 0 < t_conc := by positivity
        have ht_val : t_conc * β / Real.sqrt (((k + N₁ : ℕ) : ℝ)) = ε₀ := by
          dsimp [t_conc]
          have hsq : Real.sqrt (((k + N₁ : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          field_simp [hβ_pos.ne', hsq]
        have ht_exp : 2 * Real.exp (-t_conc ^ 2 / 4) = 2 * q₂ ^ (k + N₁) := by
          congr 1
          dsimp [t_conc, q₂]
          rw [← Real.exp_nat_mul]
          congr 1
          have hsq : Real.sqrt (((k + N₁ : ℕ) : ℝ)) ^ 2 = ((k + N₁ : ℕ) : ℝ) :=
            Real.sq_sqrt hN_pos.le
          calc -(ε₀ * Real.sqrt (((k + N₁ : ℕ) : ℝ)) / β) ^ 2 / 4
              = -(ε₀ ^ 2 * Real.sqrt (((k + N₁ : ℕ) : ℝ)) ^ 2 / (4 * β ^ 2)) := by ring
            _ = ((k + N₁ : ℕ) : ℝ) * -(ε₀ ^ 2 / (4 * β ^ 2)) := by rw [hsq]; ring
        have hB2_le : P.real (B₂ (k + N₁)) ≤ 2 * q₂ ^ (k + N₁) := by
          have hc :=
            isPSpinProcess_satisfiesPressureSelfAveraging hU p hp2 (k + N₁) hN1 β hβ_pos.le
              0 le_rfl t_conc ht_pos
          simp only [quantumPressure_zero_gamma, ht_val] at hc
          exact hc.trans_eq ht_exp
        have hB3_le : P.real (B₃ (k + N₁)) ≤ 2 * q₂ ^ (k + N₁) := by
          have hc :=
            isPSpinProcess_satisfiesPressureSelfAveraging hU p hp2 (k + N₁) hN1 β hβ_pos.le
              Γ hΓ t_conc ht_pos
          simp only [ht_val] at hc
          exact hc.trans_eq ht_exp
        have hunion :=
          (measureReal_union_le (μ := P) (B₁ (k + N₁) ∪ B₂ (k + N₁)) (B₃ (k + N₁))).trans
            (add_le_add_left (measureReal_union_le (μ := P) (B₁ (k + N₁)) (B₂ (k + N₁))) _)
        have hpow1 : q₁ ^ (k + N₁) = q₁ ^ N₁ * q₁ ^ k := by rw [add_comm, pow_add]
        have hpow2 : q₂ ^ (k + N₁) = q₂ ^ N₁ * q₂ ^ k := by rw [add_comm, pow_add]
        linarith
      have hnull : P (Filter.limsup B Filter.atTop) = 0 :=
        ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hB_summable
      have hcompl_ne : (Filter.limsup B Filter.atTop)ᶜ.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
        rw [hempty, measure_univ] at hnull
        exact one_ne_zero hnull
      obtain ⟨ω₀, hω₀⟩ := hcompl_ne
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω₀
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_compl_iff, Set.mem_iInter,
        Set.mem_iUnion, not_forall, not_exists] at hω₀
      obtain ⟨N₂, hN₂⟩ := hω₀
      have hev_g : ∀ᶠ N in Filter.atTop,
          g p N ≤ 2 * β * Γ * Real.sqrt (r p * (L p : ℝ)) +
            max (f p N) (β * ε₀ + Real.log (Real.cosh (β * Γ))) + 3 * ε₀ := by
        rw [Filter.eventually_atTop]
        refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
        have hN_ge1 : N₁ ≤ N := (le_max_left _ _).trans hN
        have hN_ge2 : N₂ ≤ N := (le_max_right _ _).trans hN
        have hN_pos1 : 1 ≤ N := hN₀_pos.trans ((le_max_left _ _).trans hN_ge1)
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN_pos1)
        have hnotB : ω₀ ∉ B₁ N ∪ B₂ N ∪ B₃ N := by
          have h := hN₂ N hN_ge2
          rwa [show B N = B₁ N ∪ B₂ N ∪ B₃ N from ite_eq_left hN_ge1] at h
        have hnot1 : ω₀ ∉ B₁ N := fun h ↦ hnotB (Or.inl (Or.inl h))
        have hnot2 : ω₀ ∉ B₂ N := fun h ↦ hnotB (Or.inl (Or.inr h))
        have hnot3 : ω₀ ∉ B₃ N := fun h ↦ hnotB (Or.inr h)
        have hdiam_ω₀ : ∀ C ∈ maximalRConnectedComponents (extremeNegNbhd N (U p N · ω₀) ε₀) (r p),
            ∀ σ ∈ C, ∀ σ' ∈ C, (hammingDist σ σ' : ℝ) ≤ (N : ℝ) * r p * (L p : ℝ) := by
          intro C hC σ hσ σ' hσ'
          by_contra hgt
          push Not at hgt
          exact hnot1 ⟨C, hC, σ, hσ, σ', hσ', hgt⟩
        have hNr_ge : 12 ≤ (N : ℝ) * r p := by
          have hceil : 12 / r p ≤ (N : ℝ) :=
            (Nat.le_ceil (12 / r p)).trans
              (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hN_ge1)))
          exact (div_le_iff₀ hr0).mp hceil
        have hinv_lt : (r p * (L p : ℝ))⁻¹ < (N : ℝ) :=
          (hN_bound N ((le_max_left _ _).trans hN_ge1)).1
        have hdet := quantumPressure_le_of_cluster_diam_le hN_pos1 hβ_pos.le hΓ hε₀ hr0 hL2
          (by linarith) (by linarith [mul_comm (r p) (L p : ℝ)]) hinv_lt (U p N · ω₀) hdiam_ω₀
        have hcl_close : classicalPressure N (U p N · ω₀) β ≤ f p N + ε₀ := by
          have hle : |classicalPressure N (U p N · ω₀) β - f p N| ≤ ε₀ := not_lt.mp hnot2
          linarith [(abs_le.mp hle).2]
        have hqu_close : g p N ≤ quantumPressure N (U p N · ω₀) β Γ + ε₀ := by
          have hle : |quantumPressure N (U p N · ω₀) β Γ - g p N| ≤ ε₀ := not_lt.mp hnot3
          linarith [(abs_le.mp hle).1]
        have hlog2_le : (N : ℝ)⁻¹ * Real.log 2 ≤ ε₀ := by
          have hceil : Real.log 2 / ε₀ ≤ (N : ℝ) :=
            (Nat.le_ceil (Real.log 2 / ε₀)).trans
              (Nat.cast_le.mpr (by
                have hle : N_log ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN_ge1)
                dsimp [N_log] at hle
                omega))
          calc (N : ℝ)⁻¹ * Real.log 2 = Real.log 2 / (N : ℝ) := by ring
            _ ≤ ε₀ := (div_le_iff₀ hN_pos).mpr
                (((div_le_iff₀ hε₀).mp hceil).trans_eq (mul_comm _ _))
        have hmax_le : max (classicalPressure N (U p N · ω₀) β)
            (β * ε₀ + Real.log (Real.cosh (β * Γ))) ≤
            max (f p N) (β * ε₀ + Real.log (Real.cosh (β * Γ))) + ε₀ := by
          refine max_le ?_ ?_
          · exact hcl_close.trans (add_le_add_left (le_max_left _ _) ε₀)
          · linarith [le_max_right (f p N) (β * ε₀ + Real.log (Real.cosh (β * Γ)))]
        linarith
      have hf_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (f p) :=
        ⟨remPressure β, Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
          expected_classicalPressure_le_remPressure hU hp2 hN hβ_pos.le⟩⟩
      let c_const : ℝ := β * ε₀ + Real.log (Real.cosh (β * Γ))
      let shift : ℝ := 2 * β * Γ * Real.sqrt (r p * (L p : ℝ)) + 3 * ε₀
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hev_f : ∀ᶠ N in Filter.atTop, f p N < F_sup p + δ :=
        Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hf_bdd_above
      refine Filter.limsup_le_of_le
        (integral_quantumPressure_bdd_below hU hp2 hβ_pos.le hΓ).isCoboundedUnder_le ?_
      filter_upwards [hev_g, hev_f] with N hNg hNf
      have hmax_f : max (f p N) c_const ≤ max (F_sup p) c_const + δ :=
        max_le (by linarith [le_max_left (F_sup p) c_const])
          (by linarith [le_max_right (F_sup p) c_const])
      dsimp only [G_sup, shift, c_const] at hmax_f ⊢
      linarith
    let U_bound : ℕ → ℝ := fun p ↦
      2 * β * Γ * Real.sqrt (r p * (L p : ℝ)) +
        max (F_sup p) (β * ε₀ + Real.log (Real.cosh (β * Γ))) + 3 * ε₀
    have hU_tendsto : Filter.Tendsto U_bound Filter.atTop
        (nhds (max (remPressure β) (β * ε₀ + Real.log (Real.cosh (β * Γ))) + 3 * ε₀)) := by
      have h1 : Filter.Tendsto (fun p ↦ 2 * β * Γ * Real.sqrt (r p * (L p : ℝ)))
          Filter.atTop (nhds 0) := by
        have hmul : Filter.Tendsto (fun p ↦ r p * (L p : ℝ)) Filter.atTop (nhds 0) :=
          hLr_tendsto.congr fun p ↦ mul_comm _ _
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hmul).const_mul (2 * β * Γ)
      have h2 : Filter.Tendsto
          (fun p ↦ max (F_sup p) (β * ε₀ + Real.log (Real.cosh (β * Γ))))
          Filter.atTop (nhds (max (remPressure β) (β * ε₀ + Real.log (Real.cosh (β * Γ))))) :=
        (classicalPressure_limsup_tendsto_remPressure hU hβ_pos.le).max tendsto_const_nhds
      simpa [U_bound] using (h1.add h2).add tendsto_const_nhds
    have hU_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop U_bound :=
      hU_tendsto.isBoundedUnder_le
    have hlimsup_p : Filter.limsup G_sup Filter.atTop ≤
        max (remPressure β) (β * ε₀ + Real.log (Real.cosh (β * Γ))) + 3 * ε₀ := by
      calc Filter.limsup G_sup Filter.atTop
          ≤ Filter.limsup U_bound Filter.atTop :=
            Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨max 2 P₀, hG_p⟩)
              hG_bdd_below.isCoboundedUnder_le hU_bdd_above
        _ = max (remPressure β) (β * ε₀ + Real.log (Real.cosh (β * Γ))) + 3 * ε₀ :=
            hU_tendsto.limsup_eq
    have hqrem_err : max (remPressure β) (β * ε₀ + Real.log (Real.cosh (β * Γ))) + 3 * ε₀ ≤
        qremPressure β Γ + ε := by
      rw [qremPressure_def]
      have hmax : max (remPressure β) (β * ε₀ + Real.log (Real.cosh (β * Γ))) ≤
          max (remPressure β) (Real.log (Real.cosh (β * Γ))) + β * ε₀ := by
        refine max_le ?_ ?_
        · exact (le_max_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hβ_pos.le hε₀.le))
        · linarith [le_max_right (remPressure β) (Real.log (Real.cosh (β * Γ)))]
      have hε_eq : β * ε₀ + 3 * ε₀ = ε := by
        dsimp [ε₀]
        have hne : β + 3 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    exact hlimsup_p.trans hqrem_err

/-- **Theorem 1.2 (`\label{thm:main}`, Equation (1.11))**: for any centered Gaussian $p$-spin
process with covariance satisfying Equation (1.3) and any $\beta, \Gamma \ge 0$,
$$\lim_{p \to \infty} \liminf_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] =
  \lim_{p \to \infty} \limsup_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] =
  \Phi_\infty(\beta, \Gamma).$$ -/
theorem quantumPSpin_pressure_limit_eq_qremPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Filter.Tendsto (fun p ↦ Filter.liminf (fun N ↦
      ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P) Filter.atTop) Filter.atTop
        (nhds (qremPressure β Γ)) ∧
    Filter.Tendsto (fun p ↦ Filter.limsup (fun N ↦
      ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P) Filter.atTop) Filter.atTop
        (nhds (qremPressure β Γ)) := by
  let g : ℕ → ℕ → ℝ := fun p N ↦ ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P
  let G_inf : ℕ → ℝ := fun p ↦ Filter.liminf (g p) Filter.atTop
  let G_sup : ℕ → ℝ := fun p ↦ Filter.limsup (g p) Filter.atTop
  let L : ℝ := Real.log (Real.cosh (β * Γ))
  let C : ℝ := L + β * betaCrit
  have h_le : ∀ p : ℕ, 2 ≤ p → G_inf p ≤ G_sup p := fun p hp ↦
    Filter.liminf_le_limsup (integral_quantumPressure_bdd_above hU hp hβ hΓ)
      (integral_quantumPressure_bdd_below hU hp hβ hΓ)
  have hG_inf_ge_L : ∀ p : ℕ, 2 ≤ p → L ≤ G_inf p := fun p hp ↦
    Filter.le_liminf_of_le (integral_quantumPressure_bdd_above hU hp hβ hΓ).isCoboundedUnder_ge
      (Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
        (le_max_right _ _).trans (expected_quantumPressure_ge_max hN hβ hΓ
          (hU.isGaussianProcess p hp _ hN) (hU.mean_zero p hp _ hN))⟩)
  have hG_sup_le_C : ∀ p : ℕ, 2 ≤ p → G_sup p ≤ C := fun p hp ↦
    Filter.limsup_le_of_le (integral_quantumPressure_bdd_below hU hp hβ hΓ).isCoboundedUnder_le
      (Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
        expected_quantumPressure_le_const hU hp hN hβ hΓ⟩)
  have hG_inf_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop G_inf :=
    ⟨L, Filter.eventually_atTop.mpr ⟨2, hG_inf_ge_L⟩⟩
  have hG_inf_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop G_inf :=
    ⟨C, Filter.eventually_atTop.mpr ⟨2, fun p hp ↦ (h_le p hp).trans (hG_sup_le_C p hp)⟩⟩
  have hG_sup_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop G_sup :=
    ⟨L, Filter.eventually_atTop.mpr ⟨2, fun p hp ↦ (hG_inf_ge_L p hp).trans (h_le p hp)⟩⟩
  have hG_sup_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop G_sup :=
    ⟨C, Filter.eventually_atTop.mpr ⟨2, hG_sup_le_C⟩⟩
  have hlow : qremPressure β Γ ≤ Filter.liminf G_inf Filter.atTop :=
    quantumPressure_liminf_ge_qremPressure hU
      (fun β' hβ' ↦ classicalPressure_liminf_ge_remPressure hU hβ') hβ hΓ
  have hhigh : Filter.limsup G_sup Filter.atTop ≤ qremPressure β Γ :=
    quantumPressure_limsup_le_qremPressure hU hβ hΓ
  have hliminf_mono : Filter.liminf G_inf Filter.atTop ≤ Filter.liminf G_sup Filter.atTop :=
    Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨2, h_le⟩)
      hG_inf_bdd_below hG_sup_bdd_above.isCoboundedUnder_ge
  have hlimsup_mono : Filter.limsup G_inf Filter.atTop ≤ Filter.limsup G_sup Filter.atTop :=
    Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨2, h_le⟩)
      hG_inf_bdd_below.isCoboundedUnder_le hG_sup_bdd_above
  refine ⟨?_, ?_⟩
  · exact tendsto_of_le_liminf_of_limsup_le hlow (hlimsup_mono.trans hhigh)
      hG_inf_bdd_above hG_inf_bdd_below
  · exact tendsto_of_le_liminf_of_limsup_le (hlow.trans hliminf_mono) hhigh
      hG_sup_bdd_above hG_sup_bdd_below

/-- **Remark 1 (Even-$p$ thermodynamic limit)**: whenever the infinite-volume limit
$\Phi_q(p) = \lim_{N \to \infty} \mathbb{E}[\Phi_{2p,N}(\beta, \Gamma)]$ exists for all
$p \ge 1$,
$$\lim_{p \to \infty} \lim_{N \to \infty} \mathbb{E}[\Phi_{2p,N}(\beta, \Gamma)] =
  \Phi_\infty(\beta, \Gamma).$$ -/
theorem quantumPSpin_pressure_even_limit_eq_qremPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    {Φ_q : ℕ → ℝ}
    (hΦ : ∀ p : ℕ, 1 ≤ p →
      Filter.Tendsto (fun N ↦ ∫ ω, quantumPressure N (U (2 * p) N · ω) β Γ ∂P)
        Filter.atTop (nhds (Φ_q p))) :
    Filter.Tendsto Φ_q Filter.atTop (nhds (qremPressure β Γ)) := by
  have heven : Filter.Tendsto (fun p : ℕ ↦ 2 * p) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hsub := (quantumPSpin_pressure_limit_eq_qremPressure hU hβ hΓ).1.comp heven
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp
  exact (hΦ p hp).liminf_eq

/-- **Instantiation on the pure $p$-spin glass (Equation (1.4))**: for i.i.d. centered
unit-variance Gaussian couplings $g_{j_1,\dots,j_p}$ ($1 \le j_1 < \dots < j_p \le N$) and any
$\beta, \Gamma \ge 0$, the quenched quantum pressure of the pure $p$-spin Hamiltonian converges as
$p \to \infty$ to $\Phi_\infty(\beta, \Gamma)$. -/
theorem purePSpinEnergy_pressure_limit_eq_qremPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ∀ p N : ℕ, purePSpinCouplingIndices p N → Ω → ℝ}
    (hg_law : ∀ p N J, HasLaw (g p N J) (gaussianReal 0 1) P)
    (hg_indep : ∀ p N, iIndepFun (g p N) P)
    {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Filter.Tendsto (fun p ↦ Filter.liminf (fun N ↦
      ∫ ω, quantumPressure N (purePSpinEnergy p N (g p N) · ω) β Γ ∂P) Filter.atTop) Filter.atTop
        (nhds (qremPressure β Γ)) ∧
    Filter.Tendsto (fun p ↦ Filter.limsup (fun N ↦
      ∫ ω, quantumPressure N (purePSpinEnergy p N (g p N) · ω) β Γ ∂P) Filter.atTop) Filter.atTop
        (nhds (qremPressure β Γ)) :=
  quantumPSpin_pressure_limit_eq_qremPressure (isPSpinProcess_purePSpinEnergy hg_law hg_indep) hβ hΓ

end

end Papers.arxiv_2505_02458
