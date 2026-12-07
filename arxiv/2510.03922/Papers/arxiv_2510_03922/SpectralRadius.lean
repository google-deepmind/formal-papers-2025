module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03922.MarkovMatrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.NumberTheory.FrobeniusNumber

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative


/-!
# Spectral Radius $\rho_Q(\mathbf{p})$, Continuity, and Primitivity

This module formalizes the spectral theory of the restricted Markov transition matrix
$Q(\mathbf{p})$ in Couronné, Gallo, and Rolla (`arXiv:2510.03922`, Section 2.1):

1. **Spectral radius $\rho_Q(\mathbf{p})$ and Perron–Frobenius eigenvector**:
   `rhoQ`, `exists_eigenvector_rhoQ`, and `rhoQ_isRoot_charpoly` ($P_Q(\rho_Q(\mathbf{p})) = 0$).
2. **Gelfand's formula, monotonicity, and continuity**:
   `tendsto_transMatrix_pow_oneVec_rpow`, `rhoQ_mono`, and `continuous_rhoQ`.
3. **Primitivity (`lemma:primitive`)**:
   `transMatrix_isPrimitive` showing that when $\gcd\{k_1, \dots, k_m\} = 1$ and
   $0 < p_j < 1$ for all $j$, $Q(\mathbf{p})$ is primitive (`Matrix.IsPrimitive`).

## Main declarations

- `Papers.arxiv_2510_03922.rhoQ`: spectral radius $\rho_Q(\mathbf{p})$ of $Q(\mathbf{p})$.
- `Papers.arxiv_2510_03922.exists_eigenvector_rhoQ`,
  `Papers.arxiv_2510_03922.rhoQ_isRoot_charpoly`: Perron–Frobenius real eigenvalue and
  characteristic polynomial root property.
- `Papers.arxiv_2510_03922.tendsto_transMatrix_pow_oneVec_rpow`,
  `Papers.arxiv_2510_03922.rhoQ_mono`, `Papers.arxiv_2510_03922.continuous_rhoQ`:
  Gelfand limit, monotonicity, and continuity of $\rho_Q(\mathbf{p})$.
- `Papers.arxiv_2510_03922.transMatrix_isPrimitive`: Lemma `lemma:primitive`.

## Source correspondence

- `multirange251208.tex`, Section 2.1 (lines 340–363, 500–515,
  Lemma `lemma:primitive`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial Set Topology
open scoped ENNReal Matrix.Norms.Operator

namespace Papers.arxiv_2510_03922

/-! ### 1. Spectral radius $\rho_Q(\mathbf{p})$ and Perron–Frobenius root -/

section SpectralRadius

/-- The spectral radius $\rho_Q(\mathbf{p}) = \max\{|\lambda| : \lambda \in \mathrm{Spec}(Q)\}$
of the restricted transition matrix $Q(\mathbf{p})$. -/
noncomputable def rhoQ {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval) {km : ℕ} : ℝ :=
  (spectralRadius ℂ ((transMatrix k p (km := km)).map (↑) :
    Matrix (NonzeroState km) (NonzeroState km) ℂ)).toReal

theorem rhoQ_def {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval) {km : ℕ} :
    rhoQ k p (km := km) =
      (spectralRadius ℂ ((transMatrix k p (km := km)).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ)).toReal := rfl

theorem rhoQ_nonneg {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval) {km : ℕ} :
    0 ≤ rhoQ k p (km := km) :=
  ENNReal.toReal_nonneg

theorem exists_eigenvector_rhoQ {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (hkm : 0 < km) :
    spectralRadius ℂ ((transMatrix k p (km := km)).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ) =
      ENNReal.ofReal (rhoQ k p (km := km)) ∧
    ∃ v : NonzeroState km → ℝ, 0 ≤ v ∧ v ≠ 0 ∧
      transMatrix k p (km := km) *ᵥ v = (rhoQ k p (km := km)) • v := by
  have : NeZero km := ⟨Nat.ne_of_gt hkm⟩
  obtain ⟨r, hr0, hsr, v, hv0, hvne, hv_eig⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (transMatrix_nonneg k p (km := km))
  have hrho : rhoQ k p (km := km) = r := by
    rw [rhoQ, hsr, ENNReal.toReal_ofReal hr0]
  rw [hrho]
  exact ⟨hsr, v, hv0, hvne, hv_eig⟩

theorem rhoQ_isRoot_charpoly {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (hkm : 0 < km) :
    (transMatrix k p (km := km)).charpoly.IsRoot (rhoQ k p (km := km)) := by
  obtain ⟨_, v, _, hvne, hv_eig⟩ := exists_eigenvector_rhoQ k p hkm
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  intro hunit
  have hker : ((algebraMap ℝ (Matrix (NonzeroState km) (NonzeroState km) ℝ))
      (rhoQ k p (km := km)) - transMatrix k p (km := km)) *ᵥ v = 0 := by
    ext x
    have hx := congrFun hv_eig x
    simp only [Matrix.algebraMap_eq_diagonal, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.mulVec_diagonal, Pi.algebraMap_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    change rhoQ k p (km := km) * v x - (transMatrix k p (km := km) *ᵥ v) x = 0
    linarith
  exact hvne (Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero hker)

theorem tendsto_transMatrix_pow_oneVec_rpow {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (hkm : 0 < km) :
    Tendsto (fun n : ℕ ↦
      ((transMatrix k p (km := km) ^ n *ᵥ (1 : NonzeroState km → ℝ))
        ⟨oneState km, oneState_ne_zeroState hkm⟩) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (rhoQ k p (km := km))) := by
  let A : Matrix (NonzeroState km) (NonzeroState km) ℂ :=
    (transMatrix k p (km := km)).map (↑)
  have hpow_map : ∀ n : ℕ, A ^ n = ((transMatrix k p (km := km) ^ n).map (↑) :
      Matrix (NonzeroState km) (NonzeroState km) ℂ) := by
    intro n
    induction n with
    | zero =>
      ext x y
      simp only [pow_zero, A, Matrix.one_apply, Matrix.map_apply]
      split_ifs <;> simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext x y
      simp [A, Matrix.mul_apply]
  have hnorm : ∀ n : ℕ, ‖A ^ n‖ =
      (transMatrix k p (km := km) ^ n *ᵥ (1 : NonzeroState km → ℝ))
        ⟨oneState km, oneState_ne_zeroState hkm⟩ := by
    intro n
    rw [hpow_map n, norm_transMatrix_pow_eq k p hkm n]
  have hgelf := tendsto_gelfandRadius A
  have hsr : gelfandRadius A = rhoQ k p (km := km) := by
    rw [rhoQ, spectrum.spectralRadius_eq_gelfandRadius A,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg A)]
  rw [hsr] at hgelf
  simpa only [hnorm] using hgelf

/-- Monotonicity of $\rho_Q(\mathbf{p})$ in $\mathbf{p} \in [0, 1]^m$. -/
theorem rhoQ_mono {m : ℕ} (k : Fin m → ℕ) {p q : Fin m → unitInterval} (hpq : p ≤ q)
    {km : ℕ} (hkm : 0 < km) :
    rhoQ k p (km := km) ≤ rhoQ k q (km := km) := by
  refine le_of_tendsto_of_tendsto (tendsto_transMatrix_pow_oneVec_rpow k p hkm)
    (tendsto_transMatrix_pow_oneVec_rpow k q hkm) (Eventually.of_forall fun n ↦ ?_)
  exact Real.rpow_le_rpow
    ((transMatrix_pow_oneVec_props k hkm n).1 p _)
    ((transMatrix_pow_oneVec_props k hkm n).2.2 hpq _)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

end SpectralRadius

/-! ### 2. Continuity of $\rho_Q(\mathbf{p})$ -/

section Continuity

private theorem continuous_finset_sum_fun {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun a ↦ ∑ j ∈ s, f j a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert x s hx ih =>
    have heq : (fun a ↦ ∑ j ∈ insert x s, f j a) = fun a ↦ f x a + ∑ j ∈ s, f j a := by
      ext a
      rw [Finset.sum_insert hx]
    rw [heq]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_finset_prod_coeff {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ[X])
    (hf : ∀ j ∈ s, ∀ i : ℕ, Continuous (fun a ↦ (f j a).coeff i)) :
    ∀ i : ℕ, Continuous (fun a ↦ (∏ j ∈ s, f j a).coeff i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact continuous_const
  | @insert x s hx ih =>
    intro i
    have heq : (fun a ↦ (∏ j ∈ insert x s, f j a).coeff i) =
        fun a ↦ ∑ ab ∈ Finset.antidiagonal i,
          (f x a).coeff ab.1 * (∏ j ∈ s, f j a).coeff ab.2 := by
      ext a
      rw [Finset.prod_insert hx, Polynomial.coeff_mul]
    rw [heq]
    refine continuous_finset_sum_fun _ _ fun ab _ ↦ ?_
    exact (hf x (Finset.mem_insert_self x s) ab.1).mul
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) ab.2)

private theorem charpoly_coeff_continuous {m : ℕ} (k : Fin m → ℕ) {km : ℕ} (i : ℕ) :
    Continuous (fun p : Fin m → unitInterval ↦
      ((transMatrix k p (km := km)).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ).charpoly.coeff i) := by
  let A : (Fin m → unitInterval) → Matrix (NonzeroState km) (NonzeroState km) ℂ :=
    fun p ↦ (transMatrix k p (km := km)).map (↑)
  have hA_cont : Continuous A := by
    refine continuous_matrix fun x y ↦ Complex.continuous_ofReal.comp ?_
    exact (continuous_apply_apply x y).comp (continuous_transMatrix k)
  have hsum_coeff : ∀ (s : Finset (Equiv.Perm (NonzeroState km)))
      (f : Equiv.Perm (NonzeroState km) → ℂ[X]),
      (∑ σ ∈ s, f σ).coeff i = ∑ σ ∈ s, (f σ).coeff i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  have hdet : (fun p ↦ (A p).charpoly.coeff i) = fun p ↦
      ∑ σ : Equiv.Perm (NonzeroState km),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (∏ j : NonzeroState km, Matrix.charmatrix (A p) (σ j) j).coeff i := by
    ext p
    simp only [Matrix.charpoly, Matrix.det_apply', hsum_coeff, Polynomial.coeff_intCast_mul]
  rw [hdet]
  refine continuous_finset_sum_fun _ _ fun σ _ ↦ continuous_const.mul ?_
  refine continuous_finset_prod_coeff Finset.univ
    (fun j p ↦ Matrix.charmatrix (A p) (σ j) j) (fun j _ r ↦ ?_) i
  by_cases hσ : σ j = j
  · simp only [Matrix.charmatrix_apply_eq, hσ, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    split_ifs
    · omega
    · exact continuous_const
    · exact continuous_const.sub ((continuous_apply_apply j j).comp hA_cont)
    · exact continuous_const
  · simp only [Matrix.charmatrix_apply_ne _ _ _ hσ, Polynomial.coeff_neg, Polynomial.coeff_C]
    split_ifs
    · exact ((continuous_apply_apply (σ j) j).comp hA_cont).neg
    · exact continuous_const

private theorem charpoly_eval_continuous {m : ℕ} (k : Fin m → ℕ) {km : ℕ} (hkm : 0 < km) :
    Continuous (fun q : (Fin m → unitInterval) × ℂ ↦
      (((transMatrix k q.1 (km := km)).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ).charpoly).eval q.2) := by
  have : NeZero km := ⟨Nat.ne_of_gt hkm⟩
  let N : ℕ := Fintype.card (NonzeroState km)
  have heq : (fun q : (Fin m → unitInterval) × ℂ ↦
      (((transMatrix k q.1 (km := km)).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ).charpoly).eval q.2) =
      fun q ↦ ∑ i ∈ Finset.range (N + 1),
        (((transMatrix k q.1 (km := km)).map (↑) :
          Matrix (NonzeroState km) (NonzeroState km) ℂ).charpoly).coeff i * q.2 ^ i := by
    ext q
    have hdeg : (((transMatrix k q.1 (km := km)).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ).charpoly).natDegree < N + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      exact Nat.lt_succ_self N
    exact Polynomial.eval_eq_sum_range' hdeg q.2
  rw [heq]
  refine continuous_finset_sum_fun _ _ fun i _ ↦ ?_
  exact ((charpoly_coeff_continuous k i).comp continuous_fst).mul (continuous_snd.pow i)

private theorem norm_le_rhoQ_of_mem_spectrum {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (hkm : 0 < km) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((transMatrix k p (km := km)).map (↑) :
      Matrix (NonzeroState km) (NonzeroState km) ℂ)) :
    ‖z‖ ≤ rhoQ k p (km := km) := by
  have hle_sr : (‖z‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ ((transMatrix k p (km := km)).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ) := by
    rw [spectralRadius, quasispectrum_eq_spectrum_union_zero]
    exact le_iSup₂_of_le z (Set.mem_union_left _ hz) le_rfl
  rw [(exists_eigenvector_rhoQ k p hkm).1] at hle_sr
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_sr
  rwa [ENNReal.coe_toReal, coe_nnNorm, ENNReal.toReal_ofReal (rhoQ_nonneg k p)] at this

private theorem continuous_rhoQ_upper {m : ℕ} (k : Fin m → ℕ) {km : ℕ} (hkm : 0 < km)
    (p₀ : Fin m → unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ p, dist p p₀ < δ₁ → rhoQ k p (km := km) < rhoQ k p₀ (km := km) + ε := by
  have : NeZero km := ⟨Nat.ne_of_gt hkm⟩
  let A : (Fin m → unitInterval) → Matrix (NonzeroState km) (NonzeroState km) ℂ :=
    fun p ↦ (transMatrix k p (km := km)).map (↑)
  let N : ℕ := Fintype.card (NonzeroState km)
  have hN_pos : 0 < N := Fintype.card_pos
  set r₀ : ℝ := rhoQ k p₀ (km := km)
  have hr₀_nonneg : 0 ≤ r₀ := rhoQ_nonneg k p₀
  have hcoeff_bdd : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖(A p).charpoly.coeff i‖ ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (charpoly_coeff_continuous k (km := km) i).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun p ↦ (hB p (Set.mem_univ p)).trans (le_max_left _ _)⟩
  choose B hB0 hB using hcoeff_bdd
  set R : ℝ := r₀ + ε / 2
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos hr₀_nonneg (half_pos hε)
  have hR_lt_eps : R < r₀ + ε := by simp only [R]; linarith
  set M : ℝ := max (R + 1) (1 + ∑ i ∈ Finset.range N, B i)
  have hM_pos : 1 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let K : Set ℂ := Metric.closedBall (0 : ℂ) M \ Metric.ball (0 : ℂ) R
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) M).diff Metric.isOpen_ball
  let O : Set ((Fin m → unitInterval) × ℂ) := { q | ((A q.1).charpoly).eval q.2 ≠ 0 }
  have hO_open : IsOpen O := isOpen_ne.preimage (charpoly_eval_continuous k hkm)
  have hsub_O : ({p₀} : Set (Fin m → unitInterval)) ×ˢ K ⊆ O := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    rw [Set.mem_singleton_iff] at hp
    simp only [O, Set.mem_ofPred_eq, ne_eq]
    intro hroot
    have hspec : z ∈ spectrum ℂ (A p) := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
    have hz_le : ‖z‖ ≤ r₀ := by
      dsimp only [r₀]
      have hp' : p = p₀ := hp
      have hz' := norm_le_rhoQ_of_mem_spectrum k p hkm hspec
      rw [hp'] at hz'
      exact hz'
    have hz_ge : R ≤ ‖z‖ := by
      have hnotball := hz.2
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hnotball
      exact hnotball
    dsimp only [R] at hz_ge
    linarith
  obtain ⟨U, V, hU_open, _, hp₀U, hKV, hUVO⟩ :=
    generalized_tube_lemma isCompact_singleton hK_compact hO_open hsub_O
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hU_open p₀ (hp₀U (Set.mem_singleton p₀))
  refine ⟨δ₁, hδ₁, fun p hp ↦ ?_⟩
  have hlt_R : spectralRadius ℂ (A p) < Real.toNNReal R := by
    refine spectrum.spectralRadius_lt_of_forall_lt (A p) fun z hz ↦ ?_
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal R hR_pos.le, coe_nnNorm]
    by_contra hge
    push Not at hge
    have hroot : ((A p).charpoly).eval z = 0 := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    by_cases hzM : ‖z‖ ≤ M
    · have hzK : z ∈ K := ⟨by simpa [dist_zero_right] using hzM,
        by simpa [Metric.mem_ball, dist_zero_right] using hge⟩
      have hmemO : (p, z) ∈ O := hUVO ⟨hballU (Metric.mem_ball.mpr hp), hKV hzK⟩
      exact hmemO hroot
    · push Not at hzM
      have hz1 : 1 ≤ ‖z‖ := le_trans hM_pos.le hzM.le
      have hmonic : (A p).charpoly.Monic := Matrix.charpoly_monic (A p)
      have hdeg : (A p).charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim (A p)
      have heval_eq : ((A p).charpoly).eval z =
          ∑ i ∈ Finset.range N, (A p).charpoly.coeff i * z ^ i + z ^ N := by
        rw [Polynomial.eval_eq_sum_range' (by omega : (A p).charpoly.natDegree < N + 1),
          Finset.sum_range_succ, ← hdeg, hmonic.coeff_natDegree, one_mul]
      have htail_le : ‖∑ i ∈ Finset.range N, (A p).charpoly.coeff i * z ^ i‖ ≤
          (∑ i ∈ Finset.range N, B i) * ‖z‖ ^ (N - 1) := by
        calc ‖∑ i ∈ Finset.range N, (A p).charpoly.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range N, ‖(A p).charpoly.coeff i * z ^ i‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range N, B i * ‖z‖ ^ (N - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [norm_mul, norm_pow]
              have hiN : i ≤ N - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
              exact mul_le_mul (hB i p) (pow_le_pow_right₀ hz1 hiN) (pow_nonneg (norm_nonneg z) _)
                (hB0 i)
          _ = (∑ i ∈ Finset.range N, B i) * ‖z‖ ^ (N - 1) := (Finset.sum_mul _ _ _).symm
      have hsum_lt_M : ∑ i ∈ Finset.range N, B i < M := by
        have : ∑ i ∈ Finset.range N, B i < 1 + ∑ i ∈ Finset.range N, B i := by linarith
        exact lt_of_lt_of_le this (le_max_right _ _)
      have hpow_pos : 0 < ‖z‖ ^ (N - 1) := pow_pos (lt_of_lt_of_le zero_lt_one hz1) _
      have hlead : (∑ i ∈ Finset.range N, B i) * ‖z‖ ^ (N - 1) < ‖z‖ ^ N := by
        calc (∑ i ∈ Finset.range N, B i) * ‖z‖ ^ (N - 1)
            < M * ‖z‖ ^ (N - 1) := mul_lt_mul_of_pos_right hsum_lt_M hpow_pos
          _ < ‖z‖ * ‖z‖ ^ (N - 1) := mul_lt_mul_of_pos_right hzM hpow_pos
          _ = ‖z‖ ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN_pos]
      have hne0 : ((A p).charpoly).eval z ≠ 0 := by
        intro heq0
        rw [heval_eq] at heq0
        have hnorm_eq : ‖z ^ N‖ = ‖∑ i ∈ Finset.range N, (A p).charpoly.coeff i * z ^ i‖ := by
          rw [add_eq_zero_iff_eq_neg.mp heq0, norm_neg]
        rw [norm_pow] at hnorm_eq
        linarith
      exact hne0 hroot
  have hrho_le : rhoQ k p (km := km) ≤ R := by
    rw [rhoQ]
    have hle' : spectralRadius ℂ (A p) ≤ ENNReal.ofReal R := by
      simpa [ENNReal.ofReal, Real.toNNReal_of_nonneg hR_pos.le] using hlt_R.le
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle'
    rwa [ENNReal.toReal_ofReal hR_pos.le] at this
  exact lt_of_le_of_lt hrho_le hR_lt_eps

private theorem continuous_rhoQ_lower {m : ℕ} (k : Fin m → ℕ) {km : ℕ} (hkm : 0 < km)
    (p₀ : Fin m → unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₂ > 0, ∀ p, dist p p₀ < δ₂ → rhoQ k p₀ (km := km) - ε < rhoQ k p (km := km) := by
  have : NeZero km := ⟨Nat.ne_of_gt hkm⟩
  let A : (Fin m → unitInterval) → Matrix (NonzeroState km) (NonzeroState km) ℂ :=
    fun p ↦ (transMatrix k p (km := km)).map (↑)
  let N : ℕ := Fintype.card (NonzeroState km)
  set r₀ : ℝ := rhoQ k p₀ (km := km)
  have hr₀_nonneg : 0 ≤ r₀ := rhoQ_nonneg k p₀
  by_cases hr₀_small : r₀ ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun p _ ↦ ?_⟩
    have := rhoQ_nonneg k p (km := km)
    linarith
  · push Not at hr₀_small
    set η : ℝ := min (ε / 2) (r₀ / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hη_le_eps : η ≤ ε / 2 := min_le_left _ _
    have hroot0 : ((A p₀).charpoly).eval (r₀ : ℂ) = 0 := by
      have hr : (transMatrix k p₀ (km := km)).charpoly.eval r₀ = 0 :=
        rhoQ_isRoot_charpoly k p₀ hkm
      have hmap : (A p₀).charpoly =
          ((transMatrix k p₀ (km := km)).charpoly).map (algebraMap ℝ ℂ) :=
        Matrix.charpoly_map (transMatrix k p₀ (km := km)) (algebraMap ℝ ℂ)
      have hcoe : (r₀ : ℂ) = algebraMap ℝ ℂ r₀ := rfl
      rw [hmap, Polynomial.eval_map, hcoe, Polynomial.eval₂_at_apply, hr, map_zero]
    have heval_r₀ : Continuous (fun p : Fin m → unitInterval ↦
        ((A p).charpoly).eval (r₀ : ℂ)) :=
      (charpoly_eval_continuous k hkm).comp (continuous_id.prodMk continuous_const)
    obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.continuous_iff.mp heval_r₀ p₀ (η ^ N) (pow_pos hη_pos N)
    refine ⟨δ₂, hδ₂, fun p hp ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hmonic : (A p).charpoly.Monic := Matrix.charpoly_monic (A p)
    have hdeg : (A p).charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim (A p)
    have hsplits : (A p).charpoly.Splits := IsAlgClosed.splits _
    have hcard : (A p).charpoly.roots.card = N :=
      (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hdeg
    have heval_prod : ((A p).charpoly).eval (r₀ : ℂ) =
        (((A p).charpoly).roots.map (fun z : ℂ ↦ (r₀ : ℂ) - z)).prod :=
      Polynomial.Splits.eval_eq_prod_roots_of_monic hsplits hmonic (r₀ : ℂ)
    have hfac_ge : ∀ z ∈ ((A p).charpoly).roots, η ≤ ‖(r₀ : ℂ) - z‖ := by
      intro z hz
      have hzr : (A p).charpoly.IsRoot z := Polynomial.isRoot_of_mem_roots hz
      have hzspec : z ∈ spectrum ℂ (A p) := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hzr
      have hz_norm : ‖z‖ ≤ rhoQ k p (km := km) := norm_le_rhoQ_of_mem_spectrum k p hkm hzspec
      have hrev : ‖(r₀ : ℂ)‖ - ‖z‖ ≤ ‖(r₀ : ℂ) - z‖ := norm_sub_norm_le _ _
      rw [Complex.norm_real, Real.norm_of_nonneg hr₀_nonneg] at hrev
      linarith
    have hmset_pow : ∀ s : Multiset ℝ, (∀ x ∈ s, η ≤ x) → η ^ s.card ≤ s.prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a s ih =>
        intro hs
        rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
        have ha : η ≤ a := hs a (Multiset.mem_cons_self a s)
        have hsp : η ^ s.card ≤ s.prod := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
        have hpow0 : 0 ≤ η ^ s.card := pow_nonneg hη_pos.le _
        nlinarith
    have hprod_ge : η ^ N ≤ ‖((A p).charpoly).eval (r₀ : ℂ)‖ := by
      rw [heval_prod, Multiset.norm_prod, Multiset.map_map]
      have hcard' : (((A p).charpoly).roots.map (norm ∘ fun z : ℂ ↦ (r₀ : ℂ) - z)).card = N := by
        simpa using hcard
      rw [← hcard']
      refine hmset_pow _ fun a ha ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
      exact hfac_ge z hz
    have hlt_eta : ‖((A p).charpoly).eval (r₀ : ℂ)‖ < η ^ N := by
      have := hball2 p hp
      rwa [dist_eq_norm, hroot0, sub_zero] at this
    linarith

/-- Continuity of $\rho_Q(\mathbf{p})$ as a function of $\mathbf{p} \in [0, 1]^m$. -/
theorem continuous_rhoQ {m : ℕ} (k : Fin m → ℕ) {km : ℕ} (hkm : 0 < km) :
    Continuous (fun p : Fin m → unitInterval ↦ rhoQ k p (km := km)) := by
  refine Metric.continuous_iff.mpr fun p₀ ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, h1⟩ := continuous_rhoQ_upper k hkm p₀ hε
  obtain ⟨δ₂, hδ₂, h2⟩ := continuous_rhoQ_lower k hkm p₀ hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [h2 p (lt_of_lt_of_le hp (min_le_right _ _))]
  · linarith [h1 p (lt_of_lt_of_le hp (min_le_left _ _))]

end Continuity

/-! ### 3. Primitivity of $Q(\mathbf{p})$ (`lemma:primitive`) -/

section Primitivity

private theorem addSubmonoid_closure_pos_decomp {m : ℕ} (k : Fin m → ℕ)
    {t : ℕ} (ht : t ∈ AddSubmonoid.closure (Set.range k)) (ht0 : 0 < t) :
    ∃ r ∈ AddSubmonoid.closure (Set.range k), ∃ j : Fin m, t = r + k j := by
  have hall : ∀ s ∈ AddSubmonoid.closure (Set.range k),
      s = 0 ∨ ∃ r ∈ AddSubmonoid.closure (Set.range k), ∃ j : Fin m, s = r + k j := by
    intro s hs
    induction hs using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      exact Or.inr ⟨0, zero_mem _, j, (zero_add _).symm⟩
    | zero =>
      exact Or.inl rfl
    | add a b ha hb iha ihb =>
      rcases ihb with rfl | ⟨r, hr, j, rfl⟩
      · simpa using iha
      · exact Or.inr ⟨a + r, add_mem ha hr, j, (add_assoc a r (k j)).symm⟩
  rcases hall t ht with rfl | h
  · omega
  · exact h

/-- **Lemma `lemma:primitive` of `arXiv:2510.03922`**:
If $\gcd\{k_1, \dots, k_m\} = 1$ and $0 < p_j < 1$ for every $j$, then the restricted transition
matrix $Q(\mathbf{p})$ is primitive (`Matrix.IsPrimitive`). -/
theorem transMatrix_isPrimitive {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ)
    (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ k ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (hgcd : Nat.setGcd (Set.range k) = 1)
    {p : Fin m → unitInterval} (hp0 : ∀ j, 0 < (p j : ℝ)) (hp1 : ∀ j, (p j : ℝ) < 1) :
    Matrix.IsPrimitive (transMatrix k p (km := k ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) := by
  classical
  let jm : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let km : ℕ := k jm
  have hkm : 0 < km := hk_pos jm
  let j₀ : Fin m := ⟨0, hm⟩
  let k₀ : ℕ := k j₀
  have hk₀_pos : 0 < k₀ := hk_pos j₀
  have hk₀_le : k₀ ≤ km := hk_le j₀
  refine ⟨transMatrix_nonneg k p (km := km), ?_⟩
  obtain ⟨N₀, hN₀⟩ := Nat.exists_mem_closure_of_ge (Set.range k)
  let N : ℕ := N₀ + 3 * km + 1
  refine ⟨N, by omega, fun x y ↦ ?_⟩
  have hx_ex : ∃ i : Fin km, x.1 i = true := by
    by_contra hall
    push Not at hall
    apply x.2
    ext i
    have := hall i
    cases hxi : x.1 i <;> simp [hxi] at this ⊢
  obtain ⟨⟨i₀, hi₀_lt⟩, hi₀_true⟩ := hx_ex
  let z : ℕ → Bool := fun s ↦
    if hs : s < km then x.1 ⟨s, hs⟩
    else if hN : N ≤ s then
      if hy : s - N < km then y.1 ⟨s - N, hy⟩ else false
    else
      decide (i₀ + km ≤ s ∧ s - (i₀ + km) ∈ AddSubmonoid.closure (Set.range k))
  let w : ℕ → State km := fun t r ↦ z (t + r.1)
  have hw_ne : ∀ t ≤ N, w t ≠ zeroState km := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hw0 : w 0 = x.1 := by
        ext r
        simp [w, z, r.2]
      rw [hw0]
      exact x.2
    · by_cases htN : t = N
      · subst htN
        have hwN : w N = y.1 := by
          ext r
          have hnotlt : ¬ N + r.1 < km := by omega
          have hgeN : N ≤ N + r.1 := Nat.le_add_right N r.1
          simp [w, z, hnotlt, hgeN, r.2]
        rw [hwN]
        exact y.2
      · by_cases hti₀ : t ≤ i₀
        · intro hzero
          have h1 := congrFun hzero ⟨i₀ - t, by omega⟩
          have hsum_eq : t + (i₀ - t) = i₀ := Nat.add_sub_of_le hti₀
          simp only [w, z, hsum_eq, hi₀_lt, ↓reduceDIte, zeroState_apply] at h1
          rw [hi₀_true] at h1
          exact Bool.false_ne_true h1.symm
        · by_cases htkm : t < km
          · intro hzero
            let r : Fin km := ⟨i₀ + km - t, by omega⟩
            have h1 := congrFun hzero r
            have hsum_eq : t + r.1 = i₀ + km := Nat.add_sub_of_le (by omega)
            have hnotlt : ¬ i₀ + km < km := by omega
            have hnotN : ¬ N ≤ i₀ + km := by omega
            have hmem : i₀ + km - (i₀ + km) ∈ AddSubmonoid.closure (Set.range k) := by
              rw [Nat.sub_self]
              exact zero_mem _
            simp only [w, z, hsum_eq, hnotlt, hnotN, ↓reduceDIte, zeroState_apply] at h1
            exact of_decide_eq_false h1 ⟨le_rfl, hmem⟩
          · by_cases htN₀ : t ≤ N₀ + 2 * km
            · intro hzero
              have hbase_le : i₀ + km ≤ t + km - 1 := by omega
              let q : ℕ := (t + km - 1 - (i₀ + km)) / k₀
              have hq_lo : t ≤ i₀ + km + q * k₀ := by
                have hdiv := Nat.lt_div_mul_add hk₀_pos (a := t + km - 1 - (i₀ + km))
                have : (t + km - 1 - (i₀ + km)) / k₀ * k₀ = q * k₀ := rfl
                omega
              have hq_hi : i₀ + km + q * k₀ < t + km := by
                have hdiv := Nat.div_mul_le_self (t + km - 1 - (i₀ + km)) k₀
                have : (t + km - 1 - (i₀ + km)) / k₀ * k₀ = q * k₀ := rfl
                omega
              let r : Fin km := ⟨i₀ + km + q * k₀ - t, by omega⟩
              have h1 := congrFun hzero r
              have hsum_eq : t + r.1 = i₀ + km + q * k₀ := Nat.add_sub_of_le hq_lo
              have hnotlt : ¬ i₀ + km + q * k₀ < km := by omega
              have hnotN : ¬ N ≤ i₀ + km + q * k₀ := by omega
              have hj₀_mem : k₀ ∈ AddSubmonoid.closure (Set.range k) :=
                AddSubmonoid.subset_closure ⟨j₀, rfl⟩
              have hmem : i₀ + km + q * k₀ - (i₀ + km) ∈ AddSubmonoid.closure (Set.range k) := by
                have heq : i₀ + km + q * k₀ - (i₀ + km) = q • k₀ := by
                  rw [Nat.add_sub_cancel_left, smul_eq_mul]
                rw [heq]
                exact AddSubmonoid.nsmul_mem (AddSubmonoid.closure (Set.range k)) hj₀_mem q
              simp only [w, z, hsum_eq, hnotlt, hnotN, ↓reduceDIte, zeroState_apply] at h1
              exact of_decide_eq_false h1 ⟨by omega, hmem⟩
            · intro hzero
              have h1 := congrFun hzero ⟨0, hkm⟩
              have hnotlt : ¬ t + 0 < km := by omega
              have hnotN : ¬ N ≤ t + 0 := by omega
              have hmem : t + 0 - (i₀ + km) ∈ AddSubmonoid.closure (Set.range k) := by
                refine hN₀ (t + 0 - (i₀ + km)) (by omega) ?_
                rw [hgcd]
                exact one_dvd _
              simp only [w, z, hnotlt, hnotN, ↓reduceDIte, zeroState_apply] at h1
              exact of_decide_eq_false h1 ⟨by omega, hmem⟩
  have hstep_pos : ∀ (t : ℕ) (ht : t < N),
      0 < transMatrix k p (km := km) ⟨w t, hw_ne t ht.le⟩
        ⟨w (t + 1), hw_ne (t + 1) ht⟩ := by
    intro t ht
    have hshift : w (t + 1) = shiftBoolVec (w t) (z (t + km)) := by
      ext ⟨r, hr⟩
      simp only [w, shiftBoolVec_def]
      split_ifs with h1
      · congr 1
        omega
      · have heq : r = km - 1 := by omega
        subst heq
        congr 1
        omega
    rw [transMatrix_def, fullTransMatrix_def]
    simp only [hshift]
    cases hz_val : z (t + km)
    · simp only [↓reduceIte]
      refine Finset.prod_pos fun j _ ↦ ?_
      split_ifs
      · exact sub_pos.mpr (hp1 j)
      · exact zero_lt_one
      · exact zero_lt_one
    · have hne_shift : shiftBoolVec (w t) true ≠ shiftBoolVec (w t) false := by
        intro h
        have := congrFun h ⟨km - 1, Nat.sub_lt hkm zero_lt_one⟩
        simp [shiftBoolVec_last hkm] at this
      simp only [hne_shift, ↓reduceIte, sub_pos]
      have hex_j : ∃ j : Fin m, ∃ hlt : km - k j < km, (w t) ⟨km - k j, hlt⟩ = true := by
        by_cases hsN : t + km < N
        · have hnotlt : ¬ t + km < km := by omega
          have hdec : i₀ + km ≤ t + km ∧
              t + km - (i₀ + km) ∈ AddSubmonoid.closure (Set.range k) := by
            have := hz_val
            simp only [z, hnotlt, not_le.mpr hsN, ↓reduceDIte, decide_eq_true_eq] at this
            exact this
          rcases hdec with ⟨hge_base, hmem⟩
          by_cases hu0 : t + km - (i₀ + km) = 0
          · have hkm_eq : k jm = km := rfl
            refine ⟨jm, Nat.sub_lt hkm hkm, ?_⟩
            have hidx_eq : t + (km - k jm) = i₀ := by omega
            simp only [w, hidx_eq, z, hi₀_lt, ↓reduceDIte, hi₀_true]
          · obtain ⟨r, hr, j, hj⟩ :=
              addSubmonoid_closure_pos_decomp k hmem (Nat.pos_of_ne_zero hu0)
            have hkj_le : k j ≤ km := hk_le j
            have hkj_pos : 0 < k j := hk_pos j
            have hkm_sub : km - k j + k j = km := Nat.sub_add_cancel hkj_le
            have hsub_base := Nat.add_sub_of_le hge_base
            refine ⟨j, Nat.sub_lt hkm hkj_pos, ?_⟩
            have hidx_eq : t + (km - k j) = i₀ + km + r := by linarith
            have hnotlt' : ¬ i₀ + km + r < km := by omega
            have hnotN' : ¬ N ≤ i₀ + km + r := by omega
            simp only [w, hidx_eq, z, hnotlt', hnotN', ↓reduceDIte, decide_eq_true_eq]
            refine ⟨by omega, ?_⟩
            rw [Nat.add_sub_cancel_left]
            exact hr
        · push Not at hsN
          have hkm_eq : k jm = km := rfl
          refine ⟨jm, Nat.sub_lt hkm hkm, ?_⟩
          have hidx_eq : t + (km - k jm) = t := by omega
          simp only [w, hidx_eq]
          have hnotlt' : ¬ t < km := by omega
          have hnotN' : ¬ N ≤ t := not_le.mpr ht
          simp only [z, hnotlt', hnotN', ↓reduceDIte, decide_eq_true_eq]
          refine ⟨by omega, hN₀ (t - (i₀ + km)) (by omega) ?_⟩
          rw [hgcd]
          exact one_dvd _
      obtain ⟨j, hlt, hw_true⟩ := hex_j
      have hfactor_le :
          (if h : km - k j < km then if (w t) ⟨km - k j, h⟩ then 1 - (p j : ℝ) else 1 else 1) ≤
            1 - (p j : ℝ) := by
        simp [hlt, hw_true]
      have hprod_le : surviveProb k p (w t) ≤
          if h : km - k j < km then
            if (w t) ⟨km - k j, h⟩ then 1 - (p j : ℝ) else 1
          else 1 := by
        rw [surviveProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        refine mul_le_of_le_one_right ?_ ?_
        · simp only [hlt, ↓reduceDIte, hw_true, ↓reduceIte]
          exact sub_nonneg.mpr (p j).2.2
        · let f : Fin m → ℝ := fun j' ↦
            if h : km - k j' < km then if (w t) ⟨km - k j', h⟩ then 1 - (p j' : ℝ) else 1 else 1
          change ∏ j' ∈ Finset.univ.erase j, f j' ≤ 1
          have hf0 : ∀ j', 0 ≤ f j' := fun j' ↦ by
            dsimp [f]; split_ifs
            · exact sub_nonneg.mpr (p j').2.2
            · exact zero_le_one
            · exact zero_le_one
          have hf1 : ∀ j', f j' ≤ 1 := fun j' ↦ by
            dsimp [f]; split_ifs
            · exact sub_le_self 1 (p j').2.1
            · exact le_rfl
            · exact le_rfl
          have haux : ∀ s : Finset (Fin m), ∏ j' ∈ s, f j' ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have hs0 : 0 ≤ ∏ j' ∈ s, f j' := Finset.prod_nonneg fun j' _ ↦ hf0 j'
              have ha0 := hf0 a
              have ha1 := hf1 a
              nlinarith
          exact haux _
      linarith [hp0 j]
  have hw0_eq : (⟨w 0, hw_ne 0 (Nat.zero_le N)⟩ : NonzeroState km) = x := by
    ext ⟨i, hi⟩
    simp [w, z, hi]
  have hwN_eq : (⟨w N, hw_ne N le_rfl⟩ : NonzeroState km) = y := by
    ext ⟨i, hi⟩
    have hnotlt : ¬ N + i < km := by omega
    have hgeN : N ≤ N + i := Nat.le_add_right N i
    simp [w, z, hnotlt, hgeN, hi]
  have hpow_pos : ∀ (r : ℕ) (hr : r ≤ N),
      0 < (transMatrix k p (km := km) ^ r) x ⟨w r, hw_ne r hr⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr
      have h0 : (⟨w 0, hw_ne 0 hr⟩ : NonzeroState km) = x := hw0_eq
      simp [h0]
    | succ r ihr =>
      intro hr
      rw [pow_succ, Matrix.mul_apply]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun z' _ ↦ mul_nonneg
          (matrix_pow_nonneg (transMatrix_nonneg k p (km := km)) r x z')
          (transMatrix_nonneg k p (km := km) z' _))
        (Finset.mem_univ ⟨w r, hw_ne r (Nat.le_of_succ_le hr)⟩))
      exact mul_pos (ihr (Nat.le_of_succ_le hr)) (hstep_pos r (Nat.lt_of_succ_le hr))
  have hres := hpow_pos N le_rfl
  rwa [hwN_eq] at hres

end Primitivity

end Papers.arxiv_2510_03922
