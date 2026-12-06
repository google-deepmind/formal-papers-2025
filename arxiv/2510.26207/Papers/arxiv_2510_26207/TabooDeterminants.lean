module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Fredes, Jean-François Marckert, "A
   combinatorial perspective on the Kemeny constant and more", arXiv:2510.26207,
   https://arxiv.org/abs/2510.26207. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26207.FunctionalKemeny

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Taboo Determinants, Resolvent Identities, and Tilted Kernels (`arXiv:2510.26207`)

Formalizes Sections 2.3 and 2.4 of Luis Fredes and Jean-François Marckert,
*A combinatorial perspective on the Kemeny constant and more*
(`Main.tex`, lines 528–642):

1. **Taboo matrix $\mathsf{M}^{\star v}$ and resolvent analyticity**: defines `zeroColMatrix`
   ($\mathsf{M}^{\star v}$), equates $\det(\mathrm{Id}_d - x\mathsf{M}^{\star v})$ to `minorDet` /
   `minorDetC`, proves the path-avoidance formula for $(\mathsf{M}^{\star v})^k_{a,b}$, and deduces
   Neumann-series convergence, invertibility of $\mathrm{Id}_d - x\mathsf{M}^{\star v}$, and
   nonvanishing of $\pi_v(x)$ on $B(0, R_{\mathrm{open}})$ ($R_{\mathrm{open}} > 1$).
2. **Taboo representations of $\mathsf{G}_{u,v}^{\ge t}(x)$**: expresses
   $\mathsf{G}_{u,v}^{\ge 1}(x)$, $\mathsf{G}_{u,v}^{\ge t}(x)$ ($t \ge 1$), and
   $\mathsf{G}_{u,v}^{\ge 0}(x)$ (`\label{eq:Giojj}` and `\label{eq:Giojjj}`) on
   $B(0, R_{\mathrm{open}})$ via $(\mathrm{Id}_d - x\mathsf{M}^{\star v})^{-1}(x\mathsf{M})$.
3. **Diagonal resolvent, constancy, Jacobi derivative, and Kac's formula**: proves
   `\label{invx}`, stochasticity and irreducibility of
   `resolventStochasticMatrix`, row-sum constancy,
   Jacobi's determinant derivative formula, and Kac's identity
   $\rho_v = 1 / \mathbb{E}_v(\tau_v^{\ge 1})$.
4. **Tilted kernels and $x$-deformed Kemeny constancy**: defines
   `colOnesMatrix` ($C(v)$) and `tiltedMatrix` ($\widetilde{\mathsf{M}}(v, x)$), proves
   stochasticity on $[0, 1]$ and irreducibility on $(0, 1)$ with $\tilde{\pi}_v(v) = \pi_v(x) > 0$,
   defines `tiltedDetProb` ($\mu_x$), and proves constancy of $\mathbb{E}_u[x^{\tau_{X_x}^{\ge t}}]$
   across starting states and independent realizations.

## Main declarations

* `zeroColMatrix`, `zeroColMatrix_def`,
  `zeroColMatrix_apply`, `zeroColMatrix_apply_self`,
  `zeroColMatrix_apply_of_ne`, `zeroColMatrix_map`,
  `det_one_sub_smul_zeroColMatrix`,
  `det_one_sub_smul_zeroColMatrix_complex`,
  `zeroColMatrix_pow_apply_eq_real`,
  `zeroColMatrix_pow_apply_self`,
  `zeroColMatrix_pow_apply_nonneg`,
  `exists_hittingLaw_one_pos`,
  `zeroColMatrix_pow_mul_hittingLaw_le`,
  `summable_pow_smul_pow_zeroColMatrix`,
  `isUnit_one_sub_smul_zeroColMatrix`,
  `minorDetC_ne_zero_of_mem_hittingOpenRadius`,
  `minorDetC_ne_zero_of_mem_hittingClosedRadius`,
  `hasSum_inv_one_sub_smul_zeroColMatrix`.
* `hittingPgf_one_eq_inv_zeroColMatrix_mul`,
  `hittingPgf_eq_pow_mul_inv_zeroColMatrix`,
  `hittingPgf_eq_pow_mul_inv_zeroColMatrix_hittingClosedRadius`,
  `hittingPgf_zero_eq_ite_add`,
  `hittingPgf_zero_eq_self_sub_add_one`,
  `hittingPgf_zero_eq_self_sub_add_inv_zeroColMatrix_mul`.
* `one_sub_hittingPgf_self_mul_minorDetC_eq`,
  `one_sub_hittingPgf_self_mul_minorDetC_eq_det`,
  `one_sub_hittingPgf_self_eq_div`,
  `one_sub_hittingPgf_self_eq_det_div`,
  `one_sub_hittingPgf_self_eq_inv_diag`,
  `one_sub_hittingPgf_self_eq_inv_diag_of_norm_lt_one`,
  `hittingPgf_self_eq_one_sub_inv_diag`,
  `hittingPgf_self_eq_one_sub_inv_diag_of_norm_lt_one`,
  `inv_one_sub_smul_eq_hittingPgf_div`,
  `inv_one_sub_smul_eq_hittingPgf_div_of_norm_lt_one`.
* `resolventStochasticMatrix`,
  `resolventStochasticMatrix_def`,
  `resolventStochasticMatrix_apply`,
  `hasSum_resolventStochasticMatrix`,
  `isStochasticMatrix_resolventStochasticMatrix`,
  `resolventStochasticMatrix_pos`,
  `isIrreducible_resolventStochasticMatrix`,
  `sum_hittingPgf_div_one_sub_hittingPgf_self_eq_inv`,
  `sum_hittingPgf_div_one_sub_hittingPgf_self_eq_inv_hittingOpenRadius`.
* `mul_deriv_det_one_sub_smul_eq`, `deriv_det_one_sub_smul_eq`,
  `stationaryDetProb_eq_inv_meanHittingTimeReal`.
* `colOnesMatrix`, `colOnesMatrix_def`,
  `colOnesMatrix_apply`, `tiltedMatrix`,
  `tiltedMatrix_def`, `tiltedMatrix_apply`,
  `isStochasticMatrix_tiltedMatrix`,
  `isIrreducible_tiltedMatrix`,
  `submatrixErase_tiltedMatrix_self`,
  `minorDet_pos_of_mem_Ioo_via_tiltedMatrix`,
  `tiltedDetProb`, `tiltedDetProb_def`,
  `tiltedDetProb_apply`, `isProbDist_tiltedDetProb`,
  `sum_hittingPgf_mul_tiltedDetProb_eq_const`,
  `integral_pow_hittingAfter_indep_tiltedDetProb_eq_const`.

## Source correspondence

Corresponds to `Main.tex` (Sections 2.3–2.4, lines 528–642):
* Taboo matrix $\mathsf{M}^{\star v}$ and `\label{eq:Giojj}`, `\label{eq:Giojjj}`: `zeroColMatrix`,
  `det_one_sub_smul_zeroColMatrix*`, `zeroColMatrix_pow_apply_eq_real`,
  `hasSum_inv_one_sub_smul_zeroColMatrix`, `hittingPgf_one_eq_inv_zeroColMatrix_mul`,
  `hittingPgf_eq_pow_mul_inv_zeroColMatrix*`, `hittingPgf_zero_eq_ite_add`,
  `hittingPgf_zero_eq_self_sub_add_one`.
* Identities `\label{invx}` and Corollary `\label{cor:fqqqf}`: `one_sub_hittingPgf_self_*`,
  `hittingPgf_self_eq_one_sub_inv_diag*`, `inv_one_sub_smul_eq_hittingPgf_div*`.
* Resolvent matrix `\label{MTx}` and Corollary `\label{cor:constancy}`:
  `resolventStochasticMatrix`, `hasSum_resolventStochasticMatrix`,
  `isStochasticMatrix_resolventStochasticMatrix`, `resolventStochasticMatrix_pos`,
  `isIrreducible_resolventStochasticMatrix`, `sum_hittingPgf_div_one_sub_hittingPgf_self_eq_inv*`.
* Determinant derivative `\label{cor:der:det}` and Kac's identity `\label{cor:hsg}`:
  `mul_deriv_det_one_sub_smul_eq`, `deriv_det_one_sub_smul_eq`,
  `stationaryDetProb_eq_inv_meanHittingTimeReal`.
* Tilted kernel and $x$-deformed Kemeny constancy `\label{pro:qdt}`: `colOnesMatrix`,
  `tiltedMatrix`, `isStochasticMatrix_tiltedMatrix`, `isIrreducible_tiltedMatrix`,
  `submatrixErase_tiltedMatrix_self`, `minorDet_pos_of_mem_Ioo_via_tiltedMatrix`, `tiltedDetProb`,
  `isProbDist_tiltedDetProb`, `sum_hittingPgf_mul_tiltedDetProb_eq_const`,
  `integral_pow_hittingAfter_indep_tiltedDetProb_eq_const`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2510_26207

/-! ### 1. Taboo matrix `zeroColMatrix` and resolvent analyticity -/

section TabooMatrix

/-- The taboo matrix $\mathsf{M}^{\star v}$ coinciding with `M` except with column `v` set to
`0`. -/
def zeroColMatrix {V R : Type*} [DecidableEq V] [Zero R] (M : Matrix V V R) (v : V) :
    Matrix V V R :=
  Matrix.of fun i j ↦ if j = v then 0 else M i j

/-- Unfolding formula for `zeroColMatrix`. -/
theorem zeroColMatrix_def {V R : Type*} [DecidableEq V] [Zero R] (M : Matrix V V R) (v : V) :
    zeroColMatrix M v = Matrix.of fun i j ↦ if j = v then 0 else M i j := rfl

@[simp, grind =]
theorem zeroColMatrix_apply {V R : Type*} [DecidableEq V] [Zero R] (M : Matrix V V R)
    (v i j : V) : zeroColMatrix M v i j = if j = v then 0 else M i j := rfl

/-- Every entry in column `v` of `zeroColMatrix M v` vanishes. -/
theorem zeroColMatrix_apply_self {V R : Type*} [DecidableEq V] [Zero R] (M : Matrix V V R)
    (v i : V) : zeroColMatrix M v i v = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Off-`v` column entries of `zeroColMatrix M v` agree with `M`. -/
theorem zeroColMatrix_apply_of_ne {V R : Type*} [DecidableEq V] [Zero R] (M : Matrix V V R)
    (v i : V) {j : V} (hj : j ≠ v) : zeroColMatrix M v i j = M i j :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- Entrywise mapping by a zero-preserving function commutes with `zeroColMatrix`. -/
theorem zeroColMatrix_map {V R S : Type*} [DecidableEq V] [Zero R] [Zero S] (M : Matrix V V R)
    (v : V) {f : R → S} (hf : f 0 = 0) :
    (zeroColMatrix M v).map f = zeroColMatrix (M.map f) v := by
  ext i j; by_cases hj : j = v <;> simp [hj, hf]

private lemma transpose_one_sub_smul_zeroColMatrix {V R : Type*} [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (v : V) (c : R) :
    ((1 : Matrix V V R) - c • zeroColMatrix M v)ᵀ =
      ((1 : Matrix V V R) - c • M)ᵀ.updateRow v (Pi.single v 1) := by
  ext i j
  by_cases hi : i = v
  · subst hi; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  · by_cases hij : i = j <;> [subst hij; simp [hi, hij, Ne.symm hij]]; simp [hi]

/-- Real determinant identity $\det(\mathrm{Id}_d - x \mathsf{M}^{\star v}) = \pi_v(x)$. -/
theorem det_one_sub_smul_zeroColMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V) (x : ℝ) :
    (1 - x • zeroColMatrix M v).det = minorDet M v x := by
  rw [← Matrix.det_transpose, transpose_one_sub_smul_zeroColMatrix, ← Matrix.adjugate_apply,
    ← Matrix.adjugate_transpose, Matrix.transpose_apply, adjugate_one_sub_smul_diag]

/-- Complex determinant identity $\det(\mathrm{Id}_d - z \mathsf{M}^{\star v}) = \pi_v(z)$. -/
theorem det_one_sub_smul_zeroColMatrix_complex {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V) (z : ℂ) :
    (1 - z • (zeroColMatrix M v).map Complex.ofReal).det = minorDetC M v z := by
  rw [zeroColMatrix_map M v Complex.ofReal_zero, ← Matrix.det_transpose,
    transpose_one_sub_smul_zeroColMatrix, ← Matrix.adjugate_apply, ← Matrix.adjugate_transpose,
    Matrix.transpose_apply, adjugate_one_sub_smul_diag_complex]

end TabooMatrix

section TabooAvoidanceAux

private def avoidingPrefixSet {V : Type*} (v : V) (k : ℕ) (b : V) : Set (Fin (k + 1) → V) :=
  (⋂ j : Fin k, (fun w : Fin (k + 1) → V ↦ w j.succ) ⁻¹' ({v} : Set V)ᶜ) ∩
    (fun w : Fin (k + 1) → V ↦ w (Fin.last k)) ⁻¹' {b}

private lemma measurableSet_avoidingPrefixSet {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (v : V) (k : ℕ) (b : V) :
    MeasurableSet (avoidingPrefixSet v k b) :=
  (MeasurableSet.iInter fun j : Fin k ↦
      (measurableSet_singleton v).compl.preimage (measurable_pi_apply j.succ)).inter
    ((measurableSet_singleton b).preimage (measurable_pi_apply (Fin.last k)))

private lemma preimage_avoidingPrefixSet_eq {V : Type*} (v : V) (k : ℕ) (b : V) :
    (fun (ω : ℕ → V) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' avoidingPrefixSet v k b =
      {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = b} := by
  ext ω
  simp only [avoidingPrefixSet, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.val_succ, Fin.val_last]
  refine ⟨fun ⟨havoid, hlast⟩ ↦ ⟨fun j hj ↦ ?_, hlast⟩,
    fun ⟨havoid, hlast⟩ ↦ ⟨fun j ↦ havoid (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      hlast⟩⟩
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  simpa [Nat.sub_add_cancel hj1] using havoid ⟨j - 1, by omega⟩

private lemma measurableSet_piLE_avoiding {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (v : V) (k : ℕ) (b : V) :
    MeasurableSet[Filtration.piLE k]
      {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = b} := by
  rw [Filtration.piLE_eq_comap_prefix]
  exact ⟨avoidingPrefixSet v k b, measurableSet_avoidingPrefixSet v k b,
    preimage_avoidingPrefixSet_eq v k b⟩

private lemma hittingAfter_zero_eq_one_of_notMem {V : Type*} {A : Set V} {ω : ℕ → V}
    (hω : ω 0 ∉ A) :
    hittingAfter (fun n (w : ℕ → V) ↦ w n) A 0 ω =
      hittingAfter (fun n (w : ℕ → V) ↦ w n) A 1 ω := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hjA hω
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩

end TabooAvoidanceAux

section TabooAvoidance

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isStochasticMatrix_pow {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (n : ℕ) :
    IsStochasticMatrix (M ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isStochasticMatrix_one
  | succ n ih => rw [pow_succ]; exact ih.mul hM

private lemma zeroColMatrix_nonneg {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (v : V) :
    ∀ i j : V, 0 ≤ zeroColMatrix M v i j := fun i j ↦ by
  by_cases hj : j = v <;> [simp [hj]; simpa [hj] using hM.nonneg i j]

/-- Every power of `zeroColMatrix M v` has nonnegative entries when `M` is row-stochastic. -/
theorem zeroColMatrix_pow_apply_nonneg {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (v : V)
    (k : ℕ) (a b : V) : 0 ≤ (zeroColMatrix M v ^ k) a b :=
  Matrix.pow_apply_nonneg (zeroColMatrix_nonneg hM v) k a b

/-- Every positive power `1 ≤ k` of `zeroColMatrix M v` vanishes in column `v`. -/
theorem zeroColMatrix_pow_apply_self (M : Matrix V V ℝ) (v : V) {k : ℕ} (hk : 1 ≤ k) (a : V) :
    (zeroColMatrix M v ^ k) a v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma map_ofReal_pow_mat (A : Matrix V V ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma markovChainLaw_avoiding_step {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (v : V) (k : ℕ) (u b w : V) :
    markovChainLaw (Measure.dirac u) (transitionKernel hM)
        ({ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = b} ∩
          (fun ω : ℕ → V ↦ ω (k + 1)) ⁻¹' {w}) =
      markovChainLaw (Measure.dirac u) (transitionKernel hM)
        {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = b} *
        ENNReal.ofReal (M b w) := by
  rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac u) (transitionKernel hM) k
      (measurableSet_piLE_avoiding v k b) (measurableSet_singleton w),
    setLIntegral_congr_fun (Filtration.le _ k _ (measurableSet_piLE_avoiding v k b))
      (fun ω hω ↦ by rw [hω.2]),
    setLIntegral_const, mul_comm, transitionKernel_apply_singleton hM b w]

private lemma markovChainLaw_avoiding_eq_ofReal {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (v : V) (k : ℕ) (a b : V) :
    markovChainLaw (Measure.dirac a) (transitionKernel hM)
        {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = b} =
      ENNReal.ofReal ((zeroColMatrix M v ^ k) a b) := by
  induction k generalizing b with
  | zero =>
    have hset : {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 0, ω j ≠ v) ∧ ω 0 = b} =
        {ω : ℕ → V | ω 0 = b} := by ext ω; simp
    rw [hset, Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp,
      Measure.dirac_apply' a (measurableSet_singleton b), pow_zero]
    by_cases hab : a = b <;> [subst hab; skip] <;> simp [*]
  | succ k ih =>
    by_cases hbv : b = v
    · subst hbv
      have hempty : {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 (k + 1), ω j ≠ b) ∧ ω (k + 1) = b} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun havoid hlast ↦ havoid (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hlast
      rw [hempty, measure_empty, zeroColMatrix_pow_apply_self M b (Nat.succ_pos k) a,
        ENNReal.ofReal_zero]
    · let S : V → Set (ℕ → V) := fun c ↦
        {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = c} ∩
          (fun ω : ℕ → V ↦ ω (k + 1)) ⁻¹' {b}
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) S :=
        fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.2.symm.trans h₂.1.2)
      have hS_meas : ∀ c : V, MeasurableSet (S c) := fun c ↦
        (Filtration.le _ k _ (measurableSet_piLE_avoiding v k c)).inter
          ((measurableSet_singleton b).preimage (measurable_pi_apply (k + 1)))
      have hunion : {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 (k + 1), ω j ≠ v) ∧ ω (k + 1) = b} =
          ⋃ c ∈ (Finset.univ : Finset V), S c := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_singleton_iff, true_and, exists_prop, S]
        refine ⟨fun ⟨havoid, hlast⟩ ↦ ⟨ω k, ⟨fun j hj ↦ havoid j ?_, rfl⟩, hlast⟩,
          fun ⟨c, ⟨havoid, _⟩, hlast⟩ ↦ ⟨fun j hj ↦ ?_, hlast⟩⟩
        · obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr ⟨hj1, Nat.le_succ_of_le hjk⟩
        · obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
          rcases Nat.lt_or_eq_of_le hjk with hlt | heq
          · exact havoid j (Finset.mem_Icc.mpr ⟨hj1, Nat.lt_succ_iff.mp hlt⟩)
          · simpa [heq, hlast] using hbv
      have hstep : ∀ c : V, markovChainLaw (Measure.dirac a) (transitionKernel hM) (S c) =
          ENNReal.ofReal ((zeroColMatrix M v ^ k) a c * zeroColMatrix M v c b) := fun c ↦ by
        rw [markovChainLaw_avoiding_step hM v k a c b, ih c,
          ← zeroColMatrix_apply_of_ne M v c hbv,
          ENNReal.ofReal_mul (zeroColMatrix_pow_apply_nonneg hM v k a c)]
      rw [hunion, measure_biUnion_finset hdisj fun c _ ↦ hS_meas c,
        Finset.sum_congr rfl fun c _ ↦ hstep c,
        ← ENNReal.ofReal_sum_of_nonneg fun c _ ↦
          mul_nonneg (zeroColMatrix_pow_apply_nonneg hM v k a c) (zeroColMatrix_nonneg hM v c b),
        pow_succ, Matrix.mul_apply]

/-- **Path-avoidance formula** for `zeroColMatrix M v`: `(zeroColMatrix M v ^ k) a b` equals the
Markov chain probability starting at `a` of reaching `b` at time `k` while avoiding `v` at all times
`1 ≤ j ≤ k`. -/
theorem zeroColMatrix_pow_apply_eq_real {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (v : V)
    (k : ℕ) (a b : V) :
    (zeroColMatrix M v ^ k) a b =
      (markovChainLaw (Measure.dirac a) (transitionKernel hM)).real
        {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = b} := by
  rw [measureReal_def, markovChainLaw_avoiding_eq_ofReal hM v k a b,
    ENNReal.toReal_ofReal (zeroColMatrix_pow_apply_nonneg hM v k a b)]

/-- For any irreducible chain and any pair of states `b, v`, there exists `m ≥ 1` such that
`(hittingLaw hM 1 b v).real {m} > 0`. -/
theorem exists_hittingLaw_one_pos {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (b v : V) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < (hittingLaw hM 1 b v).real {m} := by
  have hsum : HasSum (fun r : ℕ ↦ (hittingLaw hM 1 b v).real {r}) 1 := by
    simpa only [one_pow, mul_one, TauCeti.Probability.pgf_one, probReal_univ] using
      TauCeti.Probability.hasSum_pgf (hittingLaw hM 1 b v) (t := (1 : ℝ)) (by simp)
  have hne : ∃ m : ℕ, (hittingLaw hM 1 b v).real {m} ≠ 0 := by
    by_contra! hzero
    have h0 : ∑' r : ℕ, (hittingLaw hM 1 b v).real {r} = 0 := by simp [hzero]
    linarith [hsum.tsum_eq]
  obtain ⟨m, hm⟩ := hne
  have hm_pos : 0 < (hittingLaw hM 1 b v).real {m} :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hm)
  refine ⟨m, ?_, hm_pos⟩
  by_contra! hm0
  have hm_zero : m = 0 := by omega
  subst hm_zero
  rw [measureReal_def, hittingLaw_apply_eq_zero_of_lt hM hIrr zero_lt_one b v,
    ENNReal.toReal_zero] at hm_pos
  exact lt_irrefl 0 hm_pos

/-- Concatenation lower bound: avoiding `v` from time `1` to `k` while reaching `b`, followed by
first hitting `v` at `m ≥ 1` steps after time `k`, produces a first positive hitting of `v` at time
`k + m`. -/
theorem zeroColMatrix_pow_mul_hittingLaw_le {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (v : V) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (a b : V) :
    (zeroColMatrix M v ^ k) a b * (hittingLaw hM 1 b v).real {m} ≤
      (hittingLaw hM 1 a v).real {k + m} := by
  let κ := transitionKernel hM
  let P := markovChainLaw (Measure.dirac a) κ
  let F : Set (ℕ → V) := (fun (ω : ℕ → V) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' avoidingPrefixSet v k b
  have hF_eq : F = {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = b} :=
    preimage_avoidingPrefixSet_eq v k b
  let H : Set (ℕ → V) := {z : ℕ → V | hittingTimeGe 1 v z = (m : WithTop ℕ)}
  have hH_meas : MeasurableSet H :=
    (measurableSet_singleton (m : WithTop ℕ)).preimage (measurable_hittingTimeGe 1 v)
  have hsub : (shift V)^[k] ⁻¹' H ∩ F ⊆
      {ω : ℕ → V | hittingTimeGe 1 v ω = ((k + m : ℕ) : WithTop ℕ)} := by
    intro ω ⟨hshift, hF⟩
    rw [hF_eq] at hF
    have hmem : ((shift V)^[k] ω) m = v := by
      have hne_top : hittingAfter (fun n (z : ℕ → V) ↦ z n) {v} 1 ((shift V)^[k] ω) ≠ ⊤ := by
        rw [← hittingTimeGe_def, hshift]; simp
      have huntop : (hittingAfter (fun n (z : ℕ → V) ↦ z n) {v} 1 ((shift V)^[k] ω)).untopA =
          m := by rw [← hittingTimeGe_def, hshift]; rfl
      simpa [huntop] using hittingAfter_mem_set_of_ne_top hne_top
    have hle : hittingTimeGe 1 v ω ≤ ((k + m : ℕ) : WithTop ℕ) := by
      rw [hittingTimeGe_def]
      exact hittingAfter_le_of_mem (Nat.le_add_left_of_le hm)
        (Set.mem_singleton_iff.mpr (by simpa [shift_iterate_apply, Nat.add_comm] using hmem))
    refine le_antisymm hle ?_
    by_contra! hlt
    rw [hittingTimeGe_def, Nat.cast_withTop, hittingAfter_lt_iff] at hlt
    obtain ⟨j, ⟨hj1, hjk⟩, hjv⟩ := hlt
    rw [Set.mem_singleton_iff] at hjv
    rcases le_or_gt j k with hjk' | hkj
    · exact hF.1 j (Finset.mem_Icc.mpr ⟨hj1, hjk'⟩) hjv
    · let ω' : ℕ → V := (shift V)^[k] ω
      let d : ℕ := j - k
      have hd1 : 1 ≤ d := by omega
      have hdm : d < m := by omega
      have hlt_shift : (d : WithTop ℕ) < hittingAfter (fun n (z : ℕ → V) ↦ z n) {v} 1 ω' := by
        rw [← hittingTimeGe_def, hshift]; exact WithTop.coe_lt_coe.mpr hdm
      exact notMem_of_lt_hittingAfter hlt_shift hd1 (Set.mem_singleton_iff.mpr
        (by simpa [ω', shift_iterate_apply, show d + k = j by omega] using hjv))
  have hF_meas : MeasurableSet F := by
    rw [hF_eq]; exact Filtration.le _ k _ (measurableSet_piLE_avoiding v k b)
  have hmap_eval : (P.restrict F).map (fun ω : ℕ → V ↦ ω k) = P F • Measure.dirac b := by
    have hae : (fun ω : ℕ → V ↦ ω k) =ᵐ[P.restrict F] fun _ ↦ b :=
      ae_restrict_of_forall_mem hF_meas fun ω hω ↦ by rw [hF_eq] at hω; exact hω.2
    rw [Measure.map_congr hae, Measure.map_const, Measure.restrict_apply_univ]
  have hshift_eq := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac a) κ k
    (measurableSet_avoidingPrefixSet v k b)
  have hmeas_eq : P ((shift V)^[k] ⁻¹' H ∩ F) = P F * hittingLaw hM 1 b v {m} := by
    calc P ((shift V)^[k] ⁻¹' H ∩ F)
        = ((P.restrict F).map (shift V)^[k]) H := by
          rw [← Measure.restrict_apply (hH_meas.preimage (measurable_shift_iterate k)),
            Measure.map_apply (measurable_shift_iterate k) hH_meas]
      _ = markovChainLaw ((P.restrict F).map fun ω ↦ ω k) κ H :=
          congrArg (fun μ : Measure (ℕ → V) ↦ μ H) hshift_eq
      _ = P F * hittingLaw hM 1 b v {m} := by
          rw [hmap_eval, Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hH_meas κ.markovChainKernel.measurable.aemeasurable,
            lintegral_smul_measure, lintegral_dirac, Kernel.markovChainKernel_apply, smul_eq_mul,
            hittingLaw_apply_singleton hM hIrr 1 b v m]
  have hto := ENNReal.toReal_mono (measure_ne_top _ _)
    (hmeas_eq ▸ hittingLaw_apply_singleton hM hIrr 1 a v (k + m) ▸ measure_mono hsub :
      P F * hittingLaw hM 1 b v {m} ≤ hittingLaw hM 1 a v {k + m})
  rwa [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hF_eq,
    ← zeroColMatrix_pow_apply_eq_real hM v k a b] at hto

end TabooAvoidance

section TabooResolvent

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- For `x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`, the taboo resolvent series
`∑ k, x ^ k • (((zeroColMatrix M v).map Complex.ofReal) ^ k)` is summable in `Matrix V V ℂ`. -/
theorem summable_pow_smul_pow_zeroColMatrix {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    Summable (fun k : ℕ ↦ x ^ k • (((zeroColMatrix M v).map Complex.ofReal) ^ k)) := by
  have hx_lt : ‖x‖ < hittingOpenRadius hM hIrr := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  let r : ℝ := max ‖x‖ 1
  have hr_pos : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have hr_lt : r < hittingOpenRadius hM hIrr := max_lt hx_lt (one_lt_hittingOpenRadius hM hIrr)
  refine Pi.summable.mpr fun a ↦ Pi.summable.mpr fun b ↦ ?_
  by_cases hbv : b = v
  · subst hbv
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, map_ofReal_pow_mat, Matrix.map_apply,
      zeroColMatrix_pow_apply_self M b (Nat.pos_of_ne_zero (Finset.notMem_singleton.mp hk)) a,
      Complex.ofReal_zero, mul_zero]
  · obtain ⟨m, hm1, hm_pos⟩ := exists_hittingLaw_one_pos hM hIrr b v
    have hshift : Summable (fun k : ℕ ↦ (hittingLaw hM 1 a v).real {k + m} * r ^ (k + m)) :=
      (summable_nat_add_iff m).mpr
        (summable_hittingLaw_mul_pow_of_lt_hittingOpenRadius hM hIrr 1 a v hr_pos.le hr_lt)
    let c : ℝ := ((hittingLaw hM 1 b v).real {m} * r ^ m)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (mul_pos hm_pos (pow_pos hr_pos m))
    refine (hshift.mul_left c).of_norm_bounded fun k ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, map_ofReal_pow_mat, Matrix.map_apply, norm_mul,
      norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (zeroColMatrix_pow_apply_nonneg hM v k a b)]
    have h1 : ‖x‖ ^ k * (zeroColMatrix M v ^ k) a b ≤ r ^ k * (zeroColMatrix M v ^ k) a b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) k)
        (zeroColMatrix_pow_apply_nonneg hM v k a b)
    have h2 : r ^ k * (zeroColMatrix M v ^ k) a b =
        c * (((zeroColMatrix M v ^ k) a b * (hittingLaw hM 1 b v).real {m}) * r ^ (k + m)) := by
      have hden : (hittingLaw hM 1 b v).real {m} * r ^ m ≠ 0 :=
        (mul_pos hm_pos (pow_pos hr_pos m)).ne'
      dsimp only [c]; rw [pow_add]; field_simp [hden]
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (zeroColMatrix_pow_mul_hittingLaw_le hM hIrr v k hm1 a b) (pow_nonneg hr_pos.le _))
      hc_pos.le))

/-- On `Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`, `1 - x • (zeroColMatrix M v).map
Complex.ofReal` is a unit in `Matrix V V ℂ`. -/
theorem isUnit_one_sub_smul_zeroColMatrix {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    IsUnit (1 - x • (zeroColMatrix M v).map Complex.ofReal) := by
  have hsum : Summable ((x • (zeroColMatrix M v).map Complex.ofReal) ^ ·) := by
    simpa only [smul_pow] using summable_pow_smul_pow_zeroColMatrix hM hIrr v hx
  exact ⟨⟨1 - x • (zeroColMatrix M v).map Complex.ofReal,
    ∑' k : ℕ, (x • (zeroColMatrix M v).map Complex.ofReal) ^ k,
    hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

/-- Every minor determinant `minorDetC M v x` is nonzero on `Metric.ball 0 (hittingOpenRadius hM
hIrr)`. -/
theorem minorDetC_ne_zero_of_mem_hittingOpenRadius {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    minorDetC M v x ≠ 0 := by
  rw [← det_one_sub_smul_zeroColMatrix_complex]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_zeroColMatrix hM hIrr v hx)).ne_zero

/-- Every minor determinant `minorDetC M v x` is nonzero on
`Metric.closedBall 0 (hittingClosedRadius hM hIrr)`. -/
theorem minorDetC_ne_zero_of_mem_hittingClosedRadius {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (v : V) {x : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)) :
    minorDetC M v x ≠ 0 :=
  minorDetC_ne_zero_of_mem_hittingOpenRadius hM hIrr v
    (Metric.closedBall_subset_ball (hittingClosedRadius_lt_hittingOpenRadius hM hIrr) hx)

/-- On `Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`, the taboo Neumann series
`∑' k, x ^ k • (((zeroColMatrix M v).map Complex.ofReal) ^ k)` converges to
`(1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹`. -/
theorem hasSum_inv_one_sub_smul_zeroColMatrix {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    HasSum (fun k : ℕ ↦ x ^ k • (((zeroColMatrix M v).map Complex.ofReal) ^ k))
      (1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹ := by
  have hsum : Summable ((x • (zeroColMatrix M v).map Complex.ofReal) ^ ·) := by
    simpa only [smul_pow] using summable_pow_smul_pow_zeroColMatrix hM hIrr v hx
  rw [Matrix.inv_eq_right_inv hsum.one_sub_mul_tsum_pow]
  simpa only [smul_pow] using hsum.hasSum

end TabooResolvent

/-! ### 2. Taboo representations of `hittingPgf` -/

section TabooPgfRepresentations

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma hittingLaw_one_succ_eq_sum_zeroCol {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u v : V) (k : ℕ) :
    (hittingLaw hM 1 u v).real {k + 1} = ∑ b : V, (zeroColMatrix M v ^ k) u b * M b v := by
  let S : V → Set (ℕ → V) := fun b ↦
    {ω : ℕ → V | (∀ j ∈ Finset.Icc 1 k, ω j ≠ v) ∧ ω k = b} ∩
      (fun ω : ℕ → V ↦ ω (k + 1)) ⁻¹' {v}
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) S :=
    fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.2.symm.trans h₂.1.2)
  have hS_meas : ∀ b : V, MeasurableSet (S b) := fun b ↦
    (Filtration.le _ k _ (measurableSet_piLE_avoiding v k b)).inter
      ((measurableSet_singleton v).preimage (measurable_pi_apply (k + 1)))
  have hunion : {ω : ℕ → V | hittingTimeGe 1 v ω = ((k + 1 : ℕ) : WithTop ℕ)} =
      ⋃ b ∈ (Finset.univ : Finset V), S b := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, true_and, exists_prop, S]
    constructor
    · intro hhit
      have hne_top : hittingAfter (fun n (z : ℕ → V) ↦ z n) {v} 1 ω ≠ ⊤ := by
        rw [← hittingTimeGe_def, hhit]; simp
      have huntop : (hittingAfter (fun n (z : ℕ → V) ↦ z n) {v} 1 ω).untopA = k + 1 := by
        rw [← hittingTimeGe_def, hhit]; rfl
      refine ⟨ω k, ⟨fun j hj ↦ ?_, rfl⟩,
        by simpa [huntop] using hittingAfter_mem_set_of_ne_top hne_top⟩
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      have hlt : (j : WithTop ℕ) < hittingAfter (fun n (z : ℕ → V) ↦ z n) {v} 1 ω := by
        rw [← hittingTimeGe_def, hhit]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hjk)
      exact Set.mem_singleton_iff.not.mp (notMem_of_lt_hittingAfter hlt hj1)
    · rintro ⟨b, ⟨havoid, _⟩, hlast⟩
      have hle : hittingTimeGe 1 v ω ≤ ((k + 1 : ℕ) : WithTop ℕ) := by
        rw [hittingTimeGe_def]
        exact hittingAfter_le_of_mem (Nat.le_add_left 1 k) (Set.mem_singleton_iff.mpr hlast)
      refine le_antisymm hle ?_
      by_contra! hlt
      rw [hittingTimeGe_def, Nat.cast_withTop, hittingAfter_lt_iff] at hlt
      obtain ⟨j, ⟨hj1, hjk⟩, hjv⟩ := hlt
      exact havoid j (Finset.mem_Icc.mpr ⟨hj1, Nat.lt_succ_iff.mp hjk⟩)
        (Set.mem_singleton_iff.mp hjv)
  have hstep : ∀ b : V, markovChainLaw (Measure.dirac u) (transitionKernel hM) (S b) =
      ENNReal.ofReal ((zeroColMatrix M v ^ k) u b * M b v) := fun b ↦ by
    rw [markovChainLaw_avoiding_step hM v k u b v, markovChainLaw_avoiding_eq_ofReal hM v k u b,
      ENNReal.ofReal_mul (zeroColMatrix_pow_apply_nonneg hM v k u b)]
  have hmeas : hittingLaw hM 1 u v {k + 1} =
      ENNReal.ofReal (∑ b : V, (zeroColMatrix M v ^ k) u b * M b v) := by
    rw [hittingLaw_apply_singleton hM hIrr 1 u v (k + 1), hunion,
      measure_biUnion_finset hdisj fun b _ ↦ hS_meas b,
      Finset.sum_congr rfl fun b _ ↦ hstep b,
      ← ENNReal.ofReal_sum_of_nonneg fun b _ ↦
        mul_nonneg (zeroColMatrix_pow_apply_nonneg hM v k u b) (hM.nonneg b v)]
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (Finset.sum_nonneg fun b _ ↦
    mul_nonneg (zeroColMatrix_pow_apply_nonneg hM v k u b) (hM.nonneg b v))]

/-- On `Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`, the first-return PGF satisfies
$\mathsf{G}_{u,v}^{\ge 1}(x) = [(\mathrm{Id}_d - x \mathsf{M}^{\star v})^{-1}
(x \mathsf{M})]_{u,v}$. -/
theorem hittingPgf_one_eq_inv_zeroColMatrix_mul {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    hittingPgf hM 1 u v x =
      ((1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹ * (x • M.map Complex.ofReal)) u v := by
  have hx_lt : ‖x‖ < hittingOpenRadius hM hIrr := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  have hpgf_sum : Summable (fun n : ℕ ↦ (((hittingLaw hM 1 u v).real {n} : ℝ) : ℂ) * x ^ n) := by
    refine (summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr 1 u v).of_norm_bounded fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx_lt.le n) measureReal_nonneg
  have hsplit := hpgf_sum.sum_add_tsum_nat_add 1
  have hinit : (((hittingLaw hM 1 u v).real {0} : ℝ) : ℂ) * x ^ 0 = 0 := by
    rw [measureReal_def, hittingLaw_apply_eq_zero_of_lt hM hIrr zero_lt_one u v,
      ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]
  have hprod_sum : ∀ b : V,
      HasSum (fun k : ℕ ↦ x ^ (k + 1) * (((zeroColMatrix M v ^ k) u b * M b v : ℝ) : ℂ))
        (((1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹) u b *
          (x * ((M b v : ℝ) : ℂ))) := fun b ↦ by
    have hinv : HasSum (fun k : ℕ ↦ x ^ k * (((zeroColMatrix M v ^ k) u b : ℝ) : ℂ))
        (((1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹) u b) := by
      simpa only [Matrix.smul_apply, smul_eq_mul, map_ofReal_pow_mat, Matrix.map_apply] using
        Pi.hasSum.mp (Pi.hasSum.mp (hasSum_inv_one_sub_smul_zeroColMatrix hM hIrr v hx) u) b
    refine (hinv.mul_right (x * ((M b v : ℝ) : ℂ))).congr_fun fun k ↦ ?_
    push_cast; rw [pow_succ]; ring
  rw [hittingPgf_def, Combinatorics.Analytic.complexPgf_def, ← hsplit]
  simp only [Finset.sum_range_one, hinit, zero_add]
  have hshift_eq : (∑' k : ℕ, (((hittingLaw hM 1 u v).real {k + 1} : ℝ) : ℂ) * x ^ (k + 1)) =
      ∑' k : ℕ, ∑ b : V, x ^ (k + 1) * (((zeroColMatrix M v ^ k) u b * M b v : ℝ) : ℂ) := by
    refine tsum_congr fun k ↦ ?_
    rw [hittingLaw_one_succ_eq_sum_zeroCol hM hIrr u v k]
    push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hshift_eq, (hasSum_sum fun b (_ : b ∈ Finset.univ) ↦ hprod_sum b).tsum_eq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.smul_apply, smul_eq_mul]

private lemma hittingPgf_zero_eq_one_of_ne {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {u v : V} (huv : u ≠ v) (x : ℂ) :
    hittingPgf hM 0 u v x = hittingPgf hM 1 u v x := by
  have hae : (fun ω : ℕ → V ↦ hittingTimeGeNat 0 v ω) =ᵐ[
      markovChainLaw (Measure.dirac u) (transitionKernel hM)]
      fun ω : ℕ → V ↦ hittingTimeGeNat 1 v ω := by
    filter_upwards [(transitionKernel hM).ae_eval_zero_eq_self u] with ω hω0
    have hnot : ω 0 ∉ ({v} : Set V) := by rw [hω0, Set.mem_singleton_iff]; exact huv
    rw [hittingTimeGeNat_def, hittingTimeGeNat_def, hittingTimeGe_def, hittingTimeGe_def,
      hittingAfter_zero_eq_one_of_notMem hnot]
  rw [hittingPgf_def, hittingPgf_def, hittingLaw_def, hittingLaw_def, Measure.map_congr hae]

/-- Taboo representation `\label{eq:Giojj}` for $\mathsf{G}_{u,v}^{\ge 0}(x)$ on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem hittingPgf_zero_eq_ite_add {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    hittingPgf hM 0 u v x =
      (if u = v then 1 else 0) +
        (if u = v then 0 else
          ((1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹ *
            (x • M.map Complex.ofReal)) u v) := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte, zero_add]
    rw [hittingPgf_zero_eq_one_of_ne hM huv x,
      hittingPgf_one_eq_inv_zeroColMatrix_mul hM hIrr u v hx]

/-- Decomposition `\label{eq:Giojjj}` relating $\mathsf{G}_{u,v}^{\ge 0}(x)$ and
$\mathsf{G}_{u,v}^{\ge 1}(x)$. -/
theorem hittingPgf_zero_eq_self_sub_add_one {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (u v : V) (x : ℂ) :
    hittingPgf hM 0 u v x =
      (if u = v then 1 - hittingPgf hM 1 v v x else 0) + hittingPgf hM 1 u v x := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte, zero_add]
    exact hittingPgf_zero_eq_one_of_ne hM huv x

/-- Matrix-inverse variant of `\label{eq:Giojjj}` on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem hittingPgf_zero_eq_self_sub_add_inv_zeroColMatrix_mul {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    hittingPgf hM 0 u v x =
      (if u = v then 1 - hittingPgf hM 1 v v x else 0) +
        ((1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹ *
          (x • M.map Complex.ofReal)) u v := by
  rw [hittingPgf_zero_eq_self_sub_add_one hM u v x,
    hittingPgf_one_eq_inv_zeroColMatrix_mul hM hIrr u v hx]

/-- For `1 ≤ t` and `x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`,
$\mathsf{G}_{u,v}^{\ge t}(x) = [(x\mathsf{M})^{t-1} (\mathrm{Id}_d - x\mathsf{M}^{\star v})^{-1}
(x\mathsf{M})]_{u,v}$. -/
theorem hittingPgf_eq_pow_mul_inv_zeroColMatrix {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] {t : ℕ} (ht : 1 ≤ t) (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    hittingPgf hM t u v x =
      (((x • M.map Complex.ofReal) ^ (t - 1)) *
        ((1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹ *
          (x • M.map Complex.ofReal))) u v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  let MC := M.map Complex.ofReal
  let MC_star := (zeroColMatrix M v).map Complex.ofReal
  have h1 : ∀ w : V, hittingPgf hM 1 w v x = ((1 - x • MC_star)⁻¹ * (x • MC)) w v :=
    fun w ↦ hittingPgf_one_eq_inv_zeroColMatrix_mul hM hIrr w v hx
  have h0 : ∀ w : V, hittingPgf hM 0 w v x =
      (if w = v then 1 - ((1 - x • MC_star)⁻¹ * (x • MC)) v v else 0) +
        ((1 - x • MC_star)⁻¹ * (x • MC)) w v := fun w ↦ by
    rw [hittingPgf_zero_eq_self_sub_add_inv_zeroColMatrix_mul hM hIrr w v hx, h1 v]
  have hinv_mul : (1 - x • MC_star) * (1 - x • MC_star)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_zeroColMatrix hM hIrr v hx))
  have hrow_v : ∀ w : V, ((x • MC) * ((1 - x • MC_star)⁻¹ * (x • MC))) w v +
      ((x • MC) w v) * (1 - ((1 - x • MC_star)⁻¹ * (x • MC)) v v) =
      ((1 - x • MC_star)⁻¹ * (x • MC)) w v := fun w ↦ by
    have hdiff : ∀ a b : V, (x • MC) a b - (x • MC_star) a b =
        if b = v then (x • MC) a v else 0 := fun a b ↦ by
      by_cases hbv : b = v <;> [subst hbv; skip] <;> simp [MC, MC_star, *]
    have hmat : ((x • MC - x • MC_star) * ((1 - x • MC_star)⁻¹ * (x • MC))) w v =
        (x • MC) w v * ((1 - x • MC_star)⁻¹ * (x • MC)) v v := by
      rw [Matrix.mul_apply]
      have hterm : ∀ b : V, (x • MC - x • MC_star) w b *
          ((1 - x • MC_star)⁻¹ * (x • MC)) b v =
          if b = v then (x • MC) w v * ((1 - x • MC_star)⁻¹ * (x • MC)) v v else 0 := fun b ↦ by
        rw [Matrix.sub_apply, hdiff w b]
        split_ifs with hbv <;> [subst hbv; skip] <;> ring
      rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_ite_eq' Finset.univ v]; simp
    have hstar : ((x • MC_star) * ((1 - x • MC_star)⁻¹ * (x • MC))) w v =
        ((1 - x • MC_star)⁻¹ * (x • MC)) w v - (x • MC) w v := by
      have hid : (x • MC_star) * (1 - x • MC_star)⁻¹ = (1 - x • MC_star)⁻¹ - 1 := by
        calc (x • MC_star) * (1 - x • MC_star)⁻¹
            = (1 - (1 - x • MC_star)) * (1 - x • MC_star)⁻¹ := by rw [sub_sub_cancel]
          _ = (1 - x • MC_star)⁻¹ - 1 := by rw [sub_mul, Matrix.one_mul, hinv_mul]
      rw [← Matrix.mul_assoc, hid, sub_mul, Matrix.one_mul, Matrix.sub_apply]
    have hmc : ((x • MC) * ((1 - x • MC_star)⁻¹ * (x • MC))) w v =
        ((x • MC - x • MC_star) * ((1 - x • MC_star)⁻¹ * (x • MC))) w v +
          ((x • MC_star) * ((1 - x • MC_star)⁻¹ * (x • MC))) w v := by
      rw [← Matrix.add_apply, ← Matrix.add_mul, sub_add_cancel]
    rw [hmc, hmat, hstar]; ring
  rw [Nat.add_sub_cancel, hittingPgf_shift_eq_hittingOpenRadius hM hIrr (m + 1) u v hx]
  simp_rw [h0]
  have hsum_split : x ^ (m + 1) * ∑ w : V, ((M ^ (m + 1)) u w : ℂ) *
        ((if w = v then 1 - ((1 - x • MC_star)⁻¹ * (x • MC)) v v else 0) +
          ((1 - x • MC_star)⁻¹ * (x • MC)) w v) =
      (((x • MC) ^ m * (x • MC)) * ((1 - x • MC_star)⁻¹ * (x • MC))) u v +
        ((x • MC) ^ m * (x • MC)) u v * (1 - ((1 - x • MC_star)⁻¹ * (x • MC)) v v) := by
    have hpow_eq : ∀ w : V, x ^ (m + 1) * ((M ^ (m + 1)) u w : ℂ) =
        ((x • MC) ^ m * (x • MC)) u w := fun w ↦ by
      rw [← pow_succ, smul_pow, map_ofReal_pow_mat]; simp [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    have hrew : ∀ w : V, x ^ (m + 1) * (((M ^ (m + 1)) u w : ℂ) *
        ((if w = v then 1 - ((1 - x • MC_star)⁻¹ * (x • MC)) v v else 0) +
          ((1 - x • MC_star)⁻¹ * (x • MC)) w v)) =
        ((x • MC) ^ m * (x • MC)) u w * ((1 - x • MC_star)⁻¹ * (x • MC)) w v +
          if w = v then ((x • MC) ^ m * (x • MC)) u v *
            (1 - ((1 - x • MC_star)⁻¹ * (x • MC)) v v) else 0 := fun w ↦ by
      rw [← mul_assoc, hpow_eq w]; split_ifs with hwv <;> [subst hwv; skip] <;> ring
    rw [Finset.sum_congr rfl fun w _ ↦ hrew w, Finset.sum_add_distrib, ← Matrix.mul_apply,
      Finset.sum_ite_eq' Finset.univ v]; simp
  rw [hsum_split, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  linear_combination ((x • MC) ^ m) u w * hrow_v w

/-- Specialization of `hittingPgf_eq_pow_mul_inv_zeroColMatrix` to the closed disc
`Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)`. -/
theorem hittingPgf_eq_pow_mul_inv_zeroColMatrix_hittingClosedRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] {t : ℕ} (ht : 1 ≤ t)
    (u v : V) {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)) :
    hittingPgf hM t u v x =
      (((x • M.map Complex.ofReal) ^ (t - 1)) *
        ((1 - x • (zeroColMatrix M v).map Complex.ofReal)⁻¹ *
          (x • M.map Complex.ofReal))) u v :=
  hittingPgf_eq_pow_mul_inv_zeroColMatrix hM hIrr ht u v
    (Metric.closedBall_subset_ball (hittingClosedRadius_lt_hittingOpenRadius hM hIrr) hx)

end TabooPgfRepresentations

/-! ### 3. Diagonal resolvent, constancy, Jacobi derivative, and Kac's formula -/

section AnalyticAdjugateAux

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma analyticOnNhd_adjugate_one_sub_smul (M : Matrix V V ℝ) (u v : V) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).adjugate u v) Set.univ := by
  have heq : (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).adjugate u v) =
      fun z : ℂ ↦ ∑ σ : Equiv.Perm V, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : V, ((1 - z • M.map Complex.ofReal).updateRow v (Pi.single u 1)) (σ i) i := by
    ext z; rw [Matrix.adjugate_apply, Matrix.det_apply']
  rw [heq]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul ?_
  refine Finset.analyticOnNhd_fun_prod Finset.univ fun i _ ↦ ?_
  by_cases hiv : σ i = v
  · have hentry : (fun z : ℂ ↦
        ((1 - z • M.map Complex.ofReal).updateRow v (Pi.single u 1)) (σ i) i) =
        fun _ : ℂ ↦ (Pi.single u (1 : ℂ) : V → ℂ) i := by
      ext z; rw [hiv, Matrix.updateRow_self]
    rw [hentry]; exact analyticOnNhd_const
  · have hentry : (fun z : ℂ ↦
        ((1 - z • M.map Complex.ofReal).updateRow v (Pi.single u 1)) (σ i) i) =
        fun z : ℂ ↦ ((1 : Matrix V V ℂ) (σ i) i) - z * ((M (σ i) i : ℝ) : ℂ) := by
      ext z; rw [Matrix.updateRow_ne hiv]; simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hentry]
    exact analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const)

private lemma deriv_det_one_sub_smul_eq_trace_adjugate (M : Matrix V V ℝ) (x : ℂ) :
    deriv (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) x =
      ((1 - x • M.map Complex.ofReal).adjugate * (-M.map Complex.ofReal)).trace := by
  let MC := M.map Complex.ofReal
  let A : Matrix V V ℂ := 1 - x • MC
  let L : Matrix V V ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun H ↦ (A.adjugate * H).trace
      map_add' := fun H₁ H₂ ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c H ↦ by simp [Matrix.trace_smul] }
  have hfd := (Matrix.differentiable_det A).hasFDerivAt.congr_fderiv
    (g' := ⟨L, (continuous_const.matrix_mul continuous_id).matrix_trace⟩)
    (ContinuousLinearMap.ext fun H ↦ Matrix.fderiv_det_apply_adjugate A H)
  have hder := (hfd.comp_hasDerivAt_of_eq x
    ((hasDerivAt_const x (1 : Matrix V V ℂ)).sub ((hasDerivAt_id x).smul_const MC))
    (by simp [A])).deriv
  simp only [zero_sub, one_smul] at hder
  exact hder

end AnalyticAdjugateAux

section DiagonalResolventAndDerivatives

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Cleared-denominator `\label{eq:invx}` in terms of `kemenyPoly M` on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem one_sub_hittingPgf_self_mul_minorDetC_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    (1 - hittingPgf hM 1 u u x) * minorDetC M u x =
      (1 - x) * Polynomial.aeval x (kemenyPoly M) := by
  have hk0 := kemenySeries_zero_eq_kemenyPoly_hittingOpenRadius hM hIrr u hx
  have hk1 := kemenySeries_eq_pow_mul_kemenyPoly_hittingOpenRadius hM hIrr 1 u hx
  rw [pow_one] at hk1
  have hdiff : kemenySeries hM 0 u x - kemenySeries hM 1 u x =
      (1 - hittingPgf hM 1 u u x) * minorDetC M u x := by
    rw [kemenySeries_def, kemenySeries_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ v : V,
        hittingPgf hM 0 u v x * minorDetC M v x - hittingPgf hM 1 u v x * minorDetC M v x =
          if u = v then (1 - hittingPgf hM 1 v v x) * minorDetC M v x else 0 := fun v ↦ by
      rw [hittingPgf_zero_eq_self_sub_add_one hM u v x]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_ite_eq Finset.univ u]; simp
  rw [← hdiff, hk0, hk1]; ring

/-- Cleared-denominator `\label{eq:invx}` in terms of `(1 - x • M.map Complex.ofReal).det` on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem one_sub_hittingPgf_self_mul_minorDetC_eq_det {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    (1 - hittingPgf hM 1 u u x) * minorDetC M u x = (1 - x • M.map Complex.ofReal).det := by
  rw [one_sub_hittingPgf_self_mul_minorDetC_eq hM hIrr u hx]
  simpa only [map_mul, map_sub, map_one, Polynomial.aeval_X, detOneSubPoly_aeval] using
    congrArg (Polynomial.aeval x) (one_sub_X_mul_kemenyPoly hM)

/-- Quotient form of `\label{eq:invx}` via `kemenyPoly M` on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem one_sub_hittingPgf_self_eq_div {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    1 - hittingPgf hM 1 u u x =
      (1 - x) * Polynomial.aeval x (kemenyPoly M) / minorDetC M u x :=
  (eq_div_iff (minorDetC_ne_zero_of_mem_hittingOpenRadius hM hIrr u hx)).mpr
    (one_sub_hittingPgf_self_mul_minorDetC_eq hM hIrr u hx)

/-- Quotient form of `\label{eq:invx}` via `(1 - x • M.map Complex.ofReal).det` on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem one_sub_hittingPgf_self_eq_det_div {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    1 - hittingPgf hM 1 u u x = (1 - x • M.map Complex.ofReal).det / minorDetC M u x :=
  (eq_div_iff (minorDetC_ne_zero_of_mem_hittingOpenRadius hM hIrr u hx)).mpr
    (one_sub_hittingPgf_self_mul_minorDetC_eq_det hM hIrr u hx)

/-- Diagonal resolvent form of `\label{eq:invx}` on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)` wherever `(1 - x • M.map Complex.ofReal).det ≠ 0`.
-/
theorem one_sub_hittingPgf_self_eq_inv_diag {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr))
    (hdet : (1 - x • M.map Complex.ofReal).det ≠ 0) :
    1 - hittingPgf hM 1 u u x = (((1 - x • M.map Complex.ofReal)⁻¹) u u)⁻¹ := by
  rw [inv_one_sub_smul_diag_eq_div M u hdet, inv_div,
    one_sub_hittingPgf_self_eq_det_div hM hIrr u hx]

/-- Unguarded specialization of `\label{eq:invx}` on `Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_hittingPgf_self_eq_inv_diag_of_norm_lt_one {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    1 - hittingPgf hM 1 u u x = (((1 - x • M.map Complex.ofReal)⁻¹) u u)⁻¹ := by
  have : Nonempty V := ⟨u⟩
  exact one_sub_hittingPgf_self_eq_inv_diag hM hIrr u
    (Metric.ball_subset_ball (one_lt_hittingOpenRadius hM hIrr).le hx)
    (det_one_sub_smul_ne_zero_of_norm_lt_one hM hx)

/-- Corollary `\label{cor:fqqqf}` (diagonal return PGF) on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)` wherever `(1 - x • M.map Complex.ofReal).det ≠ 0`.
-/
theorem hittingPgf_self_eq_one_sub_inv_diag {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr))
    (hdet : (1 - x • M.map Complex.ofReal).det ≠ 0) :
    hittingPgf hM 1 u u x = 1 - (((1 - x • M.map Complex.ofReal)⁻¹) u u)⁻¹ := by
  rw [← one_sub_hittingPgf_self_eq_inv_diag hM hIrr u hx hdet]; ring

/-- Unguarded specialization of `hittingPgf_self_eq_one_sub_inv_diag` on `Metric.ball (0 : ℂ) 1`. -/
theorem hittingPgf_self_eq_one_sub_inv_diag_of_norm_lt_one {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    hittingPgf hM 1 u u x = 1 - (((1 - x • M.map Complex.ofReal)⁻¹) u u)⁻¹ := by
  have : Nonempty V := ⟨u⟩
  exact hittingPgf_self_eq_one_sub_inv_diag hM hIrr u
    (Metric.ball_subset_ball (one_lt_hittingOpenRadius hM hIrr).le hx)
    (det_one_sub_smul_ne_zero_of_norm_lt_one hM hx)

private lemma hittingPgf_zero_mul_minorDetC_eq_adjugate {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    hittingPgf hM 0 u v x * minorDetC M v x = (1 - x • M.map Complex.ofReal).adjugate u v := by
  have hAnalL : AnalyticOnNhd ℂ (fun z : ℂ ↦ hittingPgf hM 0 u v z * minorDetC M v z)
      (Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :=
    (analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 0 u v).mul
      ((analyticOnNhd_minorDetC M v).mono (Set.subset_univ _))
  have hAnalR : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).adjugate u v)
      (Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :=
    (analyticOnNhd_adjugate_one_sub_smul M u v).mono (Set.subset_univ _)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ),
      hittingPgf hM 0 u v z * minorDetC M v z = (1 - z • M.map Complex.ofReal).adjugate u v := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    have hdet0 := det_one_sub_smul_ne_zero_of_norm_lt_one hM hz
    have hess := hittingPgf_mul_minorDetC_div_det_eq_inv hM hIrr u v hz
    rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.smul_apply,
      smul_eq_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec] at hess
    have hmul : hittingPgf hM 0 u v z * (minorDetC M v z / (1 - z • M.map Complex.ofReal).det) *
          (1 - z • M.map Complex.ofReal).det =
        ((1 - z • M.map Complex.ofReal).det)⁻¹ *
          ((1 - z • M.map Complex.ofReal).adjugate u v) *
          (1 - z • M.map Complex.ofReal).det :=
      congrArg (fun w : ℂ ↦ w * (1 - z • M.map Complex.ofReal).det) hess
    calc hittingPgf hM 0 u v z * minorDetC M v z
        = hittingPgf hM 0 u v z * (minorDetC M v z / (1 - z • M.map Complex.ofReal).det) *
            (1 - z • M.map Complex.ofReal).det := by field_simp [hdet0]
      _ = ((1 - z • M.map Complex.ofReal).det)⁻¹ *
            ((1 - z • M.map Complex.ofReal).adjugate u v) *
            (1 - z • M.map Complex.ofReal).det := hmul
      _ = (1 - z • M.map Complex.ofReal).adjugate u v := by field_simp [hdet0]
  exact hAnalL.eqOn_of_preconnected_of_frequently_eq hAnalR
    (convex_ball (0 : ℂ) (hittingOpenRadius hM hIrr)).isPreconnected
    (Metric.mem_ball_self (zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr)))
    (hev.filter_mono nhdsWithin_le_nhds).frequently hx

/-- Corollary `\label{cor:fqqqf}` (full resolvent entry formula) on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)` wherever `(1 - x • M.map Complex.ofReal).det ≠ 0`.
-/
theorem inv_one_sub_smul_eq_hittingPgf_div {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr))
    (hdet : (1 - x • M.map Complex.ofReal).det ≠ 0) :
    ((1 - x • M.map Complex.ofReal)⁻¹) u v =
      hittingPgf hM 0 u v x / (1 - hittingPgf hM 1 v v x) := by
  have hpi : minorDetC M v x ≠ 0 := minorDetC_ne_zero_of_mem_hittingOpenRadius hM hIrr v hx
  rw [one_sub_hittingPgf_self_eq_det_div hM hIrr v hx,
    Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hdet), Matrix.smul_apply, smul_eq_mul,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec,
    ← hittingPgf_zero_mul_minorDetC_eq_adjugate hM hIrr u v hx]
  field_simp [hdet, hpi]

/-- Unguarded specialization of `inv_one_sub_smul_eq_hittingPgf_div` on `Metric.ball (0 : ℂ) 1`. -/
theorem inv_one_sub_smul_eq_hittingPgf_div_of_norm_lt_one {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    ((1 - x • M.map Complex.ofReal)⁻¹) u v =
      hittingPgf hM 0 u v x / (1 - hittingPgf hM 1 v v x) := by
  have : Nonempty V := ⟨u⟩
  exact inv_one_sub_smul_eq_hittingPgf_div hM hIrr u v
    (Metric.ball_subset_ball (one_lt_hittingOpenRadius hM hIrr).le hx)
    (det_one_sub_smul_ne_zero_of_norm_lt_one hM hx)

end DiagonalResolventAndDerivatives

section ResolventStochasticAndConstancy

private lemma perronRoot_smul_lt_one {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Matrix.perronRoot (x • M) < 1 := by
  classical
  have hsub : (x • M).IsRowSubstochastic :=
    Matrix.isRowSubstochastic_iff.mpr ⟨fun i j ↦ mul_nonneg hx.1 (hM.nonneg i j), fun i ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hM.row_sum i, mul_one]
      exact hx.2.le⟩
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hsub fun i ↦
    ⟨1, Nat.one_pos, ?_⟩
  simp only [pow_one, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hM.row_sum i, mul_one]
  exact hx.2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The resolvent stochastic matrix $N_x = (1 - x)(\mathrm{Id}_d - x\mathsf{M})^{-1}$ from
`\label{MTx}`. -/
noncomputable def resolventStochasticMatrix (M : Matrix V V ℝ) (x : ℝ) : Matrix V V ℝ :=
  (1 - x) • (1 - x • M)⁻¹

/-- Unfolding formula for `resolventStochasticMatrix`. -/
theorem resolventStochasticMatrix_def (M : Matrix V V ℝ) (x : ℝ) :
    resolventStochasticMatrix M x = (1 - x) • (1 - x • M)⁻¹ := rfl

@[simp, grind =]
theorem resolventStochasticMatrix_apply (M : Matrix V V ℝ) (x : ℝ) (u v : V) :
    resolventStochasticMatrix M x u v = (1 - x) * ((1 - x • M)⁻¹) u v := rfl

/-- For a row-stochastic matrix `M` and `x ∈ [0, 1)`, the geometric series
`∑' k, ((1 - x) * x ^ k) • M ^ k` converges to `resolventStochasticMatrix M x`. -/
theorem hasSum_resolventStochasticMatrix {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ ((1 - x) * x ^ k) • M ^ k) (resolventStochasticMatrix M x) := by
  have hsmul := (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_smul_lt_one hM hx)).const_smul (1 - x)
  rw [← resolventStochasticMatrix_def] at hsmul
  exact hsmul.congr_fun fun k ↦ by rw [smul_pow, smul_smul]

/-- For a row-stochastic matrix `M` and `x ∈ [0, 1)`, `resolventStochasticMatrix M x` is
row-stochastic. -/
theorem isStochasticMatrix_resolventStochasticMatrix {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsStochasticMatrix (resolventStochasticMatrix M x) := by
  rw [isStochasticMatrix_iff]
  have hper := perronRoot_smul_lt_one hM hx
  have hsum := hasSum_resolventStochasticMatrix hM hx
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hentry : HasSum (fun k : ℕ ↦ ((1 - x) * x ^ k) * (M ^ k) i j)
        (resolventStochasticMatrix M x i j) := by
      simpa only [Matrix.smul_apply, smul_eq_mul] using Pi.hasSum.mp (Pi.hasSum.mp hsum i) j
    rw [← hentry.tsum_eq]
    exact tsum_nonneg fun k ↦ mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hx.2.le) (pow_nonneg hx.1 k))
      ((isStochasticMatrix_pow hM k).nonneg i j)
  · have hinv_mul := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_one_sub_of_perronRoot_lt_one hper))
    have hmulVec : ((1 : Matrix V V ℝ) - x • M) *ᵥ (1 : V → ℝ) = (1 - x) • (1 : V → ℝ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      ext j; simp [Matrix.mulVec, dotProduct, hM.row_sum j]
    have hres_mulVec : resolventStochasticMatrix M x *ᵥ (1 : V → ℝ) = (1 : V → ℝ) := by
      rw [resolventStochasticMatrix_def, Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← hmulVec,
        Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun hres_mulVec i

/-- For an irreducible row-stochastic matrix `M` and `x ∈ (0, 1)`, every entry of
`resolventStochasticMatrix M x` is strictly positive. -/
theorem resolventStochasticMatrix_pos {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (u v : V) :
    0 < resolventStochasticMatrix M x u v := by
  have hsum : HasSum (fun k : ℕ ↦ ((1 - x) * x ^ k) * (M ^ k) u v)
      (resolventStochasticMatrix M x u v) := by
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      Pi.hasSum.mp (Pi.hasSum.mp (hasSum_resolventStochasticMatrix hM ⟨hx.1.le, hx.2⟩) u) v
  obtain ⟨k, _, hk⟩ := hIrr.hasAccess u v
  rw [← hsum.tsum_eq]
  exact lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.mpr hx.2) (pow_pos hx.1 k)) hk)
    (hsum.summable.le_tsum k fun n _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) (pow_nonneg hx.1.le n))
        ((isStochasticMatrix_pow hM n).nonneg u v))

/-- For an irreducible row-stochastic matrix `M` and `x ∈ (0, 1)`,
`resolventStochasticMatrix M x` is irreducible. -/
theorem isIrreducible_resolventStochasticMatrix {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (resolventStochasticMatrix M x).IsIrreducible :=
  (Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos
    (isStochasticMatrix_resolventStochasticMatrix hM ⟨hx.1.le, hx.2⟩).nonneg).mpr
    ⟨fun i j ↦ Relation.ReflTransGen.single (resolventStochasticMatrix_pos hM hIrr hx i j),
      fun i ↦ ⟨i, resolventStochasticMatrix_pos hM hIrr hx i i⟩⟩

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Corollary `\label{cor:constancy}` on `Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)` wherever
`(1 - x • M.map Complex.ofReal).det ≠ 0`. -/
theorem sum_hittingPgf_div_one_sub_hittingPgf_self_eq_inv_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr))
    (hdet : (1 - x • M.map Complex.ofReal).det ≠ 0) :
    ∑ v : V, hittingPgf hM 0 u v x / (1 - hittingPgf hM 1 v v x) = (1 - x)⁻¹ := by
  rw [Finset.sum_congr rfl fun v _ ↦ (inv_one_sub_smul_eq_hittingPgf_div hM hIrr u v hx hdet).symm]
  have hmulVec : (1 - x • M.map Complex.ofReal) *ᵥ (1 : V → ℂ) = (1 - x) • (1 : V → ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, mul_one]
    rw [← Complex.ofReal_sum, hM.row_sum i, Complex.ofReal_one, mul_one]
  have hinvVec : (1 - x • M.map Complex.ofReal)⁻¹ *ᵥ ((1 - x) • (1 : V → ℂ)) = (1 : V → ℂ) := by
    rw [← hmulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hu := congrFun hinvVec u
  rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hu
  exact eq_inv_of_mul_eq_one_right (by simpa only [Pi.one_apply, mul_one] using hu)

/-- Corollary `\label{cor:constancy}`: for all `u : V` and `x ∈ Metric.ball (0 : ℂ) 1`,
`∑ v : V, hittingPgf hM 0 u v x / (1 - hittingPgf hM 1 v v x) = (1 - x)⁻¹`. -/
theorem sum_hittingPgf_div_one_sub_hittingPgf_self_eq_inv {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    ∑ v : V, hittingPgf hM 0 u v x / (1 - hittingPgf hM 1 v v x) = (1 - x)⁻¹ := by
  have : Nonempty V := ⟨u⟩
  exact sum_hittingPgf_div_one_sub_hittingPgf_self_eq_inv_hittingOpenRadius hM hIrr u
    (Metric.ball_subset_ball (one_lt_hittingOpenRadius hM hIrr).le hx)
    (det_one_sub_smul_ne_zero_of_norm_lt_one hM hx)

end ResolventStochasticAndConstancy

section DeterminantDerivativeAndKac

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Cleared-denominator Jacobi derivative identity on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem mul_deriv_det_one_sub_smul_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    x * deriv (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) x =
      - ∑ v : V, hittingPgf hM 1 v v x * minorDetC M v x := by
  let MC := M.map Complex.ofReal
  let A : Matrix V V ℂ := 1 - x • MC
  have hmul : A.adjugate * (x • (-MC)) = A.det • (1 : Matrix V V ℂ) - A.adjugate := by
    rw [show x • (-MC) = A - 1 by simp only [A, smul_neg, sub_sub_cancel_left],
      mul_sub, Matrix.mul_one, Matrix.adjugate_mul]
  have htr : x * (A.adjugate * (-MC)).trace = (A.adjugate * (x • (-MC))).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [deriv_det_one_sub_smul_eq_trace_adjugate, htr, hmul, Matrix.trace_sub, Matrix.trace,
    Matrix.trace]
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
    Matrix.diag_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change A.det - (1 - x • M.map Complex.ofReal).adjugate v v = _
  rw [adjugate_one_sub_smul_diag_complex M x v]
  dsimp only [A, MC]
  rw [← one_sub_hittingPgf_self_mul_minorDetC_eq_det hM hIrr v hx]
  ring

/-- Guarded Jacobi derivative identity `\label{cor:der:det}` on
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) \ {0}`. -/
theorem deriv_det_one_sub_smul_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) (hx0 : x ≠ 0) :
    deriv (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) x =
      -(1 / x) * ∑ v : V, hittingPgf hM 1 v v x * minorDetC M v x := by
  have h := mul_deriv_det_one_sub_smul_eq hM hIrr hx
  apply mul_left_cancel₀ hx0
  rw [h]; field_simp [hx0]

/-- Kac's return-time identity `\label{cor:hsg}`: `stationaryDetProb M v = (meanHittingTimeReal hM 1
v v)⁻¹`, proved by differentiating `\label{eq:invx}` at `x = 1` and comparing with
`\label{cor:der:det}`. -/
theorem stationaryDetProb_eq_inv_meanHittingTimeReal {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (v : V) :
    stationaryDetProb M v = (meanHittingTimeReal hM 1 v v)⁻¹ := by
  have : Nonempty V := ⟨v⟩
  have hR1 : 1 < hittingOpenRadius hM hIrr := one_lt_hittingOpenRadius hM hIrr
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    simpa [Metric.mem_ball, dist_zero_right] using hR1
  have hminor1 : ∀ u : V, minorDetC M u 1 = (stationaryDetMeasure M u : ℂ) := fun u ↦ by
    rw [stationaryDetMeasure_def, minorDet_ofReal, Complex.ofReal_one]
  have hder1 : deriv (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) 1 =
      -(detPartitionSum M : ℂ) := by
    have h := mul_deriv_det_one_sub_smul_eq hM hIrr h1_mem
    rw [one_mul] at h
    rw [h, detPartitionSum_def, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hittingPgf_one, one_mul, hminor1 u]
  have hpgf_an : AnalyticAt ℂ (hittingPgf hM 1 v v) 1 :=
    analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 1 v v 1 h1_mem
  have hev : (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) =ᶠ[𝓝 (1 : ℂ)]
      fun z : ℂ ↦ (1 - hittingPgf hM 1 v v z) * minorDetC M v z := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (sub_pos.mpr hR1)] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    refine (one_sub_hittingPgf_self_mul_minorDetC_eq_det hM hIrr v ?_).symm
    rw [Metric.mem_ball, dist_zero_right]
    linarith [show ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ by simpa using norm_add_le (z - 1) 1,
      norm_one (α := ℂ)]
  have hprod_der := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub
    hpgf_an.differentiableAt.hasDerivAt).mul (differentiable_minorDetC M v 1).hasDerivAt
  have hder2 : deriv (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) 1 =
      -(deriv (hittingPgf hM 1 v v) 1) * (stationaryDetMeasure M v : ℂ) := by
    have hd := hprod_der.deriv
    change deriv (fun z : ℂ ↦ (1 - hittingPgf hM 1 v v z) * minorDetC M v z) 1 =
      (0 - deriv (hittingPgf hM 1 v v) 1) * minorDetC M v 1 +
        (1 - hittingPgf hM 1 v v 1) * deriv (minorDetC M v) 1 at hd
    rw [hev.deriv_eq, hd, zero_sub, hittingPgf_one, sub_self, zero_mul, add_zero, hminor1 v]
  have hpgf_d1 : deriv (hittingPgf hM 1 v v) 1 = (meanHittingTimeReal hM 1 v v : ℂ) := by
    have hfun : Combinatorics.Analytic.complexPgf (hittingLaw hM 1 v v) = hittingPgf hM 1 v v :=
      (funext (hittingPgf_def hM 1 v v)).symm
    have hc := Combinatorics.Analytic.deriv_complexPgf_one (μ := hittingLaw hM 1 v v)
      (hfun ▸ hpgf_an)
    exact Complex.ext (by rw [Complex.ofReal_re, meanHittingTimeReal_def, hc.2.1, hfun])
      (by rw [Complex.ofReal_im, ← hfun, hc.2.2])
  have hreal : detPartitionSum M = meanHittingTimeReal hM 1 v v * stationaryDetMeasure M v := by
    have heqC : (detPartitionSum M : ℂ) =
        ((meanHittingTimeReal hM 1 v v * stationaryDetMeasure M v : ℝ) : ℂ) := by
      push_cast
      have hneg : -(detPartitionSum M : ℂ) =
          -(meanHittingTimeReal hM 1 v v : ℂ) * (stationaryDetMeasure M v : ℂ) := by
        rw [← hder1, hder2, hpgf_d1]
      linear_combination -hneg
    exact Complex.ofReal_inj.mp heqC
  have hpi : stationaryDetMeasure M v ≠ 0 := (stationaryDetMeasure_pos hM hIrr v).ne'
  have hZ : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
  rw [stationaryDetProb_def, hreal]; field_simp [hpi, hZ]

end DeterminantDerivativeAndKac

/-! ### 4. Tilted kernels and `x`-deformed Kemeny constancy -/

section TiltedMatrix

/-- The rank-one column-`v` all-ones matrix $C(v)$ having `1` in column `v` and `0` elsewhere. -/
def colOnesMatrix {V : Type*} [DecidableEq V] (v : V) : Matrix V V ℝ :=
  Matrix.of fun _ j ↦ if j = v then 1 else 0

/-- Unfolding formula for `colOnesMatrix`. -/
theorem colOnesMatrix_def {V : Type*} [DecidableEq V] (v : V) :
    colOnesMatrix v = Matrix.of fun _ j ↦ if j = v then 1 else 0 := rfl

@[simp, grind =]
theorem colOnesMatrix_apply {V : Type*} [DecidableEq V] (v i j : V) :
    colOnesMatrix v i j = if j = v then 1 else 0 := rfl

/-- The tilted Markov matrix $\widetilde{\mathsf{M}}(v, x) = x \mathsf{M} + (1 - x) C(v)$. -/
def tiltedMatrix {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (v : V) (x : ℝ) :
    Matrix V V ℝ :=
  x • M + (1 - x) • colOnesMatrix v

/-- Unfolding formula for `tiltedMatrix`. -/
theorem tiltedMatrix_def {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (v : V) (x : ℝ) :
    tiltedMatrix M v x = x • M + (1 - x) • colOnesMatrix v := rfl

@[simp, grind =]
theorem tiltedMatrix_apply {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (v : V) (x : ℝ)
    (i j : V) :
    tiltedMatrix M v x i j = x * M i j + (1 - x) * (if j = v then 1 else 0) := rfl

/-- For `x ∈ [0, 1]`, `tiltedMatrix M v x` is row-stochastic. -/
theorem isStochasticMatrix_tiltedMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (v : V) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (tiltedMatrix M v x) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [tiltedMatrix_apply]
    refine add_nonneg (mul_nonneg hx.1 (hM.nonneg i j)) (mul_nonneg (sub_nonneg.mpr hx.2) ?_)
    split_ifs <;> norm_num
  · simp only [tiltedMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hM.row_sum i,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- For irreducible `M` and `x ∈ (0, 1)`, `tiltedMatrix M v x` is irreducible. -/
theorem isIrreducible_tiltedMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (v : V) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (tiltedMatrix M v x).IsIrreducible := by
  have hsto := isStochasticMatrix_tiltedMatrix hM v ⟨hx.1.le, hx.2.le⟩
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hsto.nonneg]
  have hmono : ∀ a b : V, M.supportDigraph.Adj a b →
      (tiltedMatrix M v x).supportDigraph.Adj a b := fun a b hab ↦ by
    change 0 < M a b at hab; change 0 < tiltedMatrix M v x a b
    rw [tiltedMatrix_apply]
    refine add_pos_of_pos_of_nonneg (mul_pos hx.1 hab) (mul_nonneg (sub_nonneg.mpr hx.2.le) ?_)
    split_ifs <;> norm_num
  refine ⟨fun i j ↦ ?_, fun i ↦ ⟨v, ?_⟩⟩
  · induction hIrr.isStronglyConnected_supportDigraph i j with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (hmono _ _ hbc)
  · rw [tiltedMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hx.1.le (hM.nonneg i v)) (sub_pos.mpr hx.2)

/-- Deleting row and column `v` from `tiltedMatrix M v x` leaves `x • submatrixErase M v`. -/
theorem submatrixErase_tiltedMatrix_self {V : Type*} [DecidableEq V] (M : Matrix V V ℝ)
    (v : V) (x : ℝ) :
    submatrixErase (tiltedMatrix M v x) v = x • submatrixErase M v := by
  ext i j; simp [j.2]

/-- Proposition `\label{pro:qdt}`(i) via `tiltedMatrix`: for `x ∈ (0, 1)`,
`stationaryDetMeasure (tiltedMatrix M v x) v = minorDet M v x` and `0 < minorDet M v x`. -/
theorem minorDet_pos_of_mem_Ioo_via_tiltedMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (v : V) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    stationaryDetMeasure (tiltedMatrix M v x) v = minorDet M v x ∧ 0 < minorDet M v x := by
  have heq : stationaryDetMeasure (tiltedMatrix M v x) v = minorDet M v x := by
    rw [stationaryDetMeasure_def, minorDet_def, minorDet_def, one_smul,
      submatrixErase_tiltedMatrix_self]
  exact ⟨heq, heq ▸ stationaryDetMeasure_pos
    (isStochasticMatrix_tiltedMatrix hM v ⟨hx.1.le, hx.2.le⟩)
    (isIrreducible_tiltedMatrix hM hIrr v hx) v⟩

/-- The normalized probability distribution $\mu_x(v) = \pi_v(x) / \sum_{u \in V} \pi_u(x)$ from
Proposition `\label{pro:qdt}`. -/
noncomputable def tiltedDetProb {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (x : ℝ) (v : V) : ℝ :=
  minorDet M v x / ∑ u : V, minorDet M u x

/-- Unfolding formula for `tiltedDetProb`. -/
theorem tiltedDetProb_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (x : ℝ)
    (v : V) : tiltedDetProb M x v = minorDet M v x / ∑ u : V, minorDet M u x := rfl

@[simp, grind =]
theorem tiltedDetProb_apply {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (x : ℝ)
    (v : V) : tiltedDetProb M x v = minorDet M v x / ∑ u : V, minorDet M u x := rfl

/-- For an irreducible row-stochastic matrix `M` and `x ∈ [0, 1]`, `tiltedDetProb M x` is a
probability distribution on `V` (`\label{pro:qdt}`(i)). -/
theorem isProbDist_tiltedDetProb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (tiltedDetProb M x) := by
  have hsum_pos : 0 < ∑ u : V, minorDet M u x :=
    Finset.sum_pos (fun u _ ↦ minorDet_pos_of_mem_Icc hM hIrr x hx u) Finset.univ_nonempty
  refine isProbDist_iff.mpr ⟨fun v ↦ div_nonneg
      (minorDet_pos_of_mem_Icc hM hIrr x hx v).le hsum_pos.le, ?_⟩
  simp_rw [tiltedDetProb_apply, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

private noncomputable def powHittingProdFun {V : Type*} (x : ℝ) (t : ℕ) (p : (ℕ → V) × V) : ℝ :=
  x ^ hittingTimeGeNat t p.2 p.1

private lemma powHittingProdFun_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (x : ℝ) (t : ℕ)
    (p : (ℕ → V) × V) :
    powHittingProdFun x t p =
      ∑ v : V, x ^ hittingTimeGeNat t v p.1 * (if p.2 = v then (1 : ℝ) else 0) := by
  rw [powHittingProdFun, Finset.sum_eq_single p.2]
  · simp
  · intro v _ hv; simp [hv.symm]
  · intro hmem; exact absurd (Finset.mem_univ p.2) hmem

end TiltedMatrix

section TiltedConstancy

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Weighted PGF constancy (`\label{pro:qdt}`(ii)): for `x ∈ [0, 1]` and `t : ℕ`,
`∑ v, G_{u,v}^{≥ t}(x) * μ_x(v)` is independent of the starting state `u`. -/
theorem sum_hittingPgf_mul_tiltedDetProb_eq_const {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u w : V) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ v : V, hittingPgf hM t u v (x : ℂ) * (tiltedDetProb M x v : ℂ) =
      ∑ v : V, hittingPgf hM t w v (x : ℂ) * (tiltedDetProb M x v : ℂ) := by
  have : Nonempty V := ⟨u⟩
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2.trans_lt (one_lt_hittingOpenRadius hM hIrr)
  have hval : ∀ s : V, ∑ v : V, hittingPgf hM t s v (x : ℂ) * (tiltedDetProb M x v : ℂ) =
      ((x : ℂ) ^ t * Polynomial.aeval (x : ℂ) (kemenyPoly M)) /
        ((∑ q : V, minorDet M q x : ℝ) : ℂ) := fun s ↦ by
    have hrew : ∀ v : V, hittingPgf hM t s v (x : ℂ) * (tiltedDetProb M x v : ℂ) =
        (hittingPgf hM t s v (x : ℂ) * minorDetC M v (x : ℂ)) /
          ((∑ q : V, minorDet M q x : ℝ) : ℂ) := fun v ↦ by
      rw [tiltedDetProb_apply, Complex.ofReal_div, minorDet_ofReal]; ring
    rw [Finset.sum_congr rfl fun v _ ↦ hrew v, ← Finset.sum_div, ← kemenySeries_def,
      kemenySeries_eq_pow_mul_kemenyPoly_hittingOpenRadius hM hIrr t s hx_ball]
  rw [hval u, hval w]

private lemma integrable_powHitting_chain {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u v : V) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun w : ℕ → V ↦ x ^ hittingTimeGeNat t v w)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) := by
  refine Integrable.of_bound
    ((measurable_of_countable _).comp (measurable_hittingTimeGeNat t v)).aestronglyMeasurable
    1 (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_one₀ hx.1 hx.2

private lemma integrable_powHitting_term_prod {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun p : (ℕ → V) × V ↦
        x ^ hittingTimeGeNat t v p.1 * (if p.2 = v then (1 : ℝ) else 0))
      ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
        (isProbDist_tiltedDetProb hM hIrr hx).toPMF.toMeasure) :=
  (integrable_powHitting_chain hM t u v hx).mul_prod
    (Integrable.of_bound (Measurable.ite (measurableSet_singleton v)
      measurable_const measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        split_ifs <;> norm_num))

private lemma integral_powHittingProd_eq_sum {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((∫ p : (ℕ → V) × V, x ^ hittingTimeGeNat t p.2 p.1
        ∂((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
          (isProbDist_tiltedDetProb hM hIrr hx).toPMF.toMeasure) : ℝ) : ℂ) =
      ∑ v : V, hittingPgf hM t u v (x : ℂ) * (tiltedDetProb M x v : ℂ) := by
  let μC := markovChainLaw (Measure.dirac u) (transitionKernel hM)
  let μX := (isProbDist_tiltedDetProb hM hIrr hx).toPMF.toMeasure
  have hx_lt : ‖(x : ℂ)‖ < hittingOpenRadius hM hIrr := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2.trans_lt (one_lt_hittingOpenRadius hM hIrr)
  have hprod_eq : ∫ p : (ℕ → V) × V, x ^ hittingTimeGeNat t p.2 p.1 ∂(μC.prod μX) =
      ∑ v : V, (∫ w : ℕ → V, x ^ hittingTimeGeNat t v w ∂μC) * tiltedDetProb M x v := by
    change ∫ p, powHittingProdFun x t p ∂(μC.prod μX) = _
    rw [show powHittingProdFun (V := V) x t = fun p : (ℕ → V) × V ↦
          ∑ v : V, x ^ hittingTimeGeNat t v p.1 * (if p.2 = v then (1 : ℝ) else 0) from
        funext (powHittingProdFun_eq_sum x t),
      integral_finsetSum Finset.univ fun v _ ↦ integrable_powHitting_term_prod hM hIrr t u v hx]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_prod_mul (f := fun w : ℕ → V ↦ x ^ hittingTimeGeNat t v w)
      (g := fun y : V ↦ if y = v then (1 : ℝ) else 0)]
    congr 1
    rw [show (fun y : V ↦ if y = v then (1 : ℝ) else 0) = ({v} : Set V).indicator 1 by
        ext y; simp [Set.indicator_apply],
      integral_indicator_one (measurableSet_singleton v), measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]
    exact (isProbDist_tiltedDetProb hM hIrr hx).toReal_toPMF_apply v
  rw [hprod_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Complex.ofReal_mul]; congr 1
  have hcomm := Complex.ofRealCLM.integral_comp_comm (integrable_powHitting_chain hM t u v hx)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow] at hcomm
  rw [← hcomm, ← hittingPgf_eq_integral_hittingOpenRadius hM hIrr t u v hx_lt]

/-- Proposition `\label{pro:qdt}`(ii) across arbitrary realizations: for `x ∈ [0, 1]`, `t : ℕ`,
and any two independent realizations `(C₁, X₁)` on `(Ω₁, P₁)` started at `u` and `(C₂, X₂)` on
`(Ω₂, P₂)` started at `w`, with `Xᵢ` distributed according to `tiltedDetProb M x`,
`∫ ω, x ^ ((hittingAfter C₁ {X₁ ω} t ω).untopD 0 : ℕ) ∂P₁ =
∫ ω, x ^ ((hittingAfter C₂ {X₂ ω} t ω).untopD 0 : ℕ) ∂P₂`. -/
theorem integral_pow_hittingAfter_indep_tiltedDetProb_eq_const {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u w : V)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {C₁ : ℕ → Ω₁ → V} {X₁ : Ω₁ → V} {C₂ : ℕ → Ω₂ → V} {X₂ : Ω₂ → V}
    (hC₁ : HasLaw (fun ω n ↦ C₁ n ω)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) P₁)
    (hX₁ : HasLaw X₁ (isProbDist_tiltedDetProb hM hIrr hx).toPMF.toMeasure P₁)
    (hInd₁ : IndepFun (fun ω n ↦ C₁ n ω) X₁ P₁)
    (hC₂ : HasLaw (fun ω n ↦ C₂ n ω)
      (markovChainLaw (Measure.dirac w) (transitionKernel hM)) P₂)
    (hX₂ : HasLaw X₂ (isProbDist_tiltedDetProb hM hIrr hx).toPMF.toMeasure P₂)
    (hInd₂ : IndepFun (fun ω n ↦ C₂ n ω) X₂ P₂) :
    ∫ ω, x ^ ((hittingAfter C₁ {X₁ ω} t ω).untopD 0 : ℕ) ∂P₁ =
      ∫ ω, x ^ ((hittingAfter C₂ {X₂ ω} t ω).untopD 0 : ℕ) ∂P₂ := by
  have hmeas : Measurable (powHittingProdFun (V := V) x t) := by
    rw [show powHittingProdFun (V := V) x t = fun p : (ℕ → V) × V ↦
        ∑ v : V, x ^ hittingTimeGeNat t v p.1 * (if p.2 = v then (1 : ℝ) else 0) from
      funext (powHittingProdFun_eq_sum x t)]
    exact Finset.measurable_sum Finset.univ fun v _ ↦
      ((measurable_of_countable _).comp
          ((measurable_hittingTimeGeNat t v).comp measurable_fst)).mul
        (Measurable.ite ((measurableSet_singleton v).preimage measurable_snd)
          measurable_const measurable_const)
  have hcomp₁ : (fun ω ↦ x ^ ((hittingAfter C₁ {X₁ ω} t ω).untopD 0 : ℕ)) =
      powHittingProdFun x t ∘ fun ω ↦ ((fun n ↦ C₁ n ω), X₁ ω) := rfl
  have hcomp₂ : (fun ω ↦ x ^ ((hittingAfter C₂ {X₂ ω} t ω).untopD 0 : ℕ)) =
      powHittingProdFun x t ∘ fun ω ↦ ((fun n ↦ C₂ n ω), X₂ ω) := rfl
  rw [hcomp₁, hcomp₂,
    ((indepFun_iff_hasLaw_prodMk_prod hC₁ hX₁).mp hInd₁).integral_comp hmeas.aestronglyMeasurable,
    ((indepFun_iff_hasLaw_prodMk_prod hC₂ hX₂).mp hInd₂).integral_comp hmeas.aestronglyMeasurable]
  apply Complex.ofReal_inj.mp
  change ((∫ p, powHittingProdFun x t p ∂_ : ℝ) : ℂ) =
    ((∫ p, powHittingProdFun x t p ∂_ : ℝ) : ℂ)
  rw [show powHittingProdFun (V := V) x t = fun p : (ℕ → V) × V ↦ x ^ hittingTimeGeNat t p.2 p.1
      from rfl,
    integral_powHittingProd_eq_sum hM hIrr t u hx,
    integral_powHittingProd_eq_sum hM hIrr t w hx]
  exact sum_hittingPgf_mul_tiltedDetProb_eq_const hM hIrr t u w hx

end TiltedConstancy

end Papers.arxiv_2510_26207
