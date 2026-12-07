module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Papers.arxiv_2502_08604.LaxPair
public import Papers.arxiv_2502_08604.ScatteringConditions
public import Papers.arxiv_2502_08604.SystematicScattering
public import Papers.arxiv_2502_08604.SobolevBridges
public import Papers.arxiv_2502_08604.SobolevScattering
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Order.Filter.AtTopBot.Basic

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identity Scattering Map and Exact Asymptotic State Formulas

Formalization under standard Lean axioms of the scattering-map identity theorem
(`thm:scatteringTrivial` and Section 4.2 of `Final.tex`) for Gaspard Ohlmann, "Scattering of
Rational Solutions to the Half-Wave Maps Equation" (`arXiv:2502.08604`):
1. Explicit asymptotic $2 \times 2$ spin formula `asymptoticSpinMat` (with the verified `+` sign).
2. Characteristic-polynomial eigenvalue permutation `perm_speeds_of_diag` along any nontrivial
   filter with $|t| \to \infty$.
3. Unified row-scaling Schur resolvent limit `rowScaling_resolvent_limit` for lower-half-plane
   probes $z = v_k t + w$ ($w \in \mathbb{C}^-$, $\|G_{kk}\| + 1 < \|w\|$), avoiding any
   $G_{kk} = 0$ case split.
4. Two-probe identification `match_asymptotics_of_probe` yielding $a_k^\pm = (P^{-1} X(0) P)_{kk}$
   and $R_k^\pm = \mathrm{asymptoticSpinMat}(P, k)$.
5. Main theorems `theorem_scatteringMap_identity` and `theorem_scatteringTrivial` establishing
   two-sided ($t \to \pm\infty$) $H^r(\mathbb{R})$ and $\dot{H}^r(\mathbb{R})$ scattering to the
   same asymptotic soliton profile for all $r \ge 0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate NNReal Topology BesselPotentialSpace
open Finset Filter

variable {N : ℕ}

/-! ### 1. Asymptotic Spin Formula and Algebraic Helpers -/

/-- Explicit asymptotic $2 \times 2$ matrix spin $R_k$ associated with a diagonalization
$L(0) = P\,\mathrm{diag}(v)\,P^{-1}$ of the Matsuno–Ohlmann Lax matrix. -/
def asymptoticSpinMat {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) (P : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (stackIdT N)ᵀ * blockDiagE hsol 0 * blockDiagH N * doubledMatrix P * blockProj k *
    (doubledMatrix P)⁻¹ * blockDiagF hsol 0 * stackIdT N

/-- Definitional expansion of `asymptoticSpinMat`. -/
theorem asymptoticSpinMat_def {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    (P : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    asymptoticSpinMat hsol P k =
      (stackIdT N)ᵀ * blockDiagE hsol 0 * blockDiagH N * doubledMatrix P * blockProj k *
        (doubledMatrix P)⁻¹ * blockDiagF hsol 0 * stackIdT N := by rfl

/-- Compact half-spin sandwich reduction of `asymptoticSpinMat`. -/
theorem asymptoticSpinMat_eq {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    (P : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    asymptoticSpinMat hsol P k =
      halfSpinMatE hsol 0 * (P * singleUnit k * P⁻¹) * halfSpinMatXi hsol 0 := by
  rw [asymptoticSpinMat_def, doubled_asymptotic_spin_eq]

private lemma inv_conj_unit {M U : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnit U) (hM : IsUnit M) :
    (U * M * U⁻¹)⁻¹ = U * M⁻¹ * U⁻¹ := by
  have hUd := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hMd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U⁻¹ U, Matrix.nonsing_inv_mul _ hUd,
    Matrix.one_mul, ← Matrix.mul_assoc M M⁻¹, Matrix.mul_nonsing_inv _ hMd, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hUd]

private lemma real_diag_of_hasNonSingularSpectrum {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    (hspec : HasNonSingularSpectrum hsol) :
    ∃ (v : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℂ),
      IsUnit P ∧ Function.Injective v ∧
      laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹ := by
  obtain ⟨vC, P, hP, hvC, hL⟩ := (hasNonSingularSpectrum_def hsol).mp hspec
  have hre : ∀ j, ((vC j).re : ℂ) = vC j := fun j ↦
    Complex.ext rfl (nonSingularSpectrum_eigenvalues_real hsol hP hL j).symm
  refine ⟨fun j ↦ (vC j).re, P, hP, fun j k h ↦
    hvC ((hre j).symm.trans ((congr_arg Complex.ofReal h).trans (hre k))), ?_⟩
  simpa only [hre] using hL

private lemma two_le_of_ne {j k : Fin N} (hjk : j ≠ k) : 2 ≤ N := by
  have := j.isLt; have := k.isLt; have : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h); omega

private lemma tendsto_inv_real_complex {l : Filter ℝ} (hl : Tendsto (fun t ↦ |t|) l atTop) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| (tendsto_inv_atTop_zero.comp hl).congr fun t ↦ by
    simp only [Function.comp_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs]

private lemma tendsto_finset_sum' {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (u : Finset ι) {l : Filter ℝ} {f : ι → ℝ → M} {a : ι → M}
    (hf : ∀ i ∈ u, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ u, f i t) l (𝓝 (∑ i ∈ u, a i)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x u hx ih =>
    simpa only [sum_insert hx] using
      (hf x (mem_insert_self x u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_finset_prod' {ι : Type*} (u : Finset ι) {l : Filter ℝ}
    {f : ι → ℝ → ℂ} {a : ι → ℂ} (hf : ∀ i ∈ u, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∏ i ∈ u, f i t) l (𝓝 (∏ i ∈ u, a i)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x u hx ih =>
    simpa only [prod_insert hx] using
      (hf x (mem_insert_self x u)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-! ### 2. Characteristic-Polynomial Eigenvalue Permutation -/

/-- Any injective asymptotic pole speeds along a nontrivial filter with $|t| \to \infty$ must
be a permutation of the eigenvalues of $L(0)$. -/
theorem perm_speeds_of_diag {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹)
    {l : Filter ℝ} [NeBot l] (hl : Tendsto (fun t ↦ |t|) l atTop)
    {v' : Fin N → ℝ} (hv'_inj : Function.Injective v') {xInf : Fin N → ℂ}
    (hx : ∀ j, Tendsto (fun t ↦ x t j - ((v' j * t : ℝ) : ℂ)) l (𝓝 (xInf j))) :
    ∃ φ : Equiv.Perm (Fin N), ∀ j, v' j = v (φ j) := by
  classical
  let G : Matrix (Fin N) (Fin N) ℂ := P⁻¹ * laxX x 0 * P
  have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hinv_t := tendsto_inv_real_complex hl
  have ht_ne : ∀ᶠ t : ℝ in l, t ≠ 0 :=
    (hl.eventually (eventually_ge_atTop (1 : ℝ))).mono fun t ht ↦ abs_pos.mp (by linarith)
  have hroot : ∀ j : Fin N, ∃ k : Fin N, v' j = v k := fun j ↦ by
    have hlim_z : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * x t j) l (𝓝 (v' j : ℂ)) := by
      have hsub : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * x t j - (v' j : ℂ)) l (𝓝 0) := by
        refine (by simpa only [zero_mul] using hinv_t.mul (hx j) :
          Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (x t j - ((v' j * t : ℝ) : ℂ))) l (𝓝 0)).congr'
            (ht_ne.mono fun t ht ↦ ?_)
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
        rw [mul_sub, Complex.ofReal_mul]; field_simp [htC]
      simpa only [zero_add] using (hsub.add_const (v' j : ℂ)).congr fun t ↦ sub_add_cancel _ _
    let A_t (t : ℝ) := Matrix.diagonal (fun k ↦ (v k : ℂ)) + (t : ℂ)⁻¹ • G
    let M_t (t : ℝ) := Matrix.scalar (Fin N) ((t : ℂ)⁻¹ * x t j) - A_t t
    let M_lim : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.scalar (Fin N) (v' j : ℂ) - Matrix.diagonal (fun k ↦ (v k : ℂ))
    have hdet_zero : ∀ᶠ t : ℝ in l, (M_t t).det = 0 := ht_ne.mono fun t ht ↦ by
      have hroot_x : (laxX x t).charpoly.IsRoot (x t j) := by
        rw [Polynomial.IsRoot.def, laxX_def, Matrix.charpoly_diagonal, Polynomial.eval_prod]
        exact prod_eq_zero (mem_univ j) (by simp)
      rw [charpoly_laxX_eq hsol t, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot_x
      have hsc : P⁻¹ * Matrix.scalar (Fin N) (x t j) * P = Matrix.scalar (Fin N) (x t j) := by
        rw [show Matrix.scalar (Fin N) (x t j) = (x t j) • (1 : Matrix (Fin N) (Fin N) ℂ) by
          ext a b; by_cases hab : a = b <;> simp [Matrix.scalar_apply, hab],
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hPdet]
      have hdiag : P⁻¹ * (P * Matrix.diagonal (fun k ↦ (v k : ℂ)) * P⁻¹) * P =
          Matrix.diagonal (fun k ↦ (v k : ℂ)) := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]
      have hconj_M : P⁻¹ * (Matrix.scalar (Fin N) (x t j) -
          (laxX x 0 + (t : ℂ) • laxL hsol 0)) * P =
          Matrix.scalar (Fin N) (x t j) - (G + (t : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ))) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, hL, hsc, hdiag]
      have hdet_conj : (Matrix.scalar (Fin N) (x t j) -
          (G + (t : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ)))).det = 0 := by
        rw [← hconj_M, Matrix.det_mul, Matrix.det_mul, hroot_x, mul_zero, zero_mul]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      have hM_eq : M_t t = (t : ℂ)⁻¹ • (Matrix.scalar (Fin N) (x t j) -
          (G + (t : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ)))) := by
        ext a b; by_cases hab : a = b
        · subst hab; simp only [M_t, A_t, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.scalar_apply, Matrix.diagonal_apply_eq, smul_eq_mul]; field_simp [htC]; ring
        · simp only [M_t, A_t, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab, zero_add, zero_sub, smul_eq_mul]
          ring
      rw [hM_eq, Matrix.det_smul, hdet_conj, mul_zero]
    have hEntry : ∀ a b : Fin N, Tendsto (fun t ↦ M_t t a b) l (𝓝 (M_lim a b)) := fun a b ↦ by
      have hA : Tendsto (fun t ↦ A_t t a b) l (𝓝 (Matrix.diagonal (fun k ↦ (v k : ℂ)) a b)) := by
        simpa only [A_t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_zero, zero_mul] using
          tendsto_const_nhds.add (hinv_t.mul_const (G a b))
      by_cases hab : a = b
      · subst hab; simpa only [M_t, M_lim, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply_eq] using hlim_z.sub hA
      · simpa only [M_t, M_lim, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply_ne _ hab] using tendsto_const_nhds.sub hA
    have hdet_lim : Tendsto (fun t ↦ (M_t t).det) l (𝓝 M_lim.det) := by
      simp_rw [Matrix.det_apply']
      exact tendsto_finset_sum' univ fun σ _ ↦
        Tendsto.const_mul _ (tendsto_finset_prod' univ fun i _ ↦ hEntry (σ i) i)
    have hMlim_det : M_lim.det = 0 := tendsto_nhds_unique hdet_lim
      (tendsto_const_nhds.congr' (hdet_zero.mono fun _ h ↦ h.symm))
    have hprod : ∏ k : Fin N, ((v' j : ℂ) - (v k : ℂ)) = 0 := by
      have hdiag : M_lim = Matrix.diagonal (fun k ↦ (v' j : ℂ) - (v k : ℂ)) := by
        ext a b; by_cases hab : a = b <;> simp [M_lim, Matrix.scalar_apply, hab]
      rwa [hdiag, Matrix.det_diagonal] at hMlim_det
    obtain ⟨k, -, hk⟩ := prod_eq_zero_iff.mp hprod
    exact ⟨k, Complex.ofReal_injective (sub_eq_zero.mp hk)⟩
  choose f hf using hroot
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    hv'_inj ((hf j₁).trans ((congr_arg v h).trans (hf j₂).symm))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩), hf⟩

/-! ### 3. Unified Row-Scaling Schur Resolvent Limit -/

section LinftyOps
open scoped Matrix.Norms.Operator

private lemma linfty_opNorm_le_of_row_sum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i : m, ∑ j : n, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : Finset.univ.sup (fun i ↦ ∑ j : n, ‖A i j‖₊) ≤ (⟨C, hC⟩ : NNReal) :=
    Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp <| by
      calc ((∑ j : n, ‖A i j‖₊ : NNReal) : ℝ)
          = ∑ j : n, ‖A i j‖ := by simp only [NNReal.coe_sum, coe_nnNorm]
        _ ≤ C := hA i
        _ = ((⟨C, hC⟩ : NNReal) : ℝ) := rfl
  exact NNReal.coe_le_coe.mpr hsup

private lemma rowScaling_resolvent_norm_bound {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hv_inj : Function.Injective v)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹)
    (k : Fin N) {w : ℂ} (hw_im : w.im < 0)
    (hw_norm : ‖(P⁻¹ * laxX x 0 * P) k k‖ + 1 < ‖w‖) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t : ℝ, T₀ ≤ |t| → ∀ r c : Fin 2,
      ‖ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) (((v k * t : ℝ) : ℂ) + w) r c -
        ((w - (P⁻¹ * laxX x 0 * P) k k)⁻¹ • asymptoticSpinMat hsol P k) r c‖ ≤
        C * |t|⁻¹ := by
  let G : Matrix (Fin N) (Fin N) ℂ := P⁻¹ * laxX x 0 * P
  have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hGw_norm : 1 < ‖G k k - w‖ := by
    have htri := norm_sub_le (G k k) (G k k - w); rw [sub_sub_cancel] at htri; linarith
  have hGw_ne : G k k - w ≠ 0 := norm_pos_iff.mp (by linarith)
  let M_inf : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
    if i = k then (if j = k then G k k - w else G k j)
    else (if i = j then (v i - v k : ℂ) else 0)
  let N_inf : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦
    if i = k then (if j = k then (G k k - w)⁻¹ else -(G k k - w)⁻¹ * G k j * (v j - v k : ℂ)⁻¹)
    else (if i = j then (v i - v k : ℂ)⁻¹ else 0)
  have hMN : M_inf * N_inf = 1 := by
    ext r c; rw [Matrix.mul_apply]
    by_cases hrk : r = k
    · rw [hrk]; by_cases hck : c = k
      · rw [hck, Finset.sum_eq_single k (fun m _ hmk ↦ by simp [N_inf, hmk])
          (fun h ↦ (h (mem_univ k)).elim)]
        simp [M_inf, N_inf, mul_inv_cancel₀ hGw_ne]
      · have hvc : (v c - v k : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne (hv_inj.ne hck))
        rw [← Finset.add_sum_erase _ _ (mem_univ k),
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hck, mem_univ c⟩),
          Finset.sum_eq_zero (fun m hm ↦ by
            simp [N_inf, ne_of_mem_erase (mem_of_mem_erase hm), ne_of_mem_erase hm]),
          add_zero, Matrix.one_apply_ne (Ne.symm hck)]
        simp only [M_inf, N_inf, Matrix.of_apply, ↓reduceIte, hck]; field_simp [hGw_ne, hvc]; ring
    · rw [Finset.sum_eq_single r (fun m _ hmr ↦ by simp [M_inf, hrk, hmr.symm])
        (fun h ↦ (h (mem_univ r)).elim)]
      have hvr : (v r - v k : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (hv_inj.ne hrk))
      by_cases hrc : r = c
      · subst hrc; simp [M_inf, N_inf, hrk, mul_inv_cancel₀ hvr]
      · simp [M_inf, N_inf, hrk, hrc, Matrix.one_apply_ne hrc]
  have hM_unit : IsUnit M_inf := isUnit_iff_exists.mpr ⟨N_inf, hMN, mul_eq_one_comm.mp hMN⟩
  have hM_inv : M_inf⁻¹ = N_inf := Matrix.inv_eq_right_inv hMN
  let C_E : ℝ := ‖w‖ + ∑ i : Fin N, ∑ j : Fin N, ‖G i j‖
  let C_mat : ℝ := 2 * ‖N_inf‖ ^ 2 * C_E + ‖N_inf‖
  let C : ℝ := ‖halfSpinMatE hsol 0‖ * ‖P‖ * C_mat * ‖P⁻¹‖ * ‖halfSpinMatXi hsol 0‖
  have hCE_nn : 0 ≤ C_E :=
    add_nonneg (norm_nonneg w) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨max 1 (2 * ‖N_inf‖ * C_E + 1), le_max_left _ _, C, by dsimp only [C, C_mat]; positivity,
    fun t ht r c ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left 1 _).trans ht
  have ht_pos : 0 < |t| := by linarith
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp ht_pos)
  let z : ℂ := ((v k * t : ℝ) : ℂ) + w
  have hz_ne : ∀ j : Fin N, z ≠ x t j := fun j h ↦ by
    have := congr_arg Complex.im h
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add] at this
    linarith [(hsol.constraints t trivial).2.1 j]
  let M_t : Matrix (Fin N) (Fin N) ℂ :=
    G + Matrix.diagonal (fun m ↦ ((v m - v k : ℝ) : ℂ) * (t : ℂ) - w)
  have hconj_M : laxX x 0 + (t : ℂ) • laxL hsol 0 - z • (1 : Matrix (Fin N) (Fin N) ℂ) =
      P * M_t * P⁻¹ := by
    have hG : P * G * P⁻¹ = laxX x 0 := by
      simp only [G, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one]
    have hD : Matrix.diagonal (fun m ↦ ((v m - v k : ℝ) : ℂ) * (t : ℂ) - w) =
        (t : ℂ) • Matrix.diagonal (fun m ↦ (v m : ℂ)) - z • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [z, Complex.ofReal_mul]; ring
      · simp [hab]
    rw [hL, Matrix.mul_add, Matrix.add_mul, hG, hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hPdet]; abel
  let S_t : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun m ↦ if m = k then (1 : ℂ) else (t : ℂ)⁻¹)
  have hS_unit : IsUnit S_t := (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_diagonal]; exact prod_ne_zero_iff.mpr fun m _ ↦ by
      by_cases hm : m = k <;> simp [hm, inv_ne_zero htC]
  let E_t : Matrix (Fin N) (Fin N) ℂ := S_t * M_t - M_inf
  have hE_norm : ‖E_t‖ ≤ C_E * |t|⁻¹ := linfty_opNorm_le_of_row_sum E_t (by positivity) fun i ↦ by
    by_cases hik : i = k
    · subst hik
      have hrow0 : ∀ j, E_t i j = 0 := fun j ↦ by
        by_cases hij : i = j
        · subst hij; simp [E_t, S_t, M_t, M_inf, Matrix.diagonal_mul]
        · simp [E_t, S_t, M_t, M_inf, Matrix.diagonal_mul, hij, Ne.symm hij]
      simp only [hrow0, norm_zero, sum_const_zero]; positivity
    · have hrow : ∀ j : Fin N, ‖E_t i j‖ ≤ |t|⁻¹ * (‖G i j‖ + if i = j then ‖w‖ else 0) :=
        fun j ↦ by
          by_cases hij : i = j
          · subst hij
            have he : E_t i i = (t : ℂ)⁻¹ * (G i i - w) := by
              simp only [E_t, S_t, M_t, M_inf, Matrix.sub_apply, Matrix.diagonal_mul,
                Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, hik, ↓reduceIte,
                Complex.ofReal_sub]; field_simp [htC]; ring
            rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              ((norm_sub_le (G i i) w).trans (by simp)) (by positivity)
          · have he : E_t i j = (t : ℂ)⁻¹ * G i j := by
              simp [E_t, S_t, M_t, M_inf, Matrix.diagonal_mul, hik, hij]
            rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]; simp [hij]
      refine (sum_le_sum fun j _ ↦ hrow j).trans ?_
      rw [← mul_sum, sum_add_distrib, Fintype.sum_ite_eq i (fun _ ↦ ‖w‖), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [single_le_sum (f := fun a ↦ ∑ j : Fin N, ‖G a j‖)
        (fun a _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ i)]
  have hNE_le : ‖N_inf‖ * ‖E_t‖ ≤ 1 / 2 := by
    have h2 : 2 * ‖N_inf‖ * C_E ≤ |t| := by linarith [(le_max_right 1 _).trans ht]
    refine (mul_le_mul_of_nonneg_left hE_norm (norm_nonneg _)).trans ?_
    calc ‖N_inf‖ * (C_E * |t|⁻¹) = (‖N_inf‖ * C_E) * |t|⁻¹ := by ring
      _ ≤ ((1 / 2 : ℝ) * |t|) * |t|⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ht_pos.le)
      _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one]
  obtain ⟨hSM_unit, hSM_inv_le⟩ := Matrix.isUnit_add_and_linfty_opNorm_inv_le hM_unit
    (by rw [hM_inv]; linarith : ‖M_inf⁻¹‖ * ‖E_t‖ < 1)
  have hSM_eq : M_inf + E_t = S_t * M_t := by simp [E_t]
  rw [hSM_eq] at hSM_unit hSM_inv_le; rw [hM_inv] at hSM_inv_le
  have hSM_inv_bd : ‖(S_t * M_t)⁻¹‖ ≤ 2 * ‖N_inf‖ := hSM_inv_le.trans <| by
    by_cases hN0 : ‖N_inf‖ = 0
    · simp [hN0]
    · have hNp : 0 < ‖N_inf‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hN0)
      rw [div_le_iff₀ (by linarith)]; nlinarith
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hSMdet := (Matrix.isUnit_iff_isUnit_det _).mp hSM_unit
  have hSt_Mt : M_t = S_t⁻¹ * (S_t * M_t) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul]
  have hM_unit_t : IsUnit M_t := hSt_Mt ▸ (isUnit_iff_exists.mpr
    ⟨S_t, Matrix.nonsing_inv_mul _ hSdet, Matrix.mul_nonsing_inv _ hSdet⟩).mul hSM_unit
  have hMt_inv : M_t⁻¹ = (S_t * M_t)⁻¹ * S_t := Matrix.inv_eq_right_inv <| by
    calc M_t * ((S_t * M_t)⁻¹ * S_t)
        = (S_t⁻¹ * (S_t * M_t)) * ((S_t * M_t)⁻¹ * S_t) :=
          congrArg (· * ((S_t * M_t)⁻¹ * S_t)) hSt_Mt
      _ = S_t⁻¹ * ((S_t * M_t) * (S_t * M_t)⁻¹) * S_t := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hSMdet, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ hSdet]
  have hSM_diff_eq : (S_t * M_t)⁻¹ - N_inf = -(N_inf * E_t * (S_t * M_t)⁻¹) := by
    have hNdet := (Matrix.isUnit_iff_isUnit_det M_inf).mp hM_unit
    calc (S_t * M_t)⁻¹ - N_inf
        = (N_inf * M_inf) * (S_t * M_t)⁻¹ - N_inf * ((S_t * M_t) * (S_t * M_t)⁻¹) := by
          rw [← hM_inv, Matrix.nonsing_inv_mul _ hNdet, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ hSMdet, Matrix.mul_one]
      _ = N_inf * (M_inf - S_t * M_t) * (S_t * M_t)⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = -(N_inf * E_t * (S_t * M_t)⁻¹) := by
          rw [show M_inf - S_t * M_t = -E_t by simp [E_t], Matrix.mul_neg, Matrix.neg_mul]
  have hSM_diff_norm : ‖(S_t * M_t)⁻¹ - N_inf‖ ≤ 2 * ‖N_inf‖ ^ 2 * C_E * |t|⁻¹ := by
    rw [hSM_diff_eq, norm_neg]
    have hmul : ‖N_inf * E_t * (S_t * M_t)⁻¹‖ ≤ ‖N_inf‖ * ‖E_t‖ * ‖(S_t * M_t)⁻¹‖ :=
      (norm_mul_le (N_inf * E_t) (S_t * M_t)⁻¹).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le N_inf E_t) (norm_nonneg _))
    exact hmul.trans <| (by gcongr : ‖N_inf‖ * ‖E_t‖ * ‖(S_t * M_t)⁻¹‖ ≤
      ‖N_inf‖ * (C_E * |t|⁻¹) * (2 * ‖N_inf‖)).trans_eq (by ring)
  have hS_norm : ‖S_t‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m ↦ ?_
    by_cases hm : m = k
    · simp [hm]
    · simp only [hm, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact inv_le_one_of_one_le₀ ht1
  have hS_sub_norm : ‖S_t - singleUnit k‖ ≤ |t|⁻¹ := by
    rw [show S_t - singleUnit k =
        Matrix.diagonal (fun m ↦ if m = k then (0 : ℂ) else (t : ℂ)⁻¹) by
      ext a b; by_cases hab : a = b
      · subst hab; by_cases hak : a = k <;> simp [S_t, singleUnit_apply, hak]
      · simp [S_t, singleUnit_apply, hab,
          show ¬(a = k ∧ b = k) from fun h ↦ hab (h.1.trans h.2.symm)],
      Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
    by_cases hm : m = k <;> simp [hm, Complex.norm_real]
  have hN_single : N_inf * singleUnit k = (G k k - w)⁻¹ • singleUnit k := by
    ext a b; rw [Matrix.mul_apply]
    by_cases hbk : b = k
    · subst hbk; rw [Finset.sum_eq_single b (fun m _ hmb ↦ by simp [singleUnit_apply, hmb])
        (fun h ↦ (h (mem_univ b)).elim)]
      by_cases hak : a = b <;> simp [N_inf, singleUnit_apply, hak]
    · simp [singleUnit_apply, hbk]
  have hMt_diff_norm : ‖M_t⁻¹ - (G k k - w)⁻¹ • singleUnit k‖ ≤ C_mat * |t|⁻¹ := by
    rw [show M_t⁻¹ - (G k k - w)⁻¹ • singleUnit k =
        ((S_t * M_t)⁻¹ - N_inf) * S_t + N_inf * (S_t - singleUnit k) by
      rw [hMt_inv, ← hN_single, Matrix.sub_mul, Matrix.mul_sub]; abel]
    calc ‖((S_t * M_t)⁻¹ - N_inf) * S_t + N_inf * (S_t - singleUnit k)‖
        ≤ ‖((S_t * M_t)⁻¹ - N_inf) * S_t‖ + ‖N_inf * (S_t - singleUnit k)‖ := norm_add_le _ _
      _ ≤ ‖(S_t * M_t)⁻¹ - N_inf‖ * ‖S_t‖ + ‖N_inf‖ * ‖S_t - singleUnit k‖ :=
          add_le_add (Matrix.linfty_opNorm_mul _ _) (Matrix.linfty_opNorm_mul _ _)
      _ ≤ (2 * ‖N_inf‖ ^ 2 * C_E * |t|⁻¹) * 1 + ‖N_inf‖ * |t|⁻¹ := by gcongr
      _ = C_mat * |t|⁻¹ := by dsimp only [C_mat]; ring
  have htot_eq : ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) z -
        (w - G k k)⁻¹ • asymptoticSpinMat hsol P k =
      -(halfSpinMatE hsol 0 * (P * (M_t⁻¹ - (G k k - w)⁻¹ • singleUnit k) * P⁻¹) *
        halfSpinMatXi hsol 0) := by
    rw [ratSolMatrixNeg_eq_neg_halfSpin_inv hsol t hz_ne, hconj_M, inv_conj_unit hP hM_unit_t,
      asymptoticSpinMat_eq, show (w - G k k)⁻¹ = -(G k k - w)⁻¹ by rw [← inv_neg, neg_sub]]
    simp only [neg_smul, sub_neg_eq_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]; abel
  have htot_norm : ‖ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) z -
        (w - G k k)⁻¹ • asymptoticSpinMat hsol P k‖ ≤ C * |t|⁻¹ := by
    rw [htot_eq, norm_neg]
    have hmul : ‖halfSpinMatE hsol 0 * (P * (M_t⁻¹ - (G k k - w)⁻¹ • singleUnit k) * P⁻¹) *
          halfSpinMatXi hsol 0‖ ≤ ‖halfSpinMatE hsol 0‖ *
        (‖P‖ * ‖M_t⁻¹ - (G k k - w)⁻¹ • singleUnit k‖ * ‖P⁻¹‖) * ‖halfSpinMatXi hsol 0‖ :=
      (Matrix.linfty_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
        ((Matrix.linfty_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
    exact hmul.trans <| (by gcongr : ‖halfSpinMatE hsol 0‖ *
      (‖P‖ * ‖M_t⁻¹ - (G k k - w)⁻¹ • singleUnit k‖ * ‖P⁻¹‖) * ‖halfSpinMatXi hsol 0‖ ≤
      ‖halfSpinMatE hsol 0‖ * (‖P‖ * (C_mat * |t|⁻¹) * ‖P⁻¹‖) *
        ‖halfSpinMatXi hsol 0‖).trans_eq (by dsimp only [C]; ring)
  exact (Matrix.norm_apply_le_linfty_opNorm _ r c).trans htot_norm

end LinftyOps

/-- Unified row-scaling Schur limit for the Lax resolvent along any filter with $|t| \to \infty$,
valid for every lower-half-plane probe $w$ with $\|G_{kk}\| + 1 < \|w\|$. -/
theorem rowScaling_resolvent_limit {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hv_inj : Function.Injective v)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹)
    (l : Filter ℝ) (hl : Tendsto (fun t ↦ |t|) l atTop) (k : Fin N) {w : ℂ}
    (hw_im : w.im < 0) (hw_norm : ‖(P⁻¹ * laxX x 0 * P) k k‖ + 1 < ‖w‖) :
    Tendsto (fun t : ℝ ↦
        ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) (((v k * t : ℝ) : ℂ) + w))
      l (𝓝 ((w - (P⁻¹ * laxX x 0 * P) k k)⁻¹ • asymptoticSpinMat hsol P k)) := by
  obtain ⟨T₀, -, C, -, hbd⟩ := rowScaling_resolvent_norm_bound hsol hP hv_inj hL k hw_im hw_norm
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hl.eventually (eventually_ge_atTop T₀)).mono fun t ht ↦ hbd t ht r c)
        (by simpa only [Function.comp_def, mul_zero] using
          (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hl))

/-! ### 4. Two-Probe Identification of Asymptotic Offsets and Matrix Spins -/

private lemma continuous_pauliC : Continuous pauliC := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  fin_cases r <;> fin_cases c <;> simp only [pauliC_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> fun_prop

private lemma ratSolMatrixNeg_probe_tendsto {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    {v : Fin N → ℝ} (hv_inj : Function.Injective v)
    {l : Filter ℝ} (hl : Tendsto (fun t ↦ |t|) l atTop)
    {σ : Equiv.Perm (Fin N)} {a : Fin N → ℂ} {b : Fin N → Fin 3 → ℂ}
    (ha_im : ∀ k, 0 < (a k).im)
    (hx : ∀ k, Tendsto (fun t ↦ x t (σ.symm k) - ((v k * t : ℝ) : ℂ)) l (𝓝 (a k)))
    (hs : ∀ k, Tendsto (fun t ↦ s t (σ.symm k)) l (𝓝 (b k)))
    (k : Fin N) {w : ℂ} (hw_im : w.im < 0) :
    Tendsto (fun t : ℝ ↦
        ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) (((v k * t : ℝ) : ℂ) + w))
      l (𝓝 ((w - a k)⁻¹ • pauliC (b k))) := by
  have hsum_eq : ∀ t : ℝ,
      ratSolMatrixNeg (fun j ↦ pauliC (s t j)) (x t) (((v k * t : ℝ) : ℂ) + w) =
        (((v k * t : ℝ) : ℂ) + w - x t (σ.symm k))⁻¹ • pauliC (s t (σ.symm k)) +
        ∑ m ∈ univ.erase k,
          (((v k * t : ℝ) : ℂ) + w - x t (σ.symm m))⁻¹ • pauliC (s t (σ.symm m)) := fun t ↦ by
    rw [ratSolMatrixNeg_def, ← Equiv.sum_comp σ.symm
      (fun j ↦ (((v k * t : ℝ) : ℂ) + w - x t j)⁻¹ • pauliC (s t j)),
      ← Finset.add_sum_erase univ _ (mem_univ k)]
  simp_rw [hsum_eq]
  have hwa_ne : w - a k ≠ 0 := fun h ↦ by
    have := congr_arg Complex.im h; simp only [Complex.sub_im, Complex.zero_im] at this
    linarith [ha_im k]
  have hmain : Tendsto (fun t : ℝ ↦
      (((v k * t : ℝ) : ℂ) + w - x t (σ.symm k))⁻¹ • pauliC (s t (σ.symm k)))
      l (𝓝 ((w - a k)⁻¹ • pauliC (b k))) :=
    (((tendsto_const_nhds.sub (hx k)).congr fun t ↦ by ring).inv₀ hwa_ne).smul
      ((continuous_pauliC.continuousAt.tendsto.comp (hs k)).congr fun _ ↦ rfl)
  have hoff : ∀ m ∈ univ.erase k, Tendsto (fun t : ℝ ↦
      (((v k * t : ℝ) : ℂ) + w - x t (σ.symm m))⁻¹ • pauliC (s t (σ.symm m))) l (𝓝 0) := by
    intro m hm
    have hvmk : 0 < |v k - v m| :=
      abs_pos.mpr (sub_ne_zero.mpr (hv_inj.ne (ne_of_mem_erase hm).symm))
    have hnorm_top : Tendsto (fun t : ℝ ↦ ‖((v k * t : ℝ) : ℂ) + w - x t (σ.symm m)‖) l atTop := by
      have hbd : ∀ᶠ t : ℝ in l,
          |v k - v m| * |t| + -(‖w - a m‖ + 1) ≤ ‖((v k * t : ℝ) : ℂ) + w - x t (σ.symm m)‖ := by
        refine (((tendsto_const_nhds (x := w)).sub (hx m)).norm.eventually
          (ge_mem_nhds (lt_add_one ‖w - a m‖))).mono fun t ht ↦ ?_
        have hsplit : ((v k * t : ℝ) : ℂ) + w - x t (σ.symm m) =
            (((v k - v m) * t : ℝ) : ℂ) + (w - (x t (σ.symm m) - ((v m * t : ℝ) : ℂ))) := by
          simp [Complex.ofReal_sub, Complex.ofReal_mul]; ring
        have htri := norm_sub_norm_le (((v k - v m) * t : ℝ) : ℂ)
          (-(w - (x t (σ.symm m) - ((v m * t : ℝ) : ℂ))))
        rw [sub_neg_eq_add, ← hsplit, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_mul] at htri
        linarith
      exact tendsto_atTop_mono' l hbd ((hl.const_mul_atTop hvmk).atTop_add tendsto_const_nhds)
    have hinv0 : Tendsto (fun t : ℝ ↦ (((v k * t : ℝ) : ℂ) + w - x t (σ.symm m))⁻¹) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        (tendsto_inv_atTop_zero.comp hnorm_top).congr fun t ↦ by
          simp only [Function.comp_apply, norm_inv]
    simpa only [zero_smul, Function.comp_def] using hinv0.smul
      (continuous_pauliC.continuousAt.tendsto.comp (hs m))
  simpa only [add_zero, sum_const_zero] using hmain.add (tendsto_finset_sum' (univ.erase k) hoff)

/-- Identifying both the asymptotic pole offsets $a_k = (P^{-1} X(0) P)_{kk}$ and the asymptotic
matrix spins `pauliC (b k) = asymptoticSpinMat hsol P k` by evaluating at two lower-half-plane
probes. -/
theorem match_asymptotics_of_probe {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hv_inj : Function.Injective v)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹)
    {l : Filter ℝ} [NeBot l] (hl : Tendsto (fun t ↦ |t|) l atTop)
    {σ : Equiv.Perm (Fin N)} {a : Fin N → ℂ} {b : Fin N → Fin 3 → ℂ}
    (ha_im : ∀ k, 0 < (a k).im) (hb_ne : ∀ k, b k ≠ 0)
    (hx : ∀ k, Tendsto (fun t ↦ x t (σ.symm k) - ((v k * t : ℝ) : ℂ)) l (𝓝 (a k)))
    (hs : ∀ k, Tendsto (fun t ↦ s t (σ.symm k)) l (𝓝 (b k))) :
    ∀ k : Fin N, a k = (P⁻¹ * laxX x 0 * P) k k ∧
      pauliC (b k) = asymptoticSpinMat hsol P k := by
  intro k
  let G : Matrix (Fin N) (Fin N) ℂ := P⁻¹ * laxX x 0 * P
  let w₁ : ℂ := -((‖G k k‖ + 2 : ℝ) : ℂ) * Complex.I
  let w₂ : ℂ := -((‖G k k‖ + 3 : ℝ) : ℂ) * Complex.I
  have hw₁_im : w₁.im < 0 := by simp [w₁]; linarith [norm_nonneg (G k k)]
  have hw₂_im : w₂.im < 0 := by simp [w₂]; linarith [norm_nonneg (G k k)]
  have hw₁_norm : ‖G k k‖ + 1 < ‖w₁‖ := by
    have : ‖w₁‖ = ‖G k k‖ + 2 := by
      dsimp only [w₁]
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [norm_nonneg (G k k)])]
    linarith
  have hw₂_norm : ‖G k k‖ + 1 < ‖w₂‖ := by
    have : ‖w₂‖ = ‖G k k‖ + 3 := by
      dsimp only [w₂]
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [norm_nonneg (G k k)])]
    linarith
  have h1 : (w₁ - a k)⁻¹ • pauliC (b k) = (w₁ - G k k)⁻¹ • asymptoticSpinMat hsol P k :=
    tendsto_nhds_unique (ratSolMatrixNeg_probe_tendsto hv_inj hl ha_im hx hs k hw₁_im)
      (rowScaling_resolvent_limit hsol hP hv_inj hL l hl k hw₁_im hw₁_norm)
  have h2 : (w₂ - a k)⁻¹ • pauliC (b k) = (w₂ - G k k)⁻¹ • asymptoticSpinMat hsol P k :=
    tendsto_nhds_unique (ratSolMatrixNeg_probe_tendsto hv_inj hl ha_im hx hs k hw₂_im)
      (rowScaling_resolvent_limit hsol hP hv_inj hL l hl k hw₂_im hw₂_norm)
  have hwa : ∀ w : ℂ, w.im < 0 → w - a k ≠ 0 := fun w hw h ↦ by
    have := congr_arg Complex.im h; simp only [Complex.sub_im, Complex.zero_im] at this
    linarith [ha_im k]
  have hwG : ∀ w : ℂ, ‖G k k‖ + 1 < ‖w‖ → w - G k k ≠ 0 := fun w hw h ↦ by
    have htri : ‖w‖ ≤ ‖G k k‖ + ‖w - G k k‖ := by
      simpa only [add_sub_cancel] using norm_add_le (G k k) (w - G k k)
    rw [h, norm_zero, add_zero] at htri; linarith
  have hwG₁ := hwG w₁ hw₁_norm
  have hB_ne : pauliC (b k) ≠ 0 := fun h ↦
    hb_ne k (pauliC_injective (h.trans (map_zero pauliC).symm))
  obtain ⟨r, c, hrc⟩ : ∃ r c : Fin 2, pauliC (b k) r c ≠ 0 := by
    by_contra hno; push Not at hno; exact hB_ne (Matrix.ext hno)
  have he₁ := congr_fun (congr_fun h1 r) c
  have he₂ := congr_fun (congr_fun h2 r) c
  simp only [Matrix.smul_apply, smul_eq_mul] at he₁ he₂
  have hR_rc : asymptoticSpinMat hsol P k r c =
      (w₁ - G k k) * (w₁ - a k)⁻¹ * pauliC (b k) r c := by
    calc asymptoticSpinMat hsol P k r c
        = (w₁ - G k k) * ((w₁ - G k k)⁻¹ * asymptoticSpinMat hsol P k r c) := by
          rw [← mul_assoc, mul_inv_cancel₀ hwG₁, one_mul]
      _ = (w₁ - G k k) * ((w₁ - a k)⁻¹ * pauliC (b k) r c) := by rw [← he₁]
      _ = (w₁ - G k k) * (w₁ - a k)⁻¹ * pauliC (b k) r c := by ring
  rw [hR_rc] at he₂
  have hfrac : (w₂ - a k)⁻¹ = (w₂ - G k k)⁻¹ * ((w₁ - G k k) * (w₁ - a k)⁻¹) :=
    mul_right_cancel₀ hrc (by linear_combination he₂)
  have hcross : (w₁ - a k) * (w₂ - G k k) = (w₁ - G k k) * (w₂ - a k) := by
    field_simp [hwa w₁ hw₁_im, hwa w₂ hw₂_im, hwG w₂ hw₂_norm] at hfrac
    rw [mul_comm (w₁ - a k), mul_comm (w₁ - G k k)]; exact hfrac
  have hw12 : w₁ - w₂ = Complex.I := by
    simp only [w₁, w₂, neg_mul, sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_ofNat]; ring
  have hak : a k = G k k := by
    have hprod : (w₁ - w₂) * (a k - G k k) = 0 := by linear_combination hcross
    rw [hw12] at hprod
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left Complex.I_ne_zero)
  refine ⟨hak, ?_⟩
  rw [hak] at h1
  simpa only [smul_smul, mul_inv_cancel₀ hwG₁, one_smul] using congr_arg ((w₁ - G k k) • ·) h1

/-! ### 5. Backward Scattering, Permutation Invariance, and Main Theorems -/

private lemma ratSolPerturbLp_congr {s₁ s₂ : Fin N → Fin 3 → ℂ} {x₁ x₂ : Fin N → ℂ}
    (hx₁ : ∀ j, 0 < (x₁ j).im) (hx₂ : ∀ j, 0 < (x₂ j).im) (hs : s₁ = s₂) (hx : x₁ = x₂) :
    ratSolPerturbLp s₁ x₁ hx₁ = ratSolPerturbLp s₂ x₂ hx₂ := by subst hs hx; rfl

private lemma ratSolPerturbBessel_congr (r : ℝ) (hr : 0 ≤ r) {s₁ s₂ : Fin N → Fin 3 → ℂ}
    {x₁ x₂ : Fin N → ℂ} (hx₁ : ∀ j, 0 < (x₁ j).im) (hx₂ : ∀ j, 0 < (x₂ j).im)
    (hs : s₁ = s₂) (hx : x₁ = x₂) :
    ratSolPerturbBessel r hr s₁ x₁ hx₁ = ratSolPerturbBessel r hr s₂ x₂ hx₂ := by subst hs hx; rfl

private lemma ratSolPerturbLp_neg {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ}
    (hx : ∀ j, 0 < (x j).im) :
    ratSolPerturbLp (fun j ↦ -s j) x hx = -ratSolPerturbLp s x hx := MeasureTheory.Lp.ext <| by
  filter_upwards [coeFn_ratSolPerturbLp (fun j ↦ -s j) x hx 0,
    MeasureTheory.Lp.coeFn_neg (ratSolPerturbLp s x hx), coeFn_ratSolPerturbLp s x hx 0]
    with u h1 hn h2
  rw [h1, hn, Pi.neg_apply, h2, ← WithLp.toLp_neg]
  congr 1; ext i; simp [ratSolSpin_def, ratSolNeg_def, add_comm]

private lemma ratSolPerturbBessel_neg (r : ℝ) (hr : 0 ≤ r) {s : Fin N → Fin 3 → ℂ}
    {x : Fin N → ℂ} (hx : ∀ j, 0 < (x j).im) :
    ratSolPerturbBessel r hr (fun j ↦ -s j) x hx = -ratSolPerturbBessel r hr s x hx :=
  BesselPotentialSpace.ext <| by
    simp only [toDistr_ratSolPerturbBessel, BesselPotentialSpace.toDistr_neg, ratSolPerturbLp_neg,
      ← MeasureTheory.Lp.toTemperedDistributionCLM_apply (F := EuclideanSpace ℂ (Fin 3))
        (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (p := 2), map_neg]

private lemma ratSolPerturbLp_comp_equiv (σ : Equiv.Perm (Fin N)) (s' : Fin N → Fin 3 → ℂ)
    (x' : Fin N → ℂ) (hx : ∀ j, 0 < (x' j).im) :
    ratSolPerturbLp (fun k ↦ s' (σ k)) (fun k ↦ x' (σ k)) (fun k ↦ hx (σ k)) =
      ratSolPerturbLp s' x' hx := by
  have hneg : ratSolNegLp (fun k ↦ s' (σ k)) (fun k ↦ x' (σ k)) (fun k ↦ hx (σ k)) =
      ratSolNegLp s' x' hx := by
    rw [ratSolNegLp_def, ratSolNegLp_def]
    exact Equiv.sum_comp σ fun j ↦ spanLp (s' j) (invSubLp 0 (hx j).ne')
  rw [ratSolPerturbLp_eq_add_conjVecL2, ratSolPerturbLp_eq_add_conjVecL2, hneg]

private lemma ratSolPerturbBessel_comp_equiv (r : ℝ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin N))
    (s' : Fin N → Fin 3 → ℂ) (x' : Fin N → ℂ) (hx : ∀ j, 0 < (x' j).im) :
    ratSolPerturbBessel r hr (fun k ↦ s' (σ k)) (fun k ↦ x' (σ k)) (fun k ↦ hx (σ k)) =
      ratSolPerturbBessel r hr s' x' hx :=
  BesselPotentialSpace.ext <| by
    simp only [toDistr_ratSolPerturbBessel]; rw [ratSolPerturbLp_comp_equiv]

private lemma eq_of_tendsto_linear_shift {v : Fin N → ℝ} (hv_inj : Function.Injective v)
    {x : ℝ → Fin N → ℂ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {l : Filter ℝ} [NeBot l] (hl : Tendsto (fun t ↦ |t|) l atTop)
    {a₁ a₂ : Fin N → ℂ} {b₁ b₂ : Fin N → Fin 3 → ℂ} {σ₁ σ₂ : Equiv.Perm (Fin N)}
    (hx₁ : ∀ k, Tendsto (fun t ↦ x t (σ₁.symm k) - ((v k * t : ℝ) : ℂ)) l (𝓝 (a₁ k)))
    (hs₁ : ∀ k, Tendsto (fun t ↦ s t (σ₁.symm k)) l (𝓝 (b₁ k)))
    (hx₂ : ∀ k, Tendsto (fun t ↦ x t (σ₂.symm k) - ((v k * t : ℝ) : ℂ)) l (𝓝 (a₂ k)))
    (hs₂ : ∀ k, Tendsto (fun t ↦ s t (σ₂.symm k)) l (𝓝 (b₂ k))) :
    a₂ = a₁ ∧ b₂ = b₁ := by
  have hperm : ∀ k, σ₂.symm k = σ₁.symm k := fun k ↦ by
    let m : Fin N := σ₁ (σ₂.symm k)
    have hjm : σ₁.symm m = σ₂.symm k := Equiv.symm_apply_apply σ₁ (σ₂.symm k)
    have hdiff : Tendsto (fun t : ℝ ↦ (((v m - v k) * t : ℝ) : ℂ)) l (𝓝 (a₂ k - a₁ m)) := by
      refine ((hx₂ k).sub (hjm ▸ hx₁ m)).congr fun t ↦ ?_
      simp only [Complex.ofReal_sub, Complex.ofReal_mul]; ring
    have hnorm : Tendsto (fun t : ℝ ↦ |v m - v k| * |t|) l (𝓝 ‖a₂ k - a₁ m‖) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_mul] using hdiff.norm
    have hvmk : v m = v k := by
      by_contra hne
      obtain ⟨t, ht1, ht2⟩ := (((hl.const_mul_atTop (abs_pos.mpr (sub_ne_zero.mpr hne))).eventually
        (eventually_gt_atTop (‖a₂ k - a₁ m‖ + 1))).and
        (hnorm.eventually (gt_mem_nhds (lt_add_one ‖a₂ k - a₁ m‖)))).exists
      linarith
    rw [← hjm, hv_inj hvmk]
  exact ⟨funext fun k ↦ tendsto_nhds_unique (hx₂ k) (by simpa only [hperm k] using hx₁ k),
    funext fun k ↦ tendsto_nhds_unique (hs₂ k) (by simpa only [hperm k] using hs₁ k)⟩

/-- Backward (`atBot`) scattering theorem for any global rational HWM solution with a real
diagonalization of $L(0)$. -/
private lemma backward_scattering_of_diag {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hv_inj : Function.Injective v)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹) :
    ∃ (v_bot : Fin N → ℝ) (xInf_bot : Fin N → ℂ) (sInf_bot : Fin N → Fin 3 → ℂ),
      Function.Injective v_bot ∧ (∀ j, 0 < (xInf_bot j).im) ∧ (∀ j, sInf_bot j ≠ 0) ∧
      (∀ j, Tendsto (fun t ↦ x t j - ((v_bot j * t : ℝ) : ℂ)) atBot (𝓝 (xInf_bot j))) ∧
      (∀ j, Tendsto (fun t ↦ s t j) atBot (𝓝 (sInf_bot j))) ∧
      (∀ (r : ℝ) (hr : 0 ≤ r) (hx : ∀ j, 0 < (xInf_bot j).im),
        Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (fun j ↦ (hsol.constraints t
          (Set.mem_univ t)).2.1 j) - ratSolPerturbBessel r hr sInf_bot (fun j ↦ xInf_bot j +
          ((v_bot j * t : ℝ) : ℂ)) (fun j ↦ by simpa using hx j)‖) atBot (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) - ratSolPerturbLp sInf_bot
          (fun j ↦ xInf_bot j + ((v_bot j * t : ℝ) : ℂ)) (fun j ↦ by simpa using hx j)))
          atBot (𝓝 0)) := by
  have hspec : HasNonSingularSpectrum hsol := (hasNonSingularSpectrum_def hsol).mpr
    ⟨fun j ↦ (v j : ℂ), P, hP, Complex.ofReal_injective.comp hv_inj, hL⟩
  obtain ⟨t₀, ht₀, hsep_poles⟩ := lemma_poles hsol hP hv_inj hL
  obtain ⟨C, hC, hspin_bd⟩ := spin_bounded_of_nonSingularSpectrum hsol hspec
  have hC1_bot : ∃ (t_bot η S_bound : ℝ), 0 < η ∧
      (∀ t < t_bot, ∀ j k, j ≠ k → η * (-t) ≤ ‖x t j - x t k‖) ∧
      (∀ t < t_bot, ∀ j, spinNorm (s t j) ≤ S_bound) := by
    by_cases hN2 : 2 ≤ N
    · refine ⟨-(max t₀ 1), minSpeedGap v / 2, C, half_pos (minSpeedGap_pos hN2 hv_inj),
        fun t ht j k hjk ↦ ?_, fun t _ j ↦ hspin_bd t j⟩
      have ht_neg : t < 0 := by linarith [le_max_right t₀ 1]
      have hsep := hsep_poles t (by rw [abs_of_neg ht_neg]; linarith [le_max_left t₀ 1]) j k hjk
      rw [abs_of_neg ht_neg] at hsep
      linarith [show minSpeedGap v / 2 * -t = -t * minSpeedGap v / 2 by ring]
    · exact ⟨0, 1, C, one_pos, fun _ _ j k hjk ↦ (hN2 (two_le_of_ne hjk)).elim,
        fun t _ j ↦ hspin_bd t j⟩
  obtain ⟨v_bot, xInf_bot, sInf_bot, hv_bot_inj, hxInf_im, hx_lim, hs_lim, -⟩ :=
    scattering_conditionC1_imp_C3_atBot hsol hC1_bot
  obtain ⟨t_bot, η, Sb, hη, hsep_bot, hs_bot⟩ := hC1_bot
  have hsInf_ne : ∀ j : Fin N, sInf_bot j ≠ 0 := fun j ↦ by
    have hsol_rev := isRationalHWMSolution_timeReverse hsol
    let T₁ := max (-t_bot) 0 + 1; let S := max Sb 0; let Ck := 2 * (N : ℝ) * S / η ^ 2
    have hT₁_pos : 0 < T₁ := by linarith [le_max_right (-t_bot) (0 : ℝ)]
    have hT₁_gt : -t_bot < T₁ := by linarith [le_max_left (-t_bot) (0 : ℝ)]
    have hge := ge_of_tendsto (continuous_spinNorm.continuousAt.tendsto.comp
        (((hs_lim j).neg).comp tendsto_neg_atTop_atBot)) <| by
      filter_upwards [eventually_ge_atTop T₁] with τ hτ
      dsimp only [Function.comp_def]
      simpa only [zero_add, one_mul] using spinNorm_ge_of_deriv_le_inv_sq_mul
        (f := fun u ↦ -s (-u) j) (f' := fun u ↦ spinODERhs (fun k ↦ -s (-u) k) (x (-u)) j)
        (C := Ck) (D := 0) (η := 1) hτ (by positivity) one_pos (by linarith)
        (fun u _ ↦ hsol_rev.spin_ne_zero u trivial j)
        (fun u _ ↦ (hsol_rev.hasDerivAt_spin u j).hasDerivWithinAt)
        (fun u hu ↦ (spinNorm_spinODERhs_le (le_max_right _ _) (mul_pos hη (hT₁_pos.trans_le hu.1))
          (fun k ↦ by simpa only [spinNorm_neg] using
            (hs_bot (-u) (by linarith [hu.1]) k).trans (le_max_left _ _))
          (fun j' k' hjk ↦ by
            simpa only [neg_neg] using hsep_bot (-u) (by linarith [hu.1]) j' k' hjk) j).trans_eq <|
          by dsimp only [Ck, S]; simp only [zero_add, one_mul]
             field_simp [hη.ne', (hT₁_pos.trans_le hu.1).ne'])
    rw [← spinNorm_pos_iff, ← spinNorm_neg]
    exact lt_of_lt_of_le (mul_pos ((spinNorm_pos_iff _).mpr
      (hsol_rev.spin_ne_zero T₁ trivial j)) (Real.exp_pos _)) hge
  refine ⟨v_bot, xInf_bot, sInf_bot, hv_bot_inj, hxInf_im, hsInf_ne, hx_lim, hs_lim,
    fun r hr _ ↦ ?_⟩
  let s_rev : ℝ → Fin N → Fin 3 → ℂ := fun τ j ↦ -s (-τ) j
  let x_rev : ℝ → Fin N → ℂ := fun τ j ↦ x (-τ) j
  have hx_rev_im : ∀ τ j, 0 < (x_rev τ j).im := fun τ j ↦
    (hsol.constraints (-τ) (Set.mem_univ _)).2.1 j
  obtain ⟨-, -, hB_rev, hH_rev⟩ := proposition_scattering_sobolev r hr (fun j ↦ -v_bot j)
    xInf_bot hxInf_im (fun j ↦ -sInf_bot j) x_rev hx_rev_im
    (fun j ↦ ((hx_lim j).comp tendsto_neg_atTop_atBot).congr fun τ ↦ by simp [x_rev, neg_mul])
    s_rev (fun j ↦ ((hs_lim j).neg).comp tendsto_neg_atTop_atBot)
  refine ⟨(hB_rev.comp tendsto_neg_atBot_atTop).congr fun t ↦ ?_,
    (hH_rev.comp tendsto_neg_atBot_atTop).congr fun t ↦ ?_⟩
  · simp only [Function.comp_def, s_rev, x_rev, neg_neg, neg_mul, mul_neg]
    rw [show ∀ pf, ratSolPerturbBessel r hr (fun j ↦ -s t j) (fun j ↦ x t j) pf =
          -ratSolPerturbBessel r hr (s t) (x t)
            (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) from fun pf ↦
        (ratSolPerturbBessel_congr r hr pf _ rfl rfl).trans (ratSolPerturbBessel_neg r hr _),
      show ∀ pf, ratSolPerturbBessel r hr (fun j ↦ -sInf_bot j)
          (fun j ↦ ((v_bot j * t : ℝ) : ℂ) + xInf_bot j) pf = -ratSolPerturbBessel r hr sInf_bot
          (fun j ↦ xInf_bot j + ((v_bot j * t : ℝ) : ℂ)) (fun j ↦ by simpa using hxInf_im j)
        from fun pf ↦ (ratSolPerturbBessel_congr r hr pf _ rfl (funext fun j ↦ add_comm _ _)).trans
          (ratSolPerturbBessel_neg r hr _), neg_sub_neg, norm_sub_rev]
  · simp only [Function.comp_def, s_rev, x_rev, neg_neg, neg_mul, mul_neg]
    rw [show ∀ pf, ratSolPerturbLp (fun j ↦ -s t j) (fun j ↦ x t j) pf = -ratSolPerturbLp (s t)
          (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) from fun pf ↦
        (ratSolPerturbLp_congr pf _ rfl rfl).trans (ratSolPerturbLp_neg _),
      show ∀ pf, ratSolPerturbLp (fun j ↦ -sInf_bot j)
          (fun j ↦ ((v_bot j * t : ℝ) : ℂ) + xInf_bot j) pf = -ratSolPerturbLp sInf_bot
          (fun j ↦ xInf_bot j + ((v_bot j * t : ℝ) : ℂ)) (fun j ↦ by simpa using hxInf_im j)
        from fun pf ↦ (ratSolPerturbLp_congr pf _ rfl (funext fun j ↦ add_comm _ _)).trans
          (ratSolPerturbLp_neg _), neg_sub_neg, ← MeasureTheory.Lp.homSobolevNorm_neg, neg_sub]

/-- **Identity Theorem for the Scattering Map** (`Final.tex` Section 4.2, with the corrected `+`
sign on the explicit spin matrix formula): any global rational HWM solution whose Lax matrix $L(0)$
has real distinct eigenvalues $v_1, \dots, v_N$ ($L(0) = P\,\mathrm{diag}(v)\,P^{-1}$) scatters
as both $t \to +\infty$ and $t \to -\infty$ in $H^r(\mathbb{R})$ and $\dot{H}^r(\mathbb{R})$
($r \ge 0$) to the identical asymptotic soliton profile with pole offsets
$a_k = (P^{-1} X(0) P)_{kk}$ and spins $\mathbf{b}_k$ satisfying
$\mathbf{b}_k \cdot \sigma = \mathrm{asymptoticSpinMat}(hsol, P, k)$. -/
theorem theorem_scatteringMap_identity {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hv_inj : Function.Injective v)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹) :
    ∃ (a : Fin N → ℂ) (b : Fin N → Fin 3 → ℂ) (φ ψ : Equiv.Perm (Fin N)),
      (∀ k, a k = (P⁻¹ * laxX x 0 * P) k k ∧ 0 < (a k).im) ∧
      (∀ k, pauliC (b k) = asymptoticSpinMat hsol P k ∧ b k ≠ 0) ∧
      (∀ k, Tendsto (fun t ↦ x t (φ.symm k) - ((v k * t : ℝ) : ℂ)) atTop (𝓝 (a k)) ∧
        Tendsto (fun t ↦ s t (φ.symm k)) atTop (𝓝 (b k))) ∧
      (∀ k, Tendsto (fun t ↦ x t (ψ.symm k) - ((v k * t : ℝ) : ℂ)) atBot (𝓝 (a k)) ∧
        Tendsto (fun t ↦ s t (ψ.symm k)) atBot (𝓝 (b k))) ∧
      (∀ (r : ℝ) (hr : 0 ≤ r) (ha_im : ∀ k, 0 < (a k).im),
        Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (fun j ↦ (hsol.constraints t
          (Set.mem_univ t)).2.1 j) - ratSolPerturbBessel r hr b (fun k ↦ a k +
          ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)‖) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) - ratSolPerturbLp b
          (fun k ↦ a k + ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)))
          atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (fun j ↦ (hsol.constraints t
          (Set.mem_univ t)).2.1 j) - ratSolPerturbBessel r hr b (fun k ↦ a k +
          ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)‖) atBot (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) - ratSolPerturbLp b
          (fun k ↦ a k + ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)))
          atBot (𝓝 0)) ∧
      (∀ (aPlus aMinus : Fin N → ℂ) (bPlus bMinus : Fin N → Fin 3 → ℂ)
        (φPlus φMinus : Equiv.Perm (Fin N)),
        (∀ k, Tendsto (fun t ↦ x t (φPlus.symm k) - ((v k * t : ℝ) : ℂ)) atTop (𝓝 (aPlus k))) →
        (∀ k, Tendsto (fun t ↦ s t (φPlus.symm k)) atTop (𝓝 (bPlus k))) →
        (∀ k, Tendsto (fun t ↦ x t (φMinus.symm k) - ((v k * t : ℝ) : ℂ)) atBot (𝓝 (aMinus k))) →
        (∀ k, Tendsto (fun t ↦ s t (φMinus.symm k)) atBot (𝓝 (bMinus k))) →
        aPlus = a ∧ aMinus = a ∧ bPlus = b ∧ bMinus = b ∧
        ∀ t u : ℝ,
          ratSolSpin m₀ bPlus (fun k ↦ aPlus k + ((v k * t : ℝ) : ℂ)) u =
            ratSolSpin m₀ bMinus (fun k ↦ aMinus k + ((v k * t : ℝ) : ℂ)) u ∧
          ratSolMatrix m₀ (fun k ↦ pauliC (bPlus k)) (fun k ↦ aPlus k + ((v k * t : ℝ) : ℂ)) u =
            ratSolMatrix m₀ (fun k ↦ pauliC (bMinus k))
              (fun k ↦ aMinus k + ((v k * t : ℝ) : ℂ)) u) := by
  have hspec : HasNonSingularSpectrum hsol := (hasNonSingularSpectrum_def hsol).mpr
    ⟨fun j ↦ (v j : ℂ), P, hP, Complex.ofReal_injective.comp hv_inj, hL⟩
  obtain ⟨-, v_top, xInf_top, sInf_top, hv_top_inj, hx_top_im, hs_top_ne, hx_top, hs_top, -,
    hsob_top⟩ := theorem_systematicScattering hsol hspec
  obtain ⟨v_bot, xInf_bot, sInf_bot, hv_bot_inj, hx_bot_im, hs_bot_ne, hx_bot, hs_bot, hsob_bot⟩ :=
    backward_scattering_of_diag hsol hP hv_inj hL
  obtain ⟨φ, hφ⟩ := perm_speeds_of_diag hsol hP hL tendsto_abs_atTop_atTop hv_top_inj hx_top
  obtain ⟨ψ, hψ⟩ := perm_speeds_of_diag hsol hP hL tendsto_abs_atBot_atTop hv_bot_inj hx_bot
  let a : Fin N → ℂ := fun k ↦ xInf_top (φ.symm k)
  let b : Fin N → Fin 3 → ℂ := fun k ↦ sInf_top (φ.symm k)
  let a_bot : Fin N → ℂ := fun k ↦ xInf_bot (ψ.symm k)
  let b_bot : Fin N → Fin 3 → ℂ := fun k ↦ sInf_bot (ψ.symm k)
  have hx_top_p : ∀ k, Tendsto (fun t ↦ x t (φ.symm k) - ((v k * t : ℝ) : ℂ)) atTop (𝓝 (a k)) :=
    fun k ↦ by simpa only [hφ (φ.symm k), Equiv.apply_symm_apply] using hx_top (φ.symm k)
  have hx_bot_p : ∀ k,
      Tendsto (fun t ↦ x t (ψ.symm k) - ((v k * t : ℝ) : ℂ)) atBot (𝓝 (a_bot k)) := fun k ↦ by
    simpa only [hψ (ψ.symm k), Equiv.apply_symm_apply] using hx_bot (ψ.symm k)
  have hm_top := match_asymptotics_of_probe hsol hP hv_inj hL tendsto_abs_atTop_atTop
    (fun k ↦ hx_top_im (φ.symm k)) (fun k ↦ hs_top_ne (φ.symm k)) hx_top_p (fun k ↦ hs_top _)
  have hm_bot := match_asymptotics_of_probe hsol hP hv_inj hL tendsto_abs_atBot_atTop
    (fun k ↦ hx_bot_im (ψ.symm k)) (fun k ↦ hs_bot_ne (ψ.symm k)) hx_bot_p (fun k ↦ hs_bot _)
  have ha_eq : a_bot = a := funext fun k ↦ (hm_bot k).1.trans (hm_top k).1.symm
  have hb_eq : b_bot = b := funext fun k ↦ pauliC_injective ((hm_bot k).2.trans (hm_top k).2.symm)
  have hx_bot_a : ∀ k, Tendsto (fun t ↦ x t (ψ.symm k) - ((v k * t : ℝ) : ℂ)) atBot (𝓝 (a k)) :=
    ha_eq ▸ hx_bot_p
  have hs_bot_b : ∀ k, Tendsto (fun t ↦ s t (ψ.symm k)) atBot (𝓝 (b k)) :=
    hb_eq ▸ fun k ↦ hs_bot (ψ.symm k)
  refine ⟨a, b, φ, ψ, fun k ↦ ⟨(hm_top k).1, hx_top_im (φ.symm k)⟩,
    fun k ↦ ⟨(hm_top k).2, hs_top_ne (φ.symm k)⟩, fun k ↦ ⟨hx_top_p k, hs_top (φ.symm k)⟩,
    fun k ↦ ⟨hx_bot_a k, hs_bot_b k⟩, fun r hr ha_im ↦ ?_, ?_⟩
  · obtain ⟨hBt, hHt⟩ := hsob_top r hr hx_top_im
    obtain ⟨hBb, hHb⟩ := hsob_bot r hr hx_bot_im
    refine ⟨hBt.congr fun t ↦ ?_, hHt.congr fun t ↦ ?_, hBb.congr fun t ↦ ?_,
      hHb.congr fun t ↦ ?_⟩
    · rw [show ∀ pf, ratSolPerturbBessel r hr sInf_top (fun j ↦ ((v_top j * t : ℝ) : ℂ) +
          xInf_top j) pf = ratSolPerturbBessel r hr b (fun k ↦ a k + ((v k * t : ℝ) : ℂ))
          (fun k ↦ by simpa using ha_im k) from fun pf ↦
        (ratSolPerturbBessel_comp_equiv r hr φ.symm sInf_top _ pf).symm.trans
          (ratSolPerturbBessel_congr r hr _ _ rfl (funext fun k ↦ by
            simp [a, hφ (φ.symm k), add_comm]))]
    · rw [show ∀ pf, ratSolPerturbLp sInf_top (fun j ↦ ((v_top j * t : ℝ) : ℂ) + xInf_top j) pf =
          ratSolPerturbLp b (fun k ↦ a k + ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)
        from fun pf ↦ (ratSolPerturbLp_comp_equiv φ.symm sInf_top _ pf).symm.trans
          (ratSolPerturbLp_congr _ _ rfl (funext fun k ↦ by simp [a, hφ (φ.symm k), add_comm]))]
    · rw [show ∀ pf, ratSolPerturbBessel r hr sInf_bot (fun j ↦ xInf_bot j +
          ((v_bot j * t : ℝ) : ℂ)) pf = ratSolPerturbBessel r hr b (fun k ↦ a k +
          ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k) from fun pf ↦
        (ratSolPerturbBessel_comp_equiv r hr ψ.symm sInf_bot _ pf).symm.trans
          (ratSolPerturbBessel_congr r hr _ _ hb_eq (funext fun k ↦ by
            rw [← ha_eq]; simp [a_bot, hψ (ψ.symm k)]))]
    · rw [show ∀ pf, ratSolPerturbLp sInf_bot (fun j ↦ xInf_bot j + ((v_bot j * t : ℝ) : ℂ)) pf =
          ratSolPerturbLp b (fun k ↦ a k + ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)
        from fun pf ↦ (ratSolPerturbLp_comp_equiv ψ.symm sInf_bot _ pf).symm.trans
          (ratSolPerturbLp_congr _ _ hb_eq (funext fun k ↦ by
            rw [← ha_eq]; simp [a_bot, hψ (ψ.symm k)]))]
  · intro aPlus aMinus bPlus bMinus φPlus φMinus hxP hsP hxM hsM
    obtain ⟨haP, hbP⟩ := eq_of_tendsto_linear_shift hv_inj tendsto_abs_atTop_atTop
      hx_top_p (fun k ↦ hs_top (φ.symm k)) hxP hsP
    obtain ⟨haM, hbM⟩ := eq_of_tendsto_linear_shift hv_inj tendsto_abs_atBot_atTop
      hx_bot_a hs_bot_b hxM hsM
    refine ⟨haP, haM, hbP, hbM, fun t u ↦ ?_⟩
    subst haP haM hbP hbM; exact ⟨rfl, rfl⟩

/-- **Triviality of the Scattering Map** (`thm:scatteringTrivial`): any global rational HWM
solution with non-singular spectrum scatters in $H^r(\mathbb{R})$ and $\dot{H}^r(\mathbb{R})$ as
both $t \to +\infty$ and $t \to -\infty$ to the same rational asymptotic soliton profile for every
$r \ge 0$. -/
theorem theorem_scatteringTrivial {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    (hspec : HasNonSingularSpectrum hsol) :
    ∃ (v : Fin N → ℝ) (a : Fin N → ℂ) (b : Fin N → Fin 3 → ℂ) (φ ψ : Equiv.Perm (Fin N)),
      Function.Injective v ∧ (∀ k, 0 < (a k).im) ∧ (∀ k, b k ≠ 0) ∧
      (∀ k, Tendsto (fun t ↦ x t (φ.symm k) - ((v k * t : ℝ) : ℂ)) atTop (𝓝 (a k))) ∧
      (∀ k, Tendsto (fun t ↦ s t (φ.symm k)) atTop (𝓝 (b k))) ∧
      (∀ k, Tendsto (fun t ↦ x t (ψ.symm k) - ((v k * t : ℝ) : ℂ)) atBot (𝓝 (a k))) ∧
      (∀ k, Tendsto (fun t ↦ s t (ψ.symm k)) atBot (𝓝 (b k))) ∧
      (∀ (r : ℝ) (hr : 0 ≤ r) (ha_im : ∀ k, 0 < (a k).im),
        Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (fun j ↦ (hsol.constraints t
          (Set.mem_univ t)).2.1 j) - ratSolPerturbBessel r hr b (fun k ↦ a k +
          ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)‖) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) - ratSolPerturbLp b
          (fun k ↦ a k + ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)))
          atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (fun j ↦ (hsol.constraints t
          (Set.mem_univ t)).2.1 j) - ratSolPerturbBessel r hr b (fun k ↦ a k +
          ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)‖) atBot (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) - ratSolPerturbLp b
          (fun k ↦ a k + ((v k * t : ℝ) : ℂ)) (fun k ↦ by simpa using ha_im k)))
          atBot (𝓝 0)) := by
  obtain ⟨v, P, hP, hv_inj, hL⟩ := real_diag_of_hasNonSingularSpectrum hsol hspec
  obtain ⟨a, b, φ, ψ, ha, hb, htop, hbot, hsob, -⟩ :=
    theorem_scatteringMap_identity hsol hP hv_inj hL
  exact ⟨v, a, b, φ, ψ, hv_inj, fun k ↦ (ha k).2, fun k ↦ (hb k).2,
    fun k ↦ (htop k).1, fun k ↦ (htop k).2, fun k ↦ (hbot k).1, fun k ↦ (hbot k).2, hsob⟩

end Papers.arxiv_2502_08604
