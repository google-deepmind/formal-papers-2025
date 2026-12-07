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
public import Papers.arxiv_2502_08604.ScatteringConditions
public import Papers.arxiv_2502_08604.LocalCondition
public import Papers.arxiv_2502_08604.LocalExistence
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Creation of $N$-Soliton Solutions with Prescribed Approximate Spectrum

Formalization under standard Lean axioms of Section 3 and Theorem `thm:creationForN` from
Gaspard Ohlmann, "Scattering of Rational Solutions to the Half-Wave Maps Equation"
(arXiv:2502.08604):
1. Approximate initial spins and poles (`approxSpin`, `approxPole`) matching target speeds
   $\omega_j$ with $|\omega_j| < 1$ up to $O(1/D)$ (`lemma_approx_initial_condition`).
2. Banach contraction `creationPhi` via `ContractingWith.fixedPoint` producing exact constraint
   solutions `SatisfiesConstraints` for $N \ge 2$, together with scale invariance of the canonical
   velocity factor (`inv_spinNormSq_smul_crossProduct_smul`).
3. Global forward existence and scattering of $N$-soliton solutions with asymptotic speeds and
   all-time velocities within $\varepsilon$ of any injective sub-unit spectrum
   (`theorem_creationForN`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate NNReal Topology
open Finset Filter

variable {N : ℕ}

/-! ### 1. Approximate Initial Data and `lemma_approx_initial_condition` -/

/-- Reference asymptotic spin $\mathbf{m}_0 = (0, 0, 1) \in \mathbb{S}^2$ used in the soliton
creation construction. -/
def creationM0 : Fin 3 → ℝ := ![0, 0, 1]

theorem creationM0_def : creationM0 = ![0, 0, 1] := by rfl

/-- Auxiliary vertical spin parameter $\gamma_j = \sqrt{1 - \omega_j^2}$ for $|\omega_j| < 1$. -/
def creationGamma (ω : Fin N → ℝ) (j : Fin N) : ℝ := Real.sqrt (1 - ω j ^ 2)

theorem creationGamma_def (ω : Fin N → ℝ) (j : Fin N) :
    creationGamma ω j = Real.sqrt (1 - ω j ^ 2) := by rfl

/-- Approximate initial spin vector $\mathbf{s}_j^0 = (1, -i \omega_j, i \gamma_j)$. -/
def approxSpin (ω : Fin N → ℝ) (j : Fin N) : Fin 3 → ℂ :=
  ![1, -Complex.I * (ω j : ℂ), Complex.I * (creationGamma ω j : ℂ)]

theorem approxSpin_def (ω : Fin N → ℝ) (j : Fin N) : approxSpin ω j =
    ![1, -Complex.I * (ω j : ℂ), Complex.I * (creationGamma ω j : ℂ)] := by rfl

/-- Approximate initial pole location $x_j^0(D) = D \omega_j + i \gamma_j^{-1}$. -/
def approxPole (ω : Fin N → ℝ) (D : ℝ) (j : Fin N) : ℂ :=
  ((D * ω j : ℝ) : ℂ) + Complex.I * ((creationGamma ω j)⁻¹ : ℂ)

theorem approxPole_def (ω : Fin N → ℝ) (D : ℝ) (j : Fin N) : approxPole ω D j =
    ((D * ω j : ℝ) : ℂ) + Complex.I * ((creationGamma ω j)⁻¹ : ℂ) := by rfl

/-- Minimum pairwise gap $\min_{j \neq k} |\omega_j - \omega_k|$ (zero when $N \le 1$). -/
def minOmegaGap (ω : Fin N → ℝ) : ℝ :=
  if h : (univ : Finset (Fin N)).offDiag.Nonempty then
    (univ : Finset (Fin N)).offDiag.inf' h (fun p ↦ |ω p.1 - ω p.2|) else 0

theorem minOmegaGap_def (ω : Fin N → ℝ) : minOmegaGap ω =
    if h : (univ : Finset (Fin N)).offDiag.Nonempty then
      (univ : Finset (Fin N)).offDiag.inf' h (fun p ↦ |ω p.1 - ω p.2|) else 0 := by rfl

/-- Minimum vertical spin parameter $\min_j \gamma_j$ (zero when $N = 0$). -/
def minCreationGamma (ω : Fin N → ℝ) : ℝ :=
  if h : (univ : Finset (Fin N)).Nonempty then
    (univ : Finset (Fin N)).inf' h (creationGamma ω) else 0

theorem minCreationGamma_def (ω : Fin N → ℝ) : minCreationGamma ω =
    if h : (univ : Finset (Fin N)).Nonempty then
      (univ : Finset (Fin N)).inf' h (creationGamma ω) else 0 := by rfl

theorem creationM0_dot_self : dotProduct creationM0 creationM0 = 1 := by
  simp [creationM0_def, dotProduct, Fin.sum_univ_three]

theorem creationGamma_pos {ω : Fin N → ℝ} {j : Fin N} (hω : |ω j| < 1) :
    0 < creationGamma ω j := by
  rw [creationGamma_def, Real.sqrt_pos]; nlinarith [abs_lt.mp hω]

theorem creationGamma_sq {ω : Fin N → ℝ} {j : Fin N} (hω : |ω j| < 1) :
    creationGamma ω j ^ 2 = 1 - ω j ^ 2 := by
  rw [creationGamma_def, Real.sq_sqrt (by nlinarith [abs_lt.mp hω])]

theorem approxSpin_ne_zero (ω : Fin N → ℝ) (j : Fin N) : approxSpin ω j ≠ 0 := fun h ↦ by
  have h0 := congr_fun h 0; simp [approxSpin_def] at h0

theorem approxSpin_dot_self {ω : Fin N → ℝ} {j : Fin N} (hω : |ω j| < 1) :
    dotProduct (approxSpin ω j) (approxSpin ω j) = 0 := by
  simp only [approxSpin_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hsq : ((creationGamma ω j : ℂ) ^ 2) = 1 - (ω j : ℂ) ^ 2 := by
    exact_mod_cast creationGamma_sq hω
  ring_nf; simp only [Complex.I_sq]; linear_combination -hsq

theorem approxSpin_normSq {ω : Fin N → ℝ} {j : Fin N} (hω : |ω j| < 1) :
    spinNormSq (approxSpin ω j) = 2 := by
  simp only [spinNormSq_def, approxSpin_def, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, norm_one, one_pow, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith [creationGamma_sq hω]

theorem approxSpin_norm {ω : Fin N → ℝ} {j : Fin N} (hω : |ω j| < 1) :
    spinNorm (approxSpin ω j) = Real.sqrt 2 := by
  rw [spinNorm_def, approxSpin_normSq hω]

theorem maxSpinNorm_approxSpin_le {ω : Fin N → ℝ} (hω : ∀ j, |ω j| < 1) :
    maxSpinNorm (approxSpin ω) ≤ Real.sqrt 2 :=
  (maxSpinNorm_le_iff (Real.sqrt_nonneg 2)).mpr fun j ↦ (approxSpin_norm (hω j)).le

theorem approxPole_im {ω : Fin N → ℝ} (D : ℝ) (j : Fin N) :
    (approxPole ω D j).im = (creationGamma ω j)⁻¹ := by
  simp [approxPole_def]

theorem approxPole_im_pos {ω : Fin N → ℝ} {j : Fin N} (hω : |ω j| < 1) (D : ℝ) :
    0 < (approxPole ω D j).im := by
  rw [approxPole_im]; exact inv_pos.mpr (creationGamma_pos hω)

theorem approxPole_re (ω : Fin N → ℝ) (D : ℝ) (j : Fin N) :
    (approxPole ω D j).re = D * ω j := by
  simp [approxPole_def]

theorem approxPole_injective {ω : Fin N → ℝ} (hω : Function.Injective ω) {D : ℝ} (hD : D ≠ 0) :
    Function.Injective (approxPole ω D) := fun j k h ↦ by
  have hre := congr_arg Complex.re h
  rw [approxPole_re, approxPole_re] at hre
  exact hω (mul_left_cancel₀ hD hre)

private lemma offDiag_nonempty_c (hN : 2 ≤ N) : (univ : Finset (Fin N)).offDiag.Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, by simp⟩⟩

private lemma minOmegaGap_pos (hN : 2 ≤ N) {ω : Fin N → ℝ} (hω : Function.Injective ω) :
    0 < minOmegaGap ω := by
  rw [minOmegaGap_def]; split_ifs with h
  · exact (lt_inf'_iff h).mpr fun _ hp ↦
      abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ (mem_offDiag.mp hp).2.2 (hω heq))
  · exact (h (offDiag_nonempty_c hN)).elim

private lemma minOmegaGap_le {ω : Fin N → ℝ} {j k : Fin N} (hjk : j ≠ k) :
    minOmegaGap ω ≤ |ω j - ω k| := by
  have hm : (j, k) ∈ (univ : Finset (Fin N)).offDiag :=
    mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩
  rw [minOmegaGap_def]; split_ifs with h
  · exact inf'_le (f := fun p : Fin N × Fin N ↦ |ω p.1 - ω p.2|) hm
  · exact (h ⟨(j, k), hm⟩).elim

private lemma minCreationGamma_pos (hN : 0 < N) {ω : Fin N → ℝ} (hω : ∀ j, |ω j| < 1) :
    0 < minCreationGamma ω := by
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  rw [minCreationGamma_def]; split_ifs
  exact (lt_inf'_iff hne).mpr fun j _ ↦ creationGamma_pos (hω j)

private lemma minCreationGamma_le (ω : Fin N → ℝ) (j : Fin N) :
    minCreationGamma ω ≤ creationGamma ω j := by
  rw [minCreationGamma_def]; split_ifs with h
  · exact inf'_le (f := creationGamma ω) (mem_univ j)
  · exact (h ⟨j, mem_univ j⟩).elim

private lemma crossProduct_approxSpin_conj (ω : Fin N → ℝ) (j : Fin N) :
    crossProduct (approxSpin ω j) (vecConj (approxSpin ω j)) =
      ![0, 2 * Complex.I * (creationGamma ω j : ℂ), 2 * Complex.I * (ω j : ℂ)] := by
  ext r; fin_cases r <;>
    (simp only [approxSpin_def, cross_apply, vecConj_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_mul, map_neg, map_one, Complex.conj_I,
      Complex.conj_ofReal, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
     ring)

private lemma poleVelocity_approx_self_term (ω : Fin N → ℝ) (j : Fin N) :
    (-Complex.I / 2) * dotProduct (crossProduct (approxSpin ω j) (vecConj (approxSpin ω j)))
        (vecReal creationM0) = (ω j : ℂ) := by
  rw [crossProduct_approxSpin_conj]
  simp only [creationM0_def, vecReal_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero, mul_zero, add_zero, zero_add,
    Complex.ofReal_one, mul_one]
  ring_nf; simp [Complex.I_sq]

private lemma dotProduct_approxSpin_self_term {ω : Fin N → ℝ} {j : Fin N} (hω : |ω j| < 1)
    (D : ℝ) :
    dotProduct (approxSpin ω j) (vecReal creationM0 +
      ((approxPole ω D j - conj (approxPole ω D j))⁻¹) • vecConj (approxSpin ω j)) = 0 := by
  have hγ_ne : (creationGamma ω j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (creationGamma_pos hω).ne'
  have hdiff : approxPole ω D j - conj (approxPole ω D j) =
      2 * Complex.I * ((creationGamma ω j : ℂ))⁻¹ := by
    simp only [approxPole_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_inv₀]
    ring
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_vecConj_self,
    approxSpin_normSq hω, hdiff]
  have hdot : dotProduct (approxSpin ω j) (vecReal creationM0) =
      Complex.I * (creationGamma ω j : ℂ) := by
    simp [approxSpin_def, creationM0_def, dotProduct, Fin.sum_univ_three]
  rw [hdot]; push_cast; field_simp [hγ_ne, Complex.I_ne_zero]
  ring_nf; simp [Complex.I_sq]

/-- Scale invariance of `(spinNormSq u)⁻¹ • (u × \bar{u})` under nonzero complex scaling. -/
theorem inv_spinNormSq_smul_crossProduct_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 3 → ℂ) :
    ((spinNormSq (c • u) : ℂ)⁻¹) • crossProduct (c • u) (vecConj (c • u)) =
      ((spinNormSq u : ℂ)⁻¹) • crossProduct u (vecConj u) := by
  have hcn : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  have hcc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hcr : crossProduct (c • u) (vecConj (c • u)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • crossProduct u (vecConj u) := by
    rw [vecConj_smul, map_smul, map_smul (f := crossProduct) c u, LinearMap.smul_apply,
      smul_smul, mul_comm (conj c) c, hcc]
  rw [spinNormSq_smul, Complex.ofReal_mul, hcr, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hcn, mul_one]

private lemma poleVelocity_scaled_approx_sub {ω : Fin N → ℝ} (hω : ∀ k, |ω k| < 1) (D : ℝ)
    {lam : Fin N → ℂ} {j : Fin N} (hl : lam j ≠ 0) :
    poleVelocity creationM0 (fun k ↦ lam k • approxSpin ω k) (approxPole ω D) j - (ω j : ℂ) =
      (-Complex.I / 2) * dotProduct (crossProduct (approxSpin ω j) (vecConj (approxSpin ω j)))
        (∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹) •
            (lam k • approxSpin ω k) +
          ∑ k ∈ univ.erase j, ((approxPole ω D j - conj (approxPole ω D k))⁻¹) •
            vecConj (lam k • approxSpin ω k)) := by
  have hsplit : spinFieldAt creationM0 (fun k ↦ lam k • approxSpin ω k) (approxPole ω D) j =
      vecReal creationM0 +
        (∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹) •
            (lam k • approxSpin ω k) +
         ∑ k ∈ univ.erase j, ((approxPole ω D j - conj (approxPole ω D k))⁻¹) •
            vecConj (lam k • approxSpin ω k)) +
        ((approxPole ω D j - conj (approxPole ω D j))⁻¹) •
          vecConj (lam j • approxSpin ω j) := by
    rw [spinFieldAt_def, ← add_sum_erase _ _ (mem_univ j)]; abel
  have hself0 : dotProduct (crossProduct (approxSpin ω j) (vecConj (approxSpin ω j)))
      (((approxPole ω D j - conj (approxPole ω D j))⁻¹) •
        vecConj (lam j • approxSpin ω j)) = 0 := by
    rw [vecConj_smul, smul_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm,
      dot_cross_self, mul_zero]
  rw [poleVelocity_def,
    show (-Complex.I / (spinNormSq (lam j • approxSpin ω j) : ℂ)) *
        dotProduct (crossProduct (lam j • approxSpin ω j)
          (vecConj (lam j • approxSpin ω j)))
          (spinFieldAt creationM0 (fun k ↦ lam k • approxSpin ω k) (approxPole ω D) j) =
      (-Complex.I) * dotProduct (((spinNormSq (lam j • approxSpin ω j) : ℂ)⁻¹) •
          crossProduct (lam j • approxSpin ω j) (vecConj (lam j • approxSpin ω j)))
        (spinFieldAt creationM0 (fun k ↦ lam k • approxSpin ω k) (approxPole ω D) j) by
      rw [smul_dotProduct, smul_eq_mul, div_eq_mul_inv]; ring,
    inv_spinNormSq_smul_crossProduct_smul hl, approxSpin_normSq (hω j),
    smul_dotProduct, smul_eq_mul, hsplit, dotProduct_add, dotProduct_add, hself0, add_zero,
    mul_add, mul_add, ← mul_assoc, ← mul_assoc, Complex.ofReal_ofNat,
    show (-Complex.I * ((2 : ℂ)⁻¹)) = -Complex.I / 2 by ring,
    poleVelocity_approx_self_term, add_sub_cancel_left]

private lemma approxPole_gap_ge {ω : Fin N → ℝ} {D : ℝ} (hD : 0 < D) {j k : Fin N}
    (hjk : j ≠ k) : D * minOmegaGap ω ≤ ‖approxPole ω D j - approxPole ω D k‖ := by
  have hre : D * minOmegaGap ω ≤ |(approxPole ω D j - approxPole ω D k).re| := by
    rw [Complex.sub_re, approxPole_re, approxPole_re, ← mul_sub, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (minOmegaGap_le hjk) hD.le
  exact hre.trans (Complex.abs_re_le_norm _)

private lemma norm_poleVelocity_scaled_sub_le (hN : 2 ≤ N) {ω : Fin N → ℝ}
    (hω_inj : Function.Injective ω) (hω_lt : ∀ k, |ω k| < 1) {D : ℝ} (hD : 0 < D)
    {lam : Fin N → ℂ} {B : ℝ} (hB : 0 ≤ B) (hlam_bd : ∀ k, ‖lam k‖ ≤ B)
    {j : Fin N} (hl : lam j ≠ 0) :
    ‖poleVelocity creationM0 (fun k ↦ lam k • approxSpin ω k) (approxPole ω D) j - (ω j : ℂ)‖ ≤
      2 * Real.sqrt 2 * (N : ℝ) * B / (D * minOmegaGap ω) := by
  set ν := minOmegaGap ω
  have hν : 0 < ν := minOmegaGap_pos hN hω_inj
  have hd : 0 < D * ν := mul_pos hD hν
  have hS : 0 ≤ B * Real.sqrt 2 := mul_nonneg hB (Real.sqrt_nonneg 2)
  have hsp : ∀ k, spinNorm (lam k • approxSpin ω k) ≤ B * Real.sqrt 2 := fun k ↦ by
    rw [spinNorm_smul, approxSpin_norm (hω_lt k)]
    exact mul_le_mul_of_nonneg_right (hlam_bd k) (Real.sqrt_nonneg 2)
  have hsum1 : spinNorm (∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹) •
      (lam k • approxSpin ω k)) ≤ (N : ℝ) * (B * Real.sqrt 2) / (D * ν) :=
    spinNorm_inv_sum_le hS hd j
      (fun k hk ↦ approxPole_gap_ge hD (ne_of_mem_erase hk).symm) hsp
  have hsum2 : spinNorm (∑ k ∈ univ.erase j, ((approxPole ω D j - conj (approxPole ω D k))⁻¹) •
      vecConj (lam k • approxSpin ω k)) ≤ (N : ℝ) * (B * Real.sqrt 2) / (D * ν) :=
    spinNorm_inv_sum_le (x := fun k ↦ conj (approxPole ω D k))
      (w := fun k ↦ vecConj (lam k • approxSpin ω k)) hS hd j
      (fun k hk ↦ (approxPole_gap_ge hD (ne_of_mem_erase hk).symm).trans
        (norm_sub_le_norm_sub_conj (approxPole_im_pos (hω_lt j) D)
          (approxPole_im_pos (hω_lt k) D)))
      (fun k ↦ by simpa only [spinNorm_conj] using hsp k)
  have hcr : spinNorm (crossProduct (approxSpin ω j) (vecConj (approxSpin ω j))) = 2 := by
    rw [spinNorm_crossProduct_conj_of_dotProduct_self_eq_zero (approxSpin_dot_self (hω_lt j)),
      approxSpin_normSq (hω_lt j)]
  rw [poleVelocity_scaled_approx_sub hω_lt D hl, norm_mul, norm_div, norm_neg, Complex.norm_I,
    show ‖(2 : ℂ)‖ = 2 by simp, one_div]
  have hdot := (norm_dotProduct_le_spinNorm_mul (crossProduct (approxSpin ω j)
    (vecConj (approxSpin ω j))) _).trans (mul_le_mul_of_nonneg_left
    ((spinNorm_add_le _ _).trans (add_le_add hsum1 hsum2)) (spinNorm_nonneg _))
  rw [hcr] at hdot
  exact (mul_le_mul_of_nonneg_left hdot (by positivity)).trans_eq (by ring)

/-- Lemma (Section 3): for any injective spectrum $(\omega_j)$ with $|\omega_j| < 1$ and
$\varepsilon > 0$, choosing the separation scale $D \ge D_0$ yields approximate initial data
satisfying $\|\mathbf{s}_j^0\| \le 10$, $|\dot{x}_j(0) - \omega_j| \le \varepsilon$,
$\mathbf{s}_j^0 \cdot \mathbf{s}_j^0 = 0$, and $|\mathbf{s}_j^0 \cdot \mathbf{F}_j| \le
\varepsilon$. -/
theorem lemma_approx_initial_condition (N : ℕ) {ω : Fin N → ℝ} (hω_inj : Function.Injective ω)
    (hω_lt : ∀ j, |ω j| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ > 0, ∀ D ≥ D₀,
      let m₀ := creationM0
      let s₀ := approxSpin ω
      let x₀ := approxPole ω D
      dotProduct m₀ m₀ = 1 ∧
      (∀ j, 0 < (x₀ j).im) ∧
      Function.Injective x₀ ∧
      (∀ j, s₀ j ≠ 0) ∧
      maxSpinNorm s₀ ≤ 10 ∧
      (∀ j, dotProduct (s₀ j) (s₀ j) = 0) ∧
      (∀ j, ‖poleVelocity m₀ s₀ x₀ j - (ω j : ℂ)‖ ≤ ε) ∧
      (∀ j, ‖dotProduct (s₀ j) (spinFieldAt m₀ s₀ x₀ j)‖ ≤ ε) := by
  by_cases hN : 2 ≤ N
  · set ν := minOmegaGap ω
    have hν : 0 < ν := minOmegaGap_pos hN hω_inj
    refine ⟨max (4 * (N : ℝ) / (ν * ε)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun D hD ↦ ?_⟩
    have hD_pos : 0 < D := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).trans_le hD
    have hD_bd : 4 * (N : ℝ) / (ν * ε) ≤ D := (le_max_left _ _).trans hD
    refine ⟨creationM0_dot_self, fun j ↦ approxPole_im_pos (hω_lt j) D,
      approxPole_injective hω_inj hD_pos.ne', approxSpin_ne_zero ω, ?_,
      fun j ↦ approxSpin_dot_self (hω_lt j), fun j ↦ ?_, fun j ↦ ?_⟩
    · refine (maxSpinNorm_approxSpin_le hω_lt).trans ?_
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    · have h1 := norm_poleVelocity_scaled_sub_le hN hω_inj hω_lt hD_pos zero_le_one
        (lam := fun _ ↦ 1) (fun _ ↦ norm_one.le) (one_ne_zero : (1 : ℂ) ≠ 0) (j := j)
      simp only [one_smul] at h1
      refine h1.trans ?_
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h2 : 2 * Real.sqrt 2 * (N : ℝ) * 1 / (D * ν) ≤ 4 * (N : ℝ) / (D * ν) := by
        refine div_le_div_of_nonneg_right ?_ (mul_pos hD_pos hν).le
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      refine h2.trans ?_
      rw [div_le_iff₀ (mul_pos hD_pos hν)]
      have h3 := (div_le_iff₀ (mul_pos hν hε)).mp hD_bd
      nlinarith
    · have hsplit : spinFieldAt creationM0 (approxSpin ω) (approxPole ω D) j =
          (vecReal creationM0 + ((approxPole ω D j - conj (approxPole ω D j))⁻¹) •
            vecConj (approxSpin ω j)) +
          (∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹) • approxSpin ω k +
           ∑ k ∈ univ.erase j, ((approxPole ω D j - conj (approxPole ω D k))⁻¹) •
            vecConj (approxSpin ω k)) := by
        rw [spinFieldAt_def, ← add_sum_erase _ _ (mem_univ j)]; abel
      rw [hsplit, dotProduct_add, dotProduct_approxSpin_self_term (hω_lt j) D, zero_add]
      have hd : 0 < D * ν := mul_pos hD_pos hν
      have hsum1 : spinNorm (∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹) •
          approxSpin ω k) ≤ (N : ℝ) * Real.sqrt 2 / (D * ν) :=
        spinNorm_inv_sum_le (Real.sqrt_nonneg 2) hd j
          (fun k hk ↦ approxPole_gap_ge hD_pos (ne_of_mem_erase hk).symm)
          (fun k ↦ (approxSpin_norm (hω_lt k)).le)
      have hsum2 : spinNorm (∑ k ∈ univ.erase j,
          ((approxPole ω D j - conj (approxPole ω D k))⁻¹) • vecConj (approxSpin ω k)) ≤
          (N : ℝ) * Real.sqrt 2 / (D * ν) :=
        spinNorm_inv_sum_le (x := fun k ↦ conj (approxPole ω D k))
          (w := fun k ↦ vecConj (approxSpin ω k)) (Real.sqrt_nonneg 2) hd j
          (fun k hk ↦ (approxPole_gap_ge hD_pos (ne_of_mem_erase hk).symm).trans
            (norm_sub_le_norm_sub_conj (approxPole_im_pos (hω_lt j) D)
              (approxPole_im_pos (hω_lt k) D)))
          (fun k ↦ by simpa only [spinNorm_conj] using (approxSpin_norm (hω_lt k)).le)
      have hdot := (norm_dotProduct_le_spinNorm_mul (approxSpin ω j) _).trans
        (mul_le_mul_of_nonneg_left ((spinNorm_add_le _ _).trans (add_le_add hsum1 hsum2))
          (spinNorm_nonneg (approxSpin ω j)))
      rw [approxSpin_norm (hω_lt j)] at hdot
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsimp : Real.sqrt 2 * ((N : ℝ) * Real.sqrt 2 / (D * ν) +
          (N : ℝ) * Real.sqrt 2 / (D * ν)) = 4 * (N : ℝ) / (D * ν) := by
        calc Real.sqrt 2 * ((N : ℝ) * Real.sqrt 2 / (D * ν) + (N : ℝ) * Real.sqrt 2 / (D * ν))
            = 2 * (N : ℝ) * (Real.sqrt 2 * Real.sqrt 2) / (D * ν) := by ring
          _ = 4 * (N : ℝ) / (D * ν) := by rw [h2]; ring
      rw [hsimp] at hdot
      refine hdot.trans ?_
      rw [div_le_iff₀ hd]
      have h3 := (div_le_iff₀ (mul_pos hν hε)).mp hD_bd
      nlinarith
  · refine ⟨1, one_pos, fun D hD ↦ ?_⟩
    have hD_pos : 0 < D := one_pos.trans_le hD
    have herase : ∀ j : Fin N, (univ : Finset (Fin N)).erase j = ∅ := fun j ↦ by
      rw [eq_empty_iff_forall_notMem]; intro k hk; exact (ne_of_mem_erase hk) (by omega)
    refine ⟨creationM0_dot_self, fun j ↦ approxPole_im_pos (hω_lt j) D,
      approxPole_injective hω_inj hD_pos.ne', approxSpin_ne_zero ω, ?_,
      fun j ↦ approxSpin_dot_self (hω_lt j), fun j ↦ ?_, fun j ↦ ?_⟩
    · refine (maxSpinNorm_approxSpin_le hω_lt).trans ?_
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    · have hv := poleVelocity_scaled_approx_sub hω_lt D (lam := fun _ ↦ 1)
        (one_ne_zero : (1 : ℂ) ≠ 0) (j := j)
      simp only [one_smul, herase j, sum_empty, add_zero, dotProduct_zero, mul_zero] at hv
      rw [hv, norm_zero]; exact hε.le
    · have hsf : spinFieldAt creationM0 (approxSpin ω) (approxPole ω D) j =
          vecReal creationM0 + ((approxPole ω D j - conj (approxPole ω D j))⁻¹) •
            vecConj (approxSpin ω j) := by
        rw [spinFieldAt_def, herase j, sum_empty, add_zero,
          ← add_sum_erase _ _ (mem_univ j), herase j, sum_empty, add_zero]
      rw [hsf, dotProduct_approxSpin_self_term (hω_lt j) D, norm_zero]; exact hε.le

/-! ### 2. Banach Contraction and Exact Constraint Solution ($N \ge 2$) -/

/-- Fixed-point operator $\Phi_D$ on scaling factors $\lambda : \mathrm{Fin}\, N \to \mathbb{C}$
for solving the exact $\mathbb{S}^2$ constraint at the poles $x_j^0(D)$. -/
def creationPhi (ω : Fin N → ℝ) (D : ℝ) (lam : Fin N → ℂ) (j : Fin N) : ℂ :=
  1 + conj ((Complex.I * (creationGamma ω j : ℂ))⁻¹ *
    (∑ k ∈ univ.erase j,
      ((approxPole ω D j - approxPole ω D k)⁻¹ * dotProduct (approxSpin ω j) (approxSpin ω k)) *
        lam k +
     ∑ k ∈ univ.erase j,
      ((approxPole ω D j - conj (approxPole ω D k))⁻¹ *
        dotProduct (approxSpin ω j) (vecConj (approxSpin ω k))) * conj (lam k)))

theorem creationPhi_def (ω : Fin N → ℝ) (D : ℝ) (lam : Fin N → ℂ) (j : Fin N) :
    creationPhi ω D lam j = 1 + conj ((Complex.I * (creationGamma ω j : ℂ))⁻¹ *
      (∑ k ∈ univ.erase j,
        ((approxPole ω D j - approxPole ω D k)⁻¹ * dotProduct (approxSpin ω j) (approxSpin ω k)) *
          lam k +
       ∑ k ∈ univ.erase j,
        ((approxPole ω D j - conj (approxPole ω D k))⁻¹ *
          dotProduct (approxSpin ω j) (vecConj (approxSpin ω k))) * conj (lam k))) := by rfl

private lemma creationPhi_zero (ω : Fin N → ℝ) (D : ℝ) :
    creationPhi ω D 0 = fun _ ↦ 1 := funext fun j ↦ by
  simp [creationPhi_def]

private lemma dotProduct_scaled_approx_iff {ω : Fin N → ℝ} (hω : ∀ j, |ω j| < 1) (D : ℝ)
    {lam : Fin N → ℂ} {j : Fin N} (hl : lam j ≠ 0) :
    dotProduct (lam j • approxSpin ω j)
        (spinFieldAt creationM0 (fun k ↦ lam k • approxSpin ω k) (approxPole ω D) j) = 0 ↔
      lam j = creationPhi ω D lam j := by
  have hsplit : spinFieldAt creationM0 (fun k ↦ lam k • approxSpin ω k) (approxPole ω D) j =
      vecReal creationM0 + ((approxPole ω D j - conj (approxPole ω D j))⁻¹) •
        vecConj (lam j • approxSpin ω j) +
      (∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹) •
          (lam k • approxSpin ω k) +
       ∑ k ∈ univ.erase j, ((approxPole ω D j - conj (approxPole ω D k))⁻¹) •
          vecConj (lam k • approxSpin ω k)) := by
    rw [spinFieldAt_def, ← add_sum_erase _ _ (mem_univ j)]; abel
  set z₀ : ℂ := Complex.I * (creationGamma ω j : ℂ)
  have hz₀ : z₀ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (creationGamma_pos (hω j)).ne')
  set R : ℂ :=
    ∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹ *
      dotProduct (approxSpin ω j) (approxSpin ω k)) * lam k +
    ∑ k ∈ univ.erase j, ((approxPole ω D j - conj (approxPole ω D k))⁻¹ *
      dotProduct (approxSpin ω j) (vecConj (approxSpin ω k))) * conj (lam k)
  have hdot_main : dotProduct (approxSpin ω j)
      (vecReal creationM0 + ((approxPole ω D j - conj (approxPole ω D j))⁻¹) •
        vecConj (lam j • approxSpin ω j)) = z₀ - z₀ * conj (lam j) := by
    have hγ_ne : (creationGamma ω j : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (creationGamma_pos (hω j)).ne'
    have hdiff : approxPole ω D j - conj (approxPole ω D j) =
        2 * Complex.I * ((creationGamma ω j : ℂ))⁻¹ := by
      simp only [approxPole_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_inv₀]
      ring
    have hdot0 : dotProduct (approxSpin ω j) (vecReal creationM0) = z₀ := by
      simp [z₀, approxSpin_def, creationM0_def, dotProduct, Fin.sum_univ_three]
    rw [dotProduct_add, hdot0, vecConj_smul, smul_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_vecConj_self, approxSpin_normSq (hω j), hdiff]
    dsimp only [z₀]; push_cast; field_simp [hγ_ne, Complex.I_ne_zero]
    ring_nf; simp [Complex.I_sq]
  have hdot_R : dotProduct (approxSpin ω j)
      (∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹) •
          (lam k • approxSpin ω k) +
       ∑ k ∈ univ.erase j, ((approxPole ω D j - conj (approxPole ω D k))⁻¹) •
          vecConj (lam k • approxSpin ω k)) = R := by
    rw [dotProduct_add, dotProduct_sum, dotProduct_sum]
    congr 1 <;> refine sum_congr rfl fun k _ ↦ ?_
    · rw [smul_smul, dotProduct_smul, smul_eq_mul]; ring
    · rw [vecConj_smul, smul_smul, dotProduct_smul, smul_eq_mul]; ring
  rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hl, hsplit, dotProduct_add,
    hdot_main, hdot_R, creationPhi_def]
  change z₀ - z₀ * conj (lam j) + R = 0 ↔ lam j = 1 + conj (z₀⁻¹ * R)
  constructor
  · intro h
    have h1 : conj (lam j) = 1 + z₀⁻¹ * R := by
      apply mul_left_cancel₀ hz₀
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hz₀, one_mul]
      linear_combination -h
    have h2 := congr_arg (starRingEnd ℂ) h1
    simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_conj, map_add,
      map_one] using h2
  · intro h
    have h1 := congr_arg (starRingEnd ℂ) h
    simp only [map_add, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
    rw [h1, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hz₀, one_mul]; ring

private lemma creationPhi_dist_le (hN : 2 ≤ N) {ω : Fin N → ℝ}
    (hω_inj : Function.Injective ω) (hω_lt : ∀ j, |ω j| < 1) {D : ℝ} (hD : 0 < D)
    (lam μ : Fin N → ℂ) :
    dist (creationPhi ω D lam) (creationPhi ω D μ) ≤
      (4 * (N : ℝ) / (D * minOmegaGap ω * minCreationGamma ω)) * dist lam μ := by
  set ν := minOmegaGap ω; set γMin := minCreationGamma ω
  have hν : 0 < ν := minOmegaGap_pos hN hω_inj
  have hγ : 0 < γMin := minCreationGamma_pos (by omega) hω_lt
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have hdiff : creationPhi ω D lam j - creationPhi ω D μ j =
      conj ((Complex.I * (creationGamma ω j : ℂ))⁻¹ *
        (∑ k ∈ univ.erase j, ((approxPole ω D j - approxPole ω D k)⁻¹ *
            dotProduct (approxSpin ω j) (approxSpin ω k)) * (lam k - μ k) +
         ∑ k ∈ univ.erase j, ((approxPole ω D j - conj (approxPole ω D k))⁻¹ *
            dotProduct (approxSpin ω j) (vecConj (approxSpin ω k))) * conj (lam k - μ k))) := by
    simp only [creationPhi_def, add_sub_add_left_eq_sub, ← map_sub, ← mul_sub]
    congr 2; rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
    congr 1 <;> refine sum_congr rfl fun k _ ↦ by (try simp only [map_sub]); ring
  rw [Pi.sub_apply, hdiff, Complex.norm_conj, norm_mul, norm_inv, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (creationGamma_pos (hω_lt j))]
  have hinv_le : (creationGamma ω j)⁻¹ ≤ γMin⁻¹ := inv_anti₀ hγ (minCreationGamma_le ω j)
  have hterm1 : ∀ k ∈ univ.erase j,
      ‖((approxPole ω D j - approxPole ω D k)⁻¹ *
        dotProduct (approxSpin ω j) (approxSpin ω k)) * (lam k - μ k)‖ ≤
      (2 / (D * ν)) * ‖lam - μ‖ := fun k hk ↦ by
    rw [norm_mul, norm_mul, norm_inv]
    have h1 := inv_anti₀ (mul_pos hD hν) (approxPole_gap_ge hD (ne_of_mem_erase hk).symm)
    have h2 : ‖dotProduct (approxSpin ω j) (approxSpin ω k)‖ ≤ 2 := by
      refine (norm_dotProduct_le_spinNorm_mul (approxSpin ω j) (approxSpin ω k)).trans ?_
      rw [approxSpin_norm (hω_lt j), approxSpin_norm (hω_lt k), Real.mul_self_sqrt (by norm_num)]
    have h3 : ‖lam k - μ k‖ ≤ ‖lam - μ‖ := norm_le_pi_norm (lam - μ) k
    calc ‖approxPole ω D j - approxPole ω D k‖⁻¹ *
          ‖dotProduct (approxSpin ω j) (approxSpin ω k)‖ * ‖lam k - μ k‖
        ≤ ((D * ν)⁻¹ * 2) * ‖lam - μ‖ :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
            (by positivity)
      _ = (2 / (D * ν)) * ‖lam - μ‖ := by ring
  have hterm2 : ∀ k ∈ univ.erase j,
      ‖((approxPole ω D j - conj (approxPole ω D k))⁻¹ *
        dotProduct (approxSpin ω j) (vecConj (approxSpin ω k))) * conj (lam k - μ k)‖ ≤
      (2 / (D * ν)) * ‖lam - μ‖ := fun k hk ↦ by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_conj]
    have hgap := (approxPole_gap_ge hD (ne_of_mem_erase hk).symm).trans
      (norm_sub_le_norm_sub_conj (approxPole_im_pos (hω_lt j) D)
        (approxPole_im_pos (hω_lt k) D))
    have h1 := inv_anti₀ (mul_pos hD hν) hgap
    have h2 : ‖dotProduct (approxSpin ω j) (vecConj (approxSpin ω k))‖ ≤ 2 := by
      refine (norm_dotProduct_le_spinNorm_mul (approxSpin ω j) _).trans ?_
      rw [spinNorm_conj, approxSpin_norm (hω_lt j), approxSpin_norm (hω_lt k),
        Real.mul_self_sqrt (by norm_num)]
    have h3 : ‖lam k - μ k‖ ≤ ‖lam - μ‖ := norm_le_pi_norm (lam - μ) k
    calc ‖approxPole ω D j - conj (approxPole ω D k)‖⁻¹ *
          ‖dotProduct (approxSpin ω j) (vecConj (approxSpin ω k))‖ * ‖lam k - μ k‖
        ≤ ((D * ν)⁻¹ * 2) * ‖lam - μ‖ :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
            (by positivity)
      _ = (2 / (D * ν)) * ‖lam - μ‖ := by ring
  have hcard : ((univ.erase j).card : ℝ) ≤ N := by
    exact_mod_cast (card_le_card (erase_subset j univ)).trans (by simp)
  have hsum_le : ∀ {f : Fin N → ℂ},
      (∀ k ∈ univ.erase j, ‖f k‖ ≤ (2 / (D * ν)) * ‖lam - μ‖) →
      ‖∑ k ∈ univ.erase j, f k‖ ≤ (2 * (N : ℝ) / (D * ν)) * ‖lam - μ‖ := fun hf ↦
    (norm_sum_le _ _).trans <| (sum_le_sum hf).trans <|
      (by rw [sum_const, nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hcard
        (by positivity)).trans_eq (by ring))
  have hs_all := (norm_add_le _ _).trans (add_le_add (hsum_le hterm1) (hsum_le hterm2))
  calc (creationGamma ω j)⁻¹ * ‖_ + _‖
      ≤ γMin⁻¹ * ((2 * (N : ℝ) / (D * ν)) * ‖lam - μ‖ + (2 * (N : ℝ) / (D * ν)) * ‖lam - μ‖) :=
        mul_le_mul hinv_le hs_all (norm_nonneg _) (inv_nonneg.mpr hγ.le)
    _ = (4 * (N : ℝ) / (D * ν * γMin)) * ‖lam - μ‖ := by ring

/-- Banach contraction property of `creationPhi ω D` with constant `1 / 2` for $N \ge 2$ and
sufficiently large $D$. -/
theorem creationPhi_contractingWith (hN : 2 ≤ N) {ω : Fin N → ℝ}
    (hω_inj : Function.Injective ω) (hω_lt : ∀ j, |ω j| < 1) {D : ℝ}
    (hD : 8 * (N : ℝ) / (minOmegaGap ω * minCreationGamma ω) ≤ D) :
    ContractingWith (1 / 2 : ℝ≥0) (creationPhi ω D) := by
  set ν := minOmegaGap ω; set γMin := minCreationGamma ω
  have hν : 0 < ν := minOmegaGap_pos hN hω_inj
  have hγ : 0 < γMin := minCreationGamma_pos (by omega) hω_lt
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun lam μ ↦ ?_⟩
  have h1 := creationPhi_dist_le hN hω_inj hω_lt hD_pos lam μ
  have hK : 4 * (N : ℝ) / (D * ν * γMin) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos hD_pos hν) hγ) two_pos]
    have hD' := (div_le_iff₀ (mul_pos hν hγ)).mp hD
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right hK dist_nonneg)

/-- Exact constraint solution for $N \ge 2$ obtained from the Banach fixed point of
`creationPhi ω D`, together with uniform norm and initial velocity error bounds. -/
theorem exists_exact_initial_condition (hN : 2 ≤ N) {ω : Fin N → ℝ}
    (hω_inj : Function.Injective ω) (hω_lt : ∀ j, |ω j| < 1) {D : ℝ}
    (hD : 16 * (N : ℝ) / (minOmegaGap ω * minCreationGamma ω) ≤ D) :
    ∃ sStar : Fin N → Fin 3 → ℂ,
      SatisfiesConstraints creationM0 sStar (approxPole ω D) ∧
      (∀ j, sStar j ≠ 0) ∧
      (∀ j, spinNorm (sStar j) ≤ (3 / 2) * Real.sqrt 2) ∧
      maxSpinNorm sStar ≤ (3 / 2) * Real.sqrt 2 ∧
      (∀ j, ‖poleVelocity creationM0 sStar (approxPole ω D) j - (ω j : ℂ)‖ ≤
        3 * Real.sqrt 2 * (N : ℝ) / (D * minOmegaGap ω)) := by
  set ν := minOmegaGap ω; set γMin := minCreationGamma ω
  have hν : 0 < ν := minOmegaGap_pos hN hω_inj
  have hγ : 0 < γMin := minCreationGamma_pos (by omega) hω_lt
  have hD8 : 8 * (N : ℝ) / (ν * γMin) ≤ D :=
    (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (by positivity)).trans hD
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hΦ := creationPhi_contractingWith hN hω_inj hω_lt hD8
  let lam : Fin N → ℂ := hΦ.fixedPoint (creationPhi ω D)
  have hfix : creationPhi ω D lam = lam := hΦ.fixedPoint_isFixedPt
  have hdist_one : dist (fun _ : Fin N ↦ (1 : ℂ)) lam ≤ 1 / 2 := by
    have h0 : dist (fun _ : Fin N ↦ (1 : ℂ)) (creationPhi ω D (fun _ ↦ 1)) ≤
        4 * (N : ℝ) / (D * ν * γMin) := by
      have h' := creationPhi_dist_le hN hω_inj hω_lt hD_pos (0 : Fin N → ℂ) (fun _ ↦ 1)
      rw [creationPhi_zero] at h'
      have hnorm1 : dist (0 : Fin N → ℂ) (fun _ ↦ 1) = 1 := by
        rw [dist_eq_norm, zero_sub, norm_neg]
        exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le)
          (by simpa using norm_le_pi_norm (fun _ : Fin N ↦ (1 : ℂ)) ⟨0, by omega⟩)
      rwa [hnorm1, mul_one] at h'
    have h1 := (hΦ.dist_fixedPoint_le (fun _ : Fin N ↦ 1)).trans
      (div_le_div_of_nonneg_right h0 hΦ.one_sub_K_pos.le)
    have h1' : dist (fun _ : Fin N ↦ (1 : ℂ)) lam ≤ 8 * (N : ℝ) / (D * ν * γMin) := by
      refine h1.trans_eq ?_
      rw [show (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]; ring
    refine h1'.trans ?_
    rw [div_le_div_iff₀ (mul_pos (mul_pos hD_pos hν) hγ) two_pos]
    have hD' := (div_le_iff₀ (mul_pos hν hγ)).mp hD
    nlinarith
  have hlam_diff : ∀ j, ‖lam j - 1‖ ≤ 1 / 2 := fun j ↦ by
    have := norm_le_pi_norm ((fun _ : Fin N ↦ (1 : ℂ)) - lam) j
    rw [Pi.sub_apply, norm_sub_rev] at this
    exact this.trans (by simpa only [dist_eq_norm] using hdist_one)
  have hlam_ne : ∀ j, lam j ≠ 0 := fun j h0 ↦ by
    have := hlam_diff j; rw [h0, zero_sub, norm_neg, norm_one] at this; norm_num at this
  have hlam_bd : ∀ j, ‖lam j‖ ≤ 3 / 2 := fun j ↦ by
    have h1 := norm_add_le (lam j - 1) 1
    rw [sub_add_cancel] at h1
    linarith [hlam_diff j, norm_one (α := ℂ)]
  refine ⟨fun k ↦ lam k • approxSpin ω k,
    ⟨creationM0_dot_self, fun j ↦ approxPole_im_pos (hω_lt j) D,
     approxPole_injective hω_inj hD_pos.ne', fun j ↦ ?_, fun j ↦ ?_⟩,
    fun j ↦ smul_ne_zero (hlam_ne j) (approxSpin_ne_zero ω j), fun j ↦ ?_, ?_, fun j ↦ ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, approxSpin_dot_self (hω_lt j), smul_zero, smul_zero]
  · exact (dotProduct_scaled_approx_iff hω_lt D (hlam_ne j)).mpr (congr_fun hfix.symm j)
  · rw [spinNorm_smul, approxSpin_norm (hω_lt j)]
    exact mul_le_mul_of_nonneg_right (hlam_bd j) (Real.sqrt_nonneg 2)
  · refine (maxSpinNorm_le_iff (by positivity)).mpr fun j ↦ ?_
    rw [spinNorm_smul, approxSpin_norm (hω_lt j)]
    exact mul_le_mul_of_nonneg_right (hlam_bd j) (Real.sqrt_nonneg 2)
  · exact (norm_poleVelocity_scaled_sub_le hN hω_inj hω_lt hD_pos (by norm_num) hlam_bd
      (hlam_ne j)).trans_eq (by ring)

/-! ### 3. Main Creation Theorem (`thm:creationForN`, Section 1.2 & Section 3) -/

/-- Theorem `thm:creationForN` (Section 1.2 / Section 3, with sub-unit speed assumption
$|\omega_j| < 1$): for any $N \in \mathbb{N}$, $\varepsilon > 0$, and pairwise distinct speeds
$\omega_1, \dots, \omega_N \in (-1, 1)$, there exists a global-forward scattering rational
$N$-soliton solution $\mathbf{m}(t, x)$ whose asymptotic speeds $v_j$ and all-time pole
velocities $\dot{x}_j(t)$ ($t \ge 0$) stay within $\varepsilon$ of $\omega_j$. -/
theorem theorem_creationForN (N : ℕ) {ω : Fin N → ℝ} (hω_inj : Function.Injective ω)
    (hω_lt : ∀ j, |ω j| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m₀ : Fin 3 → ℝ) (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ),
      IsRationalHWMSolutionNonneg N m₀ s x ∧
      ScatteringConditionC3Distinct m₀ s x ∧
      (∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ),
        Function.Injective v ∧ (∀ j, 0 < (xInf j).im) ∧
        (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
        (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) ∧
        (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 (v j : ℂ))) ∧
        (∀ j, |v j - ω j| ≤ ε)) ∧
      (∀ t ≥ 0, ∀ j, ‖poleVelocity m₀ (s t) (x t) j - (ω j : ℂ)‖ ≤ ε) := by
  rcases (by omega : N = 0 ∨ N = 1 ∨ 2 ≤ N) with rfl | rfl | hN
  · refine ⟨creationM0, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j, ?_, ?_, ?_,
      fun _ _ j ↦ Fin.elim0 j⟩
    · refine (isRationalHWMSolutionOn_iff_ode (uniqueDiffOn_Ici 0)
        (fun _ _ ↦ ⟨creationM0_dot_self, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
          fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩)
        (fun _ _ j ↦ Fin.elim0 j) (fun _ _ j ↦ Fin.elim0 j)
        (fun _ _ j ↦ Fin.elim0 j)).mpr fun _ _ j ↦ Fin.elim0 j
    · exact (scatteringConditionC3Distinct_def creationM0 (fun _ j ↦ Fin.elim0 j)
          (fun _ j ↦ Fin.elim0 j)).mpr
        ⟨(fun j : Fin 0 ↦ (Fin.elim0 j : ℝ)), (fun j : Fin 0 ↦ (Fin.elim0 j : ℂ)),
          (fun j : Fin 0 ↦ (Fin.elim0 j : Fin 3 → ℂ)),
          fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
          fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    · exact ⟨(fun j : Fin 0 ↦ (Fin.elim0 j : ℝ)), (fun j : Fin 0 ↦ (Fin.elim0 j : ℂ)),
        (fun j : Fin 0 ↦ (Fin.elim0 j : Fin 3 → ℂ)),
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  · let s : ℝ → Fin 1 → Fin 3 → ℂ := fun _ ↦ approxSpin ω
    let x : ℝ → Fin 1 → ℂ := fun t j ↦ ((ω j * t : ℝ) : ℂ) + approxPole ω 1 j
    have herase : ∀ j : Fin 1, (univ : Finset (Fin 1)).erase j = ∅ := fun j ↦ by
      rw [eq_empty_iff_forall_notMem]; intro k hk
      exact (ne_of_mem_erase hk) (Subsingleton.elim k j)
    have hcons : ∀ t ∈ Set.Ici (0 : ℝ), SatisfiesConstraints creationM0 (s t) (x t) :=
      fun t _ ↦ by
      refine ⟨creationM0_dot_self, fun j ↦ ?_, fun j k _ ↦ Subsingleton.elim j k,
        fun j ↦ approxSpin_dot_self (hω_lt j), fun j ↦ ?_⟩
      · simpa [x, Complex.add_im, Complex.ofReal_im] using approxPole_im_pos (hω_lt j) 1
      · have hdiff : x t j - conj (x t j) = approxPole ω 1 j - conj (approxPole ω 1 j) := by
          simp only [x, map_add, Complex.conj_ofReal]; ring
        have hsf : spinFieldAt creationM0 (s t) (x t) j = vecReal creationM0 +
            ((approxPole ω 1 j - conj (approxPole ω 1 j))⁻¹) • vecConj (approxSpin ω j) := by
          rw [spinFieldAt_def, herase j, sum_empty, add_zero,
            ← add_sum_erase _ _ (mem_univ j), herase j, sum_empty, add_zero, hdiff]
        rw [hsf]; exact dotProduct_approxSpin_self_term (hω_lt j) 1
    have hs_ode : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : Fin 1,
        HasDerivWithinAt (fun τ ↦ s τ j) (spinODERhs (s t) (x t) j) (Set.Ici 0) t :=
      fun t _ j ↦ by
        rw [show spinODERhs (s t) (x t) j = 0 by
          rw [spinODERhs_def, herase j, sum_empty, smul_zero]]
        exact hasDerivWithinAt_const t (Set.Ici 0) (approxSpin ω j)
    have hv_eq : ∀ t : ℝ, ∀ j : Fin 1, poleVelocity creationM0 (s t) (x t) j = (ω j : ℂ) :=
      fun t j ↦ by
        have hself0 : dotProduct (crossProduct (approxSpin ω j) (vecConj (approxSpin ω j)))
            (((x t j - conj (x t j))⁻¹) • vecConj (approxSpin ω j)) = 0 := by
          rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, dot_cross_self, mul_zero]
        have hsf : spinFieldAt creationM0 (s t) (x t) j = vecReal creationM0 +
            ((x t j - conj (x t j))⁻¹) • vecConj (approxSpin ω j) := by
          rw [spinFieldAt_def, herase j, sum_empty, add_zero,
            ← add_sum_erase _ _ (mem_univ j), herase j, sum_empty, add_zero]
        rw [poleVelocity_def, show s t j = approxSpin ω j from rfl, approxSpin_normSq (hω_lt j),
          hsf, dotProduct_add, hself0, add_zero]
        simpa [div_eq_mul_inv] using poleVelocity_approx_self_term ω j
    have hx_ode : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : Fin 1,
        HasDerivWithinAt (fun τ ↦ x τ j) (poleVelocity creationM0 (s t) (x t) j)
          (Set.Ici 0) t := fun t _ j ↦ by
      rw [hv_eq t j]
      have hlin : HasDerivWithinAt (fun τ : ℝ ↦ ω j * τ) (ω j) (Set.Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Set.Ici 0)).const_mul (ω j)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hlin).add_const (approxPole ω 1 j)
    have hsol : IsRationalHWMSolutionNonneg 1 creationM0 s x :=
      (isRationalHWMSolutionOn_iff_ode (uniqueDiffOn_Ici 0) hcons
        (fun _ _ j ↦ approxSpin_ne_zero ω j) (fun t ht j ↦ (hs_ode t ht j).differentiableWithinAt)
        (fun t ht j ↦ (hx_ode t ht j).differentiableWithinAt)).mpr
        fun t ht j ↦ ⟨hs_ode t ht j, hx_ode t ht j⟩
    have hsub : ∀ j : Fin 1, (fun t ↦ x t j - ((ω j * t : ℝ) : ℂ)) =
        fun _ ↦ approxPole ω 1 j := fun j ↦ funext fun t ↦ by simp [x]
    refine ⟨creationM0, s, x, hsol,
      (scatteringConditionC3Distinct_def creationM0 s x).mpr
        ⟨ω, approxPole ω 1, approxSpin ω, hω_inj, fun j ↦ approxPole_im_pos (hω_lt j) 1,
          fun j ↦ by rw [hsub j]; exact tendsto_const_nhds,
          fun j ↦ tendsto_const_nhds, fun j ↦ by simp_rw [hv_eq]; exact tendsto_const_nhds⟩,
      ⟨ω, approxPole ω 1, approxSpin ω, hω_inj, fun j ↦ approxPole_im_pos (hω_lt j) 1,
        fun j ↦ by rw [hsub j]; exact tendsto_const_nhds,
        fun j ↦ tendsto_const_nhds, fun j ↦ by simp_rw [hv_eq]; exact tendsto_const_nhds,
        fun j ↦ by simp [hε.le]⟩,
      fun t _ j ↦ by rw [hv_eq t j, sub_self, norm_zero]; exact hε.le⟩
  · set ν := minOmegaGap ω; set γMin := minCreationGamma ω; set S' : ℝ := 3 * Real.sqrt 2
    have hν : 0 < ν := minOmegaGap_pos hN hω_inj
    have hγ : 0 < γMin := minCreationGamma_pos (by omega) hω_lt
    have hS' : 0 < S' := by positivity
    let D : ℝ := max (16 * (N : ℝ) / (ν * γMin))
      (max (12 * Real.sqrt 2 * (N : ℝ) / (ν * ε) + 1)
        (max (48 * Real.sqrt 2 * (N : ℝ) / ν ^ 2 + 1 / ν)
          (Real.sqrt (16 * (N : ℝ) * S' ^ 2 / (ν ^ 3 * ε)) + 1)))
    have hD16 : 16 * (N : ℝ) / (ν * γMin) ≤ D := le_max_left _ _
    have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD16
    have hD_eps : 12 * Real.sqrt 2 * (N : ℝ) / (ν * ε) ≤ D :=
      (le_add_of_nonneg_right zero_le_one).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hD_nu : 48 * Real.sqrt 2 * (N : ℝ) / ν ^ 2 + 1 / ν ≤ D :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hD_sq : Real.sqrt (16 * (N : ℝ) * S' ^ 2 / (ν ^ 3 * ε)) ≤ D :=
      (le_add_of_nonneg_right zero_le_one).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    obtain ⟨sStar, hcons₀, hsne₀, _, hmax_bd, hv_bd⟩ :=
      exists_exact_initial_condition hN hω_inj hω_lt hD16
    set x₀ := approxPole ω D
    have hv0_eps : ∀ j, ‖poleVelocity creationM0 sStar x₀ j - (ω j : ℂ)‖ ≤ ε / 2 := fun j ↦ by
      refine (hv_bd j).trans ?_
      rw [div_le_div_iff₀ (mul_pos hD_pos hν) two_pos]
      have h1 := (div_le_iff₀ (mul_pos hν hε)).mp hD_eps
      nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg (α := ℝ) N)]
    have hv0_nu : ∀ j, ‖poleVelocity creationM0 sStar x₀ j - (ω j : ℂ)‖ ≤ ν / 4 := fun j ↦ by
      refine (hv_bd j).trans ?_
      rw [div_le_div_iff₀ (mul_pos hD_pos hν) (by norm_num)]
      have h1 : 48 * Real.sqrt 2 * (N : ℝ) / ν ^ 2 ≤ D := by linarith [one_div_pos.mpr hν]
      have h2 := (div_le_iff₀ (sq_pos_of_pos hν)).mp h1
      nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg (α := ℝ) N)]
    have hre0_nu : ∀ j, |(poleVelocity creationM0 sStar x₀ j).re - ω j| ≤ ν / 4 := fun j ↦
      (show |(poleVelocity creationM0 sStar x₀ j).re - ω j| ≤
          ‖poleVelocity creationM0 sStar x₀ j - (ω j : ℂ)‖ by
        simpa only [Complex.sub_re, Complex.ofReal_re] using
          Complex.abs_re_le_norm (poleVelocity creationM0 sStar x₀ j - (ω j : ℂ))).trans
        (hv0_nu j)
    have hν_gap : ν / 2 ≤ minReVelGap creationM0 sStar x₀ :=
      (le_minReVelGap_iff hN _ _ _).mpr fun j k hjk ↦ by
        have h1 := minOmegaGap_le (ω := ω) hjk
        have h2 := hre0_nu j; have h3 := hre0_nu k; rw [abs_le] at h2 h3
        rcases le_total (ω k) (ω j) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h1
          have hsub : ν / 2 ≤ (poleVelocity creationM0 sStar x₀ j).re -
              (poleVelocity creationM0 sStar x₀ k).re := by linarith
          exact hsub.trans (le_abs_self _)
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h1
          have hsub : ν / 2 ≤ (poleVelocity creationM0 sStar x₀ k).re -
              (poleVelocity creationM0 sStar x₀ j).re := by linarith
          rw [abs_sub_comm]; exact hsub.trans (le_abs_self _)
    have hν_pos : 0 < minReVelGap creationM0 sStar x₀ := lt_of_lt_of_le (half_pos hν) hν_gap
    have hord : SameOrderAsSpeeds creationM0 sStar x₀ :=
      (sameOrderAsSpeeds_def creationM0 sStar x₀).mpr fun j k hlt ↦ by
        have hne : j ≠ k := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
        have hω_lt_jk : ω k < ω j := by
          by_contra hle; push Not at hle
          have hlt' : ω j < ω k := lt_of_le_of_ne hle (fun h ↦ hne (hω_inj h))
          have hgap : ν ≤ ω k - ω j := by
            have := minOmegaGap_le (ω := ω) hne
            rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt')] at this
          have h2 := hre0_nu j; have h3 := hre0_nu k; rw [abs_le] at h2 h3; linarith
        rw [approxPole_re, approxPole_re]; exact mul_lt_mul_of_pos_left hω_lt_jk hD_pos
    have hD_pole : D * ν ≤ minRePoleGap x₀ :=
      (le_minRePoleGap_iff hN x₀).mpr fun j k hjk ↦ by
        rw [approxPole_re, approxPole_re, ← mul_sub, abs_mul, abs_of_pos hD_pos]
        exact mul_le_mul_of_nonneg_left (minOmegaGap_le hjk) hD_pos.le
    have hα_pos : 0 < localAlpha creationM0 sStar x₀ := by
      rw [localAlpha_def, sub_pos]
      have hnum : 16 * (N : ℝ) * maxSpinNorm sStar ≤ 24 * Real.sqrt 2 * (N : ℝ) := by
        have hN0 : 0 ≤ (16 : ℝ) * (N : ℝ) := by positivity
        exact (mul_le_mul_of_nonneg_left hmax_bd hN0).trans_eq (by ring)
      have hfrac : 16 * (N : ℝ) * maxSpinNorm sStar / minReVelGap creationM0 sStar x₀ ≤
          48 * Real.sqrt 2 * (N : ℝ) / ν := by
        refine (div_le_div₀ (by positivity) hnum (half_pos hν) hν_gap).trans_eq ?_
        field_simp [hν.ne']; ring
      have hmul : 48 * Real.sqrt 2 * (N : ℝ) / ν + 1 ≤ D * ν := by
        have := mul_le_mul_of_nonneg_right hD_nu hν.le
        rw [add_mul, one_div_mul_cancel hν.ne',
          show 48 * Real.sqrt 2 * (N : ℝ) / ν ^ 2 * ν = 48 * Real.sqrt 2 * (N : ℝ) / ν by
            field_simp [hν.ne']] at this
        exact this
      linarith
    obtain ⟨s, x, hs0, hx0, hsol, hsep_re, _, hs_bd, hC3⟩ :=
      corollary_localAlpha hcons₀ hsne₀ hν_pos hord hα_pos
    have hv_all : ∀ t ≥ 0, ∀ j, ‖poleVelocity creationM0 (s t) (x t) j - (ω j : ℂ)‖ ≤ ε :=
      fun t ht j ↦ by
        have hS_t : ∀ τ ∈ Set.Icc 0 t, ∀ k, spinNorm (s τ k) ≤ S' := fun τ hτ k ↦
          (hs_bd τ hτ.1 k).trans (by linarith [hmax_bd])
        have hsep_t : ∀ τ ∈ Set.Icc 0 t, ∀ j' k', j' ≠ k' →
            D * ν + (ν / 4) * τ ≤ ‖x τ j' - x τ k'‖ := fun τ hτ j' k' hjk ↦ by
          have h1 := hsep_re τ hτ.1 j' k' hjk
          have h2 : D * ν + (ν / 4) * τ ≤ minRePoleGap x₀ +
              (minReVelGap creationM0 sStar x₀ / 2) * τ := by
            have := mul_le_mul_of_nonneg_right
              (show ν / 4 ≤ minReVelGap creationM0 sStar x₀ / 2 by linarith) hτ.1
            linarith
          exact (h2.trans h1).trans (by
            simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x τ j' - x τ k'))
        have hsub := norm_sub_le_of_deriv_le_inv_pow 1 (C := 4 * (N : ℝ) * S' ^ 2)
          (D := D * ν) (η := ν / 4) ht (by positivity) (by positivity)
          (fun τ hτ ↦ (hasDerivWithinAt_poleVelocity hsol (uniqueDiffOn_Ici 0) hτ.1 j).mono
            (fun _ h ↦ h.1))
          (fun τ hτ ↦ norm_poleAccel_le hS'.le (by nlinarith [hτ.1]) (hS_t τ hτ) (hsep_t τ hτ) j)
        rw [hs0, hx0, mul_zero, add_zero] at hsub
        have htail : 0 ≤ 4 * (N : ℝ) * S' ^ 2 /
            ((1 + 1 : ℝ) * (ν / 4) * (D * ν + ν / 4 * t) ^ 2) := by positivity
        have hbd_sq : 4 * (N : ℝ) * S' ^ 2 / ((1 + 1 : ℝ) * (ν / 4) * (D * ν) ^ 2) ≤ ε / 2 := by
          have hsq' : 16 * (N : ℝ) * S' ^ 2 / (ν ^ 3 * ε) ≤ D ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD_sq 2
            rwa [Real.sq_sqrt (by positivity)] at this
          have hsq'' := (div_le_iff₀ (mul_pos (pow_pos hν 3) hε)).mp hsq'
          rw [show 4 * (N : ℝ) * S' ^ 2 / ((1 + 1 : ℝ) * (ν / 4) * (D * ν) ^ 2) =
              8 * (N : ℝ) * S' ^ 2 / (ν ^ 3 * D ^ 2) by field_simp [hν.ne', hD_pos.ne']; ring,
            div_le_div_iff₀ (mul_pos (pow_pos hν 3) (sq_pos_of_pos hD_pos)) two_pos]
          linarith
        have hv_diff : ‖poleVelocity creationM0 (s t) (x t) j -
            poleVelocity creationM0 sStar x₀ j‖ ≤ ε / 2 := by linarith
        calc ‖poleVelocity creationM0 (s t) (x t) j - (ω j : ℂ)‖
            = ‖(poleVelocity creationM0 (s t) (x t) j - poleVelocity creationM0 sStar x₀ j) +
                (poleVelocity creationM0 sStar x₀ j - (ω j : ℂ))‖ := by ring_nf
          _ ≤ ‖poleVelocity creationM0 (s t) (x t) j - poleVelocity creationM0 sStar x₀ j‖ +
                ‖poleVelocity creationM0 sStar x₀ j - (ω j : ℂ)‖ := norm_add_le _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add hv_diff (hv0_eps j)
          _ = ε := add_halves ε
    obtain ⟨v, xInf, sInf, hv_inj, hxInf_im, hx_lim, hs_lim, hv_lim⟩ :=
      (scatteringConditionC3Distinct_def creationM0 s x).mp hC3
    have hv_lim_bd : ∀ j, |v j - ω j| ≤ ε := fun j ↦ by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
      exact le_of_tendsto ((hv_lim j).sub_const (ω j : ℂ)).norm
        (by filter_upwards [eventually_ge_atTop 0] with t ht; exact hv_all t ht j)
    exact ⟨creationM0, s, x, hsol,
      (scatteringConditionC3Distinct_def creationM0 s x).mpr
        ⟨v, xInf, sInf, hv_inj, hxInf_im, hx_lim, hs_lim, hv_lim⟩,
      ⟨v, xInf, sInf, hv_inj, hxInf_im, hx_lim, hs_lim, hv_lim, hv_lim_bd⟩, hv_all⟩

end Papers.arxiv_2502_08604
