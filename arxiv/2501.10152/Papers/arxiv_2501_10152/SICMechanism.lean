module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10152.DepolarizedMechanism

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Optimal Symmetric Utility, SIC-State Constructions, and Proposed QLDP Mechanism

Closed-form quantum Chernoff information of depolarized pure states, optimization and small-`ε`
asymptotic analysis of symmetric hypothesis-testing utility, symmetric informationally complete
(SIC) quantum states with explicit constructions in dimensions `2` and `3`, and closed-form
symmetric and asymmetric utilities for the proposed SIC-based `ε`-QLDP mechanism, corresponding to
Section V (Subsections V.B–V.C) and Sections VIII.2–VIII.3 of Nam, Park, Lee, and Bae
(`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.depolarizedOverlapG`,
  `Papers.arxiv_2501_10152.quantumChernoff_depolarizedPureState`,
  `Papers.arxiv_2501_10152.quantumSymmUtility_depolarizedPureMech`,
  `Papers.arxiv_2501_10152.quantumSymmUtility_depolarizedPureMech_of_Ioo`,
  `Papers.arxiv_2501_10152.max_quantumSymmUtility_depolarizedPureMech`,
  `Papers.arxiv_2501_10152.asymptoticsApprox_opt_depolarizedPureMech`:
  closed-form Chernoff information, optimal depolarizing parameter for symmetric utility, and
  small-`ε` asymptotics.
- `Papers.arxiv_2501_10152.IsSICStates`, `Papers.arxiv_2501_10152.tetrahedralSIC`,
  `Papers.arxiv_2501_10152.isSICStates_tetrahedralSIC`, `Papers.arxiv_2501_10152.hesseSIC`,
  `Papers.arxiv_2501_10152.isSICStates_hesseSIC`, `Papers.arxiv_2501_10152.IsSICSubset`,
  `Papers.arxiv_2501_10152.exists_sicSubset_of_le_nine`:
  SIC state families, explicit tetrahedral (`d = 2`) and Hesse (`d = 3`) SIC constructions, and
  SIC subsets for `2 ≤ v ≤ 9`.
- `Papers.arxiv_2501_10152.proposedQLDPMech`,
  `Papers.arxiv_2501_10152.isQLDP_proposedQLDPMech`,
  `Papers.arxiv_2501_10152.quantumSymmUtility_proposedQLDPMech_one`,
  `Papers.arxiv_2501_10152.quantumSymmUtility_proposedQLDPMech_sq`,
  `Papers.arxiv_2501_10152.quantumAsymmUtility_proposedQLDPMech_sq`:
  proposed SIC-based `ε`-QLDP mechanism `Q^*` and closed-form symmetric and asymmetric utilities.

## Source correspondence

- `draft.tex`, Section `\label{sec:Q_mech}`, Subsections
  `Choice of pure states` and
  `\label{sec:prop_mech}`, and Section `\label{sec:pfs}`,
  Subsections `\label{sec:Q_achiev_pf}` and `\label{sec:Q_achiev_proposed_pf}`
  (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2501_10152

private lemma ofReal_smul_mat {d : ℕ} (r : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (r : ℂ) • A = r • A := by
  ext i j; simp [Complex.real_smul]

private lemma offDiag_pair_nonempty {v : ℕ} (hv : 2 ≤ v) :
    {p : Fin v × Fin v | p.1 ≠ p.2}.Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩

private lemma sinh_half_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.sinh (ε / 2) := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -(ε / 2) < ε / 2)]

/-! ### Section 1: Closed-Form Chernoff Information and Optimal Symmetric Utility -/

section DepolarizedChernoff

/-- Overlap-depolarization function
`G(c, d, μ) = c + ((1 - c) / d) ((d - 2) μ + 2 √(μ (d - (d - 1) μ)))`. -/
def depolarizedOverlapG (c : ℝ) (d : ℕ) (μ : ℝ) : ℝ :=
  c + ((1 - c) / d) * ((d - 2 : ℝ) * μ + 2 * Real.sqrt (μ * (d - (d - 1 : ℝ) * μ)))

/-- Definitional unfolding of `depolarizedOverlapG`. -/
theorem depolarizedOverlapG_def (c : ℝ) (d : ℕ) (μ : ℝ) :
    depolarizedOverlapG c d μ =
      c + ((1 - c) / d) * ((d - 2 : ℝ) * μ + 2 * Real.sqrt (μ * (d - (d - 1 : ℝ) * μ))) := rfl

private def depolarizedKernelH (d : ℕ) (μ : ℝ) : ℝ :=
  ((d - 2 : ℝ) * μ + 2 * Real.sqrt (μ * (d - (d - 1 : ℝ) * μ))) / d

private lemma depolarizedOverlapG_eq (c : ℝ) (d : ℕ) (μ : ℝ) :
    depolarizedOverlapG c d μ = c + (1 - c) * depolarizedKernelH d μ := by
  rw [depolarizedOverlapG_def, depolarizedKernelH]; ring

private lemma two_sqrt_mul_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  rw [Real.sqrt_mul hx]
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]

private lemma depolarizedKernelH_le_one {d : ℕ} (hd : 2 ≤ d) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ (d : ℝ) / (d - 1)) : depolarizedKernelH d μ ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 ≤ (d : ℝ) - (d - 1 : ℝ) * μ := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) - 1)).mp hμ1; linarith
  have ham := two_sqrt_mul_le_add hμ0 hv
  dsimp only [depolarizedKernelH]; rw [div_le_one (by linarith)]; linarith

private lemma depolarizedKernelH_pos {d : ℕ} (hd : 2 ≤ d) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < (d : ℝ) / (d - 1)) : 0 < depolarizedKernelH d μ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 < (d : ℝ) - (d - 1 : ℝ) * μ := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) - 1)).mp hμ1; linarith
  dsimp only [depolarizedKernelH]
  exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hμ0.le)
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hμ0 hv)))) (by linarith)

private lemma depolarizedOverlapG_pos_of_Ioo {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 ≤ c)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < (d : ℝ) / (d - 1)) :
    0 < depolarizedOverlapG c d μ := by
  rw [depolarizedOverlapG_eq]
  have := depolarizedKernelH_pos hd hμ0 hμ1
  have := depolarizedKernelH_le_one hd hμ0.le hμ1.le
  nlinarith

private lemma depolarizedOverlapG_le_one {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc1 : c ≤ 1)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ (d : ℝ) / (d - 1)) :
    depolarizedOverlapG c d μ ≤ 1 := by
  rw [depolarizedOverlapG_eq]; have := depolarizedKernelH_le_one hd hμ0 hμ1; nlinarith

private lemma depolarizedOverlapG_mono_left {d : ℕ} (hd : 2 ≤ d) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ (d : ℝ) / (d - 1)) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    depolarizedOverlapG c₁ d μ ≤ depolarizedOverlapG c₂ d μ := by
  rw [depolarizedOverlapG_eq, depolarizedOverlapG_eq]
  have := depolarizedKernelH_le_one hd hμ0 hμ1; nlinarith

private lemma matRpow_depolarizedPureState {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : ‖ψ‖ = 1) (μ s : ℝ) :
    matRpow (depolarizedPureState ψ μ) s =
      (((1 - μ + μ / d) ^ s : ℝ) : ℂ) • rankOneMat ψ +
        (((μ / d) ^ s : ℝ) : ℂ) • (1 - rankOneMat ψ) := by
  rw [matRpow_def, depolarizedPureState_eq_smul_proj_add_smul_one_sub]
  exact cfc_smul_proj_add_smul_one_sub (rankOneMat_isHermitian ψ)
    (rankOneMat_mul_self_of_norm_eq_one hψ) (1 - μ + μ / d) (μ / d) (fun t : ℝ ↦ t ^ s)

private lemma re_trace_two_proj_comb {d : ℕ} {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (u₁ v₁ u₂ v₂ : ℝ) :
    RCLike.re ((((u₁ : ℂ) • rankOneMat ψ + (v₁ : ℂ) • (1 - rankOneMat ψ)) *
      ((u₂ : ℂ) • rankOneMat φ + (v₂ : ℂ) • (1 - rankOneMat φ))).trace) =
      pureOverlap ψ φ * (u₁ * u₂) + ((d : ℝ) - 2 + pureOverlap ψ φ) * (v₁ * v₂) +
        (1 - pureOverlap ψ φ) * (u₁ * v₂ + v₁ * u₂) := by
  let P := rankOneMat ψ; let Q := rankOneMat φ
  have h1 : (u₁ : ℂ) • P + (v₁ : ℂ) • (1 - P) = (v₁ : ℂ) • 1 + ((u₁ - v₁ : ℝ) : ℂ) • P := by
    rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
  have h2 : (u₂ : ℂ) • Q + (v₂ : ℂ) • (1 - Q) = (v₂ : ℂ) • 1 + ((u₂ - v₂ : ℝ) : ℂ) • Q := by
    rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
  have hmul : ((v₁ : ℂ) • 1 + ((u₁ - v₁ : ℝ) : ℂ) • P) *
      ((v₂ : ℂ) • 1 + ((u₂ - v₂ : ℝ) : ℂ) • Q) =
      ((v₁ * v₂ : ℝ) : ℂ) • 1 + ((v₁ * (u₂ - v₂) : ℝ) : ℂ) • Q +
        (((u₁ - v₁) * v₂ : ℝ) : ℂ) • P + (((u₁ - v₁) * (u₂ - v₂) : ℝ) : ℂ) • (P * Q) := by
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← Complex.ofReal_mul,
      add_assoc]
    rw [mul_comm v₂ v₁, mul_comm (u₂ - v₂) v₁, mul_comm v₂ (u₁ - v₁),
      mul_comm (u₂ - v₂) (u₁ - v₁)]
  rw [h1, h2, hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, trace_rankOneMat_of_norm_eq_one hψ,
    trace_rankOneMat_of_norm_eq_one hφ, trace_rankOneMat_mul_rankOneMat ψ φ]
  simp only [smul_eq_mul, mul_one, ← pureOverlap_def, map_add,
    RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, ← Complex.ofReal_pow]
  ring

private lemma rpow_mul_rpow_one_sub {x s : ℝ} (hx : 0 ≤ x) (hs0 : 0 < s) :
    x ^ s * x ^ (1 - s) = x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow hs0.ne', zero_mul]
  · rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]

/-- Closed-form quantum Chernoff information between two depolarized pure states:
`C(Q_ψ, Q_φ) = -log G(|⟨ψ, φ⟩|^2, d, μ)`. -/
theorem quantumChernoff_depolarizedPureState {d : ℕ} (hd : 2 ≤ d)
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ (d : ℝ) / (d - 1)) :
    quantumChernoff (depolarizedPureState ψ μ) (depolarizedPureState φ μ) =
      -Real.log (depolarizedOverlapG (pureOverlap ψ φ) d μ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ 1 - μ + μ / d := by
    have hdiv : μ * ((d : ℝ) - 1) / d ≤ 1 :=
      (div_le_one hd_pos).mpr ((le_div_iff₀ (by linarith)).mp hμ1)
    have heq : 1 - μ + μ / d = 1 - μ * ((d : ℝ) - 1) / d := by field_simp [hd_pos.ne']; ring
    linarith
  have hb : 0 ≤ μ / d := div_nonneg hμ0 hd_pos.le
  set a := 1 - μ + μ / d; set b := μ / d; set c := pureOverlap ψ φ
  have hc1 := pureOverlap_le_one hψ hφ
  have hab : a * b = μ * ((d : ℝ) - (d - 1 : ℝ) * μ) / d ^ 2 := by
    dsimp only [a, b]; field_simp [hd_pos.ne']; ring
  have hrad_nn : 0 ≤ μ * ((d : ℝ) - (d - 1 : ℝ) * μ) :=
    mul_nonneg hμ0 (by linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) - 1)).mp hμ1])
  have hG_eq : depolarizedOverlapG c d μ =
      c * a + ((d : ℝ) - 2 + c) * b + (1 - c) * (2 * Real.sqrt (a * b)) := by
    rw [hab, Real.sqrt_div hrad_nn, Real.sqrt_sq hd_pos.le, depolarizedOverlapG_def]
    dsimp only [a, b]; field_simp [hd_pos.ne']; ring
  have htr : ∀ s : ℝ,
      RCLike.re (matRpow (depolarizedPureState ψ μ) s *
        matRpow (depolarizedPureState φ μ) (1 - s)).trace =
        c * (a ^ s * a ^ (1 - s)) + ((d : ℝ) - 2 + c) * (b ^ s * b ^ (1 - s)) +
          (1 - c) * (a ^ s * b ^ (1 - s) + b ^ s * a ^ (1 - s)) := fun s ↦ by
    rw [matRpow_depolarizedPureState hψ μ s, matRpow_depolarizedPureState hφ μ (1 - s)]
    exact re_trace_two_proj_comb hψ hφ (a ^ s) (b ^ s) (a ^ (1 - s)) (b ^ (1 - s))
  have hhalf : RCLike.re (matRpow (depolarizedPureState ψ μ) (1 / 2) *
      matRpow (depolarizedPureState φ μ) (1 - 1 / 2)).trace = depolarizedOverlapG c d μ := by
    rw [htr (1 / 2), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, ← Real.sqrt_mul ha,
      ← Real.sqrt_mul hb, mul_comm b a, hG_eq]; ring
  rw [quantumChernoff_eq_neg_log_of_min (isDensityMatrix_depolarizedPureState hd hψ hμ0 hμ1)
    (isDensityMatrix_depolarizedPureState hd hφ hμ0 hμ1) (c := 1 / 2) ⟨by norm_num, by norm_num⟩]
  · rw [hhalf]
  · intro s hs; rw [hhalf, htr s]
    have hab1 : a + (d - 1 : ℝ) * b = 1 := by dsimp only [a, b]; field_simp [hd_pos.ne']; ring
    have hbdry : c * a + ((d : ℝ) - 2 + c) * b + (1 - c) * (a + b) = 1 := by
      calc c * a + ((d : ℝ) - 2 + c) * b + (1 - c) * (a + b)
          = a + (d - 1 : ℝ) * b := by ring
        _ = 1 := hab1
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp only [Real.rpow_zero, sub_zero, Real.rpow_one, one_mul]
      have hcomm : b + a = a + b := add_comm b a
      rw [hcomm, hbdry]; exact depolarizedOverlapG_le_one hd hc1 hμ0 hμ1
    rcases hs.2.eq_or_lt with rfl | hs1
    · simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
      rw [hbdry]; exact depolarizedOverlapG_le_one hd hc1 hμ0 hμ1
    · have ha_s := rpow_mul_rpow_one_sub ha hs0
      have hb_s := rpow_mul_rpow_one_sub hb hs0
      have hprod_eq : (a ^ s * b ^ (1 - s)) * (b ^ s * a ^ (1 - s)) = a * b := by
        calc (a ^ s * b ^ (1 - s)) * (b ^ s * a ^ (1 - s))
            = (a ^ s * a ^ (1 - s)) * (b ^ s * b ^ (1 - s)) := by ring
          _ = a * b := by rw [ha_s, hb_s]
      have ham : 2 * Real.sqrt (a * b) ≤ a ^ s * b ^ (1 - s) + b ^ s * a ^ (1 - s) := by
        rw [← hprod_eq]
        exact two_sqrt_mul_le_add (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
          (mul_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg ha _))
      rw [hG_eq, ha_s, hb_s]; nlinarith

/-- Symmetric utility of `depolarizedPureMech ψ μ` at `η = 1` equals
`-log G(maxPureOverlap ψ, d, μ)` whenever `G(minPureOverlap ψ, d, μ) > 0`. -/
theorem quantumSymmUtility_depolarizedPureMech {v d : ℕ} (hv : 2 ≤ v) (hd : 2 ≤ d)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ (d : ℝ) / (d - 1))
    (hG : 0 < depolarizedOverlapG (minPureOverlap ψ) d μ) :
    quantumSymmUtility v 1 (depolarizedPureMech ψ μ) =
      -Real.log (depolarizedOverlapG (maxPureOverlap ψ) d μ) := by
  rw [quantumSymmUtility_def]
  have hterm : ∀ p : Fin v × Fin v, p.1 ≠ p.2 →
      quantumChernoff (ensembleState (smoothedPointMass v 1 p.1) (depolarizedPureMech ψ μ))
        (ensembleState (smoothedPointMass v 1 p.2) (depolarizedPureMech ψ μ)) =
        -Real.log (depolarizedOverlapG (pureOverlap (ψ p.1) (ψ p.2)) d μ) := fun p _ ↦ by
    rw [ensembleState_smoothedPointMass_one, ensembleState_smoothedPointMass_one,
      depolarizedPureMech_apply, depolarizedPureMech_apply]
    exact quantumChernoff_depolarizedPureState hd (hψ p.1) (hψ p.2) hμ0 hμ1
  have hG_pos : ∀ p : Fin v × Fin v, p.1 ≠ p.2 →
      0 < depolarizedOverlapG (pureOverlap (ψ p.1) (ψ p.2)) d μ := fun p hp ↦
    lt_of_lt_of_le hG
      (depolarizedOverlapG_mono_left hd hμ0 hμ1 (minPureOverlap_le_pureOverlap ψ hp))
  let S : Set ℝ := (fun p : Fin v × Fin v ↦
    quantumChernoff (ensembleState (smoothedPointMass v 1 p.1) (depolarizedPureMech ψ μ))
      (ensembleState (smoothedPointMass v 1 p.2) (depolarizedPureMech ψ μ))) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}
  have hne : S.Nonempty := by obtain ⟨p, hp⟩ := offDiag_pair_nonempty hv; exact ⟨_, p, hp, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, x₁, hne₀, hmax⟩ := exists_pair_pureOverlap_eq_maxPureOverlap hv ψ
    refine csInf_le ⟨0, ?_⟩ ⟨(x₀, x₁), hne₀, ?_⟩
    · rintro _ ⟨p, _, rfl⟩
      exact quantumChernoff_nonneg
        (isDensityMatrix_ensembleState (smoothedPointMass_nonneg (by omega) zero_le_one le_rfl p.1)
          (sum_smoothedPointMass (by omega) 1 p.1) (isCQChannel_depolarizedPureMech hd hψ hμ0 hμ1))
        (isDensityMatrix_ensembleState (smoothedPointMass_nonneg (by omega) zero_le_one le_rfl p.2)
          (sum_smoothedPointMass (by omega) 1 p.2) (isCQChannel_depolarizedPureMech hd hψ hμ0 hμ1))
    · dsimp only; rw [hterm (x₀, x₁) hne₀, hmax]
  · refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩; dsimp only; rw [hterm p hp]
    exact neg_le_neg (Real.log_le_log (hG_pos p hp)
      (depolarizedOverlapG_mono_left hd hμ0 hμ1 (pureOverlap_le_maxPureOverlap hψ hp)))

/-- Symmetric utility of `depolarizedPureMech ψ μ` at `η = 1` for interior
`μ ∈ (0, d / (d - 1))`. -/
theorem quantumSymmUtility_depolarizedPureMech_of_Ioo {v d : ℕ} (hv : 2 ≤ v) (hd : 2 ≤ d)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < (d : ℝ) / (d - 1)) :
    quantumSymmUtility v 1 (depolarizedPureMech ψ μ) =
      -Real.log (depolarizedOverlapG (maxPureOverlap ψ) d μ) :=
  quantumSymmUtility_depolarizedPureMech hv hd hψ hμ0.le hμ1.le
    (depolarizedOverlapG_pos_of_Ioo hd (minPureOverlap_nonneg hv ψ) hμ0 hμ1)

private lemma depolarizedKernelH_concave {d : ℕ} (hd : 2 ≤ d) {μ₁ μ₂ t : ℝ}
    (hμ1_0 : 0 ≤ μ₁) (hμ1_1 : μ₁ ≤ (d : ℝ) / (d - 1))
    (hμ2_0 : 0 ≤ μ₂) (hμ2_1 : μ₂ ≤ (d : ℝ) / (d - 1))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * depolarizedKernelH d μ₁ + t * depolarizedKernelH d μ₂ ≤
      depolarizedKernelH d ((1 - t) * μ₁ + t * μ₂) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hq1 : 0 ≤ μ₁ * ((d : ℝ) - (d - 1 : ℝ) * μ₁) :=
    mul_nonneg hμ1_0 (by linarith [(le_div_iff₀ hd1_pos).mp hμ1_1])
  have hq2 : 0 ≤ μ₂ * ((d : ℝ) - (d - 1 : ℝ) * μ₂) :=
    mul_nonneg hμ2_0 (by linarith [(le_div_iff₀ hd1_pos).mp hμ2_1])
  set g₁ := Real.sqrt (μ₁ * ((d : ℝ) - (d - 1 : ℝ) * μ₁))
  set g₂ := Real.sqrt (μ₂ * ((d : ℝ) - (d - 1 : ℝ) * μ₂))
  have hident : ((1 - t) * μ₁ + t * μ₂) * ((d : ℝ) - (d - 1 : ℝ) * ((1 - t) * μ₁ + t * μ₂)) -
      ((1 - t) * g₁ + t * g₂) ^ 2 =
      t * (1 - t) * (((d : ℝ) - 1) * (μ₁ - μ₂) ^ 2 + (g₁ - g₂) ^ 2) +
        (1 - t) * (μ₁ * ((d : ℝ) - (d - 1 : ℝ) * μ₁) - g₁ ^ 2) +
        t * (μ₂ * ((d : ℝ) - (d - 1 : ℝ) * μ₂) - g₂ ^ 2) := by ring
  have hsq_le : ((1 - t) * g₁ + t * g₂) ^ 2 ≤
      ((1 - t) * μ₁ + t * μ₂) * ((d : ℝ) - (d - 1 : ℝ) * ((1 - t) * μ₁ + t * μ₂)) := by
    have hrhs : 0 ≤ t * (1 - t) * (((d : ℝ) - 1) * (μ₁ - μ₂) ^ 2 + (g₁ - g₂) ^ 2) +
        (1 - t) * (μ₁ * ((d : ℝ) - (d - 1 : ℝ) * μ₁) - g₁ ^ 2) +
        t * (μ₂ * ((d : ℝ) - (d - 1 : ℝ) * μ₂) - g₂ ^ 2) := by
      rw [Real.sq_sqrt hq1, Real.sq_sqrt hq2]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1),
        mul_nonneg (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ d)) (sq_nonneg (μ₁ - μ₂)),
        sq_nonneg (g₁ - g₂)]
    linarith
  have hsqrt_le : (1 - t) * g₁ + t * g₂ ≤
      Real.sqrt (((1 - t) * μ₁ + t * μ₂) * ((d : ℝ) - (d - 1 : ℝ) * ((1 - t) * μ₁ + t * μ₂))) := by
    calc (1 - t) * g₁ + t * g₂
        = Real.sqrt (((1 - t) * g₁ + t * g₂) ^ 2) :=
          (Real.sqrt_sq (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg _))
            (mul_nonneg ht0 (Real.sqrt_nonneg _)))).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq_le
  simp only [depolarizedKernelH, mul_div_assoc', ← add_div]
  rw [div_le_div_iff_of_pos_right (by linarith)]
  nlinarith

private lemma depolarizedParam_endpoints_repr {d : ℕ} (hd : 2 ≤ d) {c ε : ℝ} (hc1 : c ≤ 1)
    (hε : 0 < ε) :
    let s := Real.sinh (ε / 2); let k := Real.sqrt (1 - c); let R := Real.sqrt (s ^ 2 + k ^ 2)
    minDepolarizingParam d c ε = d * (R - s) / (d * R - (d - 2 : ℝ) * s) ∧
      maxDepolarizingParam d c ε = d * (R + s) / (d * R + (d - 2 : ℝ) * s) ∧
      depolarizedKernelH d (minDepolarizingParam d c ε) =
        ((d - 2 : ℝ) * (R - s) + 2 * k) / (d * R - (d - 2 : ℝ) * s) ∧
      depolarizedKernelH d (maxDepolarizingParam d c ε) =
        ((d - 2 : ℝ) * (R + s) + 2 * k) / (d * R + (d - 2 : ℝ) * s) := by
  intro s k R
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hs_pos : 0 < s := sinh_half_pos hε
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hk_sq : k ^ 2 = 1 - c := Real.sq_sqrt (sub_nonneg.mpr hc1)
  have hR_sq : R ^ 2 = s ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hs_le_R : s ≤ R := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
      _ ≤ Real.sqrt (s ^ 2 + k ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg k])
  have hD1_pos : 0 < (d : ℝ) * R - (d - 2 : ℝ) * s := by nlinarith
  have hD2_pos : 0 < (d : ℝ) * R + (d - 2 : ℝ) * s := by nlinarith
  have hsqrt_rad : Real.sqrt (1 + (1 - c) / s ^ 2) = R / s := by
    have heq : 1 + (1 - c) / s ^ 2 = (s ^ 2 + k ^ 2) / s ^ 2 := by
      rw [← hk_sq]; field_simp [hs_pos.ne']
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hs_pos.le]
  have hmin : minDepolarizingParam d c ε = d * (R - s) / (d * R - (d - 2 : ℝ) * s) := by
    rw [minDepolarizingParam_def, qldpRootMinus_def]
    change d * ((1 - Real.sqrt (1 + (1 - c) / s ^ 2)) / 2) /
      (d * ((1 - Real.sqrt (1 + (1 - c) / s ^ 2)) / 2) - 1) = _
    rw [hsqrt_rad]
    have hden_ne : (d : ℝ) * ((1 - R / s) / 2) - 1 ≠ 0 := by
      have : (d : ℝ) * ((1 - R / s) / 2) - 1 = -((d : ℝ) * R - (d - 2 : ℝ) * s) / (2 * s) := by
        field_simp [hs_pos.ne']; ring
      rw [this]; exact div_ne_zero (neg_ne_zero.mpr hD1_pos.ne') (by positivity)
    rw [div_eq_div_iff hden_ne hD1_pos.ne']
    field_simp [hs_pos.ne']; ring
  have hmax : maxDepolarizingParam d c ε = d * (R + s) / (d * R + (d - 2 : ℝ) * s) := by
    rw [maxDepolarizingParam_def, qldpRootPlus_def]
    change d * ((1 + Real.sqrt (1 + (1 - c) / s ^ 2)) / 2) /
      (d * ((1 + Real.sqrt (1 + (1 - c) / s ^ 2)) / 2) - 1) = _
    rw [hsqrt_rad]
    have hden_ne : (d : ℝ) * ((1 + R / s) / 2) - 1 ≠ 0 := by
      have : (d : ℝ) * ((1 + R / s) / 2) - 1 = ((d : ℝ) * R + (d - 2 : ℝ) * s) / (2 * s) := by
        field_simp [hs_pos.ne']; ring
      rw [this]; exact div_ne_zero hD2_pos.ne' (by positivity)
    rw [div_eq_div_iff hden_ne hD2_pos.ne']
    field_simp [hs_pos.ne']; ring
  refine ⟨hmin, hmax, ?_, ?_⟩
  · rw [hmin, depolarizedKernelH]; set D₁ := (d : ℝ) * R - (d - 2 : ℝ) * s
    have hrad : (d * (R - s) / D₁) * ((d : ℝ) - (d - 1 : ℝ) * (d * (R - s) / D₁)) =
        (d * k / D₁) ^ 2 := by
      have h1 : (d : ℝ) - (d - 1 : ℝ) * (d * (R - s) / D₁) = d * (R + s) / D₁ := by
        rw [eq_div_iff hD1_pos.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hD1_pos.ne']
        dsimp only [D₁]; ring
      rw [h1]; field_simp [hD1_pos.ne']; linear_combination hR_sq
    rw [hrad, Real.sqrt_sq (div_nonneg (mul_nonneg hd_pos.le hk_nn) hD1_pos.le)]
    field_simp [hd_pos.ne', hD1_pos.ne']
  · rw [hmax, depolarizedKernelH]; set D₂ := (d : ℝ) * R + (d - 2 : ℝ) * s
    have hrad : (d * (R + s) / D₂) * ((d : ℝ) - (d - 1 : ℝ) * (d * (R + s) / D₂)) =
        (d * k / D₂) ^ 2 := by
      have h1 : (d : ℝ) - (d - 1 : ℝ) * (d * (R + s) / D₂) = d * (R - s) / D₂ := by
        rw [eq_div_iff hD2_pos.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hD2_pos.ne']
        dsimp only [D₂]; ring
      rw [h1]; field_simp [hD2_pos.ne']; linear_combination hR_sq
    rw [hrad, Real.sqrt_sq (div_nonneg (mul_nonneg hd_pos.le hk_nn) hD2_pos.le)]
    field_simp [hd_pos.ne', hD2_pos.ne']

private lemma depolarizedKernelH_min_le_max {d : ℕ} (hd : 2 ≤ d) {c ε : ℝ} (hc1 : c ≤ 1)
    (hε : 0 < ε) :
    depolarizedKernelH d (minDepolarizingParam d c ε) ≤
      depolarizedKernelH d (maxDepolarizingParam d c ε) := by
  obtain ⟨_, _, hH1, hH2⟩ := depolarizedParam_endpoints_repr hd hc1 hε
  rw [hH1, hH2]
  set s := Real.sinh (ε / 2); set k := Real.sqrt (1 - c); set R := Real.sqrt (s ^ 2 + k ^ 2)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_pos : 0 < s := sinh_half_pos hε
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = s ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hs_le_R : s ≤ R := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
      _ ≤ R := Real.sqrt_le_sqrt (by linarith [sq_nonneg k])
  have hk_le_R : k ≤ R := by
    calc k = Real.sqrt (k ^ 2) := (Real.sqrt_sq hk_nn).symm
      _ ≤ R := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hident : ((d - 2 : ℝ) * (R + s) + 2 * k) * (d * R - (d - 2 : ℝ) * s) -
      ((d - 2 : ℝ) * (R - s) + 2 * k) * (d * R + (d - 2 : ℝ) * s) =
      4 * (d - 2 : ℝ) * s * (R - k) := by ring
  have hdiff : 0 ≤ 4 * (d - 2 : ℝ) * s * (R - k) :=
    mul_nonneg (mul_nonneg (by linarith) hs_pos.le) (sub_nonneg.mpr hk_le_R)
  linarith

/-- Optimal depolarizing parameter for `S^1(depolarizedPureMech ψ μ)` over the `ε`-QLDP interval:
the maximum is attained at `μ_* = minDepolarizingParam d (minPureOverlap ψ) ε`. -/
theorem max_quantumSymmUtility_depolarizedPureMech {v d : ℕ} (hv : 2 ≤ v) (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) :
    sSup ((fun μ : ℝ ↦ quantumSymmUtility v 1 (depolarizedPureMech ψ μ)) ''
      Icc (minDepolarizingParam d (minPureOverlap ψ) ε)
        (maxDepolarizingParam d (minPureOverlap ψ) ε)) =
      -Real.log (depolarizedOverlapG (maxPureOverlap ψ) d
        (minDepolarizingParam d (minPureOverlap ψ) ε)) := by
  set cmin := minPureOverlap ψ; set cmax := maxPureOverlap ψ
  set μmin := minDepolarizingParam d cmin ε; set μmax := maxDepolarizingParam d cmin ε
  have hc_min_nn := minPureOverlap_nonneg hv ψ; have hc_min_le1 := minPureOverlap_le_one hv hψ
  have hμ_le : μmin ≤ μmax := (minDepolarizingParam_lt_maxDepolarizingParam hd hc_min_le1 ε).le
  have hμ_min_nn := minDepolarizingParam_nonneg d hc_min_le1 ε
  have hμ_max_div := maxDepolarizingParam_le_div hd hc_min_le1 ε
  have hG_pos_of_mem : ∀ μ ∈ Icc μmin μmax, 0 < depolarizedOverlapG cmin d μ := fun μ hμ ↦ by
    rcases hc_min_le1.eq_or_lt with hc1 | hc_lt1
    · dsimp only [cmin]; rw [hc1, depolarizedOverlapG_eq]; norm_num
    · exact depolarizedOverlapG_pos_of_Ioo hd hc_min_nn
        (lt_of_lt_of_le (minDepolarizingParam_pos (by omega) hc_lt1 hε) hμ.1)
        (lt_of_le_of_lt hμ.2 (maxDepolarizingParam_lt_div hd hc_lt1 hε))
  have hutil : ∀ μ ∈ Icc μmin μmax,
      quantumSymmUtility v 1 (depolarizedPureMech ψ μ) = -Real.log (depolarizedOverlapG cmax d μ) :=
    fun μ hμ ↦ quantumSymmUtility_depolarizedPureMech hv hd hψ
      (hμ_min_nn.trans hμ.1) (hμ.2.trans hμ_max_div) (hG_pos_of_mem μ hμ)
  have hG_min_le : ∀ μ ∈ Icc μmin μmax,
      depolarizedOverlapG cmax d μmin ≤ depolarizedOverlapG cmax d μ := fun μ hμ ↦ by
    rw [depolarizedOverlapG_eq, depolarizedOverlapG_eq]
    have hH_end := depolarizedKernelH_min_le_max hd hc_min_le1 hε
    have hc_max_le1 := maxPureOverlap_le_one hv hψ
    have hH_le : depolarizedKernelH d μmin ≤ depolarizedKernelH d μ := by
      rcases hμ_le.eq_or_lt with heq | hlt
      · rw [le_antisymm (heq ▸ hμ.2) hμ.1]
      · set t := (μ - μmin) / (μmax - μmin)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hμ.1) (sub_pos.mpr hlt).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hμ.2 μmin)
        have hconv : (1 - t) * μmin + t * μmax = μ := by
          dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hconc := depolarizedKernelH_concave hd hμ_min_nn (hμ_le.trans hμ_max_div)
          (hμ_min_nn.trans hμ_le) hμ_max_div ht0 ht1
        rw [hconv] at hconc
        exact (by nlinarith : depolarizedKernelH d μmin ≤
          (1 - t) * depolarizedKernelH d μmin + t * depolarizedKernelH d μmax).trans hconc
    nlinarith
  have hG_star_pos : 0 < depolarizedOverlapG cmax d μmin :=
    lt_of_lt_of_le (hG_pos_of_mem μmin ⟨le_rfl, hμ_le⟩)
      (depolarizedOverlapG_mono_left hd hμ_min_nn (hμ_le.trans hμ_max_div)
        (minPureOverlap_le_maxPureOverlap hv hψ))
  have hub : ∀ y ∈ (fun μ : ℝ ↦ quantumSymmUtility v 1 (depolarizedPureMech ψ μ)) ''
      Icc μmin μmax, y ≤ -Real.log (depolarizedOverlapG cmax d μmin) := by
    rintro _ ⟨μ, hμ, rfl⟩; dsimp only; rw [hutil μ hμ]
    exact neg_le_neg (Real.log_le_log hG_star_pos (hG_min_le μ hμ))
  exact le_antisymm (csSup_le ⟨_, μmin, ⟨le_rfl, hμ_le⟩, rfl⟩ hub)
    (le_csSup ⟨-Real.log (depolarizedOverlapG cmax d μmin), hub⟩
      ⟨μmin, ⟨le_rfl, hμ_le⟩, hutil μmin ⟨le_rfl, hμ_le⟩⟩)

private lemma tendsto_sinh_half_div_id :
    Tendsto (fun ε : ℝ ↦ Real.sinh (ε / 2) / ε) (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2)) := by
  have hexp : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1))
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 1) := by
    simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hpos : Tendsto (fun ε : ℝ ↦ ε / 2)
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) := by
    have hc : Continuous (fun ε : ℝ ↦ ε / 2) := by fun_prop
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [mem_compl_iff, mem_singleton_iff]; linarith
  have hneg : Tendsto (fun ε : ℝ ↦ -(ε / 2))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) := by
    have hc : Continuous (fun ε : ℝ ↦ -(ε / 2)) := by fun_prop
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [mem_compl_iff, mem_singleton_iff]; linarith
  have hsum := ((hexp.comp hpos).add (hexp.comp hneg)).const_mul (1 / 4 : ℝ)
  dsimp only [Function.comp_def] at hsum
  have heq : (fun ε : ℝ ↦ (1 / 4 : ℝ) * ((ε / 2)⁻¹ * (Real.exp (ε / 2) - 1) +
      (-(ε / 2))⁻¹ * (Real.exp (-(ε / 2)) - 1))) = fun ε : ℝ ↦ Real.sinh (ε / 2) / ε := by
    ext ε; rw [Real.sinh_eq]
    by_cases hε : ε = 0
    · subst hε; simp
    · field_simp [hε]; ring
  rw [heq] at hsum; convert hsum using 2; norm_num

private lemma neg_log_one_sub_sandwiches {x : ℝ} (hx1 : x < 1) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x / (1 - x) := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  refine ⟨by linarith [Real.log_le_sub_one_of_pos h1x_pos], ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  rw [Real.log_inv] at h
  have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x_pos.ne']; ring
  linarith

/-- Small-`ε` asymptotic expansion of the optimal symmetric utility of `depolarizedPureMech ψ`,
upper bound `≤ 1 / (4 d)` on its leading coefficient, and characterization of equality by
uniform pairwise overlap. -/
theorem asymptoticsApprox_opt_depolarizedPureMech {v d : ℕ} (hv : 2 ≤ v) (hd : 2 ≤ d)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1)
    (hc_max : maxPureOverlap ψ < 1) :
    AsymptoticsApprox
        (fun ε ↦ -Real.log (depolarizedOverlapG (maxPureOverlap ψ) d
          (minDepolarizingParam d (minPureOverlap ψ) ε)))
        (fun ε ↦ (1 - maxPureOverlap ψ) / (4 * d * (1 - minPureOverlap ψ)) * ε ^ 2) ∧
      (1 - maxPureOverlap ψ) / (4 * d * (1 - minPureOverlap ψ)) ≤ 1 / (4 * d) ∧
      ((1 - maxPureOverlap ψ) / (4 * d * (1 - minPureOverlap ψ)) = 1 / (4 * d) ↔
        ∀ x x', x ≠ x' → pureOverlap (ψ x) (ψ x') = minPureOverlap ψ) := by
  have hc_min : minPureOverlap ψ < 1 :=
    (minPureOverlap_le_maxPureOverlap hv hψ).trans_lt hc_max
  set cmin := minPureOverlap ψ; set cmax := maxPureOverlap ψ
  set A := (1 - cmax) / (4 * d * (1 - cmin))
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hc_min_nn := minPureOverlap_nonneg hv ψ
  have hc_le := minPureOverlap_le_maxPureOverlap hv hψ
  have h1c_min_pos : 0 < 1 - cmin := sub_pos.mpr hc_min
  have h1c_max_pos : 0 < 1 - cmax := sub_pos.mpr hc_max
  have hA_pos : 0 < A := div_pos h1c_max_pos (by positivity)
  have hcoeff_le : A ≤ 1 / (4 * d) := by
    dsimp only [A]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hcoeff_eq : A = 1 / (4 * d) ↔
      ∀ x x', x ≠ x' → pureOverlap (ψ x) (ψ x') = cmin := by
    dsimp only [A]; rw [div_eq_div_iff (by positivity) (by positivity)]
    have heq_iff : (1 - cmax) * (4 * d) = 1 * (4 * d * (1 - cmin)) ↔ cmax = cmin := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
      have := mul_right_cancel₀ (by positivity : (4 : ℝ) * d ≠ 0)
        (by linarith : (1 - cmax) * (4 * d) = (1 - cmin) * (4 * d))
      linarith
    rw [heq_iff]
    refine ⟨fun h x x' hne ↦ le_antisymm ?_ (minPureOverlap_le_pureOverlap ψ hne), fun hall ↦ ?_⟩
    · rw [← h]; dsimp only [cmax]; exact pureOverlap_le_maxPureOverlap hψ hne
    · obtain ⟨x₀, x₁, hne₀, hmax⟩ := exists_pair_pureOverlap_eq_maxPureOverlap hv ψ
      dsimp only [cmax]; rw [← hmax, hall x₀ x₁ hne₀]
  refine ⟨?_, hcoeff_le, hcoeff_eq⟩
  rw [asymptoticsApprox_iff]
  set k := Real.sqrt (1 - cmin)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr h1c_min_pos
  have hk_sq : k ^ 2 = 1 - cmin := Real.sq_sqrt h1c_min_pos.le
  let δ : ℝ → ℝ := fun ε ↦ 1 - depolarizedOverlapG cmax d (minDepolarizingParam d cmin ε)
  have hδ_repr : ∀ ε : ℝ, 0 < ε →
      δ ε = (1 - cmax) * (2 * Real.sinh (ε / 2) ^ 2 /
        ((Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2) + k) *
          ((d : ℝ) * Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2) -
            (d - 2 : ℝ) * Real.sinh (ε / 2)))) := by
    intro ε hε
    obtain ⟨_, _, hH1, _⟩ := depolarizedParam_endpoints_repr hd hc_min.le hε
    dsimp only [δ]; rw [depolarizedOverlapG_eq, hH1]
    set s := Real.sinh (ε / 2); set R := Real.sqrt (s ^ 2 + k ^ 2)
    have hs_pos : 0 < s := sinh_half_pos hε
    have hR_sq : R ^ 2 = s ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
    have hs_le_R : s ≤ R := by
      calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
        _ ≤ R := Real.sqrt_le_sqrt (by linarith [sq_nonneg k])
    have hD1_pos : 0 < (d : ℝ) * R - (d - 2 : ℝ) * s := by nlinarith
    have hRk_pos : 0 < R + k := by positivity
    have h1_sub : 1 - ((d - 2 : ℝ) * (R - s) + 2 * k) / ((d : ℝ) * R - (d - 2 : ℝ) * s) =
        2 * s ^ 2 / ((R + k) * ((d : ℝ) * R - (d - 2 : ℝ) * s)) := by
      have hnum : (d : ℝ) * R - (d - 2 : ℝ) * s - ((d - 2 : ℝ) * (R - s) + 2 * k) =
          2 * (R - k) := by ring
      have hrat : 2 * (R - k) * (R + k) = 2 * s ^ 2 := by
        have : (R - k) * (R + k) = R ^ 2 - k ^ 2 := by ring
        linear_combination 2 * this + 2 * hR_sq
      field_simp [hD1_pos.ne', hRk_pos.ne']; linarith
    have heq : 1 - (cmax + (1 - cmax) *
        (((d - 2 : ℝ) * (R - s) + 2 * k) / ((d : ℝ) * R - (d - 2 : ℝ) * s))) =
        (1 - cmax) *
          (1 - ((d - 2 : ℝ) * (R - s) + 2 * k) / ((d : ℝ) * R - (d - 2 : ℝ) * s)) := by ring
    rw [heq, h1_sub]
  have hs_tend : Tendsto (fun ε : ℝ ↦ Real.sinh (ε / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.sinh (ε / 2)) :=
      Real.continuous_sinh.comp (continuous_id.div_const 2)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hR_tend : Tendsto (fun ε : ℝ ↦ Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds k) := by
    have hrad : Tendsto (fun ε : ℝ ↦ Real.sinh (ε / 2) ^ 2 + k ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (k ^ 2)) := by
      simpa using (hs_tend.pow 2).add tendsto_const_nhds
    simpa [Function.comp_def, Real.sqrt_sq hk_pos.le] using
      (Real.continuous_sqrt.tendsto (k ^ 2)).comp hrad
  have hden_tend : Tendsto (fun ε : ℝ ↦
      (Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2) + k) *
        ((d : ℝ) * Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2) - (d - 2 : ℝ) * Real.sinh (ε / 2)))
      (nhdsWithin 0 (Ioi 0)) (nhds ((2 * k) * (d * k))) := by
    have hlim : (k + k) * ((d : ℝ) * k - (d - 2 : ℝ) * 0) = (2 * k) * (d * k) := by ring
    rw [← hlim]
    exact (hR_tend.add (tendsto_const_nhds (x := k))).mul
      ((hR_tend.const_mul (d : ℝ)).sub (hs_tend.const_mul ((d - 2 : ℝ))))
  have hratio_tend : Tendsto (fun ε : ℝ ↦ δ ε / (A * ε ^ 2)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hlim_eq : (1 - cmax) / A * (2 * (1 / 2 : ℝ) ^ 2) * ((2 * k) * (d * k))⁻¹ = 1 := by
      have hkk : k * k = 1 - cmin := by rw [← sq, hk_sq]
      dsimp only [A]
      field_simp [h1c_max_pos.ne', h1c_min_pos.ne', hd_pos.ne', hk_pos.ne']; nlinarith
    have hprod := (((tendsto_sinh_half_div_id.pow 2).const_mul (2 : ℝ)).const_mul
      ((1 - cmax) / A)).mul (hden_tend.inv₀ (by positivity))
    have hprod' : Tendsto (fun ε : ℝ ↦
        (1 - cmax) / A * (2 * (Real.sinh (ε / 2) / ε) ^ 2) *
          ((Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2) + k) *
            ((d : ℝ) * Real.sqrt (Real.sinh (ε / 2) ^ 2 + k ^ 2) -
              (d - 2 : ℝ) * Real.sinh (ε / 2)))⁻¹)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      convert hprod using 2
      exact hlim_eq.symm
    refine hprod'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hδ_repr ε hε]; field_simp [hε.ne', hA_pos.ne']
  have hδ_tend : Tendsto δ (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hzero : Tendsto (fun ε : ℝ ↦ A * ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using
        (((continuous_id.tendsto (0 : ℝ)).pow 2).const_mul A).mono_left nhdsWithin_le_nhds
    have hmul := hratio_tend.mul hzero; rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne', hA_pos.ne']
  have hub_tend : Tendsto (fun ε : ℝ ↦ (δ ε / (A * ε ^ 2)) * (1 / (1 - δ ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hδ_tend; rw [sub_zero] at h1
    simpa using hratio_tend.mul (h1.inv₀ one_ne_zero)
  have hsand : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      δ ε ≤ -Real.log (depolarizedOverlapG cmax d (minDepolarizingParam d cmin ε)) ∧
        -Real.log (depolarizedOverlapG cmax d (minDepolarizingParam d cmin ε)) ≤
          δ ε / (1 - δ ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hμ0 := minDepolarizingParam_pos (by omega : 1 ≤ d) hc_min hε
    have hμ_div : minDepolarizingParam d cmin ε < (d : ℝ) / (d - 1) :=
      (minDepolarizingParam_lt_one d hc_min.le ε).trans
        (lt_of_lt_of_le (one_lt_maxDepolarizingParam hd hc_min.le ε)
          (maxDepolarizingParam_le_div hd hc_min.le ε))
    have hG_pos : 0 < depolarizedOverlapG cmax d (minDepolarizingParam d cmin ε) :=
      depolarizedOverlapG_pos_of_Ioo hd (hc_min_nn.trans hc_le) hμ0 hμ_div
    have hlog := neg_log_one_sub_sandwiches (x := δ ε) (by dsimp only [δ]; linarith)
    have hsub : 1 - δ ε = depolarizedOverlapG cmax d (minDepolarizingParam d cmin ε) := by
      dsimp only [δ]; ring
    rw [← hsub]; exact hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hratio_tend hub_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hsand] with ε (hε : 0 < ε) hs
    exact div_le_div_of_nonneg_right hs.1 (by positivity)
  · filter_upwards [self_mem_nhdsWithin, hsand] with ε (hε : 0 < ε) hs
    calc -Real.log (depolarizedOverlapG cmax d (minDepolarizingParam d cmin ε)) / (A * ε ^ 2)
        ≤ (δ ε / (1 - δ ε)) / (A * ε ^ 2) := div_le_div_of_nonneg_right hs.2 (by positivity)
      _ = (δ ε / (A * ε ^ 2)) * (1 / (1 - δ ε)) := by ring

end DepolarizedChernoff

/-! ### Section 2: SIC Quantum States and Explicit Constructions -/

section SICStates

/-- A family of `d^2` unit vectors `{|ψ_x⟩}_{x ∈ [d^2]}` in `ℂ^d` is a set of symmetric,
informationally complete (SIC) states if `∑_x |ψ_x⟩⟨ψ_x| = d I_d` and
`|⟨ψ_x, ψ_{x'}⟩|^2 = 1 / (d + 1)` for all `x ≠ x'`. -/
def IsSICStates (d : ℕ) (ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ x, ‖ψ x‖ = 1) ∧
    (∑ x : Fin (d ^ 2), rankOneMat (ψ x) = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    (∀ x x', x ≠ x' → pureOverlap (ψ x) (ψ x') = 1 / (d + 1 : ℝ))

/-- Definitional unfolding of `IsSICStates`. -/
theorem isSICStates_def (d : ℕ) (ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)) :
    IsSICStates d ψ =
      ((∀ x, ‖ψ x‖ = 1) ∧
        (∑ x : Fin (d ^ 2), rankOneMat (ψ x) = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
        (∀ x x', x ≠ x' → pureOverlap (ψ x) (ψ x') = 1 / (d + 1 : ℝ))) := rfl

/-- Characterization of `IsSICStates`. -/
@[simp, grind =]
theorem isSICStates_iff (d : ℕ) (ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)) :
    IsSICStates d ψ ↔
      (∀ x, ‖ψ x‖ = 1) ∧
        (∑ x : Fin (d ^ 2), rankOneMat (ψ x) = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
        (∀ x x', x ≠ x' → pureOverlap (ψ x) (ψ x') = 1 / (d + 1 : ℝ)) := Iff.rfl

private def sicOmega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma sicOmega_sq : sicOmega ^ 2 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [sq]; apply Complex.ext
  · simp [sicOmega]; ring_nf; rw [hs3]; norm_num
  · simp [sicOmega]; ring

private lemma sicOmega_cube : sicOmega ^ 3 = 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : sicOmega ^ 3 = sicOmega ^ 2 * sicOmega := by ring
  rw [h, sicOmega_sq]
  apply Complex.ext
  · simp [sicOmega]; ring_nf; rw [hs3]; norm_num
  · simp [sicOmega]; ring

private lemma sicOmega_pow_four : sicOmega ^ 4 = sicOmega := by
  calc sicOmega ^ 4 = sicOmega ^ 3 * sicOmega := by ring
    _ = sicOmega := by rw [sicOmega_cube, one_mul]

private lemma sicOmega_pow_mod (n : ℕ) : sicOmega ^ n = sicOmega ^ (n % 3) := by
  calc sicOmega ^ n
      = sicOmega ^ (3 * (n / 3) + n % 3) := by rw [Nat.div_add_mod]
    _ = (sicOmega ^ 3) ^ (n / 3) * sicOmega ^ (n % 3) := by rw [pow_add, pow_mul]
    _ = sicOmega ^ (n % 3) := by rw [sicOmega_cube, one_pow, one_mul]

private lemma one_add_sicOmega_add_sq : 1 + sicOmega + sicOmega ^ 2 = 0 := by
  rw [sicOmega_sq]; apply Complex.ext <;> simp [sicOmega] <;> ring

private lemma star_sicOmega : star sicOmega = sicOmega ^ 2 := by
  rw [sicOmega_sq]; apply Complex.ext
  · simp [sicOmega]
  · simp [sicOmega]; ring

private lemma sicOmega_mul_star : sicOmega * star sicOmega = 1 := by
  rw [star_sicOmega, ← pow_succ', sicOmega_cube]

private lemma norm_sicOmega : ‖sicOmega‖ = 1 := by
  have h1 : ‖sicOmega‖ ^ 2 = 1 := by
    have hre := congrArg RCLike.re sicOmega_mul_star
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      RCLike.one_re] at hre
    exact hre
  nlinarith [norm_nonneg sicOmega]

private lemma sum_sicOmega_pow_mul {m : ℕ} (hm : m % 3 ≠ 0) :
    ∑ q : Fin 3, sicOmega ^ (q.val * m) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, pow_zero]
  rw [sicOmega_pow_mod m, sicOmega_pow_mod (2 * m)]
  have hcases : (m % 3 = 1 ∧ (2 * m) % 3 = 2) ∨ (m % 3 = 2 ∧ (2 * m) % 3 = 1) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, pow_one]; exact one_add_sicOmega_add_sq
  · rw [h1, h2, pow_one]; linear_combination one_add_sicOmega_add_sq

/-- Explicit tetrahedral SIC state family of `4` unit vectors in `ℂ^2`. -/
def tetrahedralSIC : Fin (2 ^ 2) → EuclideanSpace ℂ (Fin 2) :=
  fun x ↦ (WithLp.equiv 2 (Fin 2 → ℂ)).symm
    (match x.val with
    | 0 => ![1, 0]
    | 1 => ![1 / (Real.sqrt 3 : ℂ), (Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)]
    | 2 => ![1 / (Real.sqrt 3 : ℂ),
        (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))]
    | _ => ![1 / (Real.sqrt 3 : ℂ),
        (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))])

private lemma tetrahedralSIC_ofLp (x : Fin (2 ^ 2)) :
    (tetrahedralSIC x).ofLp =
      match x.val with
      | 0 => ![1, 0]
      | 1 => ![1 / (Real.sqrt 3 : ℂ), (Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)]
      | 2 => ![1 / (Real.sqrt 3 : ℂ), sicOmega * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))]
      | _ => ![1 / (Real.sqrt 3 : ℂ),
          sicOmega ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))] := rfl

private lemma norm_sq_ofReal_sqrt (r : ℝ) (hr : 0 ≤ r) : ‖(Real.sqrt r : ℂ)‖ ^ 2 = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr]

private lemma tetrahedral_overlap_zero (k : Fin (2 ^ 2)) (hk : k ≠ 0) :
    pureOverlap (tetrahedralSIC 0) (tetrahedralSIC k) = 1 / 3 := by
  rw [pureOverlap_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  fin_cases k
  · exact absurd rfl hk
  all_goals
    simp [tetrahedralSIC_ofLp, dotProduct, Fin.sum_univ_two]

private lemma tetrahedral_overlap_phase {z₁ z₂ : ℂ}
    (hz : star z₁ * z₂ = sicOmega ∨ star z₁ * z₂ = sicOmega ^ 2) :
    pureOverlap ((WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![1 / (Real.sqrt 3 : ℂ), z₁ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))])
      ((WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![1 / (Real.sqrt 3 : ℂ), z₂ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))]) = 1 / 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hstar_s3 : star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hstar_s2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hs3_sq_c : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [pureOverlap_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change ‖star (![1 / (Real.sqrt 3 : ℂ), z₁ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))]) ⬝ᵥ
      ![1 / (Real.sqrt 3 : ℂ), z₂ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))]‖ ^ 2 = 1 / 3
  have hin : star (![1 / (Real.sqrt 3 : ℂ), z₁ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))]) ⬝ᵥ
      ![1 / (Real.sqrt 3 : ℂ), z₂ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))] =
      (1 + 2 * (star z₁ * z₂)) / 3 := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_div₀, star_one, star_mul', hstar_s3, hstar_s2]
    field_simp [hs3_ne]
    rw [hs2_sq_c, hs3_sq_c]
    ring
  rw [hin]
  rcases hz with h1 | h2
  · rw [h1]
    have hval : (1 + 2 * sicOmega) / 3 = ⟨0, Real.sqrt 3 / 3⟩ := by
      apply Complex.ext <;> simp [sicOmega] <;> ring
    rw [hval, Complex.sq_norm, Complex.normSq_apply]
    simp; ring_nf; rw [hs3]; norm_num
  · rw [h2]
    have hval : (1 + 2 * sicOmega ^ 2) / 3 = ⟨0, -Real.sqrt 3 / 3⟩ := by
      rw [sicOmega_sq]; apply Complex.ext <;> simp <;> ring
    rw [hval, Complex.sq_norm, Complex.normSq_apply]
    simp; ring_nf; rw [hs3]; norm_num

private lemma tetrahedral_overlap_lt {x x' : Fin (2 ^ 2)} (hlt : x < x') :
    pureOverlap (tetrahedralSIC x) (tetrahedralSIC x') = 1 / 3 := by
  have h4 : sicOmega ^ 2 * sicOmega ^ 2 = sicOmega := by
    calc sicOmega ^ 2 * sicOmega ^ 2 = sicOmega ^ 4 := by ring
      _ = sicOmega := sicOmega_pow_four
  have h12 : pureOverlap (tetrahedralSIC 1) (tetrahedralSIC 2) = 1 / 3 := by
    simpa [tetrahedralSIC, sicOmega] using
      tetrahedral_overlap_phase (z₁ := 1) (z₂ := sicOmega) (Or.inl (by simp))
  have h13 : pureOverlap (tetrahedralSIC 1) (tetrahedralSIC 3) = 1 / 3 := by
    simpa [tetrahedralSIC, sicOmega] using
      tetrahedral_overlap_phase (z₁ := 1) (z₂ := sicOmega ^ 2) (Or.inr (by simp))
  have h23 : pureOverlap (tetrahedralSIC 2) (tetrahedralSIC 3) = 1 / 3 := by
    simpa [tetrahedralSIC, sicOmega] using
      tetrahedral_overlap_phase (z₁ := sicOmega) (z₂ := sicOmega ^ 2)
        (Or.inl (by rw [star_sicOmega, h4]))
  have hlt_val : x.val < x'.val := hlt
  have hx'_lt : x'.val < 4 := x'.isLt
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with hx0 | hx1 | hx2
  · have hx0' : x = 0 := Fin.ext hx0
    subst hx0'; exact tetrahedral_overlap_zero x' hlt.ne'
  · have hx1' : x = 1 := Fin.ext hx1
    rcases (by omega : x'.val = 2 ∨ x'.val = 3) with hx'2 | hx'3
    · rw [hx1', show x' = ⟨2, by norm_num⟩ from Fin.ext hx'2]; exact h12
    · rw [hx1', show x' = ⟨3, by norm_num⟩ from Fin.ext hx'3]; exact h13
  · have hx2' : x = 2 := Fin.ext hx2
    have hx'3 : x' = ⟨3, by norm_num⟩ := Fin.ext (by dsimp; omega)
    rw [hx2', hx'3]; exact h23

/-- `tetrahedralSIC` forms a valid set of SIC states in dimension `2`. -/
theorem isSICStates_tetrahedralSIC : IsSICStates 2 tetrahedralSIC := by
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hstar_s3 : star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hstar_s2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hs3_mul : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h4 : sicOmega ^ 2 * sicOmega ^ 2 = sicOmega := by
    calc sicOmega ^ 2 * sicOmega ^ 2 = sicOmega ^ 4 := by ring
      _ = sicOmega := sicOmega_pow_four
  have hnorm : ∀ x : Fin (2 ^ 2), ‖tetrahedralSIC x‖ = 1 := fun x ↦ by
    have hsq : ‖tetrahedralSIC x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases x
      · simp [tetrahedralSIC_ofLp, Fin.sum_univ_two]
      all_goals
        suffices h : (1 / Real.sqrt 3) ^ 2 + (Real.sqrt 2 / Real.sqrt 3) ^ 2 = 1 by
          simpa [tetrahedralSIC_ofLp, Fin.sum_univ_two, norm_sicOmega,
            abs_of_nonneg (Real.sqrt_nonneg _)] using h
        rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
    nlinarith [norm_nonneg (tetrahedralSIC x)]
  refine ⟨hnorm, ?_, ?_⟩
  · ext i j
    simp only [Matrix.sum_apply, rankOneMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    change ∑ c : Fin 4, (tetrahedralSIC c).ofLp i * star ((tetrahedralSIC c).ofLp j) = _
    rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j
    · suffices h : (1 : ℂ) + (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ +
          (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ +
          (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = 2 by
        simpa [tetrahedralSIC_ofLp, hstar_s3] using h
      field_simp [hs3_ne]; linear_combination -1 * hs3_mul
    · suffices h : (Real.sqrt 3 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) +
          (Real.sqrt 3 : ℂ)⁻¹ * (sicOmega ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))) +
          (Real.sqrt 3 : ℂ)⁻¹ *
            ((sicOmega ^ 2) ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))) = 0 by
        simpa [tetrahedralSIC_ofLp, hstar_s3, hstar_s2, star_sicOmega] using h
      have hfac : (Real.sqrt 3 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) +
          (Real.sqrt 3 : ℂ)⁻¹ * (sicOmega ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))) +
          (Real.sqrt 3 : ℂ)⁻¹ * ((sicOmega ^ 2) ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))) =
          (Real.sqrt 3 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
            (1 + sicOmega ^ 2 + sicOmega ^ 2 * sicOmega ^ 2) := by ring
      rw [hfac, h4]
      linear_combination ((Real.sqrt 3 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))) *
        one_add_sicOmega_add_sq
    · suffices h : ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ +
          sicOmega * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ +
          sicOmega ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ = 0 by
        simpa [tetrahedralSIC_ofLp, hstar_s3, hstar_s2, star_sicOmega] using h
      have hfac : ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ +
          sicOmega * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ +
          sicOmega ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ =
          ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ *
            (1 + sicOmega + sicOmega ^ 2) := by ring
      rw [hfac, one_add_sicOmega_add_sq, mul_zero]
    · suffices h : ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
          ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) +
          sicOmega * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
            (sicOmega ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))) +
          sicOmega ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
            ((sicOmega ^ 2) ^ 2 * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ))) = 2 by
        simpa [tetrahedralSIC_ofLp, hstar_s3, hstar_s2, star_sicOmega] using h
      field_simp [hs3_ne]
      rw [show sicOmega ^ 6 = (sicOmega ^ 3) ^ 2 by ring, sicOmega_cube,
        show (Real.sqrt 2 : ℂ) ^ 2 = 2 by rw [sq]; exact hs2_mul,
        show (Real.sqrt 3 : ℂ) ^ 2 = 3 by rw [sq]; exact hs3_mul]
      norm_num
  · intro x x' hne; norm_num
    rcases lt_trichotomy x x' with h | rfl | h
    · exact tetrahedral_overlap_lt h
    · exact absurd rfl hne
    · exact (pureOverlap_comm _ _).trans (tetrahedral_overlap_lt h)

/-- Explicit Hesse SIC state family of `9` unit vectors in `ℂ^3`, generated as the
Weyl–Heisenberg orbit of `(0, 1, -1) / √2`. -/
def hesseSIC : Fin (3 ^ 2) → EuclideanSpace ℂ (Fin 3) :=
  fun x ↦
    let pq := finProdFinEquiv.symm (finCongr (by norm_num : 3 ^ 2 = 3 * 3) x)
    (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k : Fin 3 ↦
      (1 / (Real.sqrt 2 : ℂ)) * (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ (pq.2.val * (k - pq.1).val) *
        (![0, 1, -1] : Fin 3 → ℂ) (k - pq.1)

private def hesseBase : Fin 3 → ℂ := ![0, 1, -1]

private def hesseVec (p q : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k : Fin 3 ↦
    (1 / (Real.sqrt 2 : ℂ)) * sicOmega ^ (q.val * (k - p).val) * hesseBase (k - p)

private lemma hesseSIC_eq (x : Fin (3 ^ 2)) :
    hesseSIC x = hesseVec (finProdFinEquiv.symm (finCongr (by norm_num : 3 ^ 2 = 3 * 3) x)).1
      (finProdFinEquiv.symm (finCongr (by norm_num : 3 ^ 2 = 3 * 3) x)).2 := rfl

private lemma hesseVec_ofLp (p q k : Fin 3) :
    (hesseVec p q).ofLp k =
      (1 / (Real.sqrt 2 : ℂ)) * sicOmega ^ (q.val * (k - p).val) * hesseBase (k - p) := rfl

private lemma norm_hesseVec (p q : Fin 3) : ‖hesseVec p q‖ = 1 := by
  have hsq : ‖hesseVec p q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hesseVec_ofLp, norm_mul, norm_pow,
      norm_sicOmega, one_pow, mul_one, one_div, norm_inv]
    fin_cases p <;> simp [Fin.sum_univ_three, hesseBase] <;> norm_num
  nlinarith [norm_nonneg (hesseVec p q)]

private lemma sum_rankOneMat_hesseVec :
    ∑ p : Fin 3, ∑ q : Fin 3, rankOneMat (hesseVec p q) =
      (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hs2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hstar_s2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hpow_star : ∀ n : ℕ, sicOmega ^ n * star (sicOmega ^ n) = 1 := fun n ↦ by
    rw [star_pow, ← mul_pow, sicOmega_mul_star, one_pow]
  have hstar_pow : ∀ n : ℕ, star (sicOmega ^ n) = sicOmega ^ (2 * n) := fun n ↦ by
    rw [star_pow, star_sicOmega, ← pow_mul, mul_comm]
  ext j k
  simp only [Matrix.sum_apply, rankOneMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp only [ite_true, mul_one]
    have hinner : ∀ p q : Fin 3,
        (hesseVec p q).ofLp j * star ((hesseVec p q).ofLp j) =
          (1 / 2 : ℂ) * (hesseBase (j - p) * star (hesseBase (j - p))) := fun p q ↦ by
      simp only [hesseVec_ofLp, star_mul', star_div₀, star_one, hstar_s2]
      calc _ = (1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) *
              (sicOmega ^ (q.val * (j - p).val) * star (sicOmega ^ (q.val * (j - p).val))) *
              (hesseBase (j - p) * star (hesseBase (j - p))) := by ring
        _ = (1 / 2 : ℂ) * (hesseBase (j - p) * star (hesseBase (j - p))) := by
            rw [hs2_mul, hpow_star, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    fin_cases j <;> simp [Fin.sum_univ_three, hesseBase] <;> norm_num
  · simp only [hjk, ↓reduceIte, mul_zero]
    have hterm : ∀ p q : Fin 3,
        (hesseVec p q).ofLp j * star ((hesseVec p q).ofLp k) =
          ((1 / 2 : ℂ) * hesseBase (j - p) * star (hesseBase (k - p))) *
            sicOmega ^ (q.val * ((j - p).val + 2 * (k - p).val)) := fun p q ↦ by
      simp only [hesseVec_ofLp, star_mul', star_div₀, star_one, hstar_s2, hstar_pow]
      have hexp : q.val * (j - p).val + 2 * (q.val * (k - p).val) =
          q.val * ((j - p).val + 2 * (k - p).val) := by ring
      calc _ = (1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) *
              hesseBase (j - p) * star (hesseBase (k - p)) *
              (sicOmega ^ (q.val * (j - p).val) * sicOmega ^ (2 * (q.val * (k - p).val))) := by
            ring
        _ = ((1 / 2 : ℂ) * hesseBase (j - p) * star (hesseBase (k - p))) *
              sicOmega ^ (q.val * ((j - p).val + 2 * (k - p).val)) := by
            rw [hs2_mul, ← pow_add, hexp]
    have hm : ∀ a b p : Fin 3, a ≠ b → ((a - p).val + 2 * (b - p).val) % 3 ≠ 0 := by decide
    simp_rw [hterm, ← Finset.mul_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [sum_sicOmega_pow_mul (hm j k p hjk), mul_zero]

private lemma pureOverlap_hesseVec {p q p' q' : Fin 3} (hne : (p, q) ≠ (p', q')) :
    pureOverlap (hesseVec p q) (hesseVec p' q') = 1 / 4 := by
  have hs2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq]; exact hs2_mul
  have hstar_s2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [pureOverlap_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  by_cases hp : p = p'
  · subst hp; have hq : q ≠ q' := fun h ↦ hne (congrArg (Prod.mk p) h)
    have hsum_eq : star (hesseVec p q).ofLp ⬝ᵥ (hesseVec p q').ofLp =
        (1 / 2 : ℂ) * (sicOmega ^ (q'.val + 2 * q.val) + sicOmega ^ (2 * q'.val + q.val)) := by
      have hpow1 : (sicOmega ^ 2) ^ q.val * sicOmega ^ q'.val =
          sicOmega ^ (q'.val + 2 * q.val) := by rw [← pow_mul, ← pow_add]; ring_nf
      have hpow2 : (sicOmega ^ 2) ^ (q.val * 2) * sicOmega ^ (q'.val * 2) =
          sicOmega ^ (2 * q'.val + q.val) := by
        rw [← pow_mul, ← pow_add]
        have hexp : 2 * (q.val * 2) + q'.val * 2 = 2 * q'.val + q.val + 3 * q.val := by ring
        rw [hexp, pow_add, pow_mul, sicOmega_cube, one_pow, mul_one]
      have h12_sum : ((sicOmega ^ 2) ^ q.val * sicOmega ^ q'.val +
          (sicOmega ^ 2) ^ (q.val * 2) * sicOmega ^ (q'.val * 2)) * 2 =
          (Real.sqrt 2 : ℂ) ^ 2 *
            (sicOmega ^ (q'.val + 2 * q.val) + sicOmega ^ (2 * q'.val + q.val)) := by
        rw [hpow1, hpow2, hs2_sq_c]; ring
      have h12_sum' : ((sicOmega ^ 2) ^ (q.val * 2) * sicOmega ^ (q'.val * 2) +
          (sicOmega ^ 2) ^ q.val * sicOmega ^ q'.val) * 2 =
          (Real.sqrt 2 : ℂ) ^ 2 *
            (sicOmega ^ (q'.val + 2 * q.val) + sicOmega ^ (2 * q'.val + q.val)) := by
        rw [add_comm]; exact h12_sum
      have hneg2 : ((-2 : Fin 3) : ℕ) = 1 := rfl
      simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, hesseVec_ofLp,
        star_mul', star_div₀, star_one, hstar_s2, star_pow, star_sicOmega]
      fin_cases p
      · field_simp [hs2_ne]; simpa [hesseBase] using h12_sum
      · field_simp [hs2_ne]; simpa [hesseBase] using h12_sum'
      · field_simp [hs2_ne]; simpa [hesseBase, hneg2] using h12_sum
    rw [hsum_eq]
    have hmod : ∀ a b : Fin 3, a ≠ b →
        ((b.val + 2 * a.val) % 3 = 1 ∧ (2 * b.val + a.val) % 3 = 2) ∨
          ((b.val + 2 * a.val) % 3 = 2 ∧ (2 * b.val + a.val) % 3 = 1) := by decide
    have h12 : sicOmega ^ (q'.val + 2 * q.val) + sicOmega ^ (2 * q'.val + q.val) = -1 := by
      rw [sicOmega_pow_mod (q'.val + 2 * q.val), sicOmega_pow_mod (2 * q'.val + q.val)]
      rcases hmod q q' hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, pow_one]; linear_combination one_add_sicOmega_add_sq
      · rw [h1, h2, pow_one]; linear_combination one_add_sicOmega_add_sq
    rw [h12, mul_neg_one, norm_neg]; norm_num
  · have hone_term : ‖star (hesseVec p q).ofLp ⬝ᵥ (hesseVec p' q').ofLp‖ = 1 / 2 := by
      have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
      have habs2 : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
      simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, hesseVec_ofLp,
        star_mul', star_div₀, star_one, hstar_s2, star_pow, star_sicOmega]
      fin_cases p <;> fin_cases p'
      all_goals first
        | exact absurd rfl hp
        | simpa [hesseBase, norm_sicOmega, habs2] using hinv2
    rw [hone_term]; norm_num

/-- `hesseSIC` forms a valid set of SIC states in dimension `3`. -/
theorem isSICStates_hesseSIC : IsSICStates 3 hesseSIC := by
  refine ⟨fun x ↦ norm_hesseVec _ _, ?_, fun x x' hne ↦ ?_⟩
  · have hreindex : ∑ x : Fin (3 ^ 2), rankOneMat (hesseSIC x) =
        ∑ p : Fin 3, ∑ q : Fin 3, rankOneMat (hesseVec p q) := by
      rw [← Fintype.sum_prod_type (fun pq : Fin 3 × Fin 3 ↦ rankOneMat (hesseVec pq.1 pq.2))]
      refine Fintype.sum_equiv ((finCongr (by norm_num : 3 ^ 2 = 3 * 3)).trans
        finProdFinEquiv.symm) _ _ fun x ↦ ?_
      simp [hesseSIC_eq]
    rw [hreindex, sum_rankOneMat_hesseVec, Nat.cast_ofNat]
  · norm_num
    refine pureOverlap_hesseVec fun heq ↦ hne ?_
    exact (finCongr (by norm_num : 3 ^ 2 = 3 * 3)).injective (finProdFinEquiv.symm.injective heq)

/-- A family of `v` vectors in `ℂ^d` is a SIC subset if it arises by selecting `v` distinct
vectors from a full `d^2`-element SIC state family. -/
def IsSICSubset (v d : ℕ) (ψ : Fin v → EuclideanSpace ℂ (Fin d)) : Prop :=
  ∃ (ψ_full : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)) (ι : Fin v ↪ Fin (d ^ 2)),
    IsSICStates d ψ_full ∧ ψ = ψ_full ∘ ι

/-- Definitional unfolding of `IsSICSubset`. -/
theorem isSICSubset_def (v d : ℕ) (ψ : Fin v → EuclideanSpace ℂ (Fin d)) :
    IsSICSubset v d ψ =
      ∃ (ψ_full : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)) (ι : Fin v ↪ Fin (d ^ 2)),
        IsSICStates d ψ_full ∧ ψ = ψ_full ∘ ι := rfl

/-- Characterization of `IsSICSubset`. -/
@[simp, grind =]
theorem isSICSubset_iff (v d : ℕ) (ψ : Fin v → EuclideanSpace ℂ (Fin d)) :
    IsSICSubset v d ψ ↔
      ∃ (ψ_full : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)) (ι : Fin v ↪ Fin (d ^ 2)),
        IsSICStates d ψ_full ∧ ψ = ψ_full ∘ ι := Iff.rfl

/-- Every full SIC state family is a SIC subset of itself. -/
theorem IsSICStates.isSICSubset {d : ℕ} {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)}
    (h : IsSICStates d ψ) : IsSICSubset (d ^ 2) d ψ := ⟨ψ, Function.Embedding.refl _, h, rfl⟩

/-- Every vector in a SIC subset has unit norm. -/
theorem IsSICSubset.norm_eq_one {v d : ℕ} {ψ : Fin v → EuclideanSpace ℂ (Fin d)}
    (h : IsSICSubset v d ψ) (x : Fin v) : ‖ψ x‖ = 1 := by
  obtain ⟨ψ_full, ι, hfull, rfl⟩ := h; exact hfull.1 (ι x)

/-- Distinct vectors in a SIC subset have squared overlap `1 / (d + 1)`. -/
theorem IsSICSubset.pureOverlap_eq {v d : ℕ} {ψ : Fin v → EuclideanSpace ℂ (Fin d)}
    (h : IsSICSubset v d ψ) {x x' : Fin v} (hne : x ≠ x') :
    pureOverlap (ψ x) (ψ x') = 1 / (d + 1 : ℝ) := by
  obtain ⟨ψ_full, ι, hfull, rfl⟩ := h
  exact hfull.2.2 (ι x) (ι x') (fun heq ↦ hne (ι.injective heq))

/-- For `v ≥ 2`, `minPureOverlap` of a SIC subset equals `1 / (d + 1)`. -/
theorem IsSICSubset.minPureOverlap_eq {v d : ℕ} (hv : 2 ≤ v)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (h : IsSICSubset v d ψ) :
    minPureOverlap ψ = 1 / (d + 1 : ℝ) := by
  rw [minPureOverlap_def]
  have himg : ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) = {1 / (d + 1 : ℝ)} := by
    ext u; simp only [mem_image, mem_singleton_iff]
    refine ⟨by rintro ⟨p, hp, rfl⟩; exact h.pureOverlap_eq hp, fun hu ↦ ?_⟩
    obtain ⟨p, hp⟩ := offDiag_pair_nonempty hv; exact ⟨p, hp, hu ▸ h.pureOverlap_eq hp⟩
  rw [himg, csInf_singleton]

/-- For `v ≥ 2`, `maxPureOverlap` of a SIC subset equals `1 / (d + 1)`. -/
theorem IsSICSubset.maxPureOverlap_eq {v d : ℕ} (hv : 2 ≤ v)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (h : IsSICSubset v d ψ) :
    maxPureOverlap ψ = 1 / (d + 1 : ℝ) := by
  rw [maxPureOverlap_def]
  have himg : ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) = {1 / (d + 1 : ℝ)} := by
    ext u; simp only [mem_image, mem_singleton_iff]
    refine ⟨by rintro ⟨p, hp, rfl⟩; exact h.pureOverlap_eq hp, fun hu ↦ ?_⟩
    obtain ⟨p, hp⟩ := offDiag_pair_nonempty hv; exact ⟨p, hp, hu ▸ h.pureOverlap_eq hp⟩
  rw [himg, csSup_singleton]

/-- For `v ≥ 2`, `⌈√v⌉ ≥ 2`. -/
theorem two_le_ceil_sqrt {v : ℕ} (hv : 2 ≤ v) : 2 ≤ Nat.ceil (Real.sqrt v) := by
  rw [show 2 ≤ Nat.ceil (Real.sqrt v) ↔ 1 < Nat.ceil (Real.sqrt v) by omega, Nat.lt_ceil]
  have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
  calc ((1 : ℕ) : ℝ) = Real.sqrt 1 := by simp
    _ < Real.sqrt v := Real.sqrt_lt_sqrt zero_le_one (by linarith)

/-- For every `2 ≤ v ≤ 9`, there exists a SIC subset of size `v` in dimension `⌈√v⌉`. -/
theorem exists_sicSubset_of_le_nine {v : ℕ} (hv2 : 2 ≤ v) (hv9 : v ≤ 9) :
    ∃ ψ : Fin v → EuclideanSpace ℂ (Fin (Nat.ceil (Real.sqrt v))),
      IsSICSubset v (Nat.ceil (Real.sqrt v)) ψ := by
  by_cases hv4 : v ≤ 4
  · have hceil : Nat.ceil (Real.sqrt v) = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      have hv_lo : (2 : ℝ) ≤ v := by exact_mod_cast hv2
      have hv_hi : (v : ℝ) ≤ 4 := by exact_mod_cast hv4
      refine ⟨?_, ?_⟩
      · have h1 : ((2 - 1 : ℕ) : ℝ) = Real.sqrt 1 := by simp
        exact h1.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
      · calc Real.sqrt v ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = ((2 : ℕ) : ℝ) := by rw [Real.sqrt_sq (by norm_num)]; norm_num
    rw [hceil]
    let ι : Fin v ↪ Fin (2 ^ 2) := ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
    exact ⟨tetrahedralSIC ∘ ι, tetrahedralSIC, ι, isSICStates_tetrahedralSIC, rfl⟩
  · have hceil : Nat.ceil (Real.sqrt v) = 3 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      have hv_lo : (5 : ℝ) ≤ v := by exact_mod_cast (by omega : 5 ≤ v)
      have hv_hi : (v : ℝ) ≤ 9 := by exact_mod_cast hv9
      refine ⟨?_, ?_⟩
      · have h2 : ((3 - 1 : ℕ) : ℝ) = Real.sqrt (2 ^ 2) := by
          rw [Real.sqrt_sq (by norm_num)]; norm_num
        exact h2.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by linarith))
      · calc Real.sqrt v ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = ((3 : ℕ) : ℝ) := by rw [Real.sqrt_sq (by norm_num)]; norm_num
    rw [hceil]
    let ι : Fin v ↪ Fin (3 ^ 2) := ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
    exact ⟨hesseSIC ∘ ι, hesseSIC, ι, isSICStates_hesseSIC, rfl⟩

end SICStates

/-! ### Section 3: Proposed QLDP Mechanism and Closed-Form Utilities -/

section ProposedMechanism

/-- Proposed SIC-based `ε`-QLDP mechanism `Q^*`, depolarizing a SIC subset `ψ` with parameter
`μ_* = minDepolarizingParam d (1 / (d + 1)) ε`. -/
def proposedQLDPMech {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) (ε : ℝ) :
    Fin v → Matrix (Fin d) (Fin d) ℂ :=
  depolarizedPureMech ψ (minDepolarizingParam d (1 / (d + 1 : ℝ)) ε)

/-- Definitional unfolding of `proposedQLDPMech`. -/
theorem proposedQLDPMech_def {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) (ε : ℝ) :
    proposedQLDPMech ψ ε =
      depolarizedPureMech ψ (minDepolarizingParam d (1 / (d + 1 : ℝ)) ε) := rfl

/-- Pointwise evaluation of `proposedQLDPMech`. -/
@[simp, grind =]
theorem proposedQLDPMech_apply {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) (ε : ℝ)
    (x : Fin v) :
    proposedQLDPMech ψ ε x =
      depolarizedPureState (ψ x) (minDepolarizingParam d (1 / (d + 1 : ℝ)) ε) := rfl

/-- For `v ≥ 2`, `d ≥ 2`, `ε > 0`, and any SIC subset `ψ`, `proposedQLDPMech ψ ε` is `ε`-QLDP. -/
theorem isQLDP_proposedQLDPMech {v d : ℕ} (hv : 2 ≤ v) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : IsSICSubset v d ψ) :
    IsQLDP ε (proposedQLDPMech ψ ε) := by
  rw [proposedQLDPMech_def, isQLDP_depolarizedPureMech_iff hv hd hε hψ.norm_eq_one,
    hψ.minPureOverlap_eq hv]
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc_le1 : 1 / (d + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact ⟨le_rfl, (minDepolarizingParam_lt_maxDepolarizingParam hd hc_le1 ε).le⟩

/-- Closed-form symmetric utility of `proposedQLDPMech ψ ε` at `η = 1` for any SIC subset `ψ`. -/
theorem quantumSymmUtility_proposedQLDPMech_one {v d : ℕ} (hv : 2 ≤ v) (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : IsSICSubset v d ψ) :
    quantumSymmUtility v 1 (proposedQLDPMech ψ ε) =
      -Real.log (depolarizedOverlapG (1 / (d + 1 : ℝ)) d
        (minDepolarizingParam d (1 / (d + 1 : ℝ)) ε)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_lt1 : 1 / (d + 1 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hμ0 : 0 < minDepolarizingParam d (1 / (d + 1 : ℝ)) ε :=
    minDepolarizingParam_pos (by omega) hc_lt1 hε
  have hμ1 : minDepolarizingParam d (1 / (d + 1 : ℝ)) ε < (d : ℝ) / (d - 1) :=
    (minDepolarizingParam_lt_one d hc_lt1.le ε).trans
      (lt_of_lt_of_le (one_lt_maxDepolarizingParam hd hc_lt1.le ε)
        (maxDepolarizingParam_le_div hd hc_lt1.le ε))
  rw [proposedQLDPMech_def, quantumSymmUtility_depolarizedPureMech_of_Ioo hv hd hψ.norm_eq_one
    hμ0 hμ1, hψ.maxPureOverlap_eq hv]

private lemma uniform_ensemble_proposedQLDPMech {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)} (hψ : IsSICStates d ψ) :
    ensembleState (uniformDist (d ^ 2)) (proposedQLDPMech ψ ε) =
      ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  set μmin := minDepolarizingParam d (1 / (d + 1 : ℝ)) ε
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ensembleState_def]
  have hterm : ∀ x : Fin (d ^ 2),
      (uniformDist (d ^ 2) x : ℂ) • proposedQLDPMech ψ ε x =
        (((1 / ((d ^ 2 : ℕ) : ℝ)) * (μmin / d) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (((1 / ((d ^ 2 : ℕ) : ℝ)) * (1 - μmin) : ℝ) : ℂ) • rankOneMat (ψ x) := fun x ↦ by
    rw [uniformDist_apply, proposedQLDPMech_apply, depolarizedPureState_def, smul_add,
      smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hψ.2.1,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    ← add_smul]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Nat.cast_pow]
  field_simp [hd_ne]; ring

private lemma smoothed_ensemble_proposedQLDPMech {d : ℕ} (hd : 1 ≤ d) {ε η : ℝ}
    {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)} (hψ : IsSICStates d ψ) (h : Fin (d ^ 2)) :
    ensembleState (smoothedPointMass (d ^ 2) η h) (proposedQLDPMech ψ ε) =
      depolarizedPureState (ψ h) (1 - η + minDepolarizingParam d (1 / (d + 1 : ℝ)) ε * η) := by
  set μmin := minDepolarizingParam d (1 / (d + 1 : ℝ)) ε
  rw [ensembleState_smoothedPointMass, uniform_ensemble_proposedQLDPMech hd hψ,
    proposedQLDPMech_apply, depolarizedPureState_def, depolarizedPureState_def,
    smul_add, smul_smul, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  have h1 : ((η * (μmin / d) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      ((η * (1 - μmin) : ℝ) : ℂ) • rankOneMat (ψ h) +
      (((1 - η) * (1 / (d : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      ((η * (μmin / d) + (1 - η) * (1 / (d : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ((η * (1 - μmin) : ℝ) : ℂ) • rankOneMat (ψ h) := by
    rw [Complex.ofReal_add, add_smul]; abel
  rw [h1]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : η * (μmin / d) + (1 - η) * (1 / (d : ℝ)) = (1 - η + μmin * η) / d := by
    field_simp [hd_ne]; ring
  rw [hc1, show η * (1 - μmin) = 1 - (1 - η + μmin * η) by ring]

private lemma smoothed_param_mem_Ioo {d : ℕ} (hd : 2 ≤ d) {ε η : ℝ} (hε : 0 < ε) (hη0 : 0 < η)
    (hη1 : η ≤ 1) :
    0 < 1 - η + minDepolarizingParam d (1 / (d + 1 : ℝ)) ε * η ∧
      1 - η + minDepolarizingParam d (1 / (d + 1 : ℝ)) ε * η < (d : ℝ) / (d - 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_lt1 : 1 / (d + 1 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hμ_pos := minDepolarizingParam_pos (by omega : 1 ≤ d) hc_lt1 hε
  have hμ_lt1 := minDepolarizingParam_lt_one d hc_lt1.le ε
  have hlt1 : 1 - η + minDepolarizingParam d (1 / (d + 1 : ℝ)) ε * η < 1 := by nlinarith
  exact ⟨by nlinarith, hlt1.trans (lt_of_lt_of_le (one_lt_maxDepolarizingParam hd hc_lt1.le ε)
    (maxDepolarizingParam_le_div hd hc_lt1.le ε))⟩

/-- Closed-form symmetric utility of `proposedQLDPMech ψ ε` when `v = d^2` (`d ≥ 2`) and
`η ∈ (0, 1]`. -/
theorem quantumSymmUtility_proposedQLDPMech_sq {d : ℕ} (hd : 2 ≤ d) {ε η : ℝ}
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)} (hψ : IsSICStates d ψ) :
    quantumSymmUtility (d ^ 2) η (proposedQLDPMech ψ ε) =
      -Real.log (depolarizedOverlapG (1 / (d + 1 : ℝ)) d
        (1 - η + minDepolarizingParam d (1 / (d + 1 : ℝ)) ε * η)) := by
  have hv : 2 ≤ d ^ 2 := by nlinarith
  obtain ⟨hμη_pos, hμη_lt_div⟩ := smoothed_param_mem_Ioo hd hε hη0 hη1
  set μη := 1 - η + minDepolarizingParam d (1 / (d + 1 : ℝ)) ε * η
  have heq : quantumSymmUtility (d ^ 2) η (proposedQLDPMech ψ ε) =
      quantumSymmUtility (d ^ 2) 1 (depolarizedPureMech ψ μη) := by
    rw [quantumSymmUtility_def, quantumSymmUtility_def]
    congr 1; refine Set.image_congr fun p _ ↦ ?_
    rw [smoothed_ensemble_proposedQLDPMech (by omega) hψ p.1,
      smoothed_ensemble_proposedQLDPMech (by omega) hψ p.2,
      ensembleState_smoothedPointMass_one, ensembleState_smoothedPointMass_one,
      depolarizedPureMech_apply, depolarizedPureMech_apply]
  rw [heq, quantumSymmUtility_depolarizedPureMech_of_Ioo hv hd hψ.1 hμη_pos hμη_lt_div,
    hψ.isSICSubset.maxPureOverlap_eq hv]

/-- Closed-form asymmetric utility of `proposedQLDPMech ψ ε` when `v = d^2` (`d ≥ 2`) and
`η ∈ (0, 1]`. -/
theorem quantumAsymmUtility_proposedQLDPMech_sq {d : ℕ} (hd : 2 ≤ d) {ε η : ℝ}
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)} (hψ : IsSICStates d ψ) :
    let μ_η : ℝ := 1 - η + minDepolarizingParam d (1 / (d + 1 : ℝ)) ε * η
    quantumAsymmUtility (d ^ 2) η (proposedQLDPMech ψ ε) =
      Real.log d + (1 - μ_η + μ_η / d) * Real.log (1 - μ_η + μ_η / d) +
        (d - 1 : ℝ) * ((μ_η / d) * Real.log (μ_η / d)) := by
  intro μη
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  obtain ⟨hμη_pos, hμη_lt_div⟩ := smoothed_param_mem_Ioo hd hε hη0 hη1
  have hterm : ∀ h : Fin (d ^ 2),
      (Matrix.relativeEntropy
        (ensembleState (smoothedPointMass (d ^ 2) η h) (proposedQLDPMech ψ ε))
        (ensembleState (uniformDist (d ^ 2)) (proposedQLDPMech ψ ε))).toReal =
        Real.log d + (1 - μη + μη / d) * Real.log (1 - μη + μη / d) +
          (d - 1 : ℝ) * ((μη / d) * Real.log (μη / d)) := fun h ↦ by
    rw [smoothed_ensemble_proposedQLDPMech (by omega) hψ h,
      uniform_ensemble_proposedQLDPMech (by omega) hψ, ofReal_smul_mat]
    set ρ := depolarizedPureState (ψ h) μη
    have hρ : ρ.IsDensityMatrix :=
      isDensityMatrix_depolarizedPureState hd (hψ.1 h) hμη_pos.le hμη_lt_div.le
    rw [hρ.isHermitian.relativeEntropy_smul_one (c := 1 / (d : ℝ)) (one_div_ne_zero hd_pos.ne'),
      EReal.toReal_coe, hρ.re_trace, mul_one, one_div, Real.log_inv, sub_neg_eq_add]
    have hcfc : cfc Real.negMulLog ρ =
        (Real.negMulLog (1 - μη + μη / d) : ℂ) • rankOneMat (ψ h) +
          (Real.negMulLog (μη / d) : ℂ) • (1 - rankOneMat (ψ h)) := by
      dsimp only [ρ]; rw [depolarizedPureState_eq_smul_proj_add_smul_one_sub]
      exact cfc_smul_proj_add_smul_one_sub (rankOneMat_isHermitian (ψ h))
        (rankOneMat_mul_self_of_norm_eq_one (hψ.1 h)) (1 - μη + μη / d) (μη / d) Real.negMulLog
    have hvn : ρ.vonNeumannEntropy =
        Real.negMulLog (1 - μη + μη / d) + (d - 1 : ℝ) * Real.negMulLog (μη / d) := by
      rw [Matrix.vonNeumannEntropy_def, hcfc, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, trace_rankOneMat_of_norm_eq_one (hψ.1 h), Matrix.trace_sub,
        Matrix.trace_one, Fintype.card_fin, trace_rankOneMat_of_norm_eq_one (hψ.1 h),
        smul_eq_mul, smul_eq_mul, mul_one]
      simp only [map_add, RCLike.re_eq_complex_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.sub_im,
        Complex.natCast_im, Complex.one_im, sub_self, zero_mul, sub_zero]
      ring
    rw [hvn, Real.negMulLog_def]; ring
  rw [quantumAsymmUtility_def]
  have himg : ((fun h : Fin (d ^ 2) ↦
      (Matrix.relativeEntropy
        (ensembleState (smoothedPointMass (d ^ 2) η h) (proposedQLDPMech ψ ε))
        (ensembleState (uniformDist (d ^ 2)) (proposedQLDPMech ψ ε))).toReal) '' Set.univ) =
      {Real.log d + (1 - μη + μη / d) * Real.log (1 - μη + μη / d) +
        (d - 1 : ℝ) * ((μη / d) * Real.log (μη / d))} := by
    ext u; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    exact ⟨by rintro ⟨h, rfl⟩; exact hterm h, fun hu ↦ ⟨⟨0, by positivity⟩, hu ▸ hterm _⟩⟩
  rw [himg, csInf_singleton]

end ProposedMechanism

end Papers.arxiv_2501_10152
