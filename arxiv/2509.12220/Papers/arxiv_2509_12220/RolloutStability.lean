module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12220.LocalErrorAnalysis
public import Papers.arxiv_2509_12220.NeuralLiftAndArchitectures
import Mathlib.Algebra.Field.GeomSum

/-!
# Global $n$-Step Rollout Error Bounds and Contractive vs. Expansive Stability

Formalizes difference-quotient Lipschitz proxies, composite effective-propagator Lipschitz
regularity, local and global $n$-step rollout error bounds against both fine numerical rollouts
and exact PDE solutions, contractive horizon-independent envelopes versus expansive geometric
blowup, and a joint intended-domain non-vacuity witness on $4 \times 4$ and $2 \times 2$ grids
for `arXiv:2509.12220` (`2026-03-13` revision) under standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section VI.B--D (`main.tex:1443--1633`,
  Eqs. (13)--(18)).
-/

public section

namespace Papers.arxiv_2509_12220

open scoped BigOperators NNReal

/-! ### Difference-Quotient Lipschitz Proxies and Induced Operator Norms -/

/-- Difference-quotient characterization of global Lipschitz continuity on normed spaces. -/
theorem lipschitzWith_iff_div_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [SeminormedAddCommGroup F] (L : ℝ≥0) (Φ : E → F) :
    LipschitzWith L Φ ↔ ∀ x y : E, x ≠ y → ‖Φ x - Φ y‖ / ‖x - y‖ ≤ (L : ℝ) := by
  refine ⟨fun hΦ x y hxy ↦ ?_, fun hq ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · rw [div_le_iff₀ (norm_sub_pos_iff.mpr hxy), ← dist_eq_norm, ← dist_eq_norm]
    exact hΦ.dist_le_mul x y
  · rcases eq_or_ne x y with rfl | hxy
    · simp
    · rw [dist_eq_norm, dist_eq_norm]
      exact (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mp (hq x y hxy)

/-- Local difference-quotient characterization of `LipschitzOnWith` on `D : Set E`. -/
theorem lipschitzOnWith_iff_div_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [SeminormedAddCommGroup F] (L : ℝ≥0) (Φ : E → F) (D : Set E) :
    LipschitzOnWith L Φ D ↔ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ‖Φ x - Φ y‖ / ‖x - y‖ ≤ (L : ℝ) := by
  refine ⟨fun hΦ x hx y hy hxy ↦ ?_, fun hq ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  · rw [div_le_iff₀ (norm_sub_pos_iff.mpr hxy), ← dist_eq_norm, ← dist_eq_norm]
    exact hΦ.dist_le_mul x hx y hy
  · rcases eq_or_ne x y with rfl | hxy
    · simp
    · rw [dist_eq_norm, dist_eq_norm]
      exact (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mp (hq x hx y hy hxy)

/-- Rayleigh-quotient characterization of continuous linear operator norm bounds `‖P‖ ≤ C_P`. -/
theorem opNorm_le_iff_div_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) {C_P : ℝ} (hC : 0 ≤ C_P) :
    ‖P‖ ≤ C_P ↔ ∀ x : E, x ≠ 0 → ‖P x‖ / ‖x‖ ≤ C_P := by
  refine ⟨fun hP x hx ↦ ?_, fun hq ↦ P.opNorm_le_bound hC fun x ↦ ?_⟩
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [div_le_iff₀ hpos]; exact (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right hP hpos.le)
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp (hq x hx)

/-- Exact supremum formula `‖P‖ = sSup {‖P x‖ / ‖x‖ | x ≠ 0}` on a nontrivial real normed
space. -/
theorem opNorm_eq_sSup_div_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F) :
    ‖P‖ = sSup {r : ℝ | ∃ x : E, x ≠ 0 ∧ r = ‖P x‖ / ‖x‖} := by
  let S : Set ℝ := {r : ℝ | ∃ x : E, x ≠ 0 ∧ r = ‖P x‖ / ‖x‖}
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hbdd : BddAbove S := ⟨‖P‖, by
    rintro r ⟨x, hx, rfl⟩; exact (opNorm_le_iff_div_norm_le P (norm_nonneg P)).mp le_rfl x hx⟩
  have hsup_nonneg : 0 ≤ sSup S :=
    (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  refine le_antisymm ((opNorm_le_iff_div_norm_le P hsup_nonneg).mpr fun x hx ↦
    le_csSup hbdd ⟨x, hx, rfl⟩) (csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_)
  rintro r ⟨x, hx, rfl⟩; exact (opNorm_le_iff_div_norm_le P (norm_nonneg P)).mp le_rfl x hx

/-! ### Composite Effective-Propagator Lipschitz Regularity -/

/-- Local composite Lipschitz bound on `P ⁻¹' D` when `P_c` is `L_c`-Lipschitz on `D`. -/
theorem lipschitzOnWith_effectivePropagator {U_f U_c : Type*}
    [PseudoMetricSpace U_f] [PseudoMetricSpace U_c]
    {N_θ : U_c → U_f} {P_c : U_c → U_c} {P : U_f → U_c} {D : Set U_c} {L_N L_c C_P : ℝ≥0}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzOnWith L_c P_c D) (hP : LipschitzWith C_P P) :
    LipschitzOnWith (L_N * L_c * C_P) (effectivePropagator N_θ P_c P) (P ⁻¹' D) := by
  have hNPc : LipschitzOnWith (L_N * L_c) (N_θ ∘ P_c) D :=
    (hN.lipschitzOnWith (s := Set.univ)).comp hc (Set.mapsTo_univ P_c D)
  have hcomp := hNPc.comp (hP.lipschitzOnWith (s := P ⁻¹' D)) (Set.mapsTo_preimage P D)
  rwa [Function.comp_assoc, ← effectivePropagator_def] at hcomp

/-- Local composite Lipschitz bound with continuous linear restriction `P : U_f →L[ℝ] U_c`. -/
theorem lipschitzOnWith_effectivePropagator_clm {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [NormedSpace ℝ U_f]
    [SeminormedAddCommGroup U_c] [NormedSpace ℝ U_c]
    {N_θ : U_c → U_f} {P_c : U_c → U_c} (P : U_f →L[ℝ] U_c) {D : Set U_c} {L_N L_c : ℝ≥0}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzOnWith L_c P_c D) :
    LipschitzOnWith (L_N * L_c * ‖P‖₊) (effectivePropagator N_θ P_c P) (P ⁻¹' D) :=
  lipschitzOnWith_effectivePropagator hN hc P.lipschitzWith

/-- Exact `ℝ≥0` operator norm of `spatialDecimation2D s H_c W_c`. -/
theorem nnnorm_spatialDecimation2D (s H_c W_c : ℕ)
    [Fact (0 < s)] [Fact (0 < H_c)] [Fact (0 < W_c)] :
    ‖spatialDecimation2D s H_c W_c‖₊ = (s : ℝ≥0) ^ 2 := by
  ext; simpa using norm_spatialDecimation2D s H_c W_c

/-- Local composite Lipschitz bound specialized to `spatialDecimation2D s H_c W_c`
(`C_P = s ^ 2`). -/
theorem lipschitzOnWith_effectivePropagator_spatialDecimation2D (s H_c W_c : ℕ)
    [Fact (0 < s)] [Fact (0 < H_c)] [Fact (0 < W_c)]
    {N_θ : AvgL1Grid (H_c * W_c) → AvgL1Grid ((s * H_c) * (s * W_c))}
    {P_c : AvgL1Grid (H_c * W_c) → AvgL1Grid (H_c * W_c)}
    {D : Set (AvgL1Grid (H_c * W_c))} {L_N L_c : ℝ≥0}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzOnWith L_c P_c D) :
    LipschitzOnWith (L_N * L_c * (s : ℝ≥0) ^ 2)
      (effectivePropagator N_θ P_c (spatialDecimation2D s H_c W_c))
      (spatialDecimation2D s H_c W_c ⁻¹' D) := by
  rw [← nnnorm_spatialDecimation2D s H_c W_c]
  exact lipschitzOnWith_effectivePropagator_clm (spatialDecimation2D s H_c W_c) hN hc

/-- Global composite Lipschitz bound specialized to `spatialDecimation2D s H_c W_c`
(`C_P = s ^ 2`). -/
theorem lipschitzWith_effectivePropagator_spatialDecimation2D (s H_c W_c : ℕ)
    [Fact (0 < s)] [Fact (0 < H_c)] [Fact (0 < W_c)]
    {N_θ : AvgL1Grid (H_c * W_c) → AvgL1Grid ((s * H_c) * (s * W_c))}
    {P_c : AvgL1Grid (H_c * W_c) → AvgL1Grid (H_c * W_c)} {L_N L_c : ℝ≥0}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzWith L_c P_c) :
    LipschitzWith (L_N * L_c * (s : ℝ≥0) ^ 2)
      (effectivePropagator N_θ P_c (spatialDecimation2D s H_c W_c)) := by
  rw [← nnnorm_spatialDecimation2D s H_c W_c]
  exact lipschitzWith_effectivePropagator hN hc (spatialDecimation2D s H_c W_c).lipschitzWith

/-! ### Autoregressive and RELift $n$-Step Global Rollout Error Bounds -/

/-- Global $n$-step rollout error `‖rollout P_f u₀ n - rollout Φ_hat u₀ n‖`. -/
@[expose] noncomputable def globalApproxError {U_f : Type*} [SeminormedAddCommGroup U_f]
    (P_f Φ_hat : U_f → U_f) (u₀ : U_f) (n : ℕ) : ℝ :=
  ‖rollout P_f u₀ n - rollout Φ_hat u₀ n‖

/-- Unapplied definition of `globalApproxError`. -/
theorem globalApproxError_def {U_f : Type*} [SeminormedAddCommGroup U_f]
    (P_f Φ_hat : U_f → U_f) (u₀ : U_f) :
    globalApproxError P_f Φ_hat u₀ = fun n ↦ ‖rollout P_f u₀ n - rollout Φ_hat u₀ n‖ := by rfl

/-- Pointwise evaluation of `globalApproxError`. -/
@[simp, grind =]
theorem globalApproxError_apply {U_f : Type*} [SeminormedAddCommGroup U_f]
    (P_f Φ_hat : U_f → U_f) (u₀ : U_f) (n : ℕ) :
    globalApproxError P_f Φ_hat u₀ n = ‖rollout P_f u₀ n - rollout Φ_hat u₀ n‖ := by rfl

/-- Local $n$-step autoregressive rollout error bound when both trajectories remain in `S`. -/
theorem rollout_sub_rollout_le_on {U_f : Type*} [SeminormedAddCommGroup U_f]
    {P_f Φ_θ : U_f → U_f} {S : Set U_f} {L_θ : ℝ≥0}
    (hΦ : LipschitzOnWith L_θ Φ_θ S) (u₀ : U_f) :
    ∀ n : ℕ, (∀ j < n, rollout P_f u₀ j ∈ S ∧ rollout Φ_θ u₀ j ∈ S) →
      ‖rollout P_f u₀ n - rollout Φ_θ u₀ n‖ ≤
        ∑ j ∈ Finset.range n,
          (L_θ : ℝ) ^ (n - 1 - j) * ‖P_f (rollout P_f u₀ j) - Φ_θ (rollout P_f u₀ j)‖
  | 0, _ => by simp
  | n + 1, hmem => by
    have ih := rollout_sub_rollout_le_on hΦ u₀ n fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj)
    obtain ⟨href_n, hhat_n⟩ := hmem n (Nat.lt_succ_self n)
    have hlip : ‖Φ_θ (rollout P_f u₀ n) - Φ_θ (rollout Φ_θ u₀ n)‖ ≤
        (L_θ : ℝ) * ‖rollout P_f u₀ n - rollout Φ_θ u₀ n‖ := by
      simpa [dist_eq_norm] using hΦ.dist_le_mul _ href_n _ hhat_n
    have hshift : (L_θ : ℝ) *
        (∑ j ∈ Finset.range n,
          (L_θ : ℝ) ^ (n - 1 - j) * ‖P_f (rollout P_f u₀ j) - Φ_θ (rollout P_f u₀ j)‖) =
        ∑ j ∈ Finset.range n,
          (L_θ : ℝ) ^ (n - j) * ‖P_f (rollout P_f u₀ j) - Φ_θ (rollout P_f u₀ j)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [rollout_succ, rollout_succ, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self,
      pow_zero, one_mul, ← hshift]
    have htri := norm_sub_le_norm_sub_add_norm_sub (P_f (rollout P_f u₀ n))
      (Φ_θ (rollout P_f u₀ n)) (Φ_θ (rollout Φ_θ u₀ n))
    linarith [hlip.trans (mul_le_mul_of_nonneg_left ih L_θ.coe_nonneg)]

/-- Global $n$-step autoregressive rollout error bound for a globally `L_θ`-Lipschitz `Φ_θ`. -/
theorem rollout_sub_rollout_le {U_f : Type*} [SeminormedAddCommGroup U_f]
    {P_f Φ_θ : U_f → U_f} {L_θ : ℝ≥0} (hΦ : LipschitzWith L_θ Φ_θ) (u₀ : U_f) (n : ℕ) :
    ‖rollout P_f u₀ n - rollout Φ_θ u₀ n‖ ≤
      ∑ j ∈ Finset.range n,
        (L_θ : ℝ) ^ (n - 1 - j) * ‖P_f (rollout P_f u₀ j) - Φ_θ (rollout P_f u₀ j)‖ :=
  rollout_sub_rollout_le_on (hΦ.lipschitzOnWith (s := Set.univ)) u₀ n
    fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- Local $n$-step RELift global rollout bound under coarse local Lipschitz regularity on `D` and
global neural lift regularity. -/
theorem relift_rollout_error_le_on {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (P_f : U_f → U_f) {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c} {P : U_f → U_c}
    {D : Set U_c} {L_N L_c C_P : ℝ≥0} {dt : ℝ} {u₀ : U_f} {n : ℕ}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzOnWith L_c (P_c dt) D)
    (hP : LipschitzWith C_P P)
    (hmem : ∀ j < n, P (rollout P_f u₀ j) ∈ D ∧
      P (rollout (effectivePropagator N_θ (P_c dt) P) u₀ j) ∈ D) :
    ‖rollout P_f u₀ n - rollout (effectivePropagator N_θ (P_c dt) P) u₀ n‖ ≤
      ∑ j ∈ Finset.range n,
        ((L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) ^ (n - 1 - j) *
          diagErrorE P_f N_θ P_c P dt u₀ j := by
  have hbound := rollout_sub_rollout_le_on (P_f := P_f)
    (lipschitzOnWith_effectivePropagator hN hc hP) u₀ n hmem
  simpa [NNReal.coe_mul, diagErrorE_apply, effectivePropagator_apply] using hbound

/-- Global $n$-step RELift rollout error bound in terms of `diagErrorE` ($e_j$). -/
theorem relift_rollout_error_le {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (P_f : U_f → U_f) {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c} {P : U_f → U_c}
    {L_N L_c C_P : ℝ≥0} (dt : ℝ) (u₀ : U_f) (n : ℕ)
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzWith L_c (P_c dt)) (hP : LipschitzWith C_P P) :
    ‖rollout P_f u₀ n - rollout (effectivePropagator N_θ (P_c dt) P) u₀ n‖ ≤
      ∑ j ∈ Finset.range n,
        ((L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) ^ (n - 1 - j) *
          diagErrorE P_f N_θ P_c P dt u₀ j :=
  relift_rollout_error_le_on P_f hN (hc.lipschitzOnWith (s := Set.univ)) hP
    fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- Local $n$-step RELift rollout error bound decomposed into diagnostic residuals `r_j + b_j`. -/
theorem relift_rollout_error_le_residual_add_integ_on {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (P_f : U_f → U_f) {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c} {P : U_f → U_c}
    {D : Set U_c} {L_N L_c C_P : ℝ≥0} {dt : ℝ} (ν : ℕ) {u₀ : U_f} {n : ℕ}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzOnWith L_c (P_c dt) D)
    (hP : LipschitzWith C_P P)
    (hmem : ∀ j < n, P (rollout P_f u₀ j) ∈ D ∧
      P (rollout (effectivePropagator N_θ (P_c dt) P) u₀ j) ∈ D) :
    ‖rollout P_f u₀ n - rollout (effectivePropagator N_θ (P_c dt) P) u₀ n‖ ≤
      ∑ j ∈ Finset.range n,
        ((L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) ^ (n - 1 - j) *
          (diagResidualR P_f N_θ P_c P dt ν u₀ j + diagIntegErrorB P_f N_θ P_c P dt ν u₀ j) :=
  (relift_rollout_error_le_on P_f hN hc hP hmem).trans <|
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (diagErrorE_le_add P_f N_θ P_c P dt ν u₀ j) (by positivity)

/-- Local $n$-step RELift error bound against an exact PDE solution sequence `u_exact : ℕ → U_f`
under local coarse Lipschitz regularity on `D`. -/
theorem exact_sub_relift_rollout_le_on {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (u_exact : ℕ → U_f) (P_f : U_f → U_f) {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c}
    {P : U_f → U_c} {D : Set U_c} {L_N L_c C_P : ℝ≥0} (dt : ℝ) (ν : ℕ) {u₀ : U_f} {n : ℕ}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzOnWith L_c (P_c dt) D) (hP : LipschitzWith C_P P)
    (hmem : ∀ j < n, P (rollout P_f u₀ j) ∈ D ∧
      P (rollout (effectivePropagator N_θ (P_c dt) P) u₀ j) ∈ D) :
    ‖u_exact n - rollout (effectivePropagator N_θ (P_c dt) P) u₀ n‖ ≤
      (∑ j ∈ Finset.range n,
        ((L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) ^ (n - 1 - j) *
          (diagResidualR P_f N_θ P_c P dt ν u₀ j + diagIntegErrorB P_f N_θ P_c P dt ν u₀ j)) +
        ‖u_exact n - rollout P_f u₀ n‖ := by
  have hrelift := relift_rollout_error_le_residual_add_integ_on P_f ν hN hc hP hmem
  have htri := norm_sub_le_norm_sub_add_norm_sub (u_exact n) (rollout P_f u₀ n)
    (rollout (effectivePropagator N_θ (P_c dt) P) u₀ n)
  linarith

/-- Global $n$-step RELift error bound against an exact PDE solution sequence
`u_exact : ℕ → U_f`. -/
theorem exact_sub_relift_rollout_le {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (u_exact : ℕ → U_f) (P_f : U_f → U_f) {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c}
    {P : U_f → U_c} {L_N L_c C_P : ℝ≥0} (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ)
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzWith L_c (P_c dt)) (hP : LipschitzWith C_P P) :
    ‖u_exact n - rollout (effectivePropagator N_θ (P_c dt) P) u₀ n‖ ≤
      (∑ j ∈ Finset.range n,
        ((L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) ^ (n - 1 - j) *
          (diagResidualR P_f N_θ P_c P dt ν u₀ j + diagIntegErrorB P_f N_θ P_c P dt ν u₀ j)) +
        ‖u_exact n - rollout P_f u₀ n‖ :=
  exact_sub_relift_rollout_le_on u_exact P_f dt ν hN (hc.lipschitzOnWith (s := Set.univ)) hP
    fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- Fine-scheme discretization error propagation `‖u_exact n - rollout P_f (u_exact 0) n‖` for an
`L_f`-Lipschitz fine propagator `P_f`. -/
theorem exact_sub_rollout_le {U_f : Type*} [SeminormedAddCommGroup U_f]
    (u_exact : ℕ → U_f) {P_f : U_f → U_f} {L_f : ℝ≥0} (hPf : LipschitzWith L_f P_f) :
    ∀ n : ℕ, ‖u_exact n - rollout P_f (u_exact 0) n‖ ≤
      ∑ j ∈ Finset.range n, (L_f : ℝ) ^ (n - 1 - j) * ‖u_exact (j + 1) - P_f (u_exact j)‖
  | 0 => by simp
  | n + 1 => by
    have ih := exact_sub_rollout_le u_exact hPf n
    have hlip : ‖P_f (u_exact n) - P_f (rollout P_f (u_exact 0) n)‖ ≤
        (L_f : ℝ) * ‖u_exact n - rollout P_f (u_exact 0) n‖ := by
      simpa [dist_eq_norm] using hPf.dist_le_mul (u_exact n) (rollout P_f (u_exact 0) n)
    have hshift : (L_f : ℝ) *
        (∑ j ∈ Finset.range n, (L_f : ℝ) ^ (n - 1 - j) * ‖u_exact (j + 1) - P_f (u_exact j)‖) =
        ∑ j ∈ Finset.range n, (L_f : ℝ) ^ (n - j) * ‖u_exact (j + 1) - P_f (u_exact j)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [rollout_succ, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
      ← hshift]
    have htri := norm_sub_le_norm_sub_add_norm_sub (u_exact (n + 1)) (P_f (u_exact n))
      (P_f (rollout P_f (u_exact 0) n))
    linarith [hlip.trans (mul_le_mul_of_nonneg_left ih L_f.coe_nonneg)]

/-- Full local $n$-step global error bound against an exact PDE trajectory `u_exact` under local
coarse Lipschitz regularity on `D` and $(p, l)$-order fine consistency. -/
theorem exact_sub_relift_rollout_le_on_of_fine_consistency {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (u_exact : ℕ → U_f) {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c}
    {P : U_f → U_c} {D : Set U_c} {L_f L_N L_c C_P : ℝ≥0} {dt h_f C_f : ℝ} (ν p l : ℕ) {n : ℕ}
    (hPf : LipschitzWith L_f P_f) (hN : LipschitzWith L_N N_θ)
    (hc : LipschitzOnWith L_c (P_c dt) D) (hP : LipschitzWith C_P P)
    (hmem : ∀ j < n, P (rollout P_f (u_exact 0) j) ∈ D ∧
      P (rollout (effectivePropagator N_θ (P_c dt) P) (u_exact 0) j) ∈ D)
    (hfine : ∀ j < n, ‖u_exact (j + 1) - P_f (u_exact j)‖ ≤ C_f * (dt ^ (p + 1) + h_f ^ l)) :
    ‖u_exact n - rollout (effectivePropagator N_θ (P_c dt) P) (u_exact 0) n‖ ≤
      (∑ j ∈ Finset.range n,
        ((L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) ^ (n - 1 - j) *
          (diagResidualR P_f N_θ P_c P dt ν (u_exact 0) j +
            diagIntegErrorB P_f N_θ P_c P dt ν (u_exact 0) j)) +
        (∑ j ∈ Finset.range n, (L_f : ℝ) ^ (n - 1 - j)) * (C_f * (dt ^ (p + 1) + h_f ^ l)) := by
  refine (exact_sub_relift_rollout_le_on u_exact P_f dt ν hN hc hP hmem).trans ?_
  refine add_le_add le_rfl ((exact_sub_rollout_le u_exact hPf n).trans ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left (hfine j (Finset.mem_range.mp hj)) (by positivity)

/-- Full $n$-step global error bound against an exact PDE trajectory `u_exact` when the fine
scheme has $p$-th order temporal and $l$-th order spatial local consistency error. -/
theorem exact_sub_relift_rollout_le_of_fine_consistency {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (u_exact : ℕ → U_f) {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c}
    {P : U_f → U_c} {L_f L_N L_c C_P : ℝ≥0} {dt h_f C_f : ℝ} (ν p l n : ℕ)
    (hPf : LipschitzWith L_f P_f) (hN : LipschitzWith L_N N_θ)
    (hc : LipschitzWith L_c (P_c dt)) (hP : LipschitzWith C_P P)
    (hfine : ∀ j < n, ‖u_exact (j + 1) - P_f (u_exact j)‖ ≤ C_f * (dt ^ (p + 1) + h_f ^ l)) :
    ‖u_exact n - rollout (effectivePropagator N_θ (P_c dt) P) (u_exact 0) n‖ ≤
      (∑ j ∈ Finset.range n,
        ((L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) ^ (n - 1 - j) *
          (diagResidualR P_f N_θ P_c P dt ν (u_exact 0) j +
            diagIntegErrorB P_f N_θ P_c P dt ν (u_exact 0) j)) +
        (∑ j ∈ Finset.range n, (L_f : ℝ) ^ (n - 1 - j)) * (C_f * (dt ^ (p + 1) + h_f ^ l)) :=
  exact_sub_relift_rollout_le_on_of_fine_consistency u_exact ν p l hPf hN
    (hc.lipschitzOnWith (s := Set.univ)) hP (fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩) hfine

/-! ### Contractive Horizon-Independent Envelope vs Expansive Geometric Blowup -/

/-- Contractive uniform error envelope: whenever `0 ≤ Λ < 1` and `e j ≤ e_max` (`0 ≤ e_max`), the
accumulated $n$-step rollout bound is uniformly bounded by `e_max / (1 - Λ)` for all `n`. -/
theorem contractive_rollout_envelope_le {Λ e_max : ℝ} {e : ℕ → ℝ} {n : ℕ}
    (hΛ₀ : 0 ≤ Λ) (hΛ₁ : Λ < 1) (he₀ : 0 ≤ e_max) (he : ∀ j < n, e j ≤ e_max) :
    ∑ j ∈ Finset.range n, Λ ^ (n - 1 - j) * e j ≤ e_max / (1 - Λ) := by
  have h1 : 0 < 1 - Λ := sub_pos.mpr hΛ₁
  have hsum_le : ∑ j ∈ Finset.range n, Λ ^ (n - 1 - j) * e j ≤
      (∑ j ∈ Finset.range n, Λ ^ j) * e_max := by
    rw [← Finset.sum_range_reflect (fun k ↦ Λ ^ k) n, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (he j (Finset.mem_range.mp hj)) (pow_nonneg hΛ₀ _)
  have hgeom : ∑ j ∈ Finset.range n, Λ ^ j ≤ 1 / (1 - Λ) := by
    rw [geom_sum_eq hΛ₁.ne n]
    have hpow_nonneg : 0 ≤ Λ ^ n := pow_nonneg hΛ₀ n
    have hne : Λ - 1 ≠ 0 := sub_ne_zero.mpr hΛ₁.ne
    have hrewrite : (Λ ^ n - 1) / (Λ - 1) = (1 - Λ ^ n) / (1 - Λ) := by field_simp; ring
    rw [hrewrite, div_le_div_iff_of_pos_right h1]; linarith
  exact hsum_le.trans ((mul_le_mul_of_nonneg_right hgeom he₀).trans_eq (one_div_mul_eq_div _ _))

/-- Horizon-independent local error bound for RELift whenever `L_N * L_c * C_P < 1` on `D`. -/
theorem relift_rollout_error_le_contractive_envelope_on {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (P_f : U_f → U_f) {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c} {P : U_f → U_c}
    {D : Set U_c} {L_N L_c C_P : ℝ≥0} {dt e_max : ℝ} {u₀ : U_f} {n : ℕ}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzOnWith L_c (P_c dt) D) (hP : LipschitzWith C_P P)
    (hmem : ∀ j < n, P (rollout P_f u₀ j) ∈ D ∧
      P (rollout (effectivePropagator N_θ (P_c dt) P) u₀ j) ∈ D)
    (hcontract : (L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ) < 1) (he₀ : 0 ≤ e_max)
    (he : ∀ j < n, diagErrorE P_f N_θ P_c P dt u₀ j ≤ e_max) :
    ‖rollout P_f u₀ n - rollout (effectivePropagator N_θ (P_c dt) P) u₀ n‖ ≤
      e_max / (1 - (L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) :=
  (relift_rollout_error_le_on P_f hN hc hP hmem).trans
    (contractive_rollout_envelope_le (by positivity) hcontract he₀ he)

/-- Horizon-independent global error bound for RELift whenever `L_N * L_c * C_P < 1`. -/
theorem relift_rollout_error_le_contractive_envelope {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [PseudoMetricSpace U_c]
    (P_f : U_f → U_f) {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c} {P : U_f → U_c}
    {L_N L_c C_P : ℝ≥0} {dt e_max : ℝ} {u₀ : U_f} {n : ℕ}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzWith L_c (P_c dt)) (hP : LipschitzWith C_P P)
    (hcontract : (L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ) < 1) (he₀ : 0 ≤ e_max)
    (he : ∀ j < n, diagErrorE P_f N_θ P_c P dt u₀ j ≤ e_max) :
    ‖rollout P_f u₀ n - rollout (effectivePropagator N_θ (P_c dt) P) u₀ n‖ ≤
      e_max / (1 - (L_N : ℝ) * (L_c : ℝ) * (C_P : ℝ)) :=
  relift_rollout_error_le_contractive_envelope_on P_f hN (hc.lipschitzOnWith (s := Set.univ)) hP
    (fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩) hcontract he₀ he

private theorem rollout_smul_zero {U_f : Type*} [SeminormedAddCommGroup U_f] [NormedSpace ℝ U_f]
    (L_θ : ℝ) : ∀ n : ℕ, rollout (fun u : U_f ↦ L_θ • u) 0 n = 0
  | 0 => rfl
  | n + 1 => by rw [rollout_succ, rollout_smul_zero L_θ n, smul_zero]

private theorem rollout_smul_add_const_zero {U_f : Type*}
    [SeminormedAddCommGroup U_f] [NormedSpace ℝ U_f] (L_θ : ℝ) (δ : U_f) :
    ∀ n : ℕ, rollout (fun u : U_f ↦ L_θ • u + δ) 0 n = (∑ j ∈ Finset.range n, L_θ ^ j) • δ
  | 0 => by simp
  | n + 1 => by
    rw [rollout_succ, rollout_smul_add_const_zero L_θ δ n, smul_smul, Finset.sum_range_succ',
      pow_zero, Finset.mul_sum]
    have hpow : ∑ x ∈ Finset.range n, L_θ * L_θ ^ x = ∑ x ∈ Finset.range n, L_θ ^ (x + 1) :=
      Finset.sum_congr rfl fun x _ ↦ (pow_succ' L_θ x).symm
    rw [hpow, add_smul, one_smul]

/-- Exact geometric error accumulation formula on `AvgL1Grid N_f` for an expansive operator
`Φ_θ u = L_θ • u` (`L_θ > 1`) with constant per-step miss `δ`. -/
theorem expansive_rollout_error_eq {N_f : ℕ} [Fact (0 < N_f)]
    {L_θ : ℝ} (hL : 1 < L_θ) (δ : AvgL1Grid N_f) (n : ℕ) :
    ‖rollout (fun u : AvgL1Grid N_f ↦ L_θ • u + δ) 0 n -
        rollout (fun u : AvgL1Grid N_f ↦ L_θ • u) 0 n‖ =
      ((L_θ ^ n - 1) / (L_θ - 1)) * ‖δ‖ := by
  have hquot_nonneg : 0 ≤ (L_θ ^ n - 1) / (L_θ - 1) :=
    div_nonneg (sub_nonneg.mpr (one_le_pow₀ hL.le)) (sub_pos.mpr hL).le
  rw [rollout_smul_add_const_zero, rollout_smul_zero, sub_zero, geom_sum_eq hL.ne' n,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hquot_nonneg]

/-- For any expansive Lipschitz constant `L_θ > 1` and nonzero per-step miss `δ ≠ 0` on
`AvgL1Grid N_f`, the $n$-step rollout error diverges to `+∞` as `n → ∞`. -/
theorem tendsto_expansive_rollout_error_atTop {N_f : ℕ} [Fact (0 < N_f)]
    {L_θ : ℝ} (hL : 1 < L_θ) {δ : AvgL1Grid N_f} (hδ : δ ≠ 0) :
    Filter.Tendsto
      (fun n : ℕ ↦ ‖rollout (fun u : AvgL1Grid N_f ↦ L_θ • u + δ) 0 n -
        rollout (fun u : AvgL1Grid N_f ↦ L_θ • u) 0 n‖)
      Filter.atTop Filter.atTop := by
  have hfun : (fun n : ℕ ↦ ‖rollout (fun u : AvgL1Grid N_f ↦ L_θ • u + δ) 0 n -
        rollout (fun u : AvgL1Grid N_f ↦ L_θ • u) 0 n‖) =
      fun n : ℕ ↦ (L_θ ^ n + (-1)) * ((L_θ - 1)⁻¹ * ‖δ‖) := by
    ext n; rw [expansive_rollout_error_eq hL δ n]; ring
  rw [hfun]
  exact ((tendsto_pow_atTop_atTop_of_one_lt hL).atTop_add tendsto_const_nhds).atTop_mul_const
    (mul_pos (inv_pos.mpr (sub_pos.mpr hL)) (norm_pos_iff.mpr hδ))

/-! ### Joint Non-Vacuity Witness on Fine $4 \times 4$ and Coarse $2 \times 2$ Grids -/

/-- Concrete non-degenerate intended-domain witness on fine $4 \times 4$ (`AvgL1Grid 16`) and
coarse $2 \times 2$ (`AvgL1Grid 4`) spatial grids with `spatialDecimation2D 2 2 2`, dissipative
coarse generator `L_gen ≠ 0`, `expPropagator L_gen dt`, `eulerPropagator L_gen dt`, and a
non-constant two-layer ReLU `annLift` network jointly satisfying local coarse Lipschitz
regularity, global neural lift regularity, second-order coarse truncation on a forward-invariant
bounded set `D`, and strict composite contractivity `L_N * L_c * C_P < 1`. -/
theorem exists_relift_error_analysis_witness :
    ∃ (D : Set (AvgL1Grid (2 * 2)))
      (L_gen : AvgL1Grid (2 * 2) →L[ℝ] AvgL1Grid (2 * 2))
      (dt C_trunc : ℝ) (Φ : NeuralNetwork.ANN)
      (hin : Φ.inDim = 2 * 2) (hout : Φ.outDim = (2 * 2) * (2 * 2))
      (L_N L_c C_P : ℝ≥0),
      let P := spatialDecimation2D 2 2 2
      let P_c := eulerPropagator L_gen dt
      let P_c_exact := expPropagator L_gen dt
      let N_θ := annLift Φ hin hout (fun x : ℝ ↦ max 0 x)
      Bornology.IsBounded D ∧
      (∃ w₁ ∈ D, w₁ ≠ 0 ∧ N_θ w₁ ≠ N_θ 0) ∧
      L_gen ≠ 0 ∧ 0 < dt ∧ 0 < C_trunc ∧
      0 < L_N ∧ 0 < L_c ∧ C_P = 4 ∧
      Set.MapsTo P_c D D ∧
      LipschitzOnWith L_c P_c D ∧
      LipschitzWith L_N N_θ ∧
      LipschitzWith C_P P ∧
      (∀ w ∈ D, ‖P_c_exact w - P_c w‖ ≤ C_trunc * dt ^ (1 + 1)) ∧
      L_N * L_c * C_P < 1 ∧
      LipschitzWith (L_N * L_c * C_P) (effectivePropagator N_θ P_c P) := by
  let D : Set (AvgL1Grid (2 * 2)) := Metric.closedBall 0 1
  let L_gen : AvgL1Grid (2 * 2) →L[ℝ] AvgL1Grid (2 * 2) :=
    (-1 : ℝ) • ContinuousLinearMap.id ℝ (AvgL1Grid (2 * 2))
  let dt : ℝ := 1 / 10
  let head : NeuralNetwork.AffineLayer (2 * 2) 2 :=
    { weight := Matrix.of fun i j ↦ if j.1 = i.1 then (1 : ℝ) / 10 else 0, bias := 0 }
  let tail : NeuralNetwork.AffineLayer 2 ((2 * 2) * (2 * 2)) :=
    { weight := Matrix.of fun o i ↦ if o.1 = i.1 then 1 else 0, bias := 0 }
  let Φ : NeuralNetwork.ANN :=
    { inDim := 2 * 2, outDim := (2 * 2) * (2 * 2), chain := .cons head (.single tail) }
  let L_N : ℝ≥0 := annLiftLipConst (2 * 2) ((2 * 2) * (2 * 2)) Φ 1
  let L_c : ℝ≥0 := 1 + ‖dt‖₊ * ‖L_gen‖₊
  let C_P : ℝ≥0 := ‖spatialDecimation2D 2 2 2‖₊
  obtain ⟨C_trunc, hC_pos, hC_trunc⟩ := exists_eulerPropagator_truncation_on_bounded
    L_gen (Metric.isBounded_closedBall (x := (0 : AvgL1Grid (2 * 2))) (r := 1)) dt
  refine ⟨D, L_gen, dt, C_trunc, Φ, rfl, rfl, L_N, L_c, C_P, ?_⟩
  have hhead_const : (affineLayerL1Const head : ℝ) = 1 / 5 := by
    change (∑ i : Fin 2, ∑ j : Fin 4, |head.weight i j|) = 1 / 5
    simp [head, Fin.sum_univ_two, Fin.sum_univ_four]; norm_num
  have htail_const : (affineLayerL1Const tail : ℝ) = 2 := by
    have hcol : ∀ i : Fin 2, (∑ o : Fin 16, |tail.weight o i|) = 1 := fun i ↦ by
      let o₀ : Fin 16 := ⟨i.1, by omega⟩
      have hiff : ∀ o : Fin 16, (o.1 = i.1) ↔ (o = o₀) := fun o ↦
        (Fin.ext_iff (a := o) (b := o₀)).symm
      have hfun : (fun o : Fin 16 ↦ |tail.weight o i|) = fun o ↦ if o = o₀ then 1 else 0 := by
        ext o; simp only [tail, Matrix.of_apply, hiff o, apply_ite abs, abs_one, abs_zero]
      rw [hfun, Finset.sum_ite_eq' Finset.univ o₀]; simp
    change (∑ o : Fin 16, ∑ i : Fin 2, |tail.weight o i|) = 2
    rw [Finset.sum_comm, Fin.sum_univ_two, hcol 0, hcol 1]; norm_num
  have hLN_val : (L_N : ℝ) = 1 / 10 := by
    change (((2 * 2 : ℕ) : ℝ) / (((2 * 2) * (2 * 2) : ℕ) : ℝ)) *
      ((affineLayerL1Const tail : ℝ) * (1 : ℝ) * (affineLayerL1Const head : ℝ)) = 1 / 10
    rw [hhead_const, htail_const]; norm_num
  have hLgen_le : ‖L_gen‖ ≤ 1 := by
    calc
      ‖L_gen‖ = |(-1 : ℝ)| * ‖ContinuousLinearMap.id ℝ (AvgL1Grid (2 * 2))‖ := by
        dsimp [L_gen]; rw [norm_smul, Real.norm_eq_abs]
      _ = ‖ContinuousLinearMap.id ℝ (AvgL1Grid (2 * 2))‖ := by norm_num
      _ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hLc_le : (L_c : ℝ) ≤ 11 / 10 := by
    change 1 + |dt| * ‖L_gen‖ ≤ 11 / 10
    have hdt_abs : |dt| = 1 / 10 := by norm_num [dt]
    rw [hdt_abs]; linarith
  have hCP_eq : C_P = 4 := by dsimp [C_P]; rw [nnnorm_spatialDecimation2D 2 2 2]; norm_num
  let w₁ : AvgL1Grid (2 * 2) := AvgL1Grid.ofFn fun _ ↦ 1
  have hw₁_mem : w₁ ∈ D := by
    rw [Metric.mem_closedBall, dist_zero_right, AvgL1Grid.norm_def]; simp [w₁]
  have hw₁_ne : w₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : AvgL1Grid (2 * 2) ↦ v 0) h; simp [w₁] at h0
  have hN_nonconst : annLift Φ rfl rfl (fun x : ℝ ↦ max 0 x) w₁ ≠
      annLift Φ rfl rfl (fun x : ℝ ↦ max 0 x) 0 := fun h ↦ by
    have h0 := congrArg (fun v : AvgL1Grid ((2 * 2) * (2 * 2)) ↦ v 0) h
    simp [annLift_apply, NeuralNetwork.AffineLayer.eval_apply,
      NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_four, Φ, head, tail, w₁] at h0
  have hLgen_ne : L_gen ≠ 0 := fun h ↦ by
    have hw := congrArg (fun T : AvgL1Grid (2 * 2) →L[ℝ] AvgL1Grid (2 * 2) ↦ T w₁ 0) h
    simp [L_gen, w₁] at hw
  have hmaps : Set.MapsTo (eulerPropagator L_gen dt) D D := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have heval : eulerPropagator L_gen dt u = ((9 : ℝ) / 10) • u := by
      ext i; simp [eulerPropagator_apply, L_gen, dt]; ring
    rw [heval, norm_smul, Real.norm_eq_abs, show |(9 : ℝ) / 10| = 9 / 10 by norm_num]
    linarith [norm_nonneg u]
  have hLN_pos : 0 < L_N := by exact_mod_cast (show (0 : ℝ) < L_N by rw [hLN_val]; norm_num)
  have hLc_pos : 0 < L_c := by dsimp [L_c]; positivity
  have hprod_lt : L_N * L_c * C_P < 1 := by
    rw [← NNReal.coe_lt_coe]; push_cast; rw [hLN_val, hCP_eq]; push_cast; linarith
  have hhlip_c_glob : LipschitzWith L_c (eulerPropagator L_gen dt) :=
    lipschitzWith_eulerPropagator L_gen dt
  have hhlip_N : LipschitzWith L_N (annLift Φ rfl rfl (fun x : ℝ ↦ max 0 x)) :=
    lipschitzWith_annLift_relu Φ rfl rfl
  have hhlip_P : LipschitzWith C_P (spatialDecimation2D 2 2 2) :=
    (spatialDecimation2D 2 2 2).lipschitzWith
  exact ⟨Metric.isBounded_closedBall, ⟨w₁, hw₁_mem, hw₁_ne, hN_nonconst⟩,
    hLgen_ne, by norm_num [dt], hC_pos, hLN_pos, hLc_pos, hCP_eq, hmaps,
    hhlip_c_glob.lipschitzOnWith, hhlip_N, hhlip_P,
    fun w hw ↦ hC_trunc dt ⟨by norm_num [dt], le_rfl⟩ w hw,
    hprod_lt, lipschitzWith_effectivePropagator hhlip_N hhlip_c_glob hhlip_P⟩

end Papers.arxiv_2509_12220
