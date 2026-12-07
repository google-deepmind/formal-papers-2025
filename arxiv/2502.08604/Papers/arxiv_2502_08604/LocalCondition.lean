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
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall

/-!
# Local Scattering Quantities, Bootstrap Estimates, and Constraint Preservation

Formalization under standard Lean axioms of the local sufficient condition framework from
Section 2.3 of Gaspard Ohlmann, "Scattering of Rational Solutions to the Half-Wave Maps Equation"
(arXiv:2502.08604):
1. Local quantities $S = \max_j \|\mathbf{s}_j\|$, $\nu = \min_{j \neq k} |\mathrm{Re}(\dot{x}_j)
   - \mathrm{Re}(\dot{x}_k)|$, $D = \min_{j \neq k} |\mathrm{Re}(x_j) - \mathrm{Re}(x_k)|$,
   $\alpha = D - 16 N S / \nu$, and velocity-position order `SameOrderAsSpeeds`.
2. A priori bootstrap estimates $(\alpha)$–$(\delta)$ on $[0, T]$ and $[0, \infty)$ for rational
   HWM solutions (`proposition_scattering_bootstrap_Icc`, `proposition_scattering_aPriori`).
3. Constraint preservation (`SatisfiesConstraints`) along the first-order spin/pole ODE inside
   any non-degenerate corridor (`constraints_preserved_on_Icc`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate NNReal Topology
open Finset Filter

variable {N : ℕ}

private lemma spinNorm_le_of_deriv_le_inv_sq {f f' : ℝ → Fin 3 → ℂ} {a b C D η : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hpos : 0 < D + η * a) (hne : ∀ τ ∈ Set.Icc a b, f τ ≠ 0)
    (hf : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt f (f' τ) (Set.Icc a b) τ)
    (hbd : ∀ τ ∈ Set.Icc a b, spinNorm (f' τ) ≤ C / (D + η * τ) ^ 2) :
    spinNorm (f b) ≤ spinNorm (f a) + C / (η * (D + η * a)) - C / (η * (D + η * b)) := by
  let B t := (spinNorm (f a) + C / (η * (D + η * a))) + -(C / (η * (D + η * t)))
  have hB : ∀ t ∈ Set.Icc a b, HasDerivAt B (C / (D + η * t) ^ 2) t := fun t ht ↦
    (hasDerivAt_inv_lin hη.ne' (show 0 < D + η * t by nlinarith [ht.1]).ne').const_add _
  simpa only [B, ← sub_eq_add_neg] using image_le_of_deriv_right_le_deriv_boundary
    (f := fun t ↦ spinNorm (f t))
    (f' := fun t ↦ (dotProduct (vecConj (f t)) (f' t)).re / spinNorm (f t))
    (B := B) (B' := fun t ↦ C / (D + η * t) ^ 2)
    (fun t ht ↦ (hasDerivWithinAt_spinNorm (hf t ht) (hne t ht)).continuousWithinAt)
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hasDerivWithinAt_spinNorm
      (hf t (Set.Ico_subset_Icc_self ht)) (hne t (Set.Ico_subset_Icc_self ht))))
    (by dsimp only [B]; linarith) (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ (le_abs_self _).trans <|
      (abs_re_dotProduct_conj_div_le (hne t (Set.Ico_subset_Icc_self ht))).trans
        (hbd t (Set.Ico_subset_Icc_self ht))) (Set.right_mem_Icc.mpr hab)

private lemma im_lower_bound_of_sphere {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ}
    {S' D : ℝ} (hcons : SatisfiesConstraints m₀ s x) (hD : 0 < D)
    (hs : ∀ k, spinNorm (s k) ≤ S') (hgap : ∀ j k, j ≠ k → D ≤ |(x j).re - (x k).re|)
    (j : Fin N) : (spinNorm (s j) / Real.sqrt 2) / (1 + (N : ℝ) * S' / D) ≤ (x j).im := by
  obtain ⟨hm₀, him, hinj, hss, hsb⟩ := hcons
  have hS' : 0 ≤ S' := (spinNorm_nonneg (s j)).trans (hs j); let u : ℝ := (x j).re
  have hmu_norm : spinNorm (ratSolSpin m₀ s x u) = 1 := by
    have h1 := (satisfiesConstraints_iff_sphere hm₀ him hinj).mp (fun k ↦ ⟨hss k, hsb k⟩) u
    rw [ratSolSpin_eq_vecReal, vecReal_dotProduct] at h1
    have hdot : dotProduct (ratSolSpinReal m₀ s x u) (ratSolSpinReal m₀ s x u) = 1 :=
      Complex.ofReal_injective (by simpa using h1)
    rw [ratSolSpin_eq_vecReal, spinNorm_def, spinNormSq_vecReal, hdot, Real.sqrt_one]
  have hm0_norm : spinNorm (vecReal m₀) = 1 := by
    rw [spinNorm_def, spinNormSq_vecReal, hm₀, Real.sqrt_one]
  let selfTerm := (((u : ℂ) - x j)⁻¹) • s j + (((u : ℂ) - conj (x j))⁻¹) • vecConj (s j)
  let restPos := ∑ k ∈ univ.erase j, (((u : ℂ) - x k)⁻¹) • s k
  let restNeg := ∑ k ∈ univ.erase j, (((u : ℂ) - conj (x k))⁻¹) • vecConj (s k)
  have hdecomp : selfTerm = ratSolSpin m₀ s x u - vecReal m₀ - restPos - restNeg := by
    have hsplit : ratSolSpin m₀ s x u = vecReal m₀ + (selfTerm + (restPos + restNeg)) := by
      simp only [ratSolSpin_def, ratSolNeg_def, selfTerm, restPos, restNeg]
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]; abel
    rw [hsplit]; abel
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hself_norm : spinNorm selfTerm = Real.sqrt 2 * spinNorm (s j) / (x j).im := by
    have hself_eq : selfTerm = (((-2 / (x j).im : ℝ) : ℂ)) • vecReal (vecIm (s j)) := by
      have hux : (u : ℂ) - x j = -(((x j).im : ℂ) * Complex.I) :=
        Complex.ext (by simp [u]) (by simp)
      have huxc : (u : ℂ) - conj (x j) = ((x j).im : ℂ) * Complex.I :=
        Complex.ext (by simp [u]) (by simp)
      ext r; simp only [selfTerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecConj_apply,
        vecReal_apply, vecIm_apply, hux, huxc, inv_neg, neg_mul]
      have hdiff : s j r - conj (s j r) = (2 * ((s j r).im : ℂ)) * Complex.I :=
        Complex.ext (by simp) (by simp; ring)
      have hyC : ((x j).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (him j).ne'
      rw [show -((((x j).im : ℂ) * Complex.I)⁻¹ * s j r) +
          (((x j).im : ℂ) * Complex.I)⁻¹ * conj (s j r) =
          -(((x j).im : ℂ) * Complex.I)⁻¹ * (s j r - conj (s j r)) by ring, hdiff]
      push_cast; field_simp [hyC, Complex.I_ne_zero]
    rw [hself_eq, spinNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos two_pos, abs_of_pos (him j), (dotProduct_self_eq_zero_re_im (hss j)).2.2]
    field_simp [(show Real.sqrt 2 ≠ 0 by positivity), (him j).ne']; rw [hsq2]; ring
  have hpos_le : spinNorm restPos ≤ (N : ℝ) * S' / D :=
    spinNorm_inv_sum_le hS' hD j (fun k hk ↦ (hgap j k (ne_of_mem_erase hk).symm).trans <| by
      simpa [u] using Complex.abs_re_le_norm ((u : ℂ) - x k)) hs
  have hneg_le : spinNorm restNeg ≤ (N : ℝ) * S' / D :=
    spinNorm_inv_sum_le (x := fun k ↦ conj (x k)) (w := fun k ↦ vecConj (s k)) hS' hD j
      (fun k hk ↦ (hgap j k (ne_of_mem_erase hk).symm).trans <| by
        simpa [u] using Complex.abs_re_le_norm ((u : ℂ) - conj (x k)))
      (fun k ↦ by simpa only [spinNorm_conj] using hs k)
  have htri : Real.sqrt 2 * spinNorm (s j) / (x j).im ≤ 2 * (1 + (N : ℝ) * S' / D) := by
    rw [← hself_norm, hdecomp]
    linarith [spinNorm_sub_le (ratSolSpin m₀ s x u - vecReal m₀ - restPos) restNeg,
      spinNorm_sub_le (ratSolSpin m₀ s x u - vecReal m₀) restPos,
      spinNorm_sub_le (ratSolSpin m₀ s x u) (vecReal m₀)]
  rw [div_le_iff₀ (show 0 < 1 + (N : ℝ) * S' / D by positivity)]
  have hmul := (div_le_iff₀ (him j)).mp htri
  rw [show spinNorm (s j) / Real.sqrt 2 = Real.sqrt 2 * spinNorm (s j) / 2 by
    field_simp [(show Real.sqrt 2 ≠ 0 by positivity)]; rw [hsq2]]; linarith

/-! ### 3. Local Quantities $S$, $\nu$, $D$, $\alpha$, and Velocity-Position Order -/

/-- Maximum spin norm $S = \max_j \|\mathbf{s}_j\|$ (zero when $N = 0$). -/
def maxSpinNorm (s : Fin N → Fin 3 → ℂ) : ℝ :=
  if h : (univ : Finset (Fin N)).Nonempty then univ.sup' h (fun j ↦ spinNorm (s j)) else 0
theorem maxSpinNorm_def (s : Fin N → Fin 3 → ℂ) : maxSpinNorm s =
    if h : (univ : Finset (Fin N)).Nonempty then
      univ.sup' h (fun j ↦ spinNorm (s j)) else 0 := by
  rfl
@[simp] theorem maxSpinNorm_nonneg (s : Fin N → Fin 3 → ℂ) : 0 ≤ maxSpinNorm s := by
  rw [maxSpinNorm_def]; split_ifs with h
  · obtain ⟨j, hj⟩ := h; exact (spinNorm_nonneg (s j)).trans (le_sup' (fun k ↦ spinNorm (s k)) hj)
  · exact le_rfl
theorem spinNorm_le_maxSpinNorm (s : Fin N → Fin 3 → ℂ) (j : Fin N) :
    spinNorm (s j) ≤ maxSpinNorm s := by
  rw [maxSpinNorm_def]; split_ifs with h
  · exact le_sup' (fun k ↦ spinNorm (s k)) (mem_univ j)
  · exact (h ⟨j, mem_univ j⟩).elim
theorem maxSpinNorm_le_iff {s : Fin N → Fin 3 → ℂ} {M : ℝ} (hM : 0 ≤ M) :
    maxSpinNorm s ≤ M ↔ ∀ j, spinNorm (s j) ≤ M := by
  rw [maxSpinNorm_def]; split_ifs with h
  · simp [sup'_le_iff]
  · exact ⟨fun _ j ↦ (h ⟨j, mem_univ j⟩).elim, fun _ ↦ hM⟩
theorem maxSpinNorm_pos {s : Fin N → Fin 3 → ℂ} (hN : 0 < N) (hsne : ∀ j, s j ≠ 0) :
    0 < maxSpinNorm s :=
  lt_of_lt_of_le ((spinNorm_pos_iff _).mpr (hsne ⟨0, hN⟩)) (spinNorm_le_maxSpinNorm s ⟨0, hN⟩)

private lemma offDiag_univ_nonempty (hN : 2 ≤ N) :
    (univ : Finset (Fin N)).offDiag.Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    mem_offDiag.mpr ⟨mem_univ _, mem_univ _, by simp [Fin.ext_iff]⟩⟩

/-- Minimum pairwise real velocity gap
$\nu = \min_{j \neq k} |\mathrm{Re}(\dot{x}_j) - \mathrm{Re}(\dot{x}_k)|$ (zero when $N \le 1$). -/
def minReVelGap (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) : ℝ :=
  if h : (univ : Finset (Fin N)).offDiag.Nonempty then
    (univ : Finset (Fin N)).offDiag.inf' h
      (fun p ↦ |(poleVelocity m₀ s x p.1).re - (poleVelocity m₀ s x p.2).re|) else 0
theorem minReVelGap_def (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) :
    minReVelGap m₀ s x = if h : (univ : Finset (Fin N)).offDiag.Nonempty then
      (univ : Finset (Fin N)).offDiag.inf' h
        (fun p ↦ |(poleVelocity m₀ s x p.1).re - (poleVelocity m₀ s x p.2).re|) else 0 := by
  rfl
@[simp] theorem minReVelGap_nonneg (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) :
    0 ≤ minReVelGap m₀ s x := by
  rw [minReVelGap_def]; split_ifs with h
  · exact le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl
theorem minReVelGap_le (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    {j k : Fin N} (hjk : j ≠ k) :
    minReVelGap m₀ s x ≤ |(poleVelocity m₀ s x j).re - (poleVelocity m₀ s x k).re| := by
  have hm : (j, k) ∈ (univ : Finset (Fin N)).offDiag :=
    mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩
  rw [minReVelGap_def]; split_ifs with h
  · exact inf'_le (f := fun p : Fin N × Fin N ↦
      |(poleVelocity m₀ s x p.1).re - (poleVelocity m₀ s x p.2).re|) hm
  · exact (h ⟨(j, k), hm⟩).elim
theorem le_minReVelGap_iff (hN : 2 ≤ N) (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    {c : ℝ} : c ≤ minReVelGap m₀ s x ↔
      ∀ j k : Fin N, j ≠ k →
        c ≤ |(poleVelocity m₀ s x j).re - (poleVelocity m₀ s x k).re| := by
  rw [minReVelGap_def]; split_ifs with h
  · exact ⟨fun hc j k hjk ↦ hc.trans (inf'_le (f := fun p : Fin N × Fin N ↦
        |(poleVelocity m₀ s x p.1).re - (poleVelocity m₀ s x p.2).re|)
      (show (j, k) ∈ (univ : Finset (Fin N)).offDiag from
        mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩)),
      fun hc ↦ le_inf' h _ fun p hp ↦ hc p.1 p.2 (mem_offDiag.mp hp).2.2⟩
  · exact (h (offDiag_univ_nonempty hN)).elim

/-- Minimum pairwise real pole separation
$D = \min_{j \neq k} |\mathrm{Re}(x_j) - \mathrm{Re}(x_k)|$ (zero when $N \le 1$). -/
def minRePoleGap (x : Fin N → ℂ) : ℝ :=
  if h : (univ : Finset (Fin N)).offDiag.Nonempty then
    (univ : Finset (Fin N)).offDiag.inf' h (fun p ↦ |(x p.1).re - (x p.2).re|) else 0
theorem minRePoleGap_def (x : Fin N → ℂ) : minRePoleGap x =
    if h : (univ : Finset (Fin N)).offDiag.Nonempty then
      (univ : Finset (Fin N)).offDiag.inf' h (fun p ↦ |(x p.1).re - (x p.2).re|) else 0 := by
  rfl
@[simp] theorem minRePoleGap_nonneg (x : Fin N → ℂ) : 0 ≤ minRePoleGap x := by
  rw [minRePoleGap_def]; split_ifs with h
  · exact le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl
theorem minRePoleGap_le (x : Fin N → ℂ) {j k : Fin N} (hjk : j ≠ k) :
    minRePoleGap x ≤ |(x j).re - (x k).re| := by
  have hm : (j, k) ∈ (univ : Finset (Fin N)).offDiag :=
    mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩
  rw [minRePoleGap_def]; split_ifs with h
  · exact inf'_le (f := fun p : Fin N × Fin N ↦ |(x p.1).re - (x p.2).re|) hm
  · exact (h ⟨(j, k), hm⟩).elim
theorem le_minRePoleGap_iff (hN : 2 ≤ N) (x : Fin N → ℂ) {c : ℝ} :
    c ≤ minRePoleGap x ↔ ∀ j k : Fin N, j ≠ k → c ≤ |(x j).re - (x k).re| := by
  rw [minRePoleGap_def]; split_ifs with h
  · exact ⟨fun hc j k hjk ↦ hc.trans (inf'_le (f := fun p : Fin N × Fin N ↦
        |(x p.1).re - (x p.2).re|) (show (j, k) ∈ (univ : Finset (Fin N)).offDiag from
        mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩)),
      fun hc ↦ le_inf' h _ fun p hp ↦ hc p.1 p.2 (mem_offDiag.mp hp).2.2⟩
  · exact (h (offDiag_univ_nonempty hN)).elim

/-- Local scattering indicator $\alpha = D - 16 N S / \nu$. -/
def localAlpha (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) : ℝ :=
  minRePoleGap x - 16 * (N : ℝ) * maxSpinNorm s / minReVelGap m₀ s x
theorem localAlpha_def (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) :
    localAlpha m₀ s x =
      minRePoleGap x - 16 * (N : ℝ) * maxSpinNorm s / minReVelGap m₀ s x := by
  rfl

/-- Pole real parts are ordered identically to the real parts of their canonical velocities. -/
def SameOrderAsSpeeds (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) : Prop :=
  ∀ j k : Fin N, (poleVelocity m₀ s x k).re < (poleVelocity m₀ s x j).re → (x k).re < (x j).re
theorem sameOrderAsSpeeds_def (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) :
    SameOrderAsSpeeds m₀ s x ↔
      ∀ j k : Fin N, (poleVelocity m₀ s x k).re < (poleVelocity m₀ s x j).re →
        (x k).re < (x j).re := Iff.rfl

/-- Distinct real velocities and `SameOrderAsSpeeds` force `0 < minRePoleGap`. -/
theorem minRePoleGap_pos_of_sameOrderAsSpeeds (hN : 2 ≤ N) {m₀ : Fin 3 → ℝ}
    {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ} (hν : 0 < minReVelGap m₀ s x)
    (hord : SameOrderAsSpeeds m₀ s x) : 0 < minRePoleGap x := by
  rw [minRePoleGap_def]; split_ifs with h
  · refine (lt_inf'_iff h).mpr fun p hp ↦ ?_
    have hgap := hν.trans_le (minReVelGap_le m₀ s x (mem_offDiag.mp hp).2.2)
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hgap)) with hlt | hgt
    · exact abs_pos.mpr (by linarith [hord p.2 p.1 hlt])
    · exact abs_pos.mpr (by linarith [hord p.1 p.2 hgt])
  · exact (h (offDiag_univ_nonempty hN)).elim

/-! ### 4. Bootstrap Estimates $(\alpha)$–$(\delta)$ on $[0, T]$ and $[0, \infty)$ -/

private lemma sSup_eq_right_of_continuous_bootstrap {T : ℝ} (hT : 0 ≤ T) (P : ℝ → Prop)
    (hP0 : P 0) (hP_closed : ∀ t ∈ Set.Icc 0 T, (∀ τ ∈ Set.Ico 0 t, P τ) → P t)
    (hP_open : ∀ t ∈ Set.Ico 0 T, (∀ τ ∈ Set.Icc 0 t, P τ) →
      ∃ δ > 0, ∀ τ ∈ Set.Icc t (min T (t + δ)), P τ) : ∀ t ∈ Set.Icc 0 T, P t := by
  let A : Set ℝ := {t ∈ Set.Icc 0 T | ∀ τ ∈ Set.Icc 0 t, P τ}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, fun τ hτ ↦ (le_antisymm hτ.2 hτ.1).symm ▸ hP0⟩
  have hbdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  set tstar := sSup A
  have ht0 : 0 ≤ tstar := le_csSup hbdd h0A
  have htT : tstar ≤ T := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hIco : ∀ τ ∈ Set.Ico 0 tstar, P τ := fun τ hτ ↦ by
    obtain ⟨u, huA, hτu⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hτ.2
    exact huA.2 τ ⟨hτ.1, hτu.le⟩
  have hIcc : ∀ τ ∈ Set.Icc 0 tstar, P τ := fun τ hτ ↦
    (eq_or_lt_of_le hτ.2).elim (fun h ↦ h ▸ hP_closed tstar ⟨ht0, htT⟩ hIco)
      (fun h ↦ hIco τ ⟨hτ.1, h⟩)
  have hteq : tstar = T := by
    by_contra hne
    obtain ⟨δ, hδ, hstep⟩ := hP_open tstar ⟨ht0, lt_of_le_of_ne htT hne⟩ hIcc
    have ht'A : min T (tstar + δ) ∈ A := ⟨⟨ht0.trans (le_min htT (by linarith)), min_le_left _ _⟩,
      fun τ hτ ↦ (le_total τ tstar).elim (fun h ↦ hIcc τ ⟨hτ.1, h⟩) (fun h ↦ hstep τ ⟨h, hτ.2⟩)⟩
    have hlt : tstar < min T (tstar + δ) := lt_min (lt_of_le_of_ne htT hne) (by linarith)
    linarith [le_csSup hbdd ht'A]
  exact fun t ht ↦ hIcc t (hteq ▸ ht)
private lemma le_of_continuousOn_Ico {f : ℝ → ℝ} {t c : ℝ} (ht : 0 < t)
    (hf : ContinuousOn f (Set.Icc 0 t)) (hle : ∀ τ ∈ Set.Ico 0 t, f τ ≤ c) : f t ≤ c := by
  have hne : (𝓝[Set.Ico 0 t] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht.ne]; exact Set.right_mem_Icc.mpr ht.le
  exact le_of_tendsto ((hf t (Set.right_mem_Icc.mpr ht.le)).mono_left
    (nhdsWithin_mono t Set.Ico_subset_Icc_self)) (eventually_nhdsWithin_of_forall hle)
private lemma exists_pos_forall_Icc_le_of_lt {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {T t : ℝ}
    {c : ι → ℝ} (ht : t ∈ Set.Ico 0 T) (hf : ∀ i, ContinuousOn (f i) (Set.Icc 0 T))
    (hlt : ∀ i, f i t < c i) :
    ∃ δ > 0, ∀ τ ∈ Set.Icc t (min T (t + δ)), ∀ i, f i τ ≤ c i := by
  have hall : {τ | ∀ i, f i τ < c i} ∈ 𝓝[Set.Icc 0 T] t := eventually_all.mpr fun i ↦
    (hf i t (Set.Ico_subset_Icc_self ht)).eventually (gt_mem_nhds (hlt i))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hall
  refine ⟨δ / 2, half_pos hδ, fun τ hτ i ↦ (hball ⟨Metric.mem_ball.mpr ?_,
    ⟨ht.1.trans hτ.1, hτ.2.trans (min_le_left _ _)⟩⟩ i).le⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
  linarith [hτ.2.trans (min_le_right T (t + δ / 2))]

/-- Bootstrap estimates $(\alpha)$–$(\delta)$ for any rational HWM solution on $[0, T]$ satisfying
the local scattering hypotheses at $t = 0$. -/
theorem proposition_scattering_bootstrap_Icc (hN : 2 ≤ N) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    {s₀ : Fin N → Fin 3 → ℂ} {x₀ : Fin N → ℂ} {κ S' η : ℝ}
    (hsol : IsRationalHWMSolutionOn N (Set.Icc 0 T) m₀ s x)
    (hs0 : s 0 = s₀) (hx0 : x 0 = x₀)
    (hν : 0 < minReVelGap m₀ s₀ x₀) (hord : SameOrderAsSpeeds m₀ s₀ x₀)
    (hκ : 0 < κ) (hη : 0 < η)
    (h1 : 4 / κ + η ≤ minReVelGap m₀ s₀ x₀)
    (h2 : maxSpinNorm s₀ + 2 * (N : ℝ) * S' ^ 2 / (η * minRePoleGap x₀) < S')
    (h3 : 2 * (N : ℝ) * S' ^ 2 * κ / η ≤ minRePoleGap x₀ ^ 2) :
    (∀ t ∈ Set.Icc 0 T, ∀ j k, j ≠ k → minRePoleGap x₀ + η * t ≤ |(x t j).re - (x t k).re|) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ j k,
      (poleVelocity m₀ s₀ x₀ k).re < (poleVelocity m₀ s₀ x₀ j).re →
      (x t k).re < (x t j).re ∧
      η ≤ (poleVelocity m₀ (s t) (x t) j).re - (poleVelocity m₀ (s t) (x t) k).re) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ j,
      |(poleVelocity m₀ (s t) (x t) j).re - (poleVelocity m₀ s₀ x₀ j).re| ≤ 1 / κ) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ j,
      spinNorm (s t j) ≤ maxSpinNorm s₀ + 2 * (N : ℝ) * S' ^ 2 / (η * minRePoleGap x₀)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ j,
      spinNorm (s₀ j) * Real.exp (-4 * (N : ℝ) * S' / (η * minRePoleGap x₀)) ≤ spinNorm (s t j)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ j,
      (spinNorm (s₀ j) / Real.sqrt 2) * Real.exp (-4 * (N : ℝ) * S' / (η * minRePoleGap x₀)) /
        (1 + (N : ℝ) * S' / minRePoleGap x₀) ≤ (x t j).im) := by
  set D := minRePoleGap x₀; set S := maxSpinNorm s₀; set ν := minReVelGap m₀ s₀ x₀
  have hD : 0 < D := minRePoleGap_pos_of_sameOrderAsSpeeds hN hν hord
  have hterm_nn : 0 ≤ 2 * (N : ℝ) * S' ^ 2 / (η * D) := by positivity
  have hS_lt : S < S' := by linarith
  have hS' : 0 < S' := (maxSpinNorm_nonneg s₀).trans_lt hS_lt
  have hs0_le_S' : ∀ j, spinNorm (s 0 j) ≤ S' := fun j ↦ by
    rw [hs0]; exact (spinNorm_le_maxSpinNorm s₀ j).trans hS_lt.le
  have hexp_le : Real.exp (-4 * (N : ℝ) * S' / (η * D)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity))
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have hcons0 : SatisfiesConstraints m₀ s₀ x₀ := by
      simpa [hs0, hx0] using hsol.constraints 0 ⟨le_rfl, le_rfl⟩
    refine ⟨fun t ht j k hjk ↦ ?_, fun t ht j k hlt ↦ ?_, fun t ht j ↦ ?_, fun t ht j ↦ ?_,
      fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
    · rw [le_antisymm ht.2 ht.1, hx0, mul_zero, add_zero]; exact minRePoleGap_le x₀ hjk
    · rw [le_antisymm ht.2 ht.1, hs0, hx0]
      have hne : j ≠ k := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hgap := minReVelGap_le m₀ s₀ x₀ hne
      rw [abs_of_pos (sub_pos.mpr hlt)] at hgap
      exact ⟨hord j k hlt, by linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hκ]⟩
    · rw [le_antisymm ht.2 ht.1, hs0, hx0, sub_self, abs_zero]; positivity
    · rw [le_antisymm ht.2 ht.1, hs0]; exact (spinNorm_le_maxSpinNorm s₀ j).trans (by linarith)
    · rw [le_antisymm ht.2 ht.1, hs0]; exact mul_le_of_le_one_right (spinNorm_nonneg _) hexp_le
    · rw [le_antisymm ht.2 ht.1, hx0]
      have hlb := im_lower_bound_of_sphere hcons0 hD
        (fun k ↦ (spinNorm_le_maxSpinNorm s₀ k).trans hS_lt.le) (fun _ _ h ↦ minRePoleGap_le x₀ h) j
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right
        (div_nonneg (spinNorm_nonneg _) (Real.sqrt_nonneg _)) hexp_le) (by positivity)).trans hlb
  have hU : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hTpos
  let v τ j := poleVelocity m₀ (s τ) (x τ) j
  have hv_cont : ∀ j, ContinuousOn (fun τ ↦ v τ j) (Set.Icc 0 T) := fun j τ hτ ↦
    (hasDerivWithinAt_poleVelocity hsol hU hτ j).continuousWithinAt
  have hv_abs_cont : ∀ j, ContinuousOn (fun τ ↦ |(v τ j).re - (v 0 j).re|) (Set.Icc 0 T) :=
    fun j ↦ ((Complex.continuous_re.comp_continuousOn (hv_cont j)).sub continuousOn_const).abs
  have hs_cont : ∀ j, ContinuousOn (fun τ ↦ spinNorm (s τ j)) (Set.Icc 0 T) := fun j ↦
    continuous_spinNorm.comp_continuousOn fun τ hτ ↦ (hsol.s_diff τ hτ j).continuousWithinAt
  let P (t : ℝ) : Prop :=
    (∀ j, spinNorm (s t j) ≤ S') ∧ (∀ j, |(v t j).re - (v 0 j).re| ≤ 2 / κ)
  have hP0 : P 0 := ⟨hs0_le_S', fun j ↦ by rw [sub_self, abs_zero]; positivity⟩
  have himprove : ∀ t ∈ Set.Icc 0 T, (∀ τ ∈ Set.Icc 0 t, P τ) →
      (∀ τ ∈ Set.Icc 0 t, ∀ j k, j ≠ k → D + η * τ ≤ |(x τ j).re - (x τ k).re|) ∧
      (∀ τ ∈ Set.Icc 0 t, ∀ j k, (v 0 k).re < (v 0 j).re →
        (x τ k).re < (x τ j).re ∧ η ≤ (v τ j).re - (v τ k).re) ∧
      (∀ τ ∈ Set.Icc 0 t, ∀ j, |(v τ j).re - (v 0 j).re| ≤ 1 / κ) ∧
      (∀ τ ∈ Set.Icc 0 t, ∀ j, spinNorm (s τ j) ≤ S + 2 * (N : ℝ) * S' ^ 2 / (η * D)) := by
    intro t ht hPt
    have hv_order : ∀ τ ∈ Set.Icc 0 t, ∀ j k, (v 0 k).re < (v 0 j).re →
        η ≤ (v τ j).re - (v τ k).re := fun τ hτ j k hlt ↦ by
      have hne : j ≠ k := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hgap : ν ≤ (v 0 j).re - (v 0 k).re := by
        have h1 := minReVelGap_le m₀ s₀ x₀ hne
        change ν ≤ _ at h1
        rw [← hs0, ← hx0, abs_of_pos (sub_pos.mpr hlt)] at h1; exact h1
      linarith [(abs_le.mp ((hPt τ hτ).2 j)).1, (abs_le.mp ((hPt τ hτ).2 k)).2, h1,
        show 4 / κ = 2 / κ + 2 / κ by ring]
    have hx_order : ∀ τ ∈ Set.Icc 0 t, ∀ j k, (v 0 k).re < (v 0 j).re →
        D + η * τ ≤ (x τ j).re - (x τ k).re := fun τ hτ j k hlt ↦ by
      have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right (hτ.2.trans ht.2)
      have hdiff : ∀ u ∈ Set.Icc 0 τ, HasDerivWithinAt (fun r ↦ -((x r j).re - (x r k).re))
          (-((v u j).re - (v u k).re)) (Set.Icc 0 τ) u := fun u hu ↦
        ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt u
            ((hsol.hasDerivWithinAt_pole hU (hsub hu) j).mono hsub)).fun_sub
          (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt u
            ((hsol.hasDerivWithinAt_pole hU (hsub hu) k).mono hsub))).neg
      have h0 : -((x 0 j).re - (x 0 k).re) ≤ -(D + η * 0) := by
        have hlt0 : (x 0 k).re < (x 0 j).re := by
          rw [hx0]; exact hord j k (by simpa [v, hs0, hx0] using hlt)
        have hne : j ≠ k := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
        have hgap := minRePoleGap_le x₀ hne
        change D ≤ |(x₀ j).re - (x₀ k).re| at hgap
        rw [← hx0, abs_of_pos (sub_pos.mpr hlt0)] at hgap; linarith
      have hB : ∀ u, HasDerivAt (fun r ↦ -(D + η * r)) (-η) u := fun u ↦ by
        convert ((hasDerivAt_const u D).fun_add ((hasDerivAt_id u).const_mul η)).neg using 1
        · ext r; simp
        · simp
      linarith [image_le_of_deriv_right_le_deriv_boundary
        (fun u hu ↦ (hdiff u hu).continuousWithinAt)
        (fun u hu ↦ hasDerivWithinAt_Ici_of_Icc hu (hdiff u (Set.Ico_subset_Icc_self hu)))
        h0 (fun u _ ↦ (hB u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hB u).hasDerivWithinAt)
        (fun u hu ↦ by linarith [hv_order u ⟨hu.1, hu.2.le.trans hτ.2⟩ j k hlt])
        (Set.right_mem_Icc.mpr hτ.1)]
    have hsep_t : ∀ τ ∈ Set.Icc 0 t, ∀ j k, j ≠ k → D + η * τ ≤ |(x τ j).re - (x τ k).re| :=
      fun τ hτ j k hjk ↦ by
        have hgap := hν.trans_le (minReVelGap_le m₀ s₀ x₀ hjk)
        rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hgap)) with hlt | hgt
        · rw [abs_sub_comm]; exact (hx_order τ hτ k j (by simpa [v, hs0, hx0] using hlt)).trans
            (le_abs_self _)
        · exact (hx_order τ hτ j k (by simpa [v, hs0, hx0] using hgt)).trans (le_abs_self _)
    have hsep_norm : ∀ τ ∈ Set.Icc 0 t, ∀ j k, j ≠ k → D + η * τ ≤ ‖x τ j - x τ k‖ :=
      fun τ hτ j k hjk ↦ (hsep_t τ hτ j k hjk).trans <| by
        simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x τ j - x τ k)
    refine ⟨hsep_t, fun τ hτ j k hlt ↦ ⟨by linarith [hx_order τ hτ j k hlt, mul_nonneg hη.le hτ.1],
      hv_order τ hτ j k hlt⟩, fun τ hτ j ↦ ?_, fun τ hτ j ↦ ?_⟩
    · have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right (hτ.2.trans ht.2)
      have hres := norm_sub_le_of_deriv_le_inv_pow 1 (C := 4 * (N : ℝ) * S' ^ 2) (D := D) (η := η)
        hτ.1 hη (by linarith)
        (fun u hu ↦ (hasDerivWithinAt_poleVelocity hsol hU (hsub hu) j).mono hsub)
        (fun u hu ↦ norm_poleAccel_le hS'.le (by nlinarith [hu.1])
          (hPt u ⟨hu.1, hu.2.trans hτ.2⟩).1 (hsep_norm u ⟨hu.1, hu.2.trans hτ.2⟩) j)
      have hDp : 0 < D + η * τ := by nlinarith [hτ.1]
      have htail : 0 ≤ 4 * (N : ℝ) * S' ^ 2 / ((1 + 1 : ℝ) * η * (D + η * τ) ^ 2) := by positivity
      have hbd1 : 4 * (N : ℝ) * S' ^ 2 / ((1 + 1 : ℝ) * η * (D + η * 0) ^ 2) ≤ 1 / κ := by
        rw [mul_zero, add_zero, div_le_div_iff₀ (by positivity) hκ]
        have h3' := (div_le_iff₀ hη).mp h3; linarith
      have hre_le : |(v τ j).re - (v 0 j).re| ≤ ‖v τ j - v 0 j‖ := by
        simpa only [Complex.sub_re] using Complex.abs_re_le_norm (v τ j - v 0 j)
      linarith
    · have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right (hτ.2.trans ht.2)
      have hres := spinNorm_le_of_deriv_le_inv_sq (C := 2 * (N : ℝ) * S' ^ 2) (D := D) (η := η)
        hτ.1 hη (by linarith) (fun u hu ↦ hsol.spin_ne_zero u (hsub hu) j)
        (fun u hu ↦ (hsol.hasDerivWithinAt_spin hU (hsub hu) j).mono hsub)
        (fun u hu ↦ (spinNorm_spinODERhs_le hS'.le (by nlinarith [hu.1])
          (hPt u ⟨hu.1, hu.2.trans hτ.2⟩).1 (hsep_norm u ⟨hu.1, hu.2.trans hτ.2⟩) j).trans <|
          (mul_le_mul_of_nonneg_left ((hPt u ⟨hu.1, hu.2.trans hτ.2⟩).1 j) (by positivity)).trans_eq
            (by ring))
      have hDp : 0 < D + η * τ := by nlinarith [hτ.1]
      have htail : 0 ≤ 2 * (N : ℝ) * S' ^ 2 / (η * (D + η * τ)) := by positivity
      have hs0j : spinNorm (s 0 j) ≤ S := by rw [hs0]; exact spinNorm_le_maxSpinNorm s₀ j
      rw [mul_zero, add_zero] at hres; linarith
  have hPT : ∀ t ∈ Set.Icc 0 T, P t := sSup_eq_right_of_continuous_bootstrap hT P hP0
    (fun t ht hIco ↦ (eq_or_lt_of_le ht.1).elim (fun h0 ↦ h0 ▸ hP0) fun htpos ↦
      ⟨fun j ↦ le_of_continuousOn_Ico (f := fun τ ↦ spinNorm (s τ j)) htpos
          ((hs_cont j).mono (Set.Icc_subset_Icc_right ht.2)) (fun τ hτ ↦ (hIco τ hτ).1 j),
       fun j ↦ le_of_continuousOn_Ico (f := fun τ ↦ |(v τ j).re - (v 0 j).re|) htpos
          ((hv_abs_cont j).mono (Set.Icc_subset_Icc_right ht.2)) (fun τ hτ ↦ (hIco τ hτ).2 j)⟩)
    (fun t ht hIcc ↦ by
      obtain ⟨-, -, hv1, hs1⟩ := himprove t (Set.Ico_subset_Icc_self ht) hIcc
      let F : Fin N ⊕ Fin N → ℝ → ℝ :=
        Sum.elim (fun j τ ↦ spinNorm (s τ j)) (fun j τ ↦ |(v τ j).re - (v 0 j).re|)
      let C : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ ↦ S') (fun _ ↦ 2 / κ)
      obtain ⟨δ, hδ, hstep⟩ := exists_pos_forall_Icc_le_of_lt (f := F) (c := C) ht
        (Sum.rec hs_cont hv_abs_cont)
        (Sum.rec (fun j ↦ (hs1 t (Set.right_mem_Icc.mpr ht.1) j).trans_lt h2)
          (fun j ↦ (hv1 t (Set.right_mem_Icc.mpr ht.1) j).trans_lt <| by
            dsimp only [C, Sum.elim_inr]
            linarith [div_pos one_pos hκ, show 2 / κ = 2 * (1 / κ) by ring]))
      exact ⟨δ, hδ, fun τ hτ ↦ ⟨fun j ↦ hstep τ hτ (Sum.inl j), fun j ↦ hstep τ hτ (Sum.inr j)⟩⟩)
  obtain ⟨hsep_T, hord_T, hv_T, hs_T⟩ := himprove T (Set.right_mem_Icc.mpr hT) hPT
  have hlb_T : ∀ t ∈ Set.Icc 0 T, ∀ j,
      spinNorm (s₀ j) * Real.exp (-4 * (N : ℝ) * S' / (η * D)) ≤ spinNorm (s t j) := by
    intro t ht j
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hres := spinNorm_ge_of_deriv_le_inv_sq_mul (C := 2 * (N : ℝ) * S') (D := D) (η := η)
      ht.1 (by positivity) hη (by linarith) (fun u hu ↦ hsol.spin_ne_zero u (hsub hu) j)
      (fun u hu ↦ (hsol.hasDerivWithinAt_spin hU (hsub hu) j).mono hsub)
      (fun u hu ↦ spinNorm_spinODERhs_le hS'.le (by nlinarith [hu.1]) (hPT u (hsub hu)).1
        (fun j' k' hjk ↦ (hsep_T u (hsub hu) j' k' hjk).trans <| by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x u j' - x u k')) j)
    rw [hs0, mul_zero, add_zero] at hres
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (spinNorm_nonneg _)).trans hres
    rw [show -4 * (N : ℝ) * S' / (η * D) = -(4 * (N : ℝ) * S' / (η * D)) by ring, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
  have him_T : ∀ t ∈ Set.Icc 0 T, ∀ j,
      (spinNorm (s₀ j) / Real.sqrt 2) * Real.exp (-4 * (N : ℝ) * S' / (η * D)) /
        (1 + (N : ℝ) * S' / D) ≤ (x t j).im := fun t ht j ↦ by
    have hsph := im_lower_bound_of_sphere (hsol.constraints t ht) hD (hPT t ht).1
      (fun j' k' hjk ↦ (le_add_of_nonneg_right (mul_nonneg hη.le ht.1)).trans
        (hsep_T t ht j' k' hjk)) j
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hsph
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hlb_T t ht j) (by positivity)
  exact ⟨hsep_T, fun t ht j k hlt ↦ hord_T t ht j k (by simpa [v, hs0, hx0] using hlt),
    fun t ht j ↦ by simpa [v, hs0, hx0] using hv_T t ht j, hs_T, hlb_T, him_T⟩

/-- A priori global bootstrap estimates $(\alpha)$–$(\delta)$ for any rational HWM solution on
$[0, \infty)$ satisfying the local scattering hypotheses at $t = 0$. -/
theorem proposition_scattering_aPriori (hN : 2 ≤ N) {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    {s₀ : Fin N → Fin 3 → ℂ} {x₀ : Fin N → ℂ} {κ S' η : ℝ}
    (hsol : IsRationalHWMSolutionNonneg N m₀ s x) (hs0 : s 0 = s₀) (hx0 : x 0 = x₀)
    (hν : 0 < minReVelGap m₀ s₀ x₀) (hord : SameOrderAsSpeeds m₀ s₀ x₀)
    (hκ : 0 < κ) (hη : 0 < η)
    (h1 : 4 / κ + η ≤ minReVelGap m₀ s₀ x₀)
    (h2 : maxSpinNorm s₀ + 2 * (N : ℝ) * S' ^ 2 / (η * minRePoleGap x₀) < S')
    (h3 : 2 * (N : ℝ) * S' ^ 2 * κ / η ≤ minRePoleGap x₀ ^ 2) :
    (∀ t ≥ 0, ∀ j k, j ≠ k → minRePoleGap x₀ + η * t ≤ |(x t j).re - (x t k).re|) ∧
    (∀ t ≥ 0, ∀ j k, j ≠ k →
      ∃ d ≥ η, HasDerivWithinAt (fun τ ↦ |(x τ j).re - (x τ k).re|) d (Set.Ici 0) t) ∧
    (∀ t ≥ 0, ∀ j, |(poleVelocity m₀ (s t) (x t) j).re - (poleVelocity m₀ s₀ x₀ j).re| ≤ 2 / κ) ∧
    (∀ t ≥ 0, ∀ j, spinNorm (s t j) ≤ S') ∧
    (∀ t ≥ 0, ∀ j,
      (spinNorm (s₀ j) / Real.sqrt 2) * Real.exp (-4 * (N : ℝ) * S' / (η * minRePoleGap x₀)) /
        (1 + (N : ℝ) * S' / minRePoleGap x₀) ≤ (x t j).im) := by
  have hall := fun t (ht : 0 ≤ t) ↦ proposition_scattering_bootstrap_Icc hN ht
    ⟨fun τ hτ ↦ hsol.constraints τ hτ.1, fun τ hτ ↦ hsol.spin_ne_zero τ hτ.1,
     fun τ hτ j ↦ (hsol.s_diff τ hτ.1 j).mono fun _ h ↦ h.1,
     fun τ hτ j ↦ (hsol.x_diff τ hτ.1 j).mono fun _ h ↦ h.1,
     fun τ hτ u ↦ (hsol.pde τ hτ.1 u).mono fun _ h ↦ h.1⟩ hs0 hx0 hν hord hκ hη h1 h2 h3
  refine ⟨fun t ht ↦ (hall t ht).1 t (Set.right_mem_Icc.mpr ht), fun t ht j k hjk ↦ ?_,
    fun t ht j ↦ ((hall t ht).2.2.1 t (Set.right_mem_Icc.mpr ht) j).trans
      (by linarith [div_pos one_pos hκ, show 2 / κ = 2 * (1 / κ) by ring]),
    fun t ht j ↦ ((hall t ht).2.2.2.1 t (Set.right_mem_Icc.mpr ht) j).trans h2.le,
    fun t ht ↦ (hall t ht).2.2.2.2.2 t (Set.right_mem_Icc.mpr ht)⟩
  have hgap := hν.trans_le (minReVelGap_le m₀ s₀ x₀ hjk)
  have hdj := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (hsol.hasDerivWithinAt_pole (uniqueDiffOn_Ici 0) ht j)
  have hdk := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (hsol.hasDerivWithinAt_pole (uniqueDiffOn_Ici 0) ht k)
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hgap)) with hlt | hgt
  · refine ⟨(poleVelocity m₀ (s t) (x t) k).re - (poleVelocity m₀ (s t) (x t) j).re,
      ((hall t ht).2.1 t (Set.right_mem_Icc.mpr ht) k j hlt).2,
      (hdk.fun_sub hdj).congr (fun τ hτ ↦ by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr
          ((hall τ hτ).2.1 τ (Set.right_mem_Icc.mpr hτ) k j hlt).1)]; rfl) (by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr
          ((hall t ht).2.1 t (Set.right_mem_Icc.mpr ht) k j hlt).1)]; rfl)⟩
  · refine ⟨(poleVelocity m₀ (s t) (x t) j).re - (poleVelocity m₀ (s t) (x t) k).re,
      ((hall t ht).2.1 t (Set.right_mem_Icc.mpr ht) j k hgt).2,
      (hdj.fun_sub hdk).congr (fun τ hτ ↦
        abs_of_pos (sub_pos.mpr ((hall τ hτ).2.1 τ (Set.right_mem_Icc.mpr hτ) j k hgt).1))
        (abs_of_pos (sub_pos.mpr ((hall t ht).2.1 t (Set.right_mem_Icc.mpr ht) j k hgt).1))⟩

/-! ### 5. Constraint Preservation along the First-Order Spin/Pole ODE -/

private abbrev fullPolesL (x : Fin N → ℂ) : Fin N ⊕ Fin N → ℂ := Sum.elim x (fun j ↦ conj (x j))
private abbrev fullSpinsL (s : Fin N → Fin 3 → ℂ) : Fin N ⊕ Fin N → Fin 3 → ℂ :=
  Sum.elim s (fun j ↦ vecConj (s j))
private lemma spin_cross_identity (s w b : Fin 3 → ℂ) :
    (dotProduct s w) • crossProduct s b + (dotProduct (crossProduct s w) b) • s -
      (dotProduct s b) • crossProduct s w = (dotProduct s s) • crossProduct w b := by
  simp only [funext_iff, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    cross_apply, Fin.sum_univ_three]
  intro i; fin_cases i <;> simp <;> ring
private lemma triple_cyclic (u v z : Fin 3 → ℂ) :
    dotProduct (crossProduct u v) z = dotProduct u (crossProduct v z) := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring
private lemma triple_swap (u v z : Fin 3 → ℂ) :
    dotProduct (crossProduct u v) z = -dotProduct (crossProduct u z) v := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring
private lemma poleVelocity_smul_sub_cross {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ}
    {x : Fin N → ℂ} {j : Fin N} (hss : dotProduct (s j) (s j) = 0) (hsne : s j ≠ 0) :
    poleVelocity m₀ s x j • s j - Complex.I • crossProduct (s j) (spinFieldAt m₀ s x j) =
      (-(dotProduct (s j) (spinFieldAt m₀ s x j) / (spinNormSq (s j) : ℂ))) •
        (Complex.I • crossProduct (s j) (vecConj (s j))) := by
  have hns : (spinNormSq (s j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((spinNormSq_pos_iff _).mpr hsne).ne'
  have hid := spin_cross_identity (s j) (vecConj (s j)) (spinFieldAt m₀ s x j)
  rw [dotProduct_vecConj_self, hss, zero_smul] at hid
  refine smul_right_injective (Fin 3 → ℂ) hns ?_
  ext r; have hr := congr_fun hid r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    poleVelocity_def] at hr ⊢
  rw [mul_sub]
  have h1 : (spinNormSq (s j) : ℂ) * (-Complex.I / (spinNormSq (s j) : ℂ) *
      dotProduct (crossProduct (s j) (vecConj (s j))) (spinFieldAt m₀ s x j) * s j r) =
      -Complex.I * dotProduct (crossProduct (s j) (vecConj (s j))) (spinFieldAt m₀ s x j) *
        s j r := by
    field_simp [hns]
  have h2 : (spinNormSq (s j) : ℂ) * (-(dotProduct (s j) (spinFieldAt m₀ s x j) /
      (spinNormSq (s j) : ℂ)) * (Complex.I * crossProduct (s j) (vecConj (s j)) r)) =
      -(dotProduct (s j) (spinFieldAt m₀ s x j) *
        (Complex.I * crossProduct (s j) (vecConj (s j)) r)) := by
    field_simp [hns]
  rw [h1, h2]; linear_combination -Complex.I * hr
private lemma sum_erase_swap_l {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (U : Finset ι) (f : ι → ι → M) :
    (∑ a ∈ U, ∑ b ∈ U.erase a, f a b) = ∑ a ∈ U, ∑ b ∈ U.erase a, f b a := by
  have h : ∀ g : ι → ι → M, (∑ a ∈ U, ∑ b ∈ U.erase a, g a b) =
      ∑ a ∈ U, ∑ b ∈ U, if b ≠ a then g a b else 0 := fun g ↦ sum_congr rfl fun a _ ↦ by
    rw [← sum_filter]; exact sum_congr (by ext b; simp [mem_erase, and_comm]) fun _ _ ↦ rfl
  rw [h f, h (fun a b ↦ f b a), sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
    by_cases hab : a = b <;> simp [hab, eq_comm]
private lemma sum_erase_inl_l {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [AddCommGroup M] (f : α ⊕ β → M) (j : α) :
    ∑ b ∈ univ.erase (Sum.inl j), f b =
      (∑ k ∈ univ.erase j, f (Sum.inl k)) + ∑ k : β, f (Sum.inr k) := by
  rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sum_type, add_sub_right_comm,
    ← sum_erase_eq_sub (mem_univ j)]
private lemma sum_erase_inr_l {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [AddCommGroup M] (f : α ⊕ β → M) (j : β) :
    ∑ b ∈ univ.erase (Sum.inr j), f b =
      (∑ k : α, f (Sum.inl k)) + ∑ k ∈ univ.erase j, f (Sum.inr k) := by
  rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sum_type, add_sub_assoc,
    ← sum_erase_eq_sub (mem_univ j)]
private lemma pole_ne_conj_l {x : Fin N → ℂ} (him : ∀ j, 0 < (x j).im) (j k : Fin N) :
    x j ≠ conj (x k) :=
  fun h ↦ by have := congr_arg Complex.im h; simp at this; linarith [him j, him k]
private lemma fullPolesL_inj {x : Fin N → ℂ} (him : ∀ j, 0 < (x j).im)
    (hinj : Function.Injective x) : Function.Injective (fullPolesL x) := by
  rintro (j | j) (k | k) h
  exacts [congr_arg Sum.inl (hinj h), (pole_ne_conj_l him j k h).elim,
    (pole_ne_conj_l him k j h.symm).elim, congr_arg Sum.inr (hinj ((starRingEnd ℂ).injective h))]
private lemma fullFieldAt_inl_l (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (j : Fin N) : vecReal m₀ + ∑ b ∈ univ.erase (Sum.inl j : Fin N ⊕ Fin N),
      ((fullPolesL x (Sum.inl j) - fullPolesL x b)⁻¹) • fullSpinsL s b =
        spinFieldAt m₀ s x j := by
  rw [spinFieldAt_def, sum_erase_inl_l, add_assoc]; rfl
private lemma fullFieldAt_inr_l (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (j : Fin N) : vecReal m₀ + ∑ b ∈ univ.erase (Sum.inr j : Fin N ⊕ Fin N),
      ((fullPolesL x (Sum.inr j) - fullPolesL x b)⁻¹) • fullSpinsL s b =
      vecConj (spinFieldAt m₀ s x j) := by
  rw [sum_erase_inr_l]; ext r
  simp only [spinFieldAt_def, Pi.add_apply, Finset.sum_apply, vecConj_apply, map_add, map_sum,
    Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, vecReal_apply, Complex.conj_ofReal,
    fullPolesL, fullSpinsL, Sum.elim_inl, Sum.elim_inr, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; abel
private lemma constraint_deriv_alg {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ}
    (him : ∀ j, 0 < (x j).im) (hinj : Function.Injective x)
    (hss : ∀ j, dotProduct (s j) (s j) = 0) (hsne : ∀ j, s j ≠ 0) (j : Fin N) :
    let p := fullPolesL x; let w := fullSpinsL s; let a : Fin N ⊕ Fin N := Sum.inl j
    let dw : Fin N ⊕ Fin N → Fin 3 → ℂ :=
      Sum.elim (spinODERhs s x) (fun k ↦ vecConj (spinODERhs s x k))
    let v : Fin N ⊕ Fin N → ℂ :=
      Sum.elim (poleVelocity m₀ s x) (fun k ↦ conj (poleVelocity m₀ s x k))
    let e k := (-(dotProduct (s k) (spinFieldAt m₀ s x k) / (spinNormSq (s k) : ℂ))) •
      (Complex.I • crossProduct (s k) (vecConj (s k)))
    let E : Fin N ⊕ Fin N → Fin 3 → ℂ := Sum.elim e (fun k ↦ vecConj (e k))
    dotProduct (dw a) (spinFieldAt m₀ s x j) + ∑ b ∈ univ.erase a,
        (dotProduct (w a) (dw b) / (p a - p b) -
          (v a - v b) * dotProduct (w a) (w b) / (p a - p b) ^ 2) =
      ∑ b ∈ univ.erase a, ((p a - p b) ^ 2)⁻¹ *
        (dotProduct (w a) (E b) - dotProduct (w b) (E a)) := by
  intro p w a dw v e E
  let σ : Fin N ⊕ Fin N → ℂ := Sum.elim (fun _ ↦ -Complex.I) (fun _ ↦ Complex.I)
  let F (b : Fin N ⊕ Fin N) : Fin 3 → ℂ :=
    vecReal m₀ + ∑ c ∈ univ.erase b, ((p b - p c)⁻¹) • w c
  let U : Finset (Fin N ⊕ Fin N) := univ.erase a
  have hp_inj := fullPolesL_inj him hinj
  have hFa : F a = spinFieldAt m₀ s x j := fullFieldAt_inl_l m₀ s x j
  have hdw : ∀ b, dw b = ∑ c ∈ univ.erase b,
      ((σ b + σ c) / (p b - p c) ^ 2) • crossProduct (w b) (w c) := by
    rintro (k | k)
    · rw [sum_erase_inl_l, show ∑ l : Fin N, ((σ (Sum.inl k) + σ (Sum.inr l)) /
          (p (Sum.inl k) - p (Sum.inr l)) ^ 2) •
          crossProduct (w (Sum.inl k)) (w (Sum.inr l)) = 0 by simp [σ],
        add_zero, show dw (Sum.inl k) = spinODERhs s x k from rfl, spinODERhs_def, smul_sum]
      exact sum_congr rfl fun l _ ↦ by
        simp only [p, w, σ, fullPolesL, fullSpinsL, Sum.elim_inl, smul_smul, div_eq_mul_inv]
        congr 1; ring
    · rw [sum_erase_inr_l, show ∑ l : Fin N, ((σ (Sum.inr k) + σ (Sum.inl l)) /
          (p (Sum.inr k) - p (Sum.inl l)) ^ 2) •
          crossProduct (w (Sum.inr k)) (w (Sum.inl l)) = 0 by simp [σ],
        zero_add, show dw (Sum.inr k) = vecConj (spinODERhs s x k) from rfl, spinODERhs_def,
        vecConj_smul]
      ext r; simp only [p, w, σ, fullPolesL, fullSpinsL, Sum.elim_inr, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, vecConj_apply, map_sum, map_mul, map_neg, Complex.conj_I,
        map_ofNat, map_inv₀, map_pow, map_sub, mul_sum, ← vecConj_crossProduct, div_eq_mul_inv]
      exact sum_congr rfl fun l _ ↦ by ring
  have hvE : ∀ b, v b • w b + σ b • crossProduct (w b) (F b) = E b := by
    rintro (k | k)
    · dsimp only [v, w, σ, E, F, e]; rw [fullFieldAt_inl_l]
      have hs := poleVelocity_smul_sub_cross (m₀ := m₀) (x := x) (hss k) (hsne k)
      simpa only [Sum.elim_inl, neg_smul, ← sub_eq_add_neg] using hs
    · dsimp only [v, w, σ, E, F, e]; rw [fullFieldAt_inr_l]
      have hs := poleVelocity_smul_sub_cross (m₀ := m₀) (x := x) (hss k) (hsne k)
      have hc := congr_arg vecConj hs
      simpa only [Sum.elim_inr, vecConj_sub, vecConj_smul, Complex.conj_I, vecConj_crossProduct,
        neg_smul, sub_neg_eq_add, neg_neg] using hc
  have hsum_er : ∀ (b : Fin N ⊕ Fin N) (hb : b ∈ U) (g : Fin N ⊕ Fin N → ℂ), g a = 0 →
      ∑ c ∈ univ.erase b, g c = ∑ c ∈ U.erase b, g c := fun b hb g hga ↦ by
    have ha_mem : a ∈ univ.erase b := mem_erase.mpr ⟨(ne_of_mem_erase hb).symm, mem_univ a⟩
    rw [← add_sum_erase _ _ ha_mem, hga, zero_add, erase_right_comm]
  have hdiff_F : ∀ b ∈ U, dotProduct (crossProduct (w a) (w b)) (F a - F b) =
      ∑ c ∈ U.erase b, (-(p a - p b) / ((p a - p c) * (p b - p c))) *
        dotProduct (crossProduct (w a) (w b)) (w c) := fun b hb ↦ by
    have hsub : F a - F b = (∑ c ∈ U, ((p a - p c)⁻¹) • w c) -
        ∑ c ∈ univ.erase b, ((p b - p c)⁻¹) • w c := by simp only [F, U]; abel
    have ha0 : ((p b - p a)⁻¹) * dotProduct (crossProduct (w a) (w b)) (w a) = 0 := by
      rw [triple_swap, cross_self, zero_dotProduct, neg_zero, mul_zero]
    have hb0 : ((p a - p b)⁻¹) * dotProduct (crossProduct (w a) (w b)) (w b) = 0 := by
      rw [triple_cyclic, cross_self, dotProduct_zero, mul_zero]
    rw [hsub, dotProduct_sub, dotProduct_sum, dotProduct_sum, ← add_sum_erase _ _ hb,
      dotProduct_smul, smul_eq_mul, hb0, zero_add,
      hsum_er b hb _ (by rw [dotProduct_smul, smul_eq_mul]; exact ha0), ← sum_sub_distrib]
    refine sum_congr rfl fun c hc ↦ ?_
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hac : p a - p c ≠ 0 := sub_ne_zero.mpr fun h ↦
      ne_of_mem_erase (mem_of_mem_erase hc) (hp_inj h).symm
    have hbc : p b - p c ≠ 0 := sub_ne_zero.mpr fun h ↦ ne_of_mem_erase hc (hp_inj h).symm
    field_simp [hac, hbc]; ring
  have hterm1 : dotProduct (dw a) (F a) -
      ∑ b ∈ U, (v a - v b) * dotProduct (w a) (w b) / (p a - p b) ^ 2 =
      (∑ b ∈ U, ((p a - p b) ^ 2)⁻¹ * (dotProduct (w a) (E b) - dotProduct (w b) (E a))) +
      ∑ b ∈ U, ∑ c ∈ U.erase b, (-σ b / ((p a - p b) * (p a - p c) * (p b - p c))) *
        dotProduct (crossProduct (w a) (w b)) (w c) := by
    rw [hdw a, sum_dotProduct, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b hb ↦ ?_
    have hab : p a - p b ≠ 0 := sub_ne_zero.mpr fun h ↦ ne_of_mem_erase hb (hp_inj h).symm
    have hva : v a * dotProduct (w a) (w b) =
        dotProduct (w b) (E a) + σ a * dotProduct (crossProduct (w a) (w b)) (F a) := by
      have h1 := congr_arg (fun z ↦ dotProduct z (w b)) (hvE a)
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h1
      rw [dotProduct_comm (E a), triple_swap (w a) (F a) (w b)] at h1; linear_combination h1
    have hvb : v b * dotProduct (w a) (w b) =
        dotProduct (w a) (E b) - σ b * dotProduct (crossProduct (w a) (w b)) (F b) := by
      have h1 := congr_arg (fun z ↦ dotProduct (w a) z) (hvE b)
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
      rw [← triple_cyclic] at h1; linear_combination h1
    rw [smul_dotProduct, smul_eq_mul, show ((σ a + σ b) / (p a - p b) ^ 2) *
        dotProduct (crossProduct (w a) (w b)) (F a) -
        (v a - v b) * dotProduct (w a) (w b) / (p a - p b) ^ 2 =
        ((p a - p b) ^ 2)⁻¹ * (dotProduct (w a) (E b) - dotProduct (w b) (E a)) +
        (σ b / (p a - p b) ^ 2) * dotProduct (crossProduct (w a) (w b)) (F a - F b) by
      rw [dotProduct_sub]; linear_combination
        -((p a - p b) ^ 2)⁻¹ * hva + ((p a - p b) ^ 2)⁻¹ * hvb, hdiff_F b hb, mul_sum]
    congr 1; refine sum_congr rfl fun c hc ↦ ?_
    have hac : p a - p c ≠ 0 := sub_ne_zero.mpr fun h ↦
      ne_of_mem_erase (mem_of_mem_erase hc) (hp_inj h).symm
    have hbc : p b - p c ≠ 0 := sub_ne_zero.mpr fun h ↦ ne_of_mem_erase hc (hp_inj h).symm
    field_simp [hab, hac, hbc]
  have hterm2 : ∑ b ∈ U, dotProduct (w a) (dw b) / (p a - p b) =
      ∑ b ∈ U, ∑ c ∈ U.erase b, ((σ b + σ c) / ((p a - p b) * (p b - p c) ^ 2)) *
        dotProduct (crossProduct (w a) (w b)) (w c) := by
    refine sum_congr rfl fun b hb ↦ ?_
    have ha0 : (σ b + σ a) / (p b - p a) ^ 2 * dotProduct (w a) (crossProduct (w b) (w a)) = 0 := by
      rw [dot_cross_self, mul_zero]
    rw [hdw b, dotProduct_sum, hsum_er b hb _ (by
      rw [dotProduct_smul, smul_eq_mul]; exact ha0), sum_div]
    exact sum_congr rfl fun c _ ↦ by
      rw [dotProduct_smul, smul_eq_mul, ← triple_cyclic, mul_div_right_comm, div_div,
        mul_comm ((p b - p c) ^ 2)]
  let K (b c : Fin N ⊕ Fin N) : ℂ :=
    (((σ b + σ c) / ((p a - p b) * (p b - p c) ^ 2)) +
      (-σ b / ((p a - p b) * (p a - p c) * (p b - p c)))) *
      dotProduct (crossProduct (w a) (w b)) (w c)
  have hK0 : ∑ b ∈ U, ∑ c ∈ U.erase b, K b c = 0 := by
    have h2K : (2 : ℂ) * ∑ b ∈ U, ∑ c ∈ U.erase b, K b c = 0 := by
      rw [two_mul]; nth_rw 2 [sum_erase_swap_l U K]
      rw [← sum_add_distrib]; refine sum_eq_zero fun b hb ↦ ?_
      rw [← sum_add_distrib]; refine sum_eq_zero fun c hc ↦ ?_
      have hab : p a - p b ≠ 0 := sub_ne_zero.mpr fun h ↦ ne_of_mem_erase hb (hp_inj h).symm
      have hac : p a - p c ≠ 0 := sub_ne_zero.mpr fun h ↦
        ne_of_mem_erase (mem_of_mem_erase hc) (hp_inj h).symm
      have hbc : p b - p c ≠ 0 := sub_ne_zero.mpr fun h ↦ ne_of_mem_erase hc (hp_inj h).symm
      have hcb : p c - p b ≠ 0 := sub_ne_zero.mpr fun h ↦ ne_of_mem_erase hc (hp_inj h)
      dsimp only [K]; rw [triple_swap (w a) (w c) (w b)]
      field_simp [hab, hac, hbc, hcb]; ring
    exact (mul_eq_zero.mp h2K).resolve_left two_ne_zero
  rw [← hFa, sum_sub_distrib, show ∀ A B C : ℂ, A + (B - C) = (A - C) + B from fun _ _ _ ↦ by ring,
    hterm1, hterm2, add_assoc]
  convert add_zero _ using 2
  rw [← hK0, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ by
    rw [← sum_add_distrib]; exact sum_congr rfl fun c _ ↦ by dsimp only [K]; ring

/-- Constraint preservation along the first-order spin/pole ODE on $[0, T]$: any solution of the
first-order ODE staying inside the safe non-degenerate corridor preserves `SatisfiesConstraints`
and is therefore a rational HWM solution on $[0, T]$. -/
theorem constraints_preserved_on_Icc {T R_s r_p : ℝ} (hT : 0 ≤ T) (hr : 0 < r_p)
    {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hcons0 : SatisfiesConstraints m₀ (s 0) (x 0))
    (hsne : ∀ t ∈ Set.Icc 0 T, ∀ j, s t j ≠ 0)
    (hR : ∀ t ∈ Set.Icc 0 T, ∀ j, spinNorm (s t j) ≤ R_s)
    (hsep : ∀ t ∈ Set.Icc 0 T, ∀ j k, j ≠ k → r_p ≤ ‖x t j - x t k‖)
    (him : ∀ t ∈ Set.Icc 0 T, ∀ j, r_p / 2 ≤ (x t j).im)
    (hs_ode : ∀ t ∈ Set.Icc 0 T, ∀ j,
      HasDerivWithinAt (fun τ ↦ s τ j) (spinODERhs (s t) (x t) j) (Set.Icc 0 T) t)
    (hx_ode : ∀ t ∈ Set.Icc 0 T, ∀ j,
      HasDerivWithinAt (fun τ ↦ x τ j) (poleVelocity m₀ (s t) (x t) j) (Set.Icc 0 T) t) :
    IsRationalHWMSolutionOn N (Set.Icc 0 T) m₀ s x := by
  have hm₀ : dotProduct m₀ m₀ = 1 := hcons0.1
  have him_pos : ∀ t ∈ Set.Icc 0 T, ∀ j, 0 < (x t j).im := fun t ht j ↦ by linarith [him t ht j]
  have hinj : ∀ t ∈ Set.Icc 0 T, Function.Injective (x t) := fun t ht j k hjk ↦ by
    by_contra hne; have := hsep t ht j k hne; rw [hjk, sub_self, norm_zero] at this; linarith
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · refine ⟨fun t ht ↦ (le_antisymm ht.2 ht.1).symm ▸ hcons0, hsne,
      fun t ht j ↦ (hs_ode t ht j).differentiableWithinAt,
      fun t ht j ↦ (hx_ode t ht j).differentiableWithinAt, fun t ht u ↦ ?_⟩
    rw [Set.Icc_self 0, le_antisymm ht.2 ht.1]; simp [hasDerivWithinAt_iff_tendsto_slope]
  have hU : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hTpos
  have hss : ∀ t ∈ Set.Icc 0 T, ∀ j, dotProduct (s t j) (s t j) = 0 := fun t ht j ↦ by
    have hd : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (fun r ↦ dotProduct (s r j) (s r j)) 0
        (Set.Icc 0 T) τ := fun τ hτ ↦ by
      have h1 := HasDerivWithinAt.fun_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) ↦
        (hasDerivWithinAt_pi.mp (hs_ode τ hτ j) i).fun_mul
          (hasDerivWithinAt_pi.mp (hs_ode τ hτ j) i)
      have h0 : dotProduct (s τ j) (spinODERhs (s τ) (x τ) j) = 0 := by
        rw [spinODERhs_def, dotProduct_smul, dotProduct_sum]; simp [dotProduct_smul, dot_self_cross]
      refine h1.congr_deriv ?_
      rw [show (∑ i : Fin 3, (spinODERhs (s τ) (x τ) j i * s τ j i +
          s τ j i * spinODERhs (s τ) (x τ) j i)) =
          2 * dotProduct (s τ j) (spinODERhs (s τ) (x τ) j) by
        simp only [dotProduct, Fin.sum_univ_three]; ring, h0, mul_zero]
    have hbd := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun _ _ ↦ by simp) (Set.left_mem_Icc.mpr hTpos.le) ht
    have h0 : dotProduct (s t j) (s t j) - dotProduct (s 0 j) (s 0 j) = 0 :=
      norm_le_zero_iff.mp (by simpa using hbd)
    rw [sub_eq_zero.mp h0, hcons0.2.2.2.1 j]
  let c (τ : ℝ) (j : Fin N) : ℂ := dotProduct (s τ j) (spinFieldAt m₀ (s τ) (x τ) j)
  let e (τ : ℝ) (j : Fin N) : Fin 3 → ℂ :=
    (-(c τ j / (spinNormSq (s τ j) : ℂ))) • (Complex.I • crossProduct (s τ j) (vecConj (s τ j)))
  let E (τ : ℝ) : Fin N ⊕ Fin N → Fin 3 → ℂ := Sum.elim (e τ) (fun j ↦ vecConj (e τ j))
  let Rrhs (τ : ℝ) (j : Fin N) : ℂ := ∑ b ∈ univ.erase (Sum.inl j : Fin N ⊕ Fin N),
    ((fullPolesL (x τ) (Sum.inl j) - fullPolesL (x τ) b) ^ 2)⁻¹ *
      (dotProduct (fullSpinsL (s τ) (Sum.inl j)) (E τ b) -
        dotProduct (fullSpinsL (s τ) b) (E τ (Sum.inl j)))
  have hc_hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c (Rrhs t) (Set.Icc 0 T) t := fun t ht ↦ by
    refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
    let p τ := fullPolesL (x τ); let w τ := fullSpinsL (s τ)
    let dw : Fin N ⊕ Fin N → Fin 3 → ℂ :=
      Sum.elim (spinODERhs (s t) (x t)) (fun k ↦ vecConj (spinODERhs (s t) (x t) k))
    let v : Fin N ⊕ Fin N → ℂ :=
      Sum.elim (poleVelocity m₀ (s t) (x t)) (fun k ↦ conj (poleVelocity m₀ (s t) (x t) k))
    have hp_hd : ∀ b, HasDerivWithinAt (fun τ ↦ p τ b) (v b) (Set.Icc 0 T) t := by
      rintro (k | k)
      · exact hx_ode t ht k
      · simpa only [p, v, fullPolesL, Sum.elim_inr, Complex.star_def] using (hx_ode t ht k).star
    have hw_hd : ∀ b, HasDerivWithinAt (fun τ ↦ w τ b) (dw b) (Set.Icc 0 T) t := by
      rintro (k | k)
      · exact hs_ode t ht k
      · simpa only [w, dw, fullSpinsL, Sum.elim_inr, vecConj_eq_star] using (hs_ode t ht k).star
    have hdot_hd : ∀ {f g : ℝ → Fin 3 → ℂ} {f' g' : Fin 3 → ℂ},
        HasDerivWithinAt f f' (Set.Icc 0 T) t → HasDerivWithinAt g g' (Set.Icc 0 T) t →
        HasDerivWithinAt (fun τ ↦ dotProduct (f τ) (g τ))
          (dotProduct f' (g t) + dotProduct (f t) g') (Set.Icc 0 T) t := fun hf hg ↦ by
      refine (HasDerivWithinAt.fun_sum fun r (_ : r ∈ (univ : Finset (Fin 3))) ↦
        (hasDerivWithinAt_pi.mp hf r).fun_mul (hasDerivWithinAt_pi.mp hg r)).congr_deriv ?_
      simp only [dotProduct, Fin.sum_univ_three]; ring
    have hF_hd : HasDerivWithinAt (fun τ ↦ spinFieldAt m₀ (s τ) (x τ) j)
        (∑ b ∈ univ.erase (Sum.inl j : Fin N ⊕ Fin N),
          (((p t (Sum.inl j) - p t b)⁻¹) • dw b +
            (-((v (Sum.inl j) - v b) / (p t (Sum.inl j) - p t b) ^ 2)) • w t b))
        (Set.Icc 0 T) t := by
      have hsum := (hasDerivWithinAt_const t (Set.Icc 0 T) (vecReal m₀)).fun_add <|
        HasDerivWithinAt.fun_sum fun b (hb : b ∈ univ.erase (Sum.inl j : Fin N ⊕ Fin N)) ↦ by
          have hne : p t (Sum.inl j) - p t b ≠ 0 := sub_ne_zero.mpr fun h ↦
            ne_of_mem_erase hb (fullPolesL_inj (him_pos t ht) (hinj t ht) h).symm
          have hinv := ((hp_hd (Sum.inl j)).fun_sub (hp_hd b)).inv hne
          refine hasDerivWithinAt_pi.mpr fun r ↦ ?_
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm, neg_div] using
            hinv.fun_mul (hasDerivWithinAt_pi.mp (hw_hd b) r)
      have heq : ∀ τ, spinFieldAt m₀ (s τ) (x τ) j = vecReal m₀ +
          ∑ b ∈ univ.erase (Sum.inl j : Fin N ⊕ Fin N),
            fun r ↦ (fun u ↦ p u (Sum.inl j) - p u b)⁻¹ τ * w τ b r := fun τ ↦ by
        rw [← fullFieldAt_inl_l m₀ (s τ) (x τ) j]; rfl
      refine (hsum.congr (fun τ _ ↦ heq τ) (heq t)).congr_deriv ?_
      ext r; simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        zero_add]
      refine sum_congr rfl fun b _ ↦ ?_; rw [add_comm]; rfl
    refine (hdot_hd (hs_ode t ht j) hF_hd).congr_deriv ?_
    rw [dotProduct_sum]
    have halg := constraint_deriv_alg (m₀ := m₀) (him_pos t ht) (hinj t ht) (hss t ht)
      (hsne t ht) j
    refine (congr_arg₂ (· + ·) rfl (sum_congr rfl fun b _ ↦ ?_)).trans halg
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change _ = dotProduct (s t j) (dw b) / (p t (Sum.inl j) - p t b) -
      (v (Sum.inl j) - v b) * dotProduct (s t j) (w t b) / (p t (Sum.inl j) - p t b) ^ 2
    ring
  let Kc : ℝ := 4 * (N : ℝ) * max R_s 0 / r_p ^ 2
  have hbound : ∀ t ∈ Set.Icc 0 T, ‖Rrhs t‖ ≤ Kc * ‖c t‖ := fun t ht ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    have he_norm : ∀ k, spinNorm (e t k) = ‖c t k‖ := fun k ↦ by
      have hpos : 0 < spinNormSq (s t k) := (spinNormSq_pos_iff _).mpr (hsne t ht k)
      simp only [e, spinNorm_smul, Complex.norm_I, one_mul, norm_neg, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpos,
        spinNorm_crossProduct_conj_of_dotProduct_self_eq_zero (hss t ht k)]
      exact div_mul_cancel₀ _ hpos.ne'
    have hE_norm : ∀ b, spinNorm (E t b) ≤ ‖c t‖ :=
      Sum.rec (fun k ↦ by simp only [E, Sum.elim_inl, he_norm]; exact norm_le_pi_norm (c t) k)
        (fun k ↦ by
          simp only [E, Sum.elim_inr, spinNorm_conj, he_norm]; exact norm_le_pi_norm (c t) k)
    have hw_norm : ∀ b, spinNorm (fullSpinsL (s t) b) ≤ max R_s 0 :=
      Sum.rec (fun k ↦ (hR t ht k).trans (le_max_left _ _))
        (fun k ↦ by simpa only [fullSpinsL, Sum.elim_inr, spinNorm_conj] using
          (hR t ht k).trans (le_max_left _ _))
    have hp_gap : ∀ b ∈ univ.erase (Sum.inl j : Fin N ⊕ Fin N),
        r_p ≤ ‖fullPolesL (x t) (Sum.inl j) - fullPolesL (x t) b‖ := by
      rintro (k | k) hb
      · exact hsep t ht j k fun h ↦ ne_of_mem_erase hb (by simp [h])
      · by_cases hjk : j = k
        · subst hjk; simp only [fullPolesL, Sum.elim_inl, Sum.elim_inr,
            norm_sub_conj_self (him_pos t ht j)]; linarith [him t ht j]
        · exact (hsep t ht j k hjk).trans (norm_sub_le_norm_sub_conj (him_pos t ht j)
            (him_pos t ht k))
    have hcard : ((univ.erase (Sum.inl j : Fin N ⊕ Fin N)).card : ℝ) ≤ 2 * (N : ℝ) := by
      have h : (univ.erase (Sum.inl j : Fin N ⊕ Fin N)).card ≤ 2 * N :=
        (card_le_card (erase_subset _ _)).trans (by simp [two_mul])
      exact_mod_cast h
    calc ‖Rrhs t j‖
        ≤ ∑ b ∈ univ.erase (Sum.inl j),
            ‖((fullPolesL (x t) (Sum.inl j) - fullPolesL (x t) b) ^ 2)⁻¹ *
              (dotProduct (fullSpinsL (s t) (Sum.inl j)) (E t b) -
                dotProduct (fullSpinsL (s t) b) (E t (Sum.inl j)))‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ univ.erase (Sum.inl j), ((r_p ^ 2)⁻¹ * (2 * max R_s 0 * ‖c t‖)) := by
          refine sum_le_sum fun b hb ↦ ?_; rw [norm_mul, norm_inv, norm_pow]
          have h1 := inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le (hp_gap b hb) 2)
          have h2 : ‖dotProduct (fullSpinsL (s t) (Sum.inl j)) (E t b) -
              dotProduct (fullSpinsL (s t) b) (E t (Sum.inl j))‖ ≤ 2 * max R_s 0 * ‖c t‖ := by
            have ha := (norm_dotProduct_le_spinNorm_mul _ _).trans
              (mul_le_mul (hw_norm (Sum.inl j)) (hE_norm b) (spinNorm_nonneg _) (le_max_right _ _))
            have hb' := (norm_dotProduct_le_spinNorm_mul _ _).trans
              (mul_le_mul (hw_norm b) (hE_norm (Sum.inl j)) (spinNorm_nonneg _) (le_max_right _ _))
            linarith [norm_sub_le (dotProduct (fullSpinsL (s t) (Sum.inl j)) (E t b))
              (dotProduct (fullSpinsL (s t) b) (E t (Sum.inl j)))]
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((univ.erase (Sum.inl j : Fin N ⊕ Fin N)).card : ℝ) *
            ((r_p ^ 2)⁻¹ * (2 * max R_s 0 * ‖c t‖)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ)) * ((r_p ^ 2)⁻¹ * (2 * max R_s 0 * ‖c t‖)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Kc * ‖c t‖ := by simp only [Kc]; ring
  have hc_zero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hc_hd hbound
    (Set.left_mem_Icc.mpr hTpos.le) (funext fun j ↦ hcons0.2.2.2.2 j)
  have hcons : ∀ t ∈ Set.Icc 0 T, SatisfiesConstraints m₀ (s t) (x t) := fun t ht ↦
    ⟨hm₀, him_pos t ht, hinj t ht, hss t ht, fun j ↦ congr_fun (hc_zero t ht) j⟩
  exact (isRationalHWMSolutionOn_iff_ode hU hcons hsne
    (fun t ht j ↦ (hs_ode t ht j).differentiableWithinAt)
    (fun t ht j ↦ (hx_ode t ht j).differentiableWithinAt)).mpr
    fun t ht j ↦ ⟨hs_ode t ht j, hx_ode t ht j⟩

end Papers.arxiv_2502_08604
