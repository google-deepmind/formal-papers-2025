module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2509_20350.FourPOVMComm
public import Papers.arxiv_2509_20350.MagicSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic Square Game Under Noise: Algebraic Rigidity (`arXiv:2509.20350`, §4.1)

This module formalizes the algebraic rigidity lemmas for near-optimal noisy Magic Square
strategies in Section 4.1 of Fu, Qin, Xu, and Yao (`arXiv:2509.20350`):

* `lem_mgs_consist_row_col` (`mgs-consist-row-col`): row/column/Bob observable alignment,
  near-binarity, and noisy scaling.
* `lem_mgs_commute_same_row_col` (`mag-commute-same-row`): approximate commutation within each
  row and column via `four_povm_marginals_comm_bound`.
* `lem_mgs_obs_constraint` (`mgs-obs-constraint`): row/column triple-product constraints.
* `lem_mgs_anti_commute` (`claim-mgs-anti-commute`): approximate anti-commutation for cells in
  different rows and different columns.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

section MagicSquareAlgebraicRigidity

/-- **Row/column/Bob alignment, near-binarity, and noisy scaling** (`mgs-consist-row-col`,
Lemma IV.3): if the consistency test passes with probability `≥ (1 + ρ) / 2 - ε_win` (`0 < ρ < 1`,
`0 ≤ ε_win`, `msTraceError alice bob ≤ ε_tr`), letting `ε = ε_win / ρ + ε_tr² / ρ²`, then for
every cell `(i, j)`:
* `‖P^{row}_{i,j} - Q_{i,j}ᵀ‖_2 ≤ 18 √ε`, `‖P^{col}_{i,j} - Q_{i,j}ᵀ‖_2 ≤ 18 √ε`,
  `‖P^{row}_{i,j} - P^{col}_{i,j}‖_2 ≤ 36 √ε`;
* `‖(P^{row}_{i,j})² - 1‖_2 ≤ 12 √ε`, `‖(P^{col}_{i,j})² - 1‖_2 ≤ 12 √ε`,
  `‖Q_{i,j}² - 1‖_2 ≤ 12 √ε`;
* `‖(P^{row}_{i,j})' - ρ P^{row}_{i,j}‖_2 ≤ 9 ρ √ε` and `‖Q_{i,j}' - ρ Q_{i,j}‖_2 ≤ 9 ρ √ε`. -/
theorem lem_mgs_consist_row_col {n : ℕ} {ρ ε_win ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε_win : 0 ≤ ε_win)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr)
    (hcons : (1 + ρ) / 2 - ε_win ≤
      msConsistencyPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob) :
    let ε : ℝ := ε_win / ρ + ε_tr ^ 2 / ρ ^ 2
    0 ≤ ε ∧
    (∀ x : MSLine, ∀ pos : Fin 3,
      let P := msLineObs alice x pos
      let Q := (bob (msLineCell x pos)).observable
      normFrob (P - Qᵀ) ≤ 18 * Real.sqrt ε ∧
      normFrob (P * P - 1) ≤ 12 * Real.sqrt ε ∧
      normFrob (Q * Q - 1) ≤ 12 * Real.sqrt ε ∧
      normFrob (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) P - (ρ : ℂ) • P) ≤
        9 * ρ * Real.sqrt ε ∧
      normFrob (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Q - (ρ : ℂ) • Q) ≤
        9 * ρ * Real.sqrt ε) ∧
    (∀ i j : Fin 3,
      normFrob (msRowObs alice i j - (bob (i, j)).observableᵀ) ≤ 18 * Real.sqrt ε ∧
      normFrob (msColObs alice i j - (bob (i, j)).observableᵀ) ≤ 18 * Real.sqrt ε ∧
      normFrob (msRowObs alice i j - msColObs alice i j) ≤ 36 * Real.sqrt ε) := by
  intro ε
  set φ := bipartiteTensorPower n (depolarizedTwoEpr ρ)
  have hε_nn : 0 ≤ ε := by positivity
  have hcell_ge (x : MSLine) (pos : Fin 3) :
      (1 + ρ) / 2 - 18 * ε_win - 17 * ε_tr ^ 2 / (4 * ρ) ≤
      (∑ a : Fin 3 → Bool, ∑ b : Bool,
        if a pos = b then
          (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
        else 0) := by
    let f : MSLine × Fin 3 → ℝ := fun p => ∑ a : Fin 3 → Bool, ∑ b : Bool,
      if a p.2 = b then
        (((alice p.1).effect a ⊗ₖ (bob (msLineCell p.1 p.2)).effect b) * φ).trace.re
      else 0
    have hall : 18 * ((1 + ρ) / 2 - ε_win) ≤ ∑ p : MSLine × Fin 3, f p := by
      rw [msConsistencyPassProb_eq] at hcons
      have h1 : ∑ p : MSLine × Fin 3, f p = ∑ y : MSLine, ∑ q : Fin 3, f (y, q) :=
        Fintype.sum_prod_type f
      rw [h1]; linarith
    have hrest : ∑ p ∈ Finset.univ.erase (x, pos), f p ≤
        17 * ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)) := by
      calc ∑ p ∈ Finset.univ.erase (x, pos), f p
          ≤ ∑ _p ∈ Finset.univ.erase (x, pos), ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)) :=
            Finset.sum_le_sum fun p _ => ms_cell_cons_le hρ hρ1 alice bob htr p.1 p.2
        _ = ((Finset.univ.erase (x, pos)).card : ℝ) * ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)) := by
            simp; ring
        _ = 17 * ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)) := by
            have hc : (Finset.univ.erase (x, pos)).card = 17 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
            rw [hc]; norm_num
    have hsplit := Finset.add_sum_erase _ f (Finset.mem_univ (x, pos))
    have h17 : 17 * ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)) =
        17 * ((1 + ρ) / 2) + 17 * ε_tr ^ 2 / (4 * ρ) := by ring
    change (1 + ρ) / 2 - 18 * ε_win - 17 * ε_tr ^ 2 / (4 * ρ) ≤ f (x, pos)
    linarith only [hall, hrest, hsplit, h17]
  have hline (x : MSLine) (pos : Fin 3) :
      let P := msLineObs alice x pos
      let Q := (bob (msLineCell x pos)).observable
      normFrob (P - Qᵀ) ≤ 18 * Real.sqrt ε ∧
      normFrob (P * P - 1) ≤ 12 * Real.sqrt ε ∧
      normFrob (Q * Q - 1) ≤ 12 * Real.sqrt ε ∧
      normFrob (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) P - (ρ : ℂ) • P) ≤
        9 * ρ * Real.sqrt ε ∧
      normFrob (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Q - (ρ : ℂ) • Q) ≤
        9 * ρ * Real.sqrt ε := by
    intro P Q
    have hP : IsObservable P := isObservable_msLineObs alice x pos
    have hQ : IsObservable Q := POVM.isObservable_observable (bob (msLineCell x pos))
    have htrP : |(normTrace P).re| ≤ ε_tr := by
      have hle := (msTraceError_le_iff alice bob ε_tr).mp htr
      cases x with
      | inl i => simpa only [P, msLineObs_inl] using (hle i pos).1.1
      | inr j => simpa only [P, msLineObs_inr] using (hle pos j).1.2
    have htrQ : |(normTrace Q).re| ≤ ε_tr := by
      have hle := (msTraceError_le_iff alice bob ε_tr).mp htr
      exact (hle (msLineCell x pos).1 (msLineCell x pos).2).2
    have htrQ' : |(normTrace Qᵀ).re| ≤ ε_tr := by rw [normTrace_transpose]; exact htrQ
    have hcorr_ge : ρ - 36 * ε_win - 17 * ε_tr ^ 2 / (2 * ρ) ≤
        (((P ⊗ₖ Q) * φ).trace).re := by
      have h1 := hcell_ge x pos
      rw [ms_cell_cons_prob_eq φ (trace_bipartiteTensorPower_depolarizedTwoEpr n ρ)] at h1
      have h17 : 2 * (17 * ε_tr ^ 2 / (4 * ρ)) = 17 * ε_tr ^ 2 / (2 * ρ) := by ring
      change ρ - 36 * ε_win - 17 * ε_tr ^ 2 / (2 * ρ) ≤
        (((msLineObs alice x pos ⊗ₖ (bob (msLineCell x pos)).observable) * φ).trace).re
      linarith only [h1, h17]
    have hbr := trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := n) ρ hP.isHermitian
      hQ.isHermitian
    set P' := twoQubitPauliBasis.noisyObs (msDepolWeights ρ) P
    set Q' := twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Qᵀ
    have hP'_sq : normFrob P' ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 :=
      normFrob_noisyObs_sq_le twoQubitPauliBasis (msDepolWeights ρ) hρ.le hρ1.le
        (msDepolWeights_zero ρ)
        (fun i hi => by rw [msDepolWeights_ne ρ hi, abs_of_pos hρ]) hP htrP
    have hQ'_sq : normFrob Q' ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 :=
      normFrob_noisyObs_sq_le twoQubitPauliBasis (msDepolWeights ρ) hρ.le hρ1.le
        (msDepolWeights_zero ρ)
        (fun i hi => by rw [msDepolWeights_ne ρ hi, abs_of_pos hρ]) hQ.transpose htrQ'
    have hdef_le : ρ - (normTrace (P * Q')).re ≤ 36 * ε_win + 17 * ε_tr ^ 2 / (2 * ρ) := by
      linarith [hbr.1]
    have hdef_le2 : ρ - (normTrace (Qᵀ * P')).re ≤ 36 * ε_win + 17 * ε_tr ^ 2 / (2 * ρ) := by
      have hcomm : normTrace (Qᵀ * P') = normTrace (P' * Qᵀ) := normTrace_mul_comm _ _
      rw [hcomm]; linarith [hbr.2]
    have hextract (A B : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ)
        (hA : IsObservable A) (hB : IsObservable B)
        (htrB : |(normTrace B).re| ≤ ε_tr)
        (hB'_sq : normFrob (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B) ^ 2 ≤
          ρ ^ 2 + ε_tr ^ 2)
        (hdef : ρ - (normTrace (A * twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B)).re ≤
          36 * ε_win + 17 * ε_tr ^ 2 / (2 * ρ)) :
        normFrob (A - ((ρ⁻¹ : ℝ) : ℂ) • twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B) ≤
          9 * Real.sqrt ε ∧
        normFrob (A * A - 1) ≤ 12 * Real.sqrt ε ∧
        normFrob (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B - (ρ : ℂ) • B) ≤
          9 * ρ * Real.sqrt ε := by
      set B' := twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B
      have hsos := ms_sos_identity hρ hA.isHermitian (X := B')
      have hA_sq : normFrob A ^ 2 ≤ 1 := by
        have := hA.normFrob_le_one; nlinarith [normFrob_nonneg A]
      have hB_sq : normFrob B ^ 2 ≤ 1 := by
        have := hB.normFrob_le_one; nlinarith [normFrob_nonneg B]
      have hdiv : normFrob (A - ((ρ⁻¹ : ℝ) : ℂ) • B') ^ 2 + (1 - normFrob A ^ 2) +
          (1 - normFrob B' ^ 2 / ρ ^ 2) ≤ 72 * ε_win / ρ + 17 * ε_tr ^ 2 / ρ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hsos ▸ hdef) (by positivity : 0 ≤ 2 / ρ)
        have hlhs : 2 / ρ * ((ρ / 2) * normFrob (A - ((ρ⁻¹ : ℝ) : ℂ) • B') ^ 2 +
            (ρ / 2) * (1 - normFrob A ^ 2) + (1 / (2 * ρ)) * (ρ ^ 2 - normFrob B' ^ 2)) =
            normFrob (A - ((ρ⁻¹ : ℝ) : ℂ) • B') ^ 2 + (1 - normFrob A ^ 2) +
            (1 - normFrob B' ^ 2 / ρ ^ 2) := by
          field_simp [hρ.ne']
        have hrhs : 2 / ρ * (36 * ε_win + 17 * ε_tr ^ 2 / (2 * ρ)) =
            72 * ε_win / ρ + 17 * ε_tr ^ 2 / ρ ^ 2 := by
          field_simp [hρ.ne']; ring
        linarith
      have hlow : -(ε_tr ^ 2 / ρ ^ 2) ≤ 1 - normFrob B' ^ 2 / ρ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (by linarith : -(ε_tr ^ 2) ≤ ρ ^ 2 - normFrob B' ^ 2)
          (by positivity : 0 ≤ (ρ ^ 2)⁻¹)
        have heq1 : (ρ ^ 2 - normFrob B' ^ 2) * (ρ ^ 2)⁻¹ = 1 - normFrob B' ^ 2 / ρ ^ 2 := by
          field_simp [hρ.ne']
        have heq2 : -(ε_tr ^ 2) * (ρ ^ 2)⁻¹ = -(ε_tr ^ 2 / ρ ^ 2) := by ring
        linarith
      have hε72 : 72 * ε = 72 * ε_win / ρ + 72 * (ε_tr ^ 2 / ρ ^ 2) := by
        simp only [ε]; ring
      have h17_eq : 17 * ε_tr ^ 2 / ρ ^ 2 = 17 * (ε_tr ^ 2 / ρ ^ 2) := by ring
      have htr2 : 0 ≤ ε_tr ^ 2 / ρ ^ 2 := by positivity
      have hsub_sq : normFrob (A - ((ρ⁻¹ : ℝ) : ℂ) • B') ^ 2 ≤ 72 * ε := by
        linarith only [hdiv, hA_sq, hlow, hε72, h17_eq, htr2]
      have hsub_le : normFrob (A - ((ρ⁻¹ : ℝ) : ℂ) • B') ≤ 9 * Real.sqrt ε := by
        rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hε_nn]
        linarith only [hsub_sq, hε_nn]
      have hA_bin : normFrob (A * A - 1) ≤ 12 * Real.sqrt ε := by
        have hcl := lemma_closetobservable hA
        have htrA2 : normFrob A ^ 2 = (normTrace (A * A)).re := by
          rw [normFrob_sq, hsInner_eq, hA.isHermitian.eq]
        have h1mA : 1 - (normTrace (A * A)).re ≤ 72 * ε := by
          rw [← htrA2]
          linarith only [hdiv, hlow, hε72, h17_eq, htr2,
            sq_nonneg (normFrob (A - ((ρ⁻¹ : ℝ) : ℂ) • B'))]
        rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hε_nn]
        linarith only [hcl, h1mA, hε_nn]
      have hB_sc : normFrob (B' - (ρ : ℂ) • B) ≤ 9 * ρ * Real.sqrt ε := by
        have hsc := lemma_general_obs_scaling twoQubitPauliBasis (msDepolWeights ρ)
          (msDepolWeights_zero ρ)
          (fun i hi => by rw [msDepolWeights_ne ρ hi]; exact ⟨hρ.le, le_rfl⟩) hρ1.le hB.isHermitian
        have htr2_re : (normTrace B).re ^ 2 ≤ ε_tr ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg _) htrB)).mpr htrB
        have hB'_low : 1 - normFrob B' ^ 2 / ρ ^ 2 ≤ 72 * ε := by
          linarith only [hdiv, hA_sq, hε72, h17_eq, htr2,
            sq_nonneg (normFrob (A - ((ρ⁻¹ : ℝ) : ℂ) • B'))]
        have hB'_gap : ρ ^ 2 - normFrob B' ^ 2 ≤ 72 * ρ ^ 2 * ε := by
          have hm := mul_le_mul_of_nonneg_left hB'_low (sq_nonneg ρ)
          have hl : ρ ^ 2 * (1 - normFrob B' ^ 2 / ρ ^ 2) = ρ ^ 2 - normFrob B' ^ 2 := by
            field_simp [hρ.ne']
          linarith only [hm, hl]
        have hetr_le : ε_tr ^ 2 ≤ ρ ^ 2 * ε := by
          have h1 : ρ ^ 2 * ε = ρ * ε_win + ε_tr ^ 2 := by
            simp only [ε]; field_simp [hρ.ne']
          have h2 : 0 ≤ ρ * ε_win := mul_nonneg hρ.le hε_win
          linarith only [h1, h2]
        have hsq : normFrob (B' - (ρ : ℂ) • B) ^ 2 ≤ 81 * ρ ^ 2 * ε := by
          have htr_term : 2 * (1 - ρ) * (normTrace B).re ^ 2 ≤ 2 * ε_tr ^ 2 := by
            nlinarith only [hρ, hρ1, htr2_re, sq_nonneg (normTrace B).re]
          have hB_term : ρ ^ 2 * normFrob B ^ 2 - normFrob B' ^ 2 ≤ 72 * ρ ^ 2 * ε := by
            nlinarith only [hB_sq, hB'_gap, sq_nonneg ρ]
          have hr2e : 0 ≤ ρ ^ 2 * ε := mul_nonneg (sq_nonneg ρ) hε_nn
          linarith only [hsc, htr_term, hB_term, hetr_le, hr2e]
        rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity)]
        have hrhs : (9 * ρ * Real.sqrt ε) ^ 2 = 81 * ρ ^ 2 * ε := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hε_nn]; ring
        linarith only [hsq, hrhs]
      exact ⟨hsub_le, hA_bin, hB_sc⟩
    obtain ⟨hPQ', hP_bin, hQ'_sc⟩ := hextract P Qᵀ hP hQ.transpose htrQ' hQ'_sq hdef_le
    obtain ⟨_, hQtr_bin, hP'_sc⟩ := hextract Qᵀ P hQ.transpose hP htrP hP'_sq hdef_le2
    have hQ_bin : normFrob (Q * Q - 1) ≤ 12 * Real.sqrt ε := by
      have heq : (Q * Q - 1)ᵀ = Qᵀ * Qᵀ - 1 := by rw [transpose_sub, transpose_mul, transpose_one]
      rw [← normFrob_transpose, heq]; exact hQtr_bin
    have hQ_sc : normFrob (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Q - (ρ : ℂ) • Q) ≤
        9 * ρ * Real.sqrt ε := by
      have heq : (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Q - (ρ : ℂ) • Q)ᵀ =
          Q' - (ρ : ℂ) • Qᵀ := by
        rw [transpose_sub, transpose_smul, ← twoQubitPauliBasis_noisyObs_transpose]
      rw [← normFrob_transpose, heq]; exact hQ'_sc
    have hPQ : normFrob (P - Qᵀ) ≤ 18 * Real.sqrt ε := by
      have hsc_div : normFrob (((ρ⁻¹ : ℝ) : ℂ) • Q' - Qᵀ) ≤ 9 * Real.sqrt ε := by
        have heq : ((ρ⁻¹ : ℝ) : ℂ) • Q' - Qᵀ = ((ρ⁻¹ : ℝ) : ℂ) • (Q' - (ρ : ℂ) • Qᵀ) := by
          rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ.ne',
            Complex.ofReal_one, one_smul]
        rw [heq, normFrob_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
        have := mul_le_mul_of_nonneg_left hQ'_sc (inv_nonneg.mpr hρ.le)
        have hr : ρ⁻¹ * (9 * ρ * Real.sqrt ε) = 9 * Real.sqrt ε := by field_simp [hρ.ne']
        linarith
      exact (normFrob_sub_le P (((ρ⁻¹ : ℝ) : ℂ) • Q') Qᵀ).trans (by linarith)
    exact ⟨hPQ, hP_bin, hQ_bin, hP'_sc, hQ_sc⟩
  refine ⟨hε_nn, hline, fun i j => ?_⟩
  have hrow : normFrob (msRowObs alice i j - (bob (i, j)).observableᵀ) ≤ 18 * Real.sqrt ε := by
    simpa only [msLineObs_inl, msLineCell_inl] using (hline (Sum.inl i) j).1
  have hcol : normFrob (msColObs alice i j - (bob (i, j)).observableᵀ) ≤ 18 * Real.sqrt ε := by
    simpa only [msLineObs_inr, msLineCell_inr] using (hline (Sum.inr j) i).1
  have hrc : normFrob (msRowObs alice i j - msColObs alice i j) ≤ 36 * Real.sqrt ε := by
    have h := normFrob_sub_le (msRowObs alice i j) (bob (i, j)).observableᵀ (msColObs alice i j)
    rw [normFrob_sub_comm (bob (i, j)).observableᵀ] at h
    linarith only [h, hrow, hcol]
  exact ⟨hrow, hcol, hrc⟩

/-- **Same-row and same-column near-commutation** (`mag-commute-same-row`, Lemma IV.4):
under the hypotheses of `lem_mgs_consist_row_col`,
* `‖[msLineObs alice x pos₁, msLineObs alice x pos₂]‖_2 ≤ 1200 √ε` for all `x` and `pos₁, pos₂`;
* `‖[msRowObs alice i j, msRowObs alice i j']‖_2 ≤ 1200 √ε`;
* `‖[msRowObs alice i j, msRowObs alice i' j]‖_2 ≤ 1344 √ε`. -/
theorem lem_mgs_commute_same_row_col {n : ℕ} {ρ ε_win ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε_win : 0 ≤ ε_win)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr)
    (hcons : (1 + ρ) / 2 - ε_win ≤
      msConsistencyPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob) :
    let ε : ℝ := ε_win / ρ + ε_tr ^ 2 / ρ ^ 2
    (∀ x : MSLine, ∀ pos₁ pos₂ : Fin 3,
      normFrob (matComm (msLineObs alice x pos₁) (msLineObs alice x pos₂)) ≤
        1200 * Real.sqrt ε) ∧
    (∀ i j j' : Fin 3,
      normFrob (matComm (msRowObs alice i j) (msRowObs alice i j')) ≤ 1200 * Real.sqrt ε) ∧
    (∀ i i' j : Fin 3,
      normFrob (matComm (msRowObs alice i j) (msRowObs alice i' j)) ≤ 1344 * Real.sqrt ε) := by
  intro ε
  obtain ⟨hε_nn, hline, hrc⟩ := lem_mgs_consist_row_col hρ hρ1 hε_win alice bob htr hcons
  have hsame_line (x : MSLine) (pos₁ pos₂ : Fin 3) :
      normFrob (matComm (msLineObs alice x pos₁) (msLineObs alice x pos₂)) ≤
        1200 * Real.sqrt ε := by
    set A := ∑ a : Fin 3 → Bool,
      if a pos₁ = false ∧ a pos₂ = false then (alice x).effect a else 0
    set B := ∑ a : Fin 3 → Bool,
      if a pos₁ = false ∧ a pos₂ = true then (alice x).effect a else 0
    set C := ∑ a : Fin 3 → Bool,
      if a pos₁ = true ∧ a pos₂ = false then (alice x).effect a else 0
    set D := ∑ a : Fin 3 → Bool,
      if a pos₁ = true ∧ a pos₂ = true then (alice x).effect a else 0
    have hA0 : A.PosSemidef := posSemidef_sum _ fun a _ => by
      split_ifs
      · exact (alice x).posSemidef a
      · exact PosSemidef.zero
    have hB0 : B.PosSemidef := posSemidef_sum _ fun a _ => by
      split_ifs
      · exact (alice x).posSemidef a
      · exact PosSemidef.zero
    have hC0 : C.PosSemidef := posSemidef_sum _ fun a _ => by
      split_ifs
      · exact (alice x).posSemidef a
      · exact PosSemidef.zero
    have hD0 : D.PosSemidef := posSemidef_sum _ fun a _ => by
      split_ifs
      · exact (alice x).posSemidef a
      · exact PosSemidef.zero
    have hsum : A + B + C + D = 1 := by
      simp only [A, B, C, D, ← Finset.sum_add_distrib]
      calc ∑ a : Fin 3 → Bool, _ = ∑ a : Fin 3 → Bool, (alice x).effect a :=
            Finset.sum_congr rfl fun a _ => by cases a pos₁ <;> cases a pos₂ <;> simp
        _ = 1 := (alice x).sum_effect
    have hR1 : (A + B) - (C + D) = msLineObs alice x pos₁ := by
      rw [msLineObs_eq]; simp only [A, B, C, D, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases a pos₁ <;> cases a pos₂ <;> simp
    have hR2 : (A + C) - (B + D) = msLineObs alice x pos₂ := by
      rw [msLineObs_eq]; simp only [A, B, C, D, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases a pos₁ <;> cases a pos₂ <;> simp
    obtain ⟨T₁, T₁', hT₁, _, hT₁_sum, _, _, hT₁_cl⟩ :=
      fact_sqrt_approx_project (isObservable_msLineObs alice x pos₁).isHermitian
    obtain ⟨T₂, T₂', hT₂, _, hT₂_sum, _, _, hT₂_cl⟩ :=
      fact_sqrt_approx_project (isObservable_msLineObs alice x pos₂).isHermitian
    have hABP : normFrob (A + B - T₁) ≤ 6 * Real.sqrt ε := by
      have heq : A + B - T₁ = ((2 : ℂ)⁻¹) • (msLineObs alice x pos₁ - (T₁ - T₁')) := by
        rw [← hR1]
        have hCD : C + D = 1 - (A + B) := by rw [← hsum]; abel
        have hP' : T₁' = 1 - T₁ := by rw [← hT₁_sum]; abel
        rw [hCD, hP']; ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]; ring
      rw [heq, normFrob_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
      have h1 := hT₁_cl.trans (hline x pos₁).2.1
      linarith
    have hACQ : normFrob (A + C - T₂) ≤ 6 * Real.sqrt ε := by
      have heq : A + C - T₂ = ((2 : ℂ)⁻¹) • (msLineObs alice x pos₂ - (T₂ - T₂')) := by
        rw [← hR2]
        have hBD : B + D = 1 - (A + C) := by rw [← hsum]; abel
        have hQ' : T₂' = 1 - T₂ := by rw [← hT₂_sum]; abel
        rw [hBD, hQ']; ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]; ring
      rw [heq, normFrob_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
      have h1 := hT₂_cl.trans (hline x pos₂).2.1
      linarith
    rw [← hR1, ← hR2]
    exact (four_povm_marginals_comm_bound (by positivity) hA0 hB0 hC0 hD0 hsum hT₁ hT₂ hABP
      hACQ).trans (by ring_nf; rfl)
  refine ⟨hsame_line,
    fun i j j' => by simpa only [msLineObs_inl] using hsame_line (Sum.inl i) j j',
    fun i i' j => ?_⟩
  have hcol : normFrob (matComm (msColObs alice i j) (msColObs alice i' j)) ≤
    1200 * Real.sqrt ε := by
    simpa only [msLineObs_inr] using hsame_line (Sum.inr j) i i'
  have hP1 := isObservable_msRowObs alice i j
  have hP2 := isObservable_msRowObs alice i' j
  have hC1 := isObservable_msColObs alice i j
  have hC2 := isObservable_msColObs alice i' j
  have hd1 := (hrc i j).2.2
  have hd2 := (hrc i' j).2.2
  have hm1 := (fact_approx_multiply hP1 hC2).trans (add_le_add hd2 hd1)
  have hm2 := (fact_approx_multiply hP2 hC1).trans (add_le_add hd1 hd2)
  have hsplit : matComm (msRowObs alice i j) (msRowObs alice i' j) =
      (msRowObs alice i j * msRowObs alice i' j - msColObs alice i j * msColObs alice i' j) -
      (msRowObs alice i' j * msRowObs alice i j - msColObs alice i' j * msColObs alice i j) +
      matComm (msColObs alice i j) (msColObs alice i' j) := by
    rw [matComm_eq, matComm_eq]; abel
  rw [hsplit]
  calc normFrob ((msRowObs alice i j * msRowObs alice i' j -
            msColObs alice i j * msColObs alice i' j) -
          (msRowObs alice i' j * msRowObs alice i j -
            msColObs alice i' j * msColObs alice i j) +
          matComm (msColObs alice i j) (msColObs alice i' j))
      ≤ normFrob ((msRowObs alice i j * msRowObs alice i' j -
            msColObs alice i j * msColObs alice i' j) -
          (msRowObs alice i' j * msRowObs alice i j -
            msColObs alice i' j * msColObs alice i j)) +
        normFrob (matComm (msColObs alice i j) (msColObs alice i' j)) := normFrob_add_le _ _
    _ ≤ normFrob (msRowObs alice i j * msRowObs alice i' j -
            msColObs alice i j * msColObs alice i' j) +
        normFrob (-(msRowObs alice i' j * msRowObs alice i j -
            msColObs alice i' j * msColObs alice i j)) +
        normFrob (matComm (msColObs alice i j) (msColObs alice i' j)) := by
          rw [sub_eq_add_neg]; exact add_le_add (normFrob_add_le _ _) le_rfl
    _ = normFrob (msRowObs alice i j * msRowObs alice i' j -
            msColObs alice i j * msColObs alice i' j) +
        normFrob (msRowObs alice i' j * msRowObs alice i j -
            msColObs alice i' j * msColObs alice i j) +
        normFrob (matComm (msColObs alice i j) (msColObs alice i' j)) := by rw [normFrob_neg]
    _ ≤ (36 * Real.sqrt ε + 36 * Real.sqrt ε) + (36 * Real.sqrt ε + 36 * Real.sqrt ε) +
        1200 * Real.sqrt ε := by linarith
    _ = 1344 * Real.sqrt ε := by ring

/-- The good-parity restricted marginal `msGoodObs alice x pos` is a valid `IsObservable`. -/
theorem isObservable_msGoodObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) :
    IsObservable (msGoodObs alice x pos) := by
  set E_p := ∑ a : Fin 3 → Bool,
    if msTripleXor a = msParityTarget x ∧ a pos = false then (alice x).effect a else 0
  set E_m := ∑ a : Fin 3 → Bool,
    if msTripleXor a = msParityTarget x ∧ a pos = true then (alice x).effect a else 0
  have hEp0 : E_p.PosSemidef := posSemidef_sum _ fun a _ => by
    split_ifs
    · exact (alice x).posSemidef a
    · exact PosSemidef.zero
  have hEm0 : E_m.PosSemidef := posSemidef_sum _ fun a _ => by
    split_ifs
    · exact (alice x).posSemidef a
    · exact PosSemidef.zero
  have hB0 : (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x).PosSemidef := by
    have hnn : (0 : ℂ) ≤ ((2 : ℝ)⁻¹ : ℂ) := by
      rw [Complex.nonneg_iff]; norm_num
    exact (msBadSum_posSemidef alice x).smul hnn
  have hsum_good : E_p + E_m = msGoodSum alice x := by
    rw [msGoodSum_eq]; simp only [E_p, E_m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : msTripleXor a = msParityTarget x
    · cases a pos <;> simp [hp]
    · simp [hp]
  have hdiff_good : E_p - E_m = msGoodObs alice x pos := by
    rw [msGoodObs_eq]; simp only [E_p, E_m, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : msTripleXor a = msParityTarget x
    · cases a pos <;> simp [hp]
    · simp [hp]
  let M : POVM Bool ι :=
    { effect := fun b =>
        (if b then E_m else E_p) + (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x)
      posSemidef := fun b => by
        cases b
        · exact hEp0.add hB0
        · exact hEm0.add hB0
      sum_effect := by
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        have hhalf : (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x) +
            (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x) = msBadSum alice x := by
          rw [← add_smul, show (((2 : ℝ)⁻¹ : ℂ) + ((2 : ℝ)⁻¹ : ℂ)) = 1 by norm_num, one_smul]
        have htot : E_m + (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x) +
            (E_p + (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x)) =
            (E_p + E_m) + ((((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x) +
              (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x)) := by abel
        rw [htot, hsum_good, hhalf, msGoodSum_add_msBadSum] }
  have hobs : M.observable = msGoodObs alice x pos := by
    rw [POVM.observable, ← hdiff_good]
    change (E_p + (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x)) -
      (E_m + (((2 : ℝ)⁻¹ : ℂ) • msBadSum alice x)) = E_p - E_m
    abel
  rw [← hobs]
  exact POVM.isObservable_observable M

/-- Helper: given four PSD contractions `E₀, E₁, E₂, E₃` with `E₀ + E₁ + E₂ + E₃ ≈_δ 1` and
three projectors `T₀, T₁, T₂` with `E₀ + E₁ ≈_δ T₀`, `E₀ + E₂ ≈_δ T₁`, `E₀ + E₃ ≈_δ T₂`,
the product of the first two sign combinations matches the third within `750 δ`. -/
private theorem four_good_effects_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E₀ E₁ E₂ E₃ T₀ T₁ T₂ : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h0 : E₀.PosSemidef) (h0' : (1 - E₀).PosSemidef)
    (h1 : E₁.PosSemidef) (h1' : (1 - E₁).PosSemidef)
    (h2 : E₂.PosSemidef) (h2' : (1 - E₂).PosSemidef)
    (h3 : E₃.PosSemidef) (h3' : (1 - E₃).PosSemidef)
    (hT₀ : IsProjector T₀) (hT₁ : IsProjector T₁) (hT₂ : IsProjector T₂)
    (hsum : normFrob (E₀ + E₁ + E₂ + E₃ - 1) ≤ δ)
    (h01 : normFrob (E₀ + E₁ - T₀) ≤ δ)
    (h02 : normFrob (E₀ + E₂ - T₁) ≤ δ)
    (h03 : normFrob (E₀ + E₃ - T₂) ≤ δ) :
    normFrob (((E₀ + E₁) - (E₂ + E₃)) * ((E₀ + E₂) - (E₁ + E₃)) -
      ((E₀ + E₃) - (E₁ + E₂))) ≤ 750 * δ := by
  have hcomp (X Y Z W T : Matrix ι ι ℂ) (hs : X + Y + Z + W = E₀ + E₁ + E₂ + E₃)
      (hXY : normFrob (X + Y - T) ≤ δ) : normFrob (Z + W - (1 - T)) ≤ 2 * δ := by
    have heq : Z + W - (1 - T) = (E₀ + E₁ + E₂ + E₃ - 1) - (X + Y - T) := by
      rw [← hs]; abel
    rw [heq, sub_eq_add_neg]
    exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
  have h23 : normFrob (E₂ + E₃ - (1 - T₀)) ≤ 2 * δ :=
    hcomp E₀ E₁ E₂ E₃ T₀ rfl h01
  have h13 : normFrob (E₁ + E₃ - (1 - T₁)) ≤ 2 * δ :=
    hcomp E₀ E₂ E₁ E₃ T₁ (by abel) h02
  have h12 : normFrob (E₁ + E₂ - (1 - T₂)) ≤ 2 * δ :=
    hcomp E₀ E₃ E₁ E₂ T₂ (by abel) h03
  have h01m : normFrob (E₀ * E₁) ≤ 31 * δ :=
    lemma_approx0 hδ h0 h0' h1 h1' h2 h2' h3 hT₀ hT₁ h01 h02 hsum
  have h02m : normFrob (E₀ * E₂) ≤ 31 * δ :=
    lemma_approx0 hδ h0 h0' h2 h2' h1 h1' h3 hT₁ hT₀ h02 h01 (by
      have : E₀ + E₂ + E₁ + E₃ - 1 = E₀ + E₁ + E₂ + E₃ - 1 := by abel
      rw [this]; exact hsum)
  have h03m : normFrob (E₀ * E₃) ≤ 31 * δ :=
    lemma_approx0 hδ h0 h0' h3 h3' h1 h1' h2 hT₂ hT₀ h03 h01 (by
      have : E₀ + E₃ + E₁ + E₂ - 1 = E₀ + E₁ + E₂ + E₃ - 1 := by abel
      rw [this]; exact hsum)
  have h23m : normFrob (E₂ * E₃) ≤ 62 * δ := by
    have h20 : normFrob (E₂ + E₀ - T₁) ≤ 2 * δ := by rw [add_comm]; linarith
    have hs : normFrob (E₂ + E₃ + E₀ + E₁ - 1) ≤ 2 * δ := by
      have : E₂ + E₃ + E₀ + E₁ - 1 = E₀ + E₁ + E₂ + E₃ - 1 := by abel
      rw [this]; linarith
    exact (lemma_approx0 (by positivity) h2 h2' h3 h3' h0 h0' h1 hT₀.one_sub hT₁ h23 h20 hs).trans
      (by ring_nf; rfl)
  have h13m : normFrob (E₁ * E₃) ≤ 62 * δ := by
    have h10 : normFrob (E₁ + E₀ - T₀) ≤ 2 * δ := by rw [add_comm]; linarith
    have hs : normFrob (E₁ + E₃ + E₀ + E₂ - 1) ≤ 2 * δ := by
      have : E₁ + E₃ + E₀ + E₂ - 1 = E₀ + E₁ + E₂ + E₃ - 1 := by abel
      rw [this]; linarith
    exact (lemma_approx0 (by positivity) h1 h1' h3 h3' h0 h0' h2 hT₁.one_sub hT₀ h13 h10 hs).trans
      (by ring_nf; rfl)
  have h12m : normFrob (E₁ * E₂) ≤ 62 * δ := by
    have h10 : normFrob (E₁ + E₀ - T₀) ≤ 2 * δ := by rw [add_comm]; linarith
    have hs : normFrob (E₁ + E₂ + E₀ + E₃ - 1) ≤ 2 * δ := by
      have : E₁ + E₂ + E₀ + E₃ - 1 = E₀ + E₁ + E₂ + E₃ - 1 := by abel
      rw [this]; linarith
    exact (lemma_approx0 (by positivity) h1 h1' h2 h2' h0 h0' h3 hT₂.one_sub hT₀ h12 h10 hs).trans
      (by ring_nf; rfl)
  have hrev (X Y : Matrix ι ι ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
      normFrob (Y * X) = normFrob (X * Y) := by
    rw [← normFrob_conjTranspose, conjTranspose_mul, hX.isHermitian.eq, hY.isHermitian.eq]
  have h10m : normFrob (E₁ * E₀) ≤ 31 * δ := by rw [hrev E₀ E₁ h0 h1]; exact h01m
  have h20m : normFrob (E₂ * E₀) ≤ 31 * δ := by rw [hrev E₀ E₂ h0 h2]; exact h02m
  have h30m : normFrob (E₃ * E₀) ≤ 31 * δ := by rw [hrev E₀ E₃ h0 h3]; exact h03m
  have h32m : normFrob (E₃ * E₂) ≤ 62 * δ := by rw [hrev E₂ E₃ h2 h3]; exact h23m
  have h31m : normFrob (E₃ * E₁) ≤ 62 * δ := by rw [hrev E₁ E₃ h1 h3]; exact h13m
  have h21m : normFrob (E₂ * E₁) ≤ 62 * δ := by rw [hrev E₁ E₂ h1 h2]; exact h12m
  have hE_obs (X : Matrix ι ι ℂ) (hX0 : X.PosSemidef) (hX1 : (1 - X).PosSemidef) :
      IsObservable X := isObservable_of_posSemidef_le_one hX0 hX1
  set S := E₀ + E₁ + E₂ + E₃ - 1
  have hid : ((E₀ + E₁) - (E₂ + E₃)) * ((E₀ + E₂) - (E₁ + E₃)) - ((E₀ + E₃) - (E₁ + E₂)) =
      (E₀ * S - E₁ * S - E₂ * S + E₃ * S) +
      ((2 : ℂ) • (E₁ * E₀ + E₁ * E₂ + E₂ * E₁ + E₂ * E₃) -
        (2 : ℂ) • (E₀ * E₁ + E₀ * E₃ + E₃ * E₀ + E₃ * E₂)) := by
    simp only [S, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_one, two_smul]; abel
  rw [hid]
  have hS0 : normFrob (E₀ * S) ≤ δ :=
    (normFrob_mul_le_of_isObservable_left (hE_obs E₀ h0 h0') S).trans hsum
  have hS1 : normFrob (E₁ * S) ≤ δ :=
    (normFrob_mul_le_of_isObservable_left (hE_obs E₁ h1 h1') S).trans hsum
  have hS2 : normFrob (E₂ * S) ≤ δ :=
    (normFrob_mul_le_of_isObservable_left (hE_obs E₂ h2 h2') S).trans hsum
  have hS3 : normFrob (E₃ * S) ≤ δ :=
    (normFrob_mul_le_of_isObservable_left (hE_obs E₃ h3 h3') S).trans hsum
  have hpart1 : normFrob (E₀ * S - E₁ * S - E₂ * S + E₃ * S) ≤ 4 * δ := by
    calc normFrob (E₀ * S - E₁ * S - E₂ * S + E₃ * S)
        ≤ normFrob (E₀ * S - E₁ * S - E₂ * S) + normFrob (E₃ * S) := normFrob_add_le _ _
      _ ≤ normFrob (E₀ * S - E₁ * S) + normFrob (-(E₂ * S)) + normFrob (E₃ * S) := by
            rw [sub_eq_add_neg (E₀ * S - E₁ * S)]; exact add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ normFrob (E₀ * S) + normFrob (-(E₁ * S)) + normFrob (E₂ * S) + normFrob (E₃ * S) := by
            rw [normFrob_neg, sub_eq_add_neg (E₀ * S)]
            exact add_le_add (add_le_add (normFrob_add_le _ _) le_rfl) le_rfl
      _ ≤ 4 * δ := by rw [normFrob_neg]; linarith
  have hpart2 : normFrob ((2 : ℂ) • (E₁ * E₀ + E₁ * E₂ + E₂ * E₁ + E₂ * E₃)) ≤ 434 * δ := by
    rw [normFrob_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h4 : normFrob (E₁ * E₀ + E₁ * E₂ + E₂ * E₁ + E₂ * E₃) ≤ 217 * δ := by
      calc normFrob (E₁ * E₀ + E₁ * E₂ + E₂ * E₁ + E₂ * E₃)
          ≤ normFrob (E₁ * E₀ + E₁ * E₂ + E₂ * E₁) + normFrob (E₂ * E₃) := normFrob_add_le _ _
        _ ≤ normFrob (E₁ * E₀ + E₁ * E₂) + normFrob (E₂ * E₁) + normFrob (E₂ * E₃) :=
              add_le_add (normFrob_add_le _ _) le_rfl
        _ ≤ normFrob (E₁ * E₀) + normFrob (E₁ * E₂) + normFrob (E₂ * E₁) + normFrob (E₂ * E₃) :=
              add_le_add (add_le_add (normFrob_add_le _ _) le_rfl) le_rfl
        _ ≤ 217 * δ := by linarith
    linarith
  have hpart3 : normFrob ((2 : ℂ) • (E₀ * E₁ + E₀ * E₃ + E₃ * E₀ + E₃ * E₂)) ≤ 310 * δ := by
    rw [normFrob_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h4 : normFrob (E₀ * E₁ + E₀ * E₃ + E₃ * E₀ + E₃ * E₂) ≤ 155 * δ := by
      calc normFrob (E₀ * E₁ + E₀ * E₃ + E₃ * E₀ + E₃ * E₂)
          ≤ normFrob (E₀ * E₁ + E₀ * E₃ + E₃ * E₀) + normFrob (E₃ * E₂) := normFrob_add_le _ _
        _ ≤ normFrob (E₀ * E₁ + E₀ * E₃) + normFrob (E₃ * E₀) + normFrob (E₃ * E₂) :=
              add_le_add (normFrob_add_le _ _) le_rfl
        _ ≤ normFrob (E₀ * E₁) + normFrob (E₀ * E₃) + normFrob (E₃ * E₀) + normFrob (E₃ * E₂) :=
              add_le_add (add_le_add (normFrob_add_le _ _) le_rfl) le_rfl
        _ ≤ 155 * δ := by linarith
    linarith
  calc normFrob ((E₀ * S - E₁ * S - E₂ * S + E₃ * S) +
          ((2 : ℂ) • (E₁ * E₀ + E₁ * E₂ + E₂ * E₁ + E₂ * E₃) -
            (2 : ℂ) • (E₀ * E₁ + E₀ * E₃ + E₃ * E₀ + E₃ * E₂)))
      ≤ normFrob (E₀ * S - E₁ * S - E₂ * S + E₃ * S) +
          normFrob ((2 : ℂ) • (E₁ * E₀ + E₁ * E₂ + E₂ * E₁ + E₂ * E₃) -
            (2 : ℂ) • (E₀ * E₁ + E₀ * E₃ + E₃ * E₀ + E₃ * E₂)) := normFrob_add_le _ _
    _ ≤ normFrob (E₀ * S - E₁ * S - E₂ * S + E₃ * S) +
          (normFrob ((2 : ℂ) • (E₁ * E₀ + E₁ * E₂ + E₂ * E₁ + E₂ * E₃)) +
            normFrob (-((2 : ℂ) • (E₀ * E₁ + E₀ * E₃ + E₃ * E₀ + E₃ * E₂)))) := by
          rw [sub_eq_add_neg ((2 : ℂ) • (E₁ * E₀ + E₁ * E₂ + E₂ * E₁ + E₂ * E₃))]
          exact add_le_add le_rfl (normFrob_add_le _ _)
    _ ≤ 750 * δ := by rw [normFrob_neg]; linarith

/-- **Magic Square observable product constraints** (`mgs-obs-constraint`, Lemma IV.5):
if the full Magic Square game (parity + consistency) is won with probability `≥ (1 + ρ) / 2 - ε_win`
(`0 < ρ < 1`, `0 ≤ ε_win`, `msTraceError alice bob ≤ ε_tr`), letting `ε = ε_win / ρ + ε_tr² / ρ²`:
* For every line `x : MSLine`, `‖P_{x,0} P_{x,1} P_{x,2} - s_x · 1‖_2 ≤ 9036 √ε`;
* For every row `i`, `‖P_{i,0} P_{i,1} P_{i,2} - 1‖_2 ≤ 9036 √ε`;
* For every column `j`, `‖P_{0,j} P_{1,j} P_{2,j} - s_j · 1‖_2 ≤ 9144 √ε` (`s_0 = s_1 = 1`,
  `s_2 = -1`). -/
theorem lem_mgs_obs_constraint {n : ℕ} {ρ ε_win ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε_win : 0 ≤ ε_win)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr)
    (hwin : (1 + ρ) / 2 - ε_win ≤
      msWinProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob) :
    let ε : ℝ := ε_win / ρ + ε_tr ^ 2 / ρ ^ 2
    (∀ x : MSLine,
      normFrob (msLineObs alice x 0 * msLineObs alice x 1 * msLineObs alice x 2 -
        (boolSign (msParityTarget x) : ℂ) • 1) ≤ 9036 * Real.sqrt ε) ∧
    (∀ i : Fin 3,
      normFrob (msRowObs alice i 0 * msRowObs alice i 1 * msRowObs alice i 2 - 1) ≤
        9036 * Real.sqrt ε) ∧
    (∀ j : Fin 3,
      normFrob (msRowObs alice 0 j * msRowObs alice 1 j * msRowObs alice 2 j -
        (boolSign (msParityTarget (Sum.inr j)) : ℂ) • 1) ≤ 9144 * Real.sqrt ε) := by
  intro ε
  obtain ⟨_, hwin_par, _, hwin_le_cons⟩ := thm_mgs_winning_rate_upper_bound hρ hρ1 alice bob htr
  have hcons : (1 + ρ) / 2 - ε_win ≤
      msConsistencyPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob :=
    hwin.trans hwin_le_cons
  obtain ⟨hε_nn, hline, hrc⟩ := lem_mgs_consist_row_col hρ hρ1 hε_win alice bob htr hcons
  -- Parity pass bound: `1 - msParityPassProb ≤ 2 ε`.
  have hpar_ge : 1 - 2 * ε ≤
      msParityPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice := by
    have h1 : ((2 + ρ) / 4) *
        (1 - msParityPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice) ≤
        ε_win + ε_tr ^ 2 / (4 * ρ) := by linarith
    have h2 : ε_win + ε_tr ^ 2 / (4 * ρ) ≤ ε := by
      have hε1 : ε_win ≤ ε_win / ρ := by
        rw [le_div_iff₀ hρ]; nlinarith
      have hε2 : ε_tr ^ 2 / (4 * ρ) ≤ ε_tr ^ 2 / ρ ^ 2 := by
        have : ρ ^ 2 ≤ 4 * ρ := by nlinarith
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hρ) this
      linarith
    have hpar_le1 : msParityPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice ≤ 1 := by
      rw [msParityPassProb_depolarizedTwoEpr_eq]
      have hle1 : ∀ x : MSLine, (normTrace (msGoodSum alice x)).re ≤ 1 := fun x => by
        have hnn := normTrace_re_nonneg_of_posSemidef (msBadSum_posSemidef alice x)
        have hsum := congrArg (fun M => (normTrace M).re) (msGoodSum_add_msBadSum alice x)
        rw [normTrace_add, Complex.add_re, normTrace_one, Complex.one_re] at hsum
        linarith
      have hsum : ∑ x : MSLine, (normTrace (msGoodSum alice x)).re ≤
          ∑ _x : MSLine, (1 : ℝ) := Finset.sum_le_sum fun x _ => hle1 x
      have hc : ∑ _x : MSLine, (1 : ℝ) = 6 := by simp [Fintype.card_sum, Fintype.card_fin]
      linarith
    have h3 : (1 / 2 : ℝ) *
        (1 - msParityPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice) ≤
        ((2 + ρ) / 4) *
        (1 - msParityPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice) := by
      nlinarith
    linarith
  have hline_prod (x : MSLine) :
      normFrob (msLineObs alice x 0 * msLineObs alice x 1 * msLineObs alice x 2 -
        (boolSign (msParityTarget x) : ℂ) • 1) ≤ 9036 * Real.sqrt ε := by
    have hbad_le : normFrob (msBadSum alice x) ≤ 4 * Real.sqrt ε := by
      have h := (lem_mgs_faulty_bounded_error alice hpar_ge x).1
      have h12 : Real.sqrt (6 * (2 * ε)) ≤ 4 * Real.sqrt ε := by
        rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity),
          mul_pow, Real.sq_sqrt hε_nn]
        linarith
      exact h.trans h12
    have hgs_le : normFrob (msGoodSum alice x - 1) ≤ 4 * Real.sqrt ε := by
      have heq : msGoodSum alice x - 1 = -(msBadSum alice x) := by
        rw [← msGoodSum_add_msBadSum alice x]; abel
      rw [heq, normFrob_neg]; exact hbad_le
    let mkGood (b0 b1 : Bool) : Fin 3 → Bool :=
      ![b0, b1, (b0 ^^ b1) ^^ msParityTarget x]
    set E₀ := (alice x).effect (mkGood false false)
    set E₁ := (alice x).effect (mkGood false true)
    set E₂ := (alice x).effect (mkGood true false)
    set E₃ := (alice x).effect (mkGood true true)
    have heff_le1 (a : Fin 3 → Bool) : (1 - (alice x).effect a).PosSemidef := by
      have heq : 1 - (alice x).effect a = ∑ b ∈ Finset.univ.erase a, (alice x).effect b := by
        have hsum := (alice x).sum_effect
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum
        rw [← hsum]; abel
      rw [heq]
      exact posSemidef_sum _ fun b _ => (alice x).posSemidef b
    have hsum_good : E₀ + E₁ + E₂ + E₃ = msGoodSum alice x := by
      rw [msGoodSum_eq]
      have hall : ∀ a : Fin 3 → Bool,
          (if msTripleXor a = msParityTarget x then (alice x).effect a else 0) =
          (if a = mkGood false false then E₀ else 0) +
          (if a = mkGood false true then E₁ else 0) +
          (if a = mkGood true false then E₂ else 0) +
          (if a = mkGood true true then E₃ else 0) := fun a => by
        have ha : a = ![a 0, a 1, a 2] := by ext k; fin_cases k <;> rfl
        rw [ha]
        cases a 0 <;> cases a 1 <;> cases a 2 <;> cases hpt : msParityTarget x <;>
          simp [E₀, E₁, E₂, E₃, mkGood, msTripleXor_eq, hpt]
      simp_rw [hall, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hG0_eq : (E₀ + E₁) - (E₂ + E₃) = msGoodObs alice x 0 := by
      rw [msGoodObs_eq]
      have hall : ∀ a : Fin 3 → Bool,
          (if msTripleXor a = msParityTarget x then
            (boolSign (a 0) : ℂ) • (alice x).effect a else 0) =
          (if a = mkGood false false then E₀ else 0) +
          (if a = mkGood false true then E₁ else 0) -
          (if a = mkGood true false then E₂ else 0) -
          (if a = mkGood true true then E₃ else 0) := fun a => by
        have ha : a = ![a 0, a 1, a 2] := by ext k; fin_cases k <;> rfl
        rw [ha]
        cases a 0 <;> cases a 1 <;> cases a 2 <;> cases hpt : msParityTarget x <;>
          simp [E₀, E₁, E₂, E₃, mkGood, msTripleXor_eq, hpt]
      simp_rw [hall, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      abel
    have hG1_eq : (E₀ + E₂) - (E₁ + E₃) = msGoodObs alice x 1 := by
      rw [msGoodObs_eq]
      have hall : ∀ a : Fin 3 → Bool,
          (if msTripleXor a = msParityTarget x then
            (boolSign (a 1) : ℂ) • (alice x).effect a else 0) =
          (if a = mkGood false false then E₀ else 0) +
          (if a = mkGood true false then E₂ else 0) -
          (if a = mkGood false true then E₁ else 0) -
          (if a = mkGood true true then E₃ else 0) := fun a => by
        have ha : a = ![a 0, a 1, a 2] := by ext k; fin_cases k <;> rfl
        rw [ha]
        cases a 0 <;> cases a 1 <;> cases a 2 <;> cases hpt : msParityTarget x <;>
          simp [E₀, E₁, E₂, E₃, mkGood, msTripleXor_eq, hpt]
      simp_rw [hall, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      abel
    have hG2_eq : (boolSign (msParityTarget x) : ℂ) • ((E₀ + E₃) - (E₁ + E₂)) =
        msGoodObs alice x 2 := by
      rw [msGoodObs_eq]
      have hall : ∀ a : Fin 3 → Bool,
          (if msTripleXor a = msParityTarget x then
            (boolSign (a 2) : ℂ) • (alice x).effect a else 0) =
          (boolSign (msParityTarget x) : ℂ) •
            ((if a = mkGood false false then E₀ else 0) +
             (if a = mkGood true true then E₃ else 0) -
             (if a = mkGood false true then E₁ else 0) -
             (if a = mkGood true false then E₂ else 0)) := fun a => by
        have ha : a = ![a 0, a 1, a 2] := by ext k; fin_cases k <;> rfl
        rw [ha]
        cases a 0 <;> cases a 1 <;> cases a 2 <;> cases hpt : msParityTarget x <;>
          simp [E₀, E₁, E₂, E₃, mkGood, msTripleXor_eq, hpt]
      simp_rw [hall, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1; abel
    have hP_G (pos : Fin 3) :
        normFrob (msLineObs alice x pos - msGoodObs alice x pos) ≤ 8 * Real.sqrt ε := by
      set B_p := ∑ a : Fin 3 → Bool,
        if msTripleXor a ≠ msParityTarget x ∧ a pos = false then (alice x).effect a else 0
      set B_m := ∑ a : Fin 3 → Bool,
        if msTripleXor a ≠ msParityTarget x ∧ a pos = true then (alice x).effect a else 0
      have hBp0 : B_p.PosSemidef := posSemidef_sum _ fun a _ => by
        split_ifs
        · exact (alice x).posSemidef a
        · exact PosSemidef.zero
      have hBm0 : B_m.PosSemidef := posSemidef_sum _ fun a _ => by
        split_ifs
        · exact (alice x).posSemidef a
        · exact PosSemidef.zero
      have hBsum : B_p + B_m = msBadSum alice x := by
        rw [msBadSum_eq]; simp only [B_p, B_m, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hp : msTripleXor a = msParityTarget x
        · simp [hp]
        · cases a pos <;> simp [hp]
      have hdiff : msLineObs alice x pos - msGoodObs alice x pos = B_p - B_m := by
        rw [msLineObs_eq, msGoodObs_eq]; simp only [B_p, B_m, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hp : msTripleXor a = msParityTarget x
        · simp [hp]
        · cases a pos <;> simp [hp]
      have hBp_le : normFrob B_p ≤ 4 * Real.sqrt ε :=
        (hBsum ▸ normFrob_le_normFrob_add_of_posSemidef hBp0 hBm0).trans hbad_le
      have hBm_le : normFrob B_m ≤ 4 * Real.sqrt ε := by
        rw [add_comm] at hBsum
        exact (hBsum ▸ normFrob_le_normFrob_add_of_posSemidef hBm0 hBp0).trans hbad_le
      rw [hdiff, sub_eq_add_neg]
      exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
    obtain ⟨T₀, T₀', hT₀, _, hT₀_sum, _, _, hT₀_cl⟩ :=
      fact_sqrt_approx_project (isObservable_msLineObs alice x 0).isHermitian
    obtain ⟨T₁, T₁', hT₁, _, hT₁_sum, _, _, hT₁_cl⟩ :=
      fact_sqrt_approx_project (isObservable_msLineObs alice x 1).isHermitian
    obtain ⟨T₂, T₂', hT₂, hT₂', hT₂_sum, _, _, hT₂_cl⟩ :=
      fact_sqrt_approx_project (isObservable_msLineObs alice x 2).isHermitian
    have hpair_proj_pos (X Y T T' : Matrix _ _ ℂ) (pos : Fin 3) (hTs : T + T' = 1)
        (hXY_sum : X + Y = msGoodSum alice x)
        (hXY_diff : X - Y = msGoodObs alice x pos)
        (hTcl : normFrob (msLineObs alice x pos - (T - T')) ≤ 12 * Real.sqrt ε) :
        normFrob (X - T) ≤ 12 * Real.sqrt ε := by
      have heq : X - T = ((2 : ℂ)⁻¹) • ((msGoodSum alice x - 1) +
          (msGoodObs alice x pos - msLineObs alice x pos) +
          (msLineObs alice x pos - (T - T'))) := by
        have hP' : T' = 1 - T := by rw [← hTs]; abel
        rw [← hXY_sum, ← hXY_diff, hP']
        ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [heq, normFrob_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
      have hpg : normFrob (msGoodObs alice x pos - msLineObs alice x pos) ≤ 8 * Real.sqrt ε := by
        rw [normFrob_sub_comm]; exact hP_G pos
      have htot : normFrob ((msGoodSum alice x - 1) +
            (msGoodObs alice x pos - msLineObs alice x pos) +
            (msLineObs alice x pos - (T - T'))) ≤ 24 * Real.sqrt ε := by
        calc normFrob ((msGoodSum alice x - 1) +
              (msGoodObs alice x pos - msLineObs alice x pos) +
              (msLineObs alice x pos - (T - T')))
            ≤ normFrob ((msGoodSum alice x - 1) +
                (msGoodObs alice x pos - msLineObs alice x pos)) +
              normFrob (msLineObs alice x pos - (T - T')) := normFrob_add_le _ _
          _ ≤ normFrob (msGoodSum alice x - 1) +
              normFrob (msGoodObs alice x pos - msLineObs alice x pos) +
              normFrob (msLineObs alice x pos - (T - T')) :=
              add_le_add (normFrob_add_le _ _) le_rfl
          _ ≤ 24 * Real.sqrt ε := by linarith
      linarith
    have h01_cl : normFrob (E₀ + E₁ - T₀) ≤ 12 * Real.sqrt ε :=
      hpair_proj_pos (E₀ + E₁) (E₂ + E₃) T₀ T₀' 0 hT₀_sum
        (by rw [← hsum_good]; abel) hG0_eq (hT₀_cl.trans (hline x 0).2.1)
    have h02_cl : normFrob (E₀ + E₂ - T₁) ≤ 12 * Real.sqrt ε :=
      hpair_proj_pos (E₀ + E₂) (E₁ + E₃) T₁ T₁' 1 hT₁_sum
        (by rw [← hsum_good]; abel) hG1_eq (hT₁_cl.trans (hline x 1).2.1)
    set T₂u := if msParityTarget x then T₂' else T₂
    have hT₂u : IsProjector T₂u := by
      simp only [T₂u]
      split_ifs
      · exact hT₂'
      · exact hT₂
    have h03_cl : normFrob (E₀ + E₃ - T₂u) ≤ 12 * Real.sqrt ε := by
      cases hpt : msParityTarget x
      · simp only [T₂u, hpt, Bool.false_eq_true, ite_false]
        have hG2' : (E₀ + E₃) - (E₁ + E₂) = msGoodObs alice x 2 := by
          simpa [hpt] using hG2_eq
        exact hpair_proj_pos (E₀ + E₃) (E₁ + E₂) T₂ T₂' 2 hT₂_sum
          (by rw [← hsum_good]; abel) hG2' (hT₂_cl.trans (hline x 2).2.1)
      · simp only [T₂u, hpt, ite_true]
        have hG2' : (E₁ + E₂) - (E₀ + E₃) = msGoodObs alice x 2 := by
          have h := hG2_eq
          simp only [hpt, boolSign_true, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
            one_smul] at h
          rw [← h]; abel
        have heq : E₀ + E₃ - T₂' = ((2 : ℂ)⁻¹) • ((msGoodSum alice x - 1) -
            (msGoodObs alice x 2 - msLineObs alice x 2) -
            (msLineObs alice x 2 - (T₂ - T₂'))) := by
          have hP : T₂ = 1 - T₂' := by rw [← hT₂_sum]; abel
          have hsum2 : (E₀ + E₃) + (E₁ + E₂) = msGoodSum alice x := by
            rw [← hsum_good]; abel
          rw [← hsum2, ← hG2', hP]
          ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [heq, normFrob_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
        have hpg : normFrob (msGoodObs alice x 2 - msLineObs alice x 2) ≤ 8 * Real.sqrt ε := by
          rw [normFrob_sub_comm]; exact hP_G 2
        have hcl2 := hT₂_cl.trans (hline x 2).2.1
        have htot : normFrob ((msGoodSum alice x - 1) -
              (msGoodObs alice x 2 - msLineObs alice x 2) -
              (msLineObs alice x 2 - (T₂ - T₂'))) ≤ 24 * Real.sqrt ε := by
          calc normFrob ((msGoodSum alice x - 1) -
                (msGoodObs alice x 2 - msLineObs alice x 2) -
                (msLineObs alice x 2 - (T₂ - T₂')))
              ≤ normFrob ((msGoodSum alice x - 1) -
                  (msGoodObs alice x 2 - msLineObs alice x 2)) +
                normFrob (-(msLineObs alice x 2 - (T₂ - T₂'))) := by
                rw [sub_eq_add_neg]; exact normFrob_add_le _ _
            _ ≤ normFrob (msGoodSum alice x - 1) +
                normFrob (-(msGoodObs alice x 2 - msLineObs alice x 2)) +
                normFrob (msLineObs alice x 2 - (T₂ - T₂')) := by
                rw [normFrob_neg, sub_eq_add_neg (msGoodSum alice x - 1)]
                exact add_le_add (normFrob_add_le _ _) le_rfl
            _ ≤ 24 * Real.sqrt ε := by rw [normFrob_neg]; linarith
        linarith
    have h4prod := four_good_effects_product (by positivity : (0 : ℝ) ≤ 12 * Real.sqrt ε)
      ((alice x).posSemidef _) (heff_le1 _)
      ((alice x).posSemidef _) (heff_le1 _)
      ((alice x).posSemidef _) (heff_le1 _)
      ((alice x).posSemidef _) (heff_le1 _)
      hT₀ hT₁ hT₂u (by rw [hsum_good]; linarith [Real.sqrt_nonneg ε]) h01_cl h02_cl h03_cl
    have hG2_inv : (E₀ + E₃) - (E₁ + E₂) =
        (boolSign (msParityTarget x) : ℂ) • msGoodObs alice x 2 := by
      rw [← hG2_eq, smul_smul, ← Complex.ofReal_mul]
      cases msParityTarget x <;> simp
    rw [hG0_eq, hG1_eq, hG2_inv] at h4prod
    -- Bridge `G₀ * G₁ - s_x • G₂` to `P₀ * P₁ - s_x • P₂`.
    set P₀ := msLineObs alice x 0
    set P₁ := msLineObs alice x 1
    set P₂ := msLineObs alice x 2
    set G₀ := msGoodObs alice x 0
    set G₁ := msGoodObs alice x 1
    set G₂ := msGoodObs alice x 2
    set sx : ℂ := (boolSign (msParityTarget x) : ℂ)
    have hsx_norm : ‖sx‖ = 1 := by
      simp only [sx]; cases msParityTarget x <;> simp
    have hPG_mul : normFrob (P₀ * P₁ - G₀ * G₁) ≤ 16 * Real.sqrt ε :=
      (fact_approx_multiply (isObservable_msLineObs alice x 0)
        (isObservable_msGoodObs alice x 1)).trans (by linarith [hP_G 0, hP_G 1])
    have hPG2 : normFrob (sx • G₂ - sx • P₂) ≤ 8 * Real.sqrt ε := by
      rw [← smul_sub, normFrob_smul, hsx_norm, one_mul, normFrob_sub_comm]
      exact hP_G 2
    have hP01_P2 : normFrob (P₀ * P₁ - sx • P₂) ≤ 9024 * Real.sqrt ε := by
      have heq : P₀ * P₁ - sx • P₂ =
          (P₀ * P₁ - G₀ * G₁) + (G₀ * G₁ - sx • G₂) + (sx • G₂ - sx • P₂) := by abel
      rw [heq]
      calc normFrob ((P₀ * P₁ - G₀ * G₁) + (G₀ * G₁ - sx • G₂) + (sx • G₂ - sx • P₂))
          ≤ normFrob ((P₀ * P₁ - G₀ * G₁) + (G₀ * G₁ - sx • G₂)) +
            normFrob (sx • G₂ - sx • P₂) := normFrob_add_le _ _
        _ ≤ normFrob (P₀ * P₁ - G₀ * G₁) + normFrob (G₀ * G₁ - sx • G₂) +
            normFrob (sx • G₂ - sx • P₂) := add_le_add (normFrob_add_le _ _) le_rfl
        _ ≤ 9024 * Real.sqrt ε := by linarith
    have hmulP2 : normFrob (P₀ * P₁ * P₂ - sx • (P₂ * P₂)) ≤ 9024 * Real.sqrt ε := by
      have heq : P₀ * P₁ * P₂ - sx • (P₂ * P₂) = (P₀ * P₁ - sx • P₂) * P₂ := by
        rw [sub_mul, Matrix.smul_mul]
      rw [heq]
      exact (normFrob_mul_le_of_isObservable_right (isObservable_msLineObs alice x 2) _).trans
        hP01_P2
    have hP2sq : normFrob (sx • (P₂ * P₂ - 1)) ≤ 12 * Real.sqrt ε := by
      rw [normFrob_smul, hsx_norm, one_mul]
      exact (hline x 2).2.1
    have hfinal : P₀ * P₁ * P₂ - sx • 1 =
        (P₀ * P₁ * P₂ - sx • (P₂ * P₂)) + sx • (P₂ * P₂ - 1) := by
      rw [smul_sub]; abel
    rw [hfinal]
    exact (normFrob_add_le _ _).trans (by linarith)
  refine ⟨hline_prod, fun i => ?_, fun j => ?_⟩
  · simpa only [msLineObs_inl, msParityTarget_inl, boolSign_false, Complex.ofReal_one, one_smul]
      using hline_prod (Sum.inl i)
  · have hcol : normFrob (msColObs alice 0 j * msColObs alice 1 j * msColObs alice 2 j -
        (boolSign (msParityTarget (Sum.inr j)) : ℂ) • 1) ≤ 9036 * Real.sqrt ε := by
      simpa only [msLineObs_inr] using hline_prod (Sum.inr j)
    set R₀ := msRowObs alice 0 j
    set R₁ := msRowObs alice 1 j
    set R₂ := msRowObs alice 2 j
    set C₀ := msColObs alice 0 j
    set C₁ := msColObs alice 1 j
    set C₂ := msColObs alice 2 j
    have htr_diff : normFrob (R₀ * R₁ * R₂ - C₀ * C₁ * C₂) ≤ 108 * Real.sqrt ε := by
      have heq : R₀ * R₁ * R₂ - C₀ * C₁ * C₂ =
          (R₀ - C₀) * C₁ * C₂ + R₀ * (R₁ - C₁) * C₂ + R₀ * R₁ * (R₂ - C₂) := by
        simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel
      rw [heq]
      have ht0 : normFrob ((R₀ - C₀) * C₁ * C₂) ≤ 36 * Real.sqrt ε := by
        calc normFrob ((R₀ - C₀) * C₁ * C₂)
            ≤ normFrob ((R₀ - C₀) * C₁) :=
              normFrob_mul_le_of_isObservable_right (isObservable_msColObs alice 2 j) _
          _ ≤ normFrob (R₀ - C₀) :=
              normFrob_mul_le_of_isObservable_right (isObservable_msColObs alice 1 j) _
          _ ≤ 36 * Real.sqrt ε := (hrc 0 j).2.2
      have ht1 : normFrob (R₀ * (R₁ - C₁) * C₂) ≤ 36 * Real.sqrt ε := by
        calc normFrob (R₀ * (R₁ - C₁) * C₂)
            ≤ normFrob (R₀ * (R₁ - C₁)) :=
              normFrob_mul_le_of_isObservable_right (isObservable_msColObs alice 2 j) _
          _ ≤ normFrob (R₁ - C₁) :=
              normFrob_mul_le_of_isObservable_left (isObservable_msRowObs alice 0 j) _
          _ ≤ 36 * Real.sqrt ε := (hrc 1 j).2.2
      have ht2 : normFrob (R₀ * R₁ * (R₂ - C₂)) ≤ 36 * Real.sqrt ε := by
        rw [Matrix.mul_assoc]
        calc normFrob (R₀ * (R₁ * (R₂ - C₂)))
            ≤ normFrob (R₁ * (R₂ - C₂)) :=
              normFrob_mul_le_of_isObservable_left (isObservable_msRowObs alice 0 j) _
          _ ≤ normFrob (R₂ - C₂) :=
              normFrob_mul_le_of_isObservable_left (isObservable_msRowObs alice 1 j) _
          _ ≤ 36 * Real.sqrt ε := (hrc 2 j).2.2
      calc normFrob ((R₀ - C₀) * C₁ * C₂ + R₀ * (R₁ - C₁) * C₂ + R₀ * R₁ * (R₂ - C₂))
          ≤ normFrob ((R₀ - C₀) * C₁ * C₂ + R₀ * (R₁ - C₁) * C₂) +
            normFrob (R₀ * R₁ * (R₂ - C₂)) := normFrob_add_le _ _
        _ ≤ normFrob ((R₀ - C₀) * C₁ * C₂) + normFrob (R₀ * (R₁ - C₁) * C₂) +
            normFrob (R₀ * R₁ * (R₂ - C₂)) := add_le_add (normFrob_add_le _ _) le_rfl
        _ ≤ 108 * Real.sqrt ε := by linarith
    have heq : R₀ * R₁ * R₂ - (boolSign (msParityTarget (Sum.inr j)) : ℂ) • 1 =
        (R₀ * R₁ * R₂ - C₀ * C₁ * C₂) +
        (C₀ * C₁ * C₂ - (boolSign (msParityTarget (Sum.inr j)) : ℂ) • 1) := by abel
    rw [heq]
    exact (normFrob_add_le _ _).trans (by linarith only [htr_diff, hcol])

/-- Helper: given three nearly binary, nearly commuting observables `f 0, f 1, f 2` with
`‖f 0 * f 1 * f 2 - s • 1‖_2 ≤ p` (`s = ±1`), any ordered pair `a ≠ b` with unique third index `d`
satisfies `‖f a * f b - s • f d‖_2 ≤ p + 2 c + b`. -/
private theorem triple_pair_prod_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Fin 3 → Matrix ι ι ℂ) (s : Bool) {p c b : ℝ} (hc : 0 ≤ c)
    (hobs : ∀ k, IsObservable (f k))
    (hbin : ∀ k, normFrob (f k * f k - 1) ≤ b)
    (hcomm : ∀ u v, normFrob (matComm (f u) (f v)) ≤ c)
    (hprod : normFrob (f 0 * f 1 * f 2 - (boolSign s : ℂ) • 1) ≤ p)
    {a b' d : Fin 3} (hab : a ≠ b') (had : a ≠ d) (hbd : b' ≠ d) :
    normFrob (f a * f b' - (boolSign s : ℂ) • f d) ≤ p + 2 * c + b := by
  set sc : ℂ := (boolSign s : ℂ)
  have h01 : normFrob (f 0 * f 1 - sc • f 2) ≤ p + b := by
    have heq : f 0 * f 1 - sc • f 2 =
        (f 0 * f 1 * f 2 - sc • 1) * f 2 - f 0 * (f 1 * (f 2 * f 2 - 1)) := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]; abel
    rw [heq, sub_eq_add_neg]
    have h1 : normFrob ((f 0 * f 1 * f 2 - sc • 1) * f 2) ≤ p :=
      (normFrob_mul_le_of_isObservable_right (hobs 2) _).trans hprod
    have h2 : normFrob (f 0 * (f 1 * (f 2 * f 2 - 1))) ≤ b :=
      (normFrob_mul_le_of_isObservable_left (hobs 0) _).trans
        ((normFrob_mul_le_of_isObservable_left (hobs 1) _).trans (hbin 2))
    exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
  have h12 : normFrob (f 1 * f 2 - sc • f 0) ≤ p + b := by
    have heq : f 1 * f 2 - sc • f 0 =
        f 0 * (f 0 * f 1 * f 2 - sc • 1) - (f 0 * f 0 - 1) * f 1 * f 2 := by
      simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]; abel
    rw [heq, sub_eq_add_neg]
    have h1 : normFrob (f 0 * (f 0 * f 1 * f 2 - sc • 1)) ≤ p :=
      (normFrob_mul_le_of_isObservable_left (hobs 0) _).trans hprod
    have h2 : normFrob ((f 0 * f 0 - 1) * f 1 * f 2) ≤ b :=
      (normFrob_mul_le_of_isObservable_right (hobs 2) _).trans
        ((normFrob_mul_le_of_isObservable_right (hobs 1) _).trans (hbin 0))
    exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
  have h02 : normFrob (f 0 * f 2 - sc • f 1) ≤ p + c + b := by
    have h021 : normFrob (f 0 * f 2 * f 1 - sc • 1) ≤ p + c := by
      have heq : f 0 * f 2 * f 1 - sc • 1 =
          (f 0 * f 1 * f 2 - sc • 1) + f 0 * matComm (f 2) (f 1) := by
        rw [matComm_eq]; simp only [mul_sub, Matrix.mul_assoc]; abel
      rw [heq]
      have hcm : normFrob (f 0 * matComm (f 2) (f 1)) ≤ c :=
        (normFrob_mul_le_of_isObservable_left (hobs 0) _).trans (hcomm 2 1)
      exact (normFrob_add_le _ _).trans (by linarith)
    have heq : f 0 * f 2 - sc • f 1 =
        (f 0 * f 2 * f 1 - sc • 1) * f 1 - f 0 * (f 2 * (f 1 * f 1 - 1)) := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]; abel
    rw [heq, sub_eq_add_neg]
    have h1 : normFrob ((f 0 * f 2 * f 1 - sc • 1) * f 1) ≤ p + c :=
      (normFrob_mul_le_of_isObservable_right (hobs 1) _).trans h021
    have h2 : normFrob (f 0 * (f 2 * (f 1 * f 1 - 1))) ≤ b :=
      (normFrob_mul_le_of_isObservable_left (hobs 0) _).trans
        ((normFrob_mul_le_of_isObservable_left (hobs 2) _).trans (hbin 1))
    exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
  have hswap (u v w : Fin 3) {M : ℝ} (huv : normFrob (f u * f v - sc • f w) ≤ M) :
      normFrob (f v * f u - sc • f w) ≤ M + c := by
    have heq : f v * f u - sc • f w = (f u * f v - sc • f w) + matComm (f v) (f u) := by
      rw [matComm_eq]; abel
    rw [heq]
    exact (normFrob_add_le _ _).trans (by linarith [hcomm v u])
  fin_cases a <;> fin_cases b' <;> fin_cases d <;> dsimp only at hab had hbd ⊢
  all_goals first
    | exact absurd rfl hab
    | exact absurd rfl had
    | exact absurd rfl hbd
    | exact h01.trans (by linarith)
    | exact h12.trans (by linarith)
    | exact h02.trans (by linarith)
    | exact (hswap 0 1 2 h01).trans (by linarith)
    | exact (hswap 1 2 0 h12).trans (by linarith)
    | exact (hswap 0 2 1 h02).trans (by linarith)

/-- **Magic Square off-line anti-commutation** (`claim-mgs-anti-commute`, Lemma IV.6):
for any near-optimal noisy Magic Square strategy (`(1 + ρ) / 2 - ε_win ≤ msWinProb`,
`msTraceError alice bob ≤ ε_tr`, `0 < ρ < 1`, `0 ≤ ε_win`), any two cells `(i, j)` and `(i', j')`
lying in different rows (`i ≠ i'`) and different columns (`j ≠ j'`) approximately anti-commute
for both Alice and Bob: `‖{P_{i,j}, P_{i',j'}}‖_2 ≤ 69876 √ε` and
`‖{Q_{i,j}, Q_{i',j'}}‖_2 ≤ 69948 √ε`, where `ε = ε_win / ρ + ε_tr² / ρ²`. -/
theorem lem_mgs_anti_commute {n : ℕ} {ρ ε_win ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε_win : 0 ≤ ε_win)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr)
    (hwin : (1 + ρ) / 2 - ε_win ≤
      msWinProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob)
    {i i' j j' : Fin 3} (hi : i ≠ i') (hj : j ≠ j') :
    let ε : ℝ := ε_win / ρ + ε_tr ^ 2 / ρ ^ 2
    normFrob (matAnticomm (msRowObs alice i j) (msRowObs alice i' j')) ≤ 69876 * Real.sqrt ε ∧
    normFrob (matAnticomm (bob (i, j)).observable (bob (i', j')).observable) ≤
      69948 * Real.sqrt ε := by
  intro ε
  obtain ⟨_, _, _, hwin_le_cons⟩ := thm_mgs_winning_rate_upper_bound hρ hρ1 alice bob htr
  have hcons : (1 + ρ) / 2 - ε_win ≤
      msConsistencyPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob :=
    hwin.trans hwin_le_cons
  obtain ⟨hε_nn, hline, hrc⟩ := lem_mgs_consist_row_col hρ hρ1 hε_win alice bob htr hcons
  obtain ⟨_, hrow_comm, hcol_comm⟩ := lem_mgs_commute_same_row_col hρ hρ1 hε_win alice bob htr hcons
  obtain ⟨_, hrow_prod, hcol_prod⟩ := lem_mgs_obs_constraint hρ hρ1 hε_win alice bob htr hwin
  set P := msRowObs alice
  have hP_obs (r c : Fin 3) : IsObservable (P r c) := isObservable_msRowObs alice r c
  have hP_bin (r c : Fin 3) : normFrob (P r c * P r c - 1) ≤ 12 * Real.sqrt ε := by
    simpa only [P, msLineObs_inl] using (hline (Sum.inl r) c).2.1
  have hrow_pair (r : Fin 3) {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
      normFrob (P r a * P r b - P r d) ≤ 11448 * Real.sqrt ε := by
    have h := triple_pair_prod_approx (fun k => P r k) false (by positivity)
      (fun k => hP_obs r k) (fun k => hP_bin r k) (fun u v => hrow_comm r u v)
      (by simpa using hrow_prod r) hab had hbd
    simpa [boolSign_false] using h.trans (by linarith)
  have hcol_pair (c : Fin 3) {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
      normFrob (P a c * P b c - (boolSign (msParityTarget (Sum.inr c)) : ℂ) • P d c) ≤
        11844 * Real.sqrt ε := by
    have h := triple_pair_prod_approx (fun k => P k c) (msParityTarget (Sum.inr c)) (by positivity)
      (fun k => hP_obs k c) (fun k => hP_bin k c) (fun u v => hcol_comm u v c)
      (hcol_prod c) hab had hbd
    exact h.trans (by linarith)
  -- Pick unique third row `i''` and third column `j''`.
  have hex3 (a b : Fin 3) (hab : a ≠ b) : ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by
    fin_cases a <;> fin_cases b <;> dsimp only at hab
    all_goals first
      | exact absurd rfl hab
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  obtain ⟨i'', hi''_i, hi''_i'⟩ := hex3 i i' hi
  obtain ⟨j'', hj''_j, hj''_j'⟩ := hex3 j j' hj
  let sj : ℂ := (boolSign (msParityTarget (Sum.inr j)) : ℂ)
  let sj' : ℂ := (boolSign (msParityTarget (Sum.inr j')) : ℂ)
  let sj'' : ℂ := (boolSign (msParityTarget (Sum.inr j'')) : ℂ)
  have hs_norm (c : Fin 3) : ‖(boolSign (msParityTarget (Sum.inr c)) : ℂ)‖ = 1 := by
    cases msParityTarget (Sum.inr c) <;> simp
  have hs_cancel : sj' * sj'' + sj = 0 := by
    fin_cases j <;> fin_cases j' <;> fin_cases j'' <;> dsimp only at hj hj''_j hj''_j'
    all_goals first
      | exact absurd rfl hj
      | exact absurd rfl hj''_j
      | exact absurd rfl hj''_j'
      | norm_num [sj, sj', sj'', msParityTarget_inr_zero, msParityTarget_inr_one,
          msParityTarget_inr_two, boolSign_false, boolSign_true]
  -- Path 1: `P i j * P i' j' ≈ (sj' * sj'') • (P i' j'' * P i'' j)` in 4 substitutions.
  have hpath1 : normFrob (P i j * P i' j' - (sj' * sj'') • (P i' j'' * P i'' j)) ≤
      46584 * Real.sqrt ε := by
    have hs1 : normFrob (P i j * P i' j' - P i j'' * P i j' * P i' j') ≤ 11448 * Real.sqrt ε := by
      have heq : P i j * P i' j' - P i j'' * P i j' * P i' j' =
          -(P i j'' * P i j' - P i j) * P i' j' := by
        simp only [sub_mul, Matrix.neg_mul]; abel
      rw [heq, Matrix.neg_mul, normFrob_neg]
      exact (normFrob_mul_le_of_isObservable_right (hP_obs i' j') _).trans
        (hrow_pair i hj''_j' hj''_j hj.symm)
    have hs2 : normFrob (P i j'' * P i j' * P i' j' - sj' • (P i j'' * P i'' j')) ≤
        11844 * Real.sqrt ε := by
      have heq : P i j'' * P i j' * P i' j' - sj' • (P i j'' * P i'' j') =
          P i j'' * (P i j' * P i' j' - sj' • P i'' j') := by
        rw [mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
      rw [heq]
      exact (normFrob_mul_le_of_isObservable_left (hP_obs i j'') _).trans
        (hcol_pair j' hi hi''_i.symm hi''_i'.symm)
    have hs3 : normFrob (sj' • (P i j'' * P i'' j') - sj' • (P i j'' * P i'' j'' * P i'' j)) ≤
        11448 * Real.sqrt ε := by
      have heq : sj' • (P i j'' * P i'' j') - sj' • (P i j'' * P i'' j'' * P i'' j) =
          (-sj') • (P i j'' * (P i'' j'' * P i'' j - P i'' j')) := by
        rw [mul_sub, neg_smul, smul_sub, Matrix.mul_assoc]; abel
      rw [heq, normFrob_smul, norm_neg, show ‖sj'‖ = 1 from hs_norm j', one_mul]
      exact (normFrob_mul_le_of_isObservable_left (hP_obs i j'') _).trans
        (hrow_pair i'' hj''_j hj''_j' hj)
    have hs4 : normFrob (sj' • (P i j'' * P i'' j'' * P i'' j) -
        (sj' * sj'') • (P i' j'' * P i'' j)) ≤ 11844 * Real.sqrt ε := by
      have heq : sj' • (P i j'' * P i'' j'' * P i'' j) - (sj' * sj'') • (P i' j'' * P i'' j) =
          sj' • ((P i j'' * P i'' j'' - sj'' • P i' j'') * P i'' j) := by
        rw [sub_mul, Matrix.smul_mul, smul_sub, smul_smul]
      rw [heq, normFrob_smul, show ‖sj'‖ = 1 from hs_norm j', one_mul]
      exact (normFrob_mul_le_of_isObservable_right (hP_obs i'' j) _).trans
        (hcol_pair j'' hi''_i.symm hi hi''_i')
    have htot : P i j * P i' j' - (sj' * sj'') • (P i' j'' * P i'' j) =
        (P i j * P i' j' - P i j'' * P i j' * P i' j') +
        (P i j'' * P i j' * P i' j' - sj' • (P i j'' * P i'' j')) +
        (sj' • (P i j'' * P i'' j') - sj' • (P i j'' * P i'' j'' * P i'' j)) +
        (sj' • (P i j'' * P i'' j'' * P i'' j) - (sj' * sj'') • (P i' j'' * P i'' j)) := by abel
    rw [htot]
    calc normFrob (_ + _ + _ + _)
        ≤ normFrob (_ + _ + _) + normFrob _ := normFrob_add_le _ _
      _ ≤ normFrob (_ + _) + normFrob _ + normFrob _ := add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ normFrob _ + normFrob _ + normFrob _ + normFrob _ :=
          add_le_add (add_le_add (normFrob_add_le _ _) le_rfl) le_rfl
      _ ≤ 46584 * Real.sqrt ε := by linarith
  -- Path 2: `P i' j' * P i j ≈ sj • (P i' j'' * P i'' j)` in 2 substitutions.
  have hpath2 : normFrob (P i' j' * P i j - sj • (P i' j'' * P i'' j)) ≤ 23292 * Real.sqrt ε := by
    have hs1 : normFrob (P i' j' * P i j - P i' j'' * P i' j * P i j) ≤ 11448 * Real.sqrt ε := by
      have heq : P i' j' * P i j - P i' j'' * P i' j * P i j =
          -(P i' j'' * P i' j - P i' j') * P i j := by
        simp only [sub_mul, Matrix.neg_mul]; abel
      rw [heq, Matrix.neg_mul, normFrob_neg]
      exact (normFrob_mul_le_of_isObservable_right (hP_obs i j) _).trans
        (hrow_pair i' hj''_j hj''_j' hj)
    have hs2 : normFrob (P i' j'' * P i' j * P i j - sj • (P i' j'' * P i'' j)) ≤
        11844 * Real.sqrt ε := by
      have heq : P i' j'' * P i' j * P i j - sj • (P i' j'' * P i'' j) =
          P i' j'' * (P i' j * P i j - sj • P i'' j) := by
        rw [mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
      rw [heq]
      exact (normFrob_mul_le_of_isObservable_left (hP_obs i' j'') _).trans
        (hcol_pair j hi.symm hi''_i'.symm hi''_i.symm)
    have htot : P i' j' * P i j - sj • (P i' j'' * P i'' j) =
        (P i' j' * P i j - P i' j'' * P i' j * P i j) +
        (P i' j'' * P i' j * P i j - sj • (P i' j'' * P i'' j)) := by abel
    rw [htot]
    exact (normFrob_add_le _ _).trans (by linarith)
  have hanti : matAnticomm (P i j) (P i' j') =
      (P i j * P i' j' - (sj' * sj'') • (P i' j'' * P i'' j)) +
      (P i' j' * P i j - sj • (P i' j'' * P i'' j)) := by
    rw [matAnticomm_eq]
    have hzero : (sj' * sj'') • (P i' j'' * P i'' j) + sj • (P i' j'' * P i'' j) = 0 := by
      rw [← add_smul, hs_cancel, zero_smul]
    calc P i j * P i' j' + P i' j' * P i j
        = P i j * P i' j' + P i' j' * P i j -
          ((sj' * sj'') • (P i' j'' * P i'' j) + sj • (P i' j'' * P i'' j)) := by
          rw [hzero, sub_zero]
      _ = _ := by abel
  have hAlice : normFrob (matAnticomm (P i j) (P i' j')) ≤ 69876 * Real.sqrt ε := by
    rw [hanti]
    exact (normFrob_add_le _ _).trans (by linarith)
  refine ⟨hAlice, ?_⟩
  set Q₁ := (bob (i, j)).observable
  set Q₂ := (bob (i', j')).observable
  have hQ₁_obs : IsObservable Q₁ᵀ := (POVM.isObservable_observable (bob (i, j))).transpose
  have hQ₂_obs : IsObservable Q₂ᵀ := (POVM.isObservable_observable (bob (i', j'))).transpose
  have hQ₁_cl : normFrob (Q₁ᵀ - P i j) ≤ 18 * Real.sqrt ε := by
    rw [normFrob_sub_comm]; exact (hrc i j).1
  have hQ₂_cl : normFrob (Q₂ᵀ - P i' j') ≤ 18 * Real.sqrt ε := by
    rw [normFrob_sub_comm]; exact (hrc i' j').1
  have hanti_tr : (matAnticomm Q₁ Q₂)ᵀ = matAnticomm Q₁ᵀ Q₂ᵀ := by
    rw [matAnticomm_eq, matAnticomm_eq, transpose_add, transpose_mul, transpose_mul, add_comm]
  rw [← normFrob_transpose, hanti_tr]
  have hm1 : normFrob (Q₁ᵀ * Q₂ᵀ - P i j * P i' j') ≤ 36 * Real.sqrt ε :=
    (fact_approx_multiply hQ₁_obs (hP_obs i' j')).trans (by linarith)
  have hm2 : normFrob (Q₂ᵀ * Q₁ᵀ - P i' j' * P i j) ≤ 36 * Real.sqrt ε :=
    (fact_approx_multiply hQ₂_obs (hP_obs i j)).trans (by linarith)
  have heq_B : matAnticomm Q₁ᵀ Q₂ᵀ = matAnticomm (P i j) (P i' j') +
      ((Q₁ᵀ * Q₂ᵀ - P i j * P i' j') + (Q₂ᵀ * Q₁ᵀ - P i' j' * P i j)) := by
    rw [matAnticomm_eq, matAnticomm_eq]; abel
  rw [heq_B]
  calc normFrob (matAnticomm (P i j) (P i' j') +
        ((Q₁ᵀ * Q₂ᵀ - P i j * P i' j') + (Q₂ᵀ * Q₁ᵀ - P i' j' * P i j)))
      ≤ normFrob (matAnticomm (P i j) (P i' j')) +
        normFrob ((Q₁ᵀ * Q₂ᵀ - P i j * P i' j') + (Q₂ᵀ * Q₁ᵀ - P i' j' * P i j)) :=
        normFrob_add_le _ _
    _ ≤ normFrob (matAnticomm (P i j) (P i' j')) +
        (normFrob (Q₁ᵀ * Q₂ᵀ - P i j * P i' j') + normFrob (Q₂ᵀ * Q₁ᵀ - P i' j' * P i j)) :=
        add_le_add le_rfl (normFrob_add_le _ _)
    _ ≤ 69948 * Real.sqrt ε := by linarith

end MagicSquareAlgebraicRigidity

end Papers.arxiv_2509_20350
