module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk between two arbitrary graphs with weakly connected bridge", arXiv:2511.12872
   (v2), https://arxiv.org/abs/2511.12872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12872.WalkSpectrumGap
public import Papers.arxiv_2511_12872.SpectralMapping
public import Papers.arxiv_2511_12872.Counterexamples
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Pulsation Asymptotics, Periodicity Window, and Concrete Graph Witnesses

Formalizes Section 4 and Section 5 of `main.tex`
(`arXiv:2511.12872v2`) for `bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε`, together with the `K₂ ⋈ K₂` Section 5
errata witnesses and concrete intended-domain witnesses (`C₄ ⋈ C₅` and `K₆ ⋈ C₁₅`):

1. **Perturbed eigenpairs & overlaps** (`exists_bridgeEvolution_perturbed_eigenpairs`): combines
   `exists_perturbed_walk_eigenpair` with spectral mapping to give unit eigenvectors of `U(ε)` for
   `{1, exp (±i θ)}`, frequency asymptotics, entrywise bounds on `H₁.Dart`, `H₂.Dart`, and `e_*`,
   and `O(ε)` overlaps.
2. **Section 5 `K₂ ⋈ K₂` witnesses**: shows constants are not `1`-eigenvectors (`ε ≠ 1`), computes
   exact `1`-eigenvector overlap `√(2 / (4 + 2 ε)) < √(2 / 4)`, and proves the unweighted formula
   has squared norm `3 / (2 (1 + cos θ)) < 1` for `θ < π / 3`.
3. **Main theorems & witnesses**: `pulsation_findingProb_asymptotics`,
   `pulsation_periodicity_window`, `pulsation_same_arc_card`, `c4_c5_pulsation_witness`, and
   `k6_c15_same_arc_witness`.

## Main declarations

- `Papers.arxiv_2511_12872.exists_bridgeEvolution_perturbed_eigenpairs`
- `Papers.arxiv_2511_12872.const_vec_not_bridgeEvolution_one_eigenvector_k2`,
  `Papers.arxiv_2511_12872.unit_one_eigenvector_overlap_ne_k2`,
  `Papers.arxiv_2511_12872.unweighted_eigenpairU_normSq_lt_one_k2`
- `Papers.arxiv_2511_12872.pulsation_findingProb_asymptotics`,
  `Papers.arxiv_2511_12872.pulsation_periodicity_window`,
  `Papers.arxiv_2511_12872.pulsation_same_arc_card`
- `Papers.arxiv_2511_12872.c4_c5_pulsation_witness`,
  `Papers.arxiv_2511_12872.k6_c15_same_arc_witness`

## Source correspondence

Corresponds to Section 4 and Section 5 of `main.tex`
(`arXiv:2511.12872v2`): `\label{lem: eigenpair of U}` (`main.tex:485-503`) and
`\label{lem: overlap}` (`main.tex:515-538`) in `exists_bridgeEvolution_perturbed_eigenpairs`;
`\label{thm: prob}` (`main.tex:213-224`) in `pulsation_findingProb_asymptotics`;
`\label{thm: periodicity}` (`main.tex:232-243`) in `pulsation_periodicity_window`;
`\label{cor: same}` (`main.tex:246-254`) and Figure 3 (`K₆ ⋈ C₁₅`) in `pulsation_same_arc_card`
and `k6_c15_same_arc_witness`.

## Formalization Notes

1. In Section 5, constants are not `1`-eigenvectors of `U(ε)` for
   `ε ≠ 1`, the unit `1`-eigenvector carries `√(w_ε(a))` (overlap `√(2 / (4 + 2 ε))` on `K₂ ⋈ K₂`),
   and the unweighted piecewise lifted vector omits `e_*` (squared norm `< 1` for `θ < π / 3`).
   Also, `f = f₀ + O(ε)` divided by `sin θ = Θ(√ε)` yields sharp `O(√ε)` entrywise error on
   `H₁.Dart ⊕ H₂.Dart` (e.g. `φ₊(1→0).re = 0` on `K₂ ⋈ K₂` vs. real part `∼ -√ε / 4`), while
   dart-reversal cancellation preserves `O(ε)` accuracy in `\label{lem: overlap}` and
   `\label{thm: prob}`.
2. In `\label{thm: periodicity}`, the discrete maximizer `τ(ε)` is localized within `O(1)` of
   `asympPeakTime` on `[0, ⌊3π / (2 θ)⌋]` rather than literally equalling `asympPeakTime`.
-/

@[expose] public section

open Finset Matrix Complex

namespace Papers.arxiv_2511_12872

/-! ### Private Algebraic, Graph, and Trigonometric Helpers -/

section Helpers

private lemma card_dart_pos_of_connected {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    (0 : ℝ) < Fintype.card H.Dart := by
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
    (H.card_neighborFinset_eq_degree v₀ ▸ hconn.degree_pos_of_two_le_card h2 v₀)
  exact_mod_cast Fintype.card_pos_iff.mpr
    ⟨(⟨(v₀, w₀), (H.mem_neighborFinset v₀ w₀).mp hw₀⟩ : H.Dart)⟩

private lemma card_dart_ge_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    (1 : ℝ) ≤ Fintype.card H.Dart :=
  mod_cast Nat.succ_le_of_lt (mod_cast card_dart_pos_of_connected H hconn h2)

private lemma sum_degrees_eq_card_dart_nat {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : (∑ u : V, H.degree u) = Fintype.card H.Dart := by
  classical
  have hreal : (∑ u : V, (H.degree u : ℝ)) = (Fintype.card H.Dart : ℝ) := by
    have hd (u : V) : (∑ d : H.Dart, if d.fst = u then (1 : ℝ) else 0) = H.degree u := by
      simpa using H.weightedMeasure_one u
    simp_rw [← hd]; rw [Finset.sum_comm]; simp
  exact_mod_cast hreal

private lemma trace_bridgeSymWalkMatrix_eq_zero {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (ξ₁ : V₁) (ξ₂ : V₂) (ε : ℝ) :
    Matrix.trace (bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε) = 0 := by
  rw [Matrix.trace]; refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Matrix.diag_apply, bridgeSymWalkMatrix_apply, SimpleGraph.weightedSymWalkMatrix_apply]
  exact Finset.sum_eq_zero fun a _ ↦ by
    simp [show ¬(a.fst = x ∧ a.snd = x) from fun ⟨h1, h2⟩ ↦ a.adj.ne (h1.trans h2.symm)]

private lemma sub_eq_sq_sub_sq_div {a b : ℝ} (hab : a + b ≠ 0) :
    a - b = (a ^ 2 - b ^ 2) / (a + b) := by rw [eq_div_iff hab]; ring

private lemma theta_pert_bounds {r C_lam ε θ : ℝ} (hr : 0 < r) (hC : 0 ≤ C_lam)
    (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hlo : r / 2 * ε ≤ 1 - Real.cos θ) (hhi : 1 - Real.cos θ ≤ 3 * r / 2 * ε)
    (hcos : |Real.cos θ - (1 - r * ε)| ≤ C_lam * ε ^ 2) :
    Real.sqrt r * Real.sqrt ε ≤ θ ∧ θ ≤ Real.pi * Real.sqrt r * Real.sqrt ε ∧
      |θ - Real.sqrt (2 * r * ε)| ≤
        ((Real.pi ^ 4 * r ^ 2 / 12 + 2 * C_lam) / Real.sqrt (2 * r)) * ε * Real.sqrt ε ∧
      |Real.pi / θ - Real.pi / Real.sqrt (2 * r * ε)| ≤
        (Real.pi * ((Real.pi ^ 4 * r ^ 2 / 12 + 2 * C_lam) / (r * Real.sqrt (2 * r)))) *
          Real.sqrt ε ∧
      Real.sqrt (r / 2) * Real.sqrt ε ≤ Real.sin θ ∧
      |Real.sqrt ε / (Real.sqrt 2 * Real.sin θ) - 1 / (2 * Real.sqrt r)| ≤
        ((2 * C_lam + (3 * r / 2) ^ 2) / (2 * r * Real.sqrt r)) * ε := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hθ_lo : Real.sqrt r * Real.sqrt ε ≤ θ := by
    rw [← Real.sqrt_mul hr.le, ← Real.sqrt_sq hθ0.le]
    exact Real.sqrt_le_sqrt (by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)])
  have hθ_hi : θ ≤ Real.pi * Real.sqrt r * Real.sqrt ε := by
    have h1 := Real.cos_le_one_sub_mul_cos_sq (x := θ) (by rw [abs_of_pos hθ0]; linarith)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 / Real.pi ^ 2) * θ ^ 2 ≤ 3 * r / 2 * ε)
      (by positivity : 0 ≤ Real.pi ^ 2 / 2)
    field_simp [(sq_pos_of_pos Real.pi_pos).ne'] at h2
    rw [← Real.sqrt_sq hθ0.le, ← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * _ * _)]
    refine Real.sqrt_le_sqrt ?_; rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hε.le]
    nlinarith [show 0 ≤ Real.pi ^ 2 * r * ε by positivity]
  have h1m_err : |(1 - Real.cos θ) - r * ε| ≤ C_lam * ε ^ 2 := by
    rwa [show (1 - Real.cos θ) - r * ε = -(Real.cos θ - (1 - r * ε)) by ring, abs_neg]
  have hθ2_diff : |θ ^ 2 - 2 * r * ε| ≤ (Real.pi ^ 4 * r ^ 2 / 12 + 2 * C_lam) * ε ^ 2 := by
    have hhalf_sq := pow_le_pow_left₀ (by have := Real.pi_lt_four; nlinarith [sq_nonneg (θ / 2)])
      (Real.sin_ge_sub_cube (show 0 ≤ θ / 2 by linarith)) 2
    have hc := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hc
    have h1m_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have h1m_lo_poly : θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ := by
      have hpow6 : 0 ≤ θ ^ 6 / 1152 := by positivity
      linarith [show 2 * (θ / 2 - (θ / 2) ^ 3 / 6) ^ 2 =
        θ ^ 2 / 2 - θ ^ 4 / 24 + θ ^ 6 / 1152 by ring]
    have hθ_4 : θ ^ 4 ≤ Real.pi ^ 4 * r ^ 2 * ε ^ 2 :=
      (pow_le_pow_left₀ hθ0.le hθ_hi 4).trans_eq (by
        rw [mul_pow, mul_pow, show (Real.sqrt r) ^ 4 = (Real.sqrt r ^ 2) ^ 2 by ring,
          show (Real.sqrt ε) ^ 4 = (Real.sqrt ε ^ 2) ^ 2 by ring,
          Real.sq_sqrt hr.le, Real.sq_sqrt hε.le])
    have h1 : |θ ^ 2 / 2 - (1 - Real.cos θ)| ≤ θ ^ 4 / 24 := by
      have := Real.one_sub_sq_div_two_le_cos (x := θ); rw [abs_of_nonneg (by linarith)]; linarith
    rw [show θ ^ 2 - 2 * r * ε = 2 * ((θ ^ 2 / 2 - (1 - Real.cos θ)) +
        ((1 - Real.cos θ) - r * ε)) by ring, abs_mul, abs_two]
    linarith [(abs_add_le _ _).trans (add_le_add h1 h1m_err)]
  have h2rε_pos : 0 < Real.sqrt (2 * r * ε) := Real.sqrt_pos.mpr (by positivity)
  have hrt : Real.sqrt (2 * r * ε) = Real.sqrt 2 * Real.sqrt r * Real.sqrt ε := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
  have hθ_diff : |θ - Real.sqrt (2 * r * ε)| ≤
      ((Real.pi ^ 4 * r ^ 2 / 12 + 2 * C_lam) / Real.sqrt (2 * r)) * ε * Real.sqrt ε := by
    rw [sub_eq_sq_sub_sq_div (by positivity), Real.sq_sqrt (by positivity), abs_div,
      abs_of_pos (by positivity : 0 < θ + Real.sqrt (2 * r * ε))]
    refine (div_le_div₀ (by positivity) hθ2_diff h2rε_pos (by linarith)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),
      show ε ^ 2 = ε * (Real.sqrt ε * Real.sqrt ε) by rw [Real.mul_self_sqrt hε.le]; ring]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * r)).ne', (Real.sqrt_pos.mpr hε).ne']
  have hpi_diff : |Real.pi / θ - Real.pi / Real.sqrt (2 * r * ε)| ≤
      (Real.pi * ((Real.pi ^ 4 * r ^ 2 / 12 + 2 * C_lam) / (r * Real.sqrt (2 * r)))) *
        Real.sqrt ε := by
    rw [show Real.pi / θ - Real.pi / Real.sqrt (2 * r * ε) = Real.pi *
          (Real.sqrt (2 * r * ε) - θ) / (θ * Real.sqrt (2 * r * ε)) by
        field_simp [hθ0.ne', h2rε_pos.ne'], abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (mul_pos hθ0 h2rε_pos), abs_sub_comm]
    have hden_lo : r * ε ≤ θ * Real.sqrt (2 * r * ε) := by
      have hle : Real.sqrt r * Real.sqrt ε ≤ Real.sqrt (2 * r * ε) := by
        rw [← Real.sqrt_mul hr.le]; exact Real.sqrt_le_sqrt (by linarith)
      calc r * ε = (Real.sqrt r * Real.sqrt ε) * (Real.sqrt r * Real.sqrt ε) := by
            rw [mul_mul_mul_comm, Real.mul_self_sqrt hr.le, Real.mul_self_sqrt hε.le]
        _ ≤ θ * Real.sqrt (2 * r * ε) := mul_le_mul hθ_lo hle (by positivity) hθ0.le
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hθ_diff Real.pi_pos.le)
      (by positivity) hden_lo).trans_eq
      (by field_simp [hr.ne', hε.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * r)).ne'])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsin_sq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (2 - (1 - Real.cos θ)) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsin_lo : Real.sqrt (r / 2) * Real.sqrt ε ≤ Real.sin θ := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ r / 2), ← Real.sqrt_sq hsin_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsin2_diff : |Real.sin θ ^ 2 - 2 * r * ε| ≤ (2 * C_lam + (3 * r / 2) ^ 2) * ε ^ 2 := by
    rw [show Real.sin θ ^ 2 - 2 * r * ε =
      2 * ((1 - Real.cos θ) - r * ε) - (1 - Real.cos θ) ^ 2 by rw [hsin_sq]; ring]
    have h2 : |(1 - Real.cos θ) ^ 2| ≤ (3 * r / 2) ^ 2 * ε ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), show (3 * r / 2) ^ 2 * ε ^ 2 = (3 * r / 2 * ε) ^ 2 by ring]
      exact pow_le_pow_left₀ (by linarith [Real.cos_le_one θ]) hhi 2
    have htri := abs_sub (2 * ((1 - Real.cos θ) - r * ε)) ((1 - Real.cos θ) ^ 2)
    rw [abs_mul, abs_two] at htri; linarith
  have hinv_sin : |Real.sqrt ε / (Real.sqrt 2 * Real.sin θ) - 1 / (2 * Real.sqrt r)| ≤
      ((2 * C_lam + (3 * r / 2) ^ 2) / (2 * r * Real.sqrt r)) * ε := by
    have h1 : 1 / (2 * Real.sqrt r) = Real.sqrt ε / (Real.sqrt 2 * Real.sqrt (2 * r * ε)) := by
      rw [hrt, ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
      field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hε).ne']
    rw [show Real.sqrt ε / (Real.sqrt 2 * Real.sin θ) - 1 / (2 * Real.sqrt r) =
        Real.sqrt ε * (Real.sqrt (2 * r * ε) - Real.sin θ) /
          (Real.sqrt 2 * Real.sin θ * Real.sqrt (2 * r * ε)) by
      rw [h1]; field_simp [(Real.sqrt_pos.mpr two_pos).ne', hsin_pos.ne', h2rε_pos.ne'],
      sub_eq_sq_sub_sq_div (by positivity), Real.sq_sqrt (by positivity), abs_div, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg ε), abs_div,
      abs_of_pos (by positivity : 0 < Real.sqrt (2 * r * ε) + Real.sin θ),
      abs_of_pos (by positivity : 0 < Real.sqrt 2 * Real.sin θ * Real.sqrt (2 * r * ε)),
      abs_sub_comm]
    have hden2 : Real.sqrt 2 * r * ε ≤ Real.sqrt 2 * Real.sin θ * Real.sqrt (2 * r * ε) := by
      have hrt' : Real.sqrt 2 * (Real.sqrt (r / 2) * Real.sqrt ε) * Real.sqrt (2 * r * ε) =
          Real.sqrt 2 * r * ε := by
        rw [Real.sqrt_div hr.le, hrt]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
        rw [Real.sq_sqrt hr.le, Real.sq_sqrt hε.le]
      exact hrt' ▸ by gcongr
    have hcomb := div_le_div₀ (by positivity) hsin2_diff h2rε_pos
      (show Real.sqrt (2 * r * ε) ≤ Real.sqrt (2 * r * ε) + Real.sin θ by linarith)
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg ε))
      (by positivity : 0 < Real.sqrt 2 * r * ε) hden2).trans_eq ?_
    rw [hrt]; field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hr).ne',
      (Real.sqrt_pos.mpr hε).ne', hr.ne', hε.ne']; rw [Real.sq_sqrt zero_le_two]
  exact ⟨hθ_lo, hθ_hi, hθ_diff, hpi_diff, hsin_lo, hinv_sin⟩

private lemma unperturbedDiffMode_side_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    (∀ u : V₁, unperturbedDiffMode H₁ H₂ (.inl u) = -(Fintype.card H₂.Dart : ℝ) /
      Real.sqrt ((Fintype.card H₁.Dart : ℝ) * (Fintype.card H₂.Dart : ℝ) *
        ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))) ∧
    (∀ w : V₂, unperturbedDiffMode H₁ H₂ (.inr w) = (Fintype.card H₁.Dart : ℝ) /
      Real.sqrt ((Fintype.card H₁.Dart : ℝ) * (Fintype.card H₂.Dart : ℝ) *
        ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))) ∧
    (∀ ξ₁ ξ₂, unperturbedDiffMode H₁ H₂ (.inr ξ₂) - unperturbedDiffMode H₁ H₂ (.inl ξ₁) =
      Real.sqrt (1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ))) ∧
    (∀ x, |unperturbedDiffMode H₁ H₂ x| ≤ 1) := by
  have ha₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  have h1 := card_dart_ge_one H₁ hconn₁ h2₁; have h2 := card_dart_ge_one H₂ hconn₂ h2₂
  set a₁ : ℝ := (Fintype.card H₁.Dart : ℝ); set a₂ : ℝ := (Fintype.card H₂.Dart : ℝ)
  have hpos_sum : 0 < a₁ + a₂ := by positivity
  have hinl (u : V₁) : unperturbedDiffMode H₁ H₂ (.inl u) =
      -a₂ / Real.sqrt (a₁ * a₂ * (a₁ + a₂)) := by
    rw [unperturbedDiffMode_inl]
    change -(Real.sqrt (a₂ / (a₁ * (a₁ + a₂)))) = -a₂ / Real.sqrt (a₁ * a₂ * (a₁ + a₂))
    rw [Real.sqrt_div ha₂.le, Real.sqrt_mul ha₁.le, Real.sqrt_mul (mul_pos ha₁ ha₂).le,
      Real.sqrt_mul ha₁.le]
    field_simp [(Real.sqrt_pos.mpr ha₁).ne', (Real.sqrt_pos.mpr ha₂).ne',
      (Real.sqrt_pos.mpr hpos_sum).ne']; rw [Real.sq_sqrt ha₂.le]
  have hinr (w : V₂) : unperturbedDiffMode H₁ H₂ (.inr w) =
      a₁ / Real.sqrt (a₁ * a₂ * (a₁ + a₂)) := by
    rw [unperturbedDiffMode_inr]
    change Real.sqrt (a₁ / (a₂ * (a₁ + a₂))) = a₁ / Real.sqrt (a₁ * a₂ * (a₁ + a₂))
    rw [Real.sqrt_div ha₁.le, Real.sqrt_mul ha₂.le, Real.sqrt_mul (mul_pos ha₁ ha₂).le,
      Real.sqrt_mul ha₁.le]
    field_simp [(Real.sqrt_pos.mpr ha₁).ne', (Real.sqrt_pos.mpr ha₂).ne',
      (Real.sqrt_pos.mpr hpos_sum).ne']; rw [Real.sq_sqrt ha₁.le]
  refine ⟨hinl, hinr, fun ξ₁ ξ₂ ↦ ?_, fun x ↦ ?_⟩
  · rw [hinr ξ₂, hinl ξ₁]
    have hnn : 0 ≤ a₁ / Real.sqrt (a₁ * a₂ * (a₁ + a₂)) -
        (-a₂) / Real.sqrt (a₁ * a₂ * (a₁ + a₂)) := by rw [neg_div, sub_neg_eq_add]; positivity
    rw [← Real.sqrt_sq hnn, neg_div, sub_neg_eq_add, ← add_div, div_pow,
      Real.sq_sqrt (by positivity)]
    congr 1; field_simp [ha₁.ne', ha₂.ne', hpos_sum.ne']; ring
  · rcases x with u | w
    · rw [unperturbedDiffMode_inl, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr
        (le_trans (by linarith) (mul_le_mul_of_nonneg_right h1 (by positivity))))
    · rw [unperturbedDiffMode_inr, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr
        (le_trans (by linarith) (mul_le_mul_of_nonneg_right h2 (by positivity))))

private lemma bridgeEvolution_spectral_max {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (ξ₁ : V₁) (ξ₂ : V₂) {γ ε θ : ℝ}
    (hε : 0 < ε) (hgap_ge : -1 ≤ 1 - γ / 2) (hlam_rng : 1 - γ / 2 < Real.cos θ ∧ Real.cos θ < 1)
    (hspec : ∀ μ : ℝ, (∃ v : V₁ ⊕ V₂ → ℝ, v ≠ 0 ∧
      bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ v = μ • v) →
      (-1 ≤ μ ∧ μ ≤ 1) ∧ (μ ≠ 1 → μ ≠ Real.cos θ → μ ≤ 1 - γ / 2))
    {μ : ℂ} {ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ} (hψ : ψ ≠ 0)
    (heig : bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = μ • ψ) (hμ1 : μ ≠ 1) :
    μ.re ≤ Real.cos θ ∧ (μ ≠ Complex.exp (Complex.I * θ) →
      μ ≠ Complex.exp (-Complex.I * θ) → μ.re ≤ 1 - γ / 2) := by
  obtain ⟨hnorm, hcase⟩ := bridgeEvolution_eigenvalue_spec H₁ H₂ ξ₁ ξ₂ hε.le hψ heig
  have hnormSq : μ.re ^ 2 + μ.im ^ 2 = 1 := by
    have h1 : Complex.normSq μ = 1 := by
      have := congrArg (· ^ 2) hnorm
      rwa [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), one_pow] at this
    simpa [Complex.normSq_apply, sq] using h1
  rcases hcase with (rfl | rfl) | ⟨g, hg_ne, hgeig⟩
  · exact absurd rfl hμ1
  · exact ⟨by simp [Real.neg_one_le_cos θ], fun _ _ ↦ by simpa using hgap_ge⟩
  · obtain ⟨_, hgap_μ⟩ := hspec μ.re ⟨g, hg_ne, by simpa [bridgeSymWalkMatrix_def] using hgeig⟩
    have hre_ne1 : μ.re ≠ 1 := fun h1 ↦ hμ1 <| Complex.ext h1 (by
      have him : μ.im = 0 := by rw [h1] at hnormSq; nlinarith
      simpa using him)
    by_cases hre_eq : μ.re = Real.cos θ
    · refine ⟨hre_eq.le, fun hne_p hne_m ↦ ?_⟩
      have hsc := Real.sin_sq_add_cos_sq θ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hre_eq] at hnormSq; linarith :
          μ.im ^ 2 = Real.sin θ ^ 2) with him | him
      · exact False.elim (hne_p <| by
          rw [mul_comm Complex.I, Complex.exp_mul_I]
          exact Complex.ext (by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, hre_eq])
            (by simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, him]))
      · exact False.elim (hne_m <| by
          rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I]
          exact Complex.ext (by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, hre_eq])
            (by simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, him]))
    · exact ⟨(hgap_μ hre_ne1 hre_eq).trans hlam_rng.1.le, fun _ _ ↦ hgap_μ hre_ne1 hre_eq⟩

private lemma perturbed_walk_theta_setup {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (ξ₁ : V₁) (ξ₂ : V₂)
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    let r : ℝ := 1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ)
    ∃ γ > 0, ∃ ε₀ > 0, ∃ C_w > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ε ≤ 1 ∧ ∃ θ : ℝ, ∃ f : V₁ ⊕ V₂ → ℝ, (0 < θ ∧ θ < Real.pi / 2) ∧
        (r / 2 * ε ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ 3 * r / 2 * ε) ∧
        bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = Real.cos θ • f ∧
        (∑ x, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x ^ 2 = 1) ∧
        |Real.cos θ - (1 - r * ε)| ≤ C_w * ε ^ 2 ∧
        (∀ x, |f x - unperturbedDiffMode H₁ H₂ x| ≤ C_w * ε) ∧
        (∀ (μ : ℂ) (ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ),
          ψ ≠ 0 → bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = μ • ψ → μ ≠ 1 →
          μ.re ≤ Real.cos θ ∧
            (μ ≠ Complex.exp (Complex.I * (θ : ℂ)) →
              μ ≠ Complex.exp (-Complex.I * (θ : ℂ)) → μ.re ≤ 1 - γ / 2)) := by
  intro r
  obtain ⟨γ, hγ, ε₀', hε₀', C_w, hCw, hwit⟩ :=
    exists_perturbed_walk_eigenpair H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
  have ha₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  have hr : 0 < r := by positivity
  set ε₀ : ℝ := min ε₀' (min 1 (min (r / (2 * (C_w + 1))) (1 / (2 * (r + C_w + 1)))))
  have hε₀_pos : 0 < ε₀ := lt_min hε₀' (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have hlam_pos_of {ε lam : ℝ} (hε : 0 < ε) (hε_lt : ε < ε₀)
      (hlam : |lam - (1 - r * ε)| ≤ C_w * ε ^ 2) : 0 < lam := by
    have hε1 : ε ≤ 1 := hε_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (r + C_w + 1))).mp
      (hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h2 : C_w * ε ^ 2 ≤ C_w * ε := mul_le_mul_of_nonneg_left (by nlinarith) hCw.le
    linarith [(abs_le.mp hlam).1]
  have hgap_ge : -1 ≤ 1 - γ / 2 := by
    obtain ⟨lam, _, _, _, _, _, hlam_ap, _, hspec⟩ :=
      hwit (ε₀ / 2) (by positivity) ((half_lt_self hε₀_pos).trans_le (min_le_left _ _))
    have hlam0 := hlam_pos_of (by positivity) (half_lt_self hε₀_pos) hlam_ap
    let hW := isHermitian_bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ (ε₀ / 2)
    have htr : ∑ x : V₁ ⊕ V₂, hW.eigenvalues x = 0 := by
      have h := hW.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, trace_bridgeSymWalkMatrix_eq_zero] at h; exact h.symm
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V₁ ⊕ V₂, hW.eigenvalues x₀ ≤ 0 := by
      by_contra h; push Not at h
      linarith [Finset.sum_pos (fun x _ ↦ h x) ⟨.inl ξ₁, Finset.mem_univ _⟩]
    have hv_ne : (⇑(hW.eigenvectorBasis x₀) : V₁ ⊕ V₂ → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hW.eigenvectorBasis.orthonormal.ne_zero x₀)
    obtain ⟨⟨hge, _⟩, hle⟩ := hspec (hW.eigenvalues x₀) ⟨_, hv_ne, hW.mulVec_eigenvectorBasis x₀⟩
    exact hge.trans (hle (by linarith) (by linarith))
  refine ⟨γ, hγ, ε₀, hε₀_pos, C_w, hCw, fun ε hε hε_lt ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCw_ε : C_w * ε ≤ r / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (C_w + 1))).mp
      (hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    nlinarith
  obtain ⟨lam, f, hWf, hnorm, _, hlam_rng, hlam_approx, hf_diff, hspec⟩ :=
    hwit ε hε (hε_lt.trans_le (min_le_left _ _))
  have hlam_pos := hlam_pos_of hε hε_lt hlam_approx
  set θ : ℝ := Real.arccos lam
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hlam_rng.2
  have hθ1 : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hlam_pos
  have hcos_eq : Real.cos θ = lam := Real.cos_arccos (by linarith) (by linarith)
  rw [← hcos_eq] at hWf hlam_rng hlam_approx hspec
  refine ⟨hε1, θ, f, ⟨hθ0, hθ1⟩,
    ⟨by nlinarith [(abs_le.mp hlam_approx).2], by nlinarith [(abs_le.mp hlam_approx).1]⟩,
    hWf, hnorm, hlam_approx, hf_diff, fun μ ψ hψ heig hμ1 ↦
      bridgeEvolution_spectral_max H₁ H₂ ξ₁ ξ₂ hε hgap_ge hlam_rng hspec hψ heig hμ1⟩

end Helpers

/-! ### 1. Section 5 Perturbed Eigenpairs, Asymptotics, and Overlaps -/

section PerturbedEigenpairs

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

omit [DecidableEq V₁] [DecidableEq V₂] in
private lemma liftedEvolutionVec_sub_target_of_unitWeight {r C_f ε θ s c₀ : ℝ}
    (hr : 0 < r) (hC_f : 0 ≤ C_f) (hε : 0 < ε) (hsin_pos : 0 < Real.sin θ)
    (hsin_lo : Real.sqrt (r / 2) * Real.sqrt ε ≤ Real.sin θ) {f : V₁ ⊕ V₂ → ℝ}
    (hdiff : ∀ x, |f x - unperturbedDiffMode H₁ H₂ x| ≤ C_f * ε)
    (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) (hw : bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a = 1)
    (hf0_fst : unperturbedDiffMode H₁ H₂ a.fst = c₀)
    (hf0_snd : unperturbedDiffMode H₁ H₂ a.snd = c₀) :
    ‖liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f a -
        (1 - Complex.exp ((s : ℂ) * Complex.I * θ)) * (c₀ : ℂ) /
          ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ)‖ ≤ (2 * C_f / Real.sqrt r) * Real.sqrt ε := by
  have hden_pos : 0 < Real.sqrt 2 * Real.sin θ := mul_pos (Real.sqrt_pos.mpr two_pos) hsin_pos
  have hden_ge : Real.sqrt r * Real.sqrt ε ≤ Real.sqrt 2 * Real.sin θ :=
    calc Real.sqrt r * Real.sqrt ε = Real.sqrt 2 * (Real.sqrt (r / 2) * Real.sqrt ε) := by
          rw [Real.sqrt_div hr.le]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
      _ ≤ _ := by gcongr
  have hexp_norm : ‖Complex.exp ((s : ℂ) * Complex.I * θ)‖ = 1 := by
    rw [show (s : ℂ) * Complex.I * θ = ((s * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (s * θ)
  rw [liftedEvolutionVec_apply, hw, Real.sqrt_one, Complex.ofReal_one, one_mul]
  let f₀ := unperturbedDiffMode H₁ H₂
  have hdiff_eq :
      ((f a.snd : ℂ) - Complex.exp ((s : ℂ) * Complex.I * θ) * (f a.fst : ℂ)) /
          ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) -
        (1 - Complex.exp ((s : ℂ) * Complex.I * θ)) * (c₀ : ℂ) /
          ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) =
        (((f a.snd - f₀ a.snd : ℝ) : ℂ) - Complex.exp ((s : ℂ) * Complex.I * θ) *
          ((f a.fst - f₀ a.fst : ℝ) : ℂ)) / ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) := by
    dsimp [f₀]; push_cast [hf0_fst, hf0_snd]; ring
  rw [hdiff_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hnum : ‖((f a.snd - f₀ a.snd : ℝ) : ℂ) -
      Complex.exp ((s : ℂ) * Complex.I * θ) * ((f a.fst - f₀ a.fst : ℝ) : ℂ)‖ ≤ 2 * C_f * ε := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hexp_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]; linarith [hdiff a.snd, hdiff a.fst]
  calc _ ≤ (2 * C_f * ε) / (Real.sqrt r * Real.sqrt ε) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_ge
    _ = (2 * C_f * (Real.sqrt ε * Real.sqrt ε)) / (Real.sqrt r * Real.sqrt ε) := by
        rw [Real.mul_self_sqrt hε.le]
    _ = _ := by field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hε).ne']

omit [DecidableEq V₁] [DecidableEq V₂] in
private lemma liftedEvolutionVec_bridge_sub_le
    {r C_f C_sin ε θ s : ℝ} (hr : 0 < r) (hC_f : 0 ≤ C_f) (hC_sin : 0 ≤ C_sin)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ0 : 0 < θ) (hθ_hi : θ ≤ Real.pi * Real.sqrt r * Real.sqrt ε)
    (hsin_pos : 0 < Real.sin θ) (hsin_lo : Real.sqrt (r / 2) * Real.sqrt ε ≤ Real.sin θ)
    (hinv_sin : |Real.sqrt ε / (Real.sqrt 2 * Real.sin θ) - 1 / (2 * Real.sqrt r)| ≤ C_sin * ε)
    (hs : s ^ 2 = 1) {f : V₁ ⊕ V₂ → ℝ}
    (hdiff : ∀ x, |f x - unperturbedDiffMode H₁ H₂ x| ≤ C_f * ε) (hf_bd : ∀ x, |f x| ≤ 1 + C_f)
    (hjump : unperturbedDiffMode H₁ H₂ (.inr ξ₂) - unperturbedDiffMode H₁ H₂ (.inl ξ₁) =
      Real.sqrt r) (b : Bool) :
    ‖liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))) -
        (if b then (1 / 2 : ℂ) else -1 / 2)‖ ≤
      (C_sin * Real.sqrt r + (2 * C_f + Real.pi * Real.sqrt r * (1 + C_f)) / Real.sqrt r) *
        Real.sqrt ε := by
  let q : ℝ := Real.sqrt ε / (Real.sqrt 2 * Real.sin θ)
  let x₀ : V₁ ⊕ V₂ := if b then .inl ξ₁ else .inr ξ₂
  let y₀ : V₁ ⊕ V₂ := if b then .inr ξ₂ else .inl ξ₁
  have h1m_exp : ‖1 - Complex.exp ((s : ℂ) * Complex.I * θ)‖ ≤
      Real.pi * Real.sqrt r * Real.sqrt ε := by
    have h2 : ‖s * θ‖ = θ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ0]
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
    rw [norm_sub_rev,
      show (s : ℂ) * Complex.I * θ = Complex.I * ((s * θ : ℝ) : ℂ) by push_cast; ring]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [h2]; exact hθ_hi)
  have hq_inv : q ≤ 1 / Real.sqrt r := by
    have hden_ge : Real.sqrt r * Real.sqrt ε ≤ Real.sqrt 2 * Real.sin θ :=
      calc Real.sqrt r * Real.sqrt ε = Real.sqrt 2 * (Real.sqrt (r / 2) * Real.sqrt ε) := by
            rw [Real.sqrt_div hr.le]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
        _ ≤ _ := by gcongr
    calc q ≤ Real.sqrt ε / (Real.sqrt r * Real.sqrt ε) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_ge
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hε).ne']
  have hsqrt_le : ε ≤ Real.sqrt ε :=
    (Real.sqrt_sq hε.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hj0 : unperturbedDiffMode H₁ H₂ y₀ - unperturbedDiffMode H₁ H₂ x₀ =
      if b then Real.sqrt r else -Real.sqrt r := by
    cases b <;> simp only [x₀, y₀, ↓reduceIte, Bool.false_eq_true] <;> [rw [← hjump]; exact hjump]
    ring
  have htgt_eq : (if b then (1 / 2 : ℂ) else -1 / 2) =
      (((1 / (2 * Real.sqrt r)) * (if b then Real.sqrt r else -Real.sqrt r) : ℝ) : ℂ) := by
    cases b <;> simp <;> field_simp [(Real.sqrt_pos.mpr hr).ne']
  have hsplit :
      liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))) -
          (if b then (1 / 2 : ℂ) else -1 / 2) =
        (((q - 1 / (2 * Real.sqrt r)) * (if b then Real.sqrt r else -Real.sqrt r) : ℝ) : ℂ) +
          (q : ℂ) * (((f y₀ - unperturbedDiffMode H₁ H₂ y₀) -
              (f x₀ - unperturbedDiffMode H₁ H₂ x₀) : ℝ) +
            (1 - Complex.exp ((s : ℂ) * Complex.I * θ)) * (f x₀ : ℂ)) := by
    have hfst : ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))).fst = x₀ := by cases b <;> rfl
    have hsnd : ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))).snd = y₀ := by cases b <;> rfl
    rw [liftedEvolutionVec_apply, bridgeWeight_symm_inr_inr, hfst, hsnd, htgt_eq]
    have hjc : ((if b then Real.sqrt r else -Real.sqrt r : ℝ) : ℂ) =
        (unperturbedDiffMode H₁ H₂ y₀ : ℂ) - (unperturbedDiffMode H₁ H₂ x₀ : ℂ) := by
      rw [← Complex.ofReal_sub]; exact_mod_cast hj0.symm
    change (Real.sqrt ε : ℂ) * _ / _ - _ = _; push_cast [q]; rw [hjc]; ring
  have ht1 : ‖(((q - 1 / (2 * Real.sqrt r)) *
      (if b then Real.sqrt r else -Real.sqrt r) : ℝ) : ℂ)‖ ≤ C_sin * Real.sqrt r * Real.sqrt ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      show |if b then Real.sqrt r else -Real.sqrt r| = Real.sqrt r by
        cases b <;> simp [abs_of_nonneg (Real.sqrt_nonneg r)]]
    exact (mul_le_mul_of_nonneg_right (hinv_sin.trans (mul_le_mul_of_nonneg_left hsqrt_le hC_sin))
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  have ht2 : ‖(q : ℂ) * (((f y₀ - unperturbedDiffMode H₁ H₂ y₀) -
        (f x₀ - unperturbedDiffMode H₁ H₂ x₀) : ℝ) +
        (1 - Complex.exp ((s : ℂ) * Complex.I * θ)) * (f x₀ : ℂ))‖ ≤
      ((2 * C_f + Real.pi * Real.sqrt r * (1 + C_f)) / Real.sqrt r) * Real.sqrt ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ q)]
    have h1 : ‖(((f y₀ - unperturbedDiffMode H₁ H₂ y₀) -
        (f x₀ - unperturbedDiffMode H₁ H₂ x₀) : ℝ) : ℂ)‖ ≤ 2 * C_f * Real.sqrt ε := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by
        calc _ ≤ 2 * C_f * ε := by linarith [hdiff y₀, hdiff x₀]
          _ ≤ _ := by gcongr)
    have h2 : ‖(1 - Complex.exp ((s : ℂ) * Complex.I * θ)) * (f x₀ : ℂ)‖ ≤
        Real.pi * Real.sqrt r * (1 + C_f) * Real.sqrt ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul h1m_exp (hf_bd x₀) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    calc q * _ ≤ (1 / Real.sqrt r) * (2 * C_f * Real.sqrt ε +
          Real.pi * Real.sqrt r * (1 + C_f) * Real.sqrt ε) :=
        mul_le_mul hq_inv ((norm_add_le _ _).trans (add_le_add h1 h2))
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hsplit]; exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

private lemma inv_sqrt_add_eps_sub_le {a₁ a₂ ε : ℝ} (hM : 0 < a₁ + a₂) (hε : 0 < ε) :
    |1 / Real.sqrt (a₁ + a₂ + 2 * ε) - 1 / Real.sqrt (a₁ + a₂)| ≤
      (1 / (a₁ + a₂) ^ (3 / 2 : ℝ)) * ε := by
  have hs_le := Real.sqrt_le_sqrt (by linarith : a₁ + a₂ ≤ a₁ + a₂ + 2 * ε)
  have hsum_pos : 0 < Real.sqrt (a₁ + a₂) + Real.sqrt (a₁ + a₂ + 2 * ε) := by positivity
  have hid : 1 / Real.sqrt (a₁ + a₂ + 2 * ε) - 1 / Real.sqrt (a₁ + a₂) =
      -(2 * ε) / (Real.sqrt (a₁ + a₂ + 2 * ε) * Real.sqrt (a₁ + a₂) *
        (Real.sqrt (a₁ + a₂) + Real.sqrt (a₁ + a₂ + 2 * ε))) := by
    have hsq : Real.sqrt (a₁ + a₂) ^ 2 - Real.sqrt (a₁ + a₂ + 2 * ε) ^ 2 = -(2 * ε) := by
      rw [Real.sq_sqrt hM.le, Real.sq_sqrt (by positivity)]; ring
    field_simp [(by positivity : Real.sqrt (a₁ + a₂ + 2 * ε) ≠ 0),
      (by positivity : Real.sqrt (a₁ + a₂) ≠ 0), hsum_pos.ne']; nlinarith [hsq]
  have hrpow : (a₁ + a₂) ^ (3 / 2 : ℝ) = (a₁ + a₂) * Real.sqrt (a₁ + a₂) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hM, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hden_ge : 2 * (a₁ + a₂) ^ (3 / 2 : ℝ) ≤ Real.sqrt (a₁ + a₂ + 2 * ε) *
      Real.sqrt (a₁ + a₂) * (Real.sqrt (a₁ + a₂) + Real.sqrt (a₁ + a₂ + 2 * ε)) := by
    have h1 : a₁ + a₂ ≤ Real.sqrt (a₁ + a₂ + 2 * ε) * Real.sqrt (a₁ + a₂) := by
      calc a₁ + a₂ = Real.sqrt (a₁ + a₂) * Real.sqrt (a₁ + a₂) := (Real.mul_self_sqrt hM.le).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hs_le (Real.sqrt_nonneg _)
    rw [hrpow]; calc 2 * ((a₁ + a₂) * Real.sqrt (a₁ + a₂))
        = (a₁ + a₂) * (2 * Real.sqrt (a₁ + a₂)) := by ring
      _ ≤ _ := mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  rw [hid, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * ε), abs_of_pos (by positivity)]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq (by ring)

/-- For connected finite simple graphs `H₁`, `H₂` with `2 ≤ |V₁|, |V₂|`, there exist `ε₀ > 0`
and `C > 0` such that for all `0 < ε < ε₀`, `bridgeEvolution` admits unit eigenvectors for `1`
(`stationaryEvolutionVec`) and `exp (±i θ)` (`liftedEvolutionVec`), with
`cos θ = 1 - (1/|A₁| + 1/|A₂|) ε + O(ε²)`, `θ = √(2 (1/|A₁| + 1/|A₂|) ε) + O(ε^(3/2))`,
entrywise asymptotics on `H₁.Dart`, `H₂.Dart`, and `e_*`, and `O(ε)` initial-state overlaps. -/
theorem exists_bridgeEvolution_perturbed_eigenpairs
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ θ : ℝ, ∃ f : V₁ ⊕ V₂ → ℝ,
        (0 < θ ∧ θ < Real.pi / 2) ∧
        bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = Real.cos θ • f ∧
        (∑ x, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x ^ 2 = 1) ∧
        |Real.cos θ - (1 - (1 / (Fintype.card H₁.Dart : ℝ) +
          1 / (Fintype.card H₂.Dart : ℝ)) * ε)| ≤ C * ε ^ 2 ∧
        |θ - Real.sqrt (2 * (1 / (Fintype.card H₁.Dart : ℝ) +
          1 / (Fintype.card H₂.Dart : ℝ)) * ε)| ≤ C * ε * Real.sqrt ε ∧
        ((∑ a, Complex.normSq (stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε a) = 1 ∧
          bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε =
            stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε) ∧
        (∑ a, Complex.normSq (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f a) = 1 ∧
          bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f =
            Complex.exp (Complex.I * (θ : ℂ)) •
              liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f) ∧
        (∑ a, Complex.normSq (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f a) = 1 ∧
          bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f =
            Complex.exp (-Complex.I * (θ : ℂ)) •
              liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f)) ∧
        (∀ a, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a).isLeft ∨
            (∃ d₂, bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a = .inr (.inl d₂)) →
          ‖stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε a -
            (1 / Real.sqrt ((Fintype.card H₁.Dart : ℝ) +
              (Fintype.card H₂.Dart : ℝ)) : ℂ)‖ ≤ C * ε) ∧
        (∀ s : ℝ, s ^ 2 = 1 →
          (∀ d₁ : H₁.Dart,
            ‖liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)) -
              (1 - Complex.exp ((s : ℂ) * Complex.I * θ)) /
                (Real.sqrt (2 * (Fintype.card H₁.Dart : ℝ) * (Fintype.card H₂.Dart : ℝ) *
                  ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ))) *
                  Real.sin θ : ℂ) * (-(Fintype.card H₂.Dart : ℂ))‖ ≤ C * Real.sqrt ε) ∧
          (∀ d₂ : H₂.Dart,
            ‖liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f
                ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))) -
              (1 - Complex.exp ((s : ℂ) * Complex.I * θ)) /
                (Real.sqrt (2 * (Fintype.card H₁.Dart : ℝ) * (Fintype.card H₂.Dart : ℝ) *
                  ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ))) *
                  Real.sin θ : ℂ) * (Fintype.card H₁.Dart : ℂ)‖ ≤ C * Real.sqrt ε) ∧
          ‖liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f
              ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))) - (1 / 2 : ℂ)‖ ≤
            C * Real.sqrt ε ∧
          ‖liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f
              ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))) - (-1 / 2 : ℂ)‖ ≤
            C * Real.sqrt ε) ∧
        |‖∑ a, star (stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε a) *
            (initialState H₁ H₂ ξ₁ ξ₂).ofLp a‖ -
          Real.sqrt ((Fintype.card H₁.Dart : ℝ) /
            ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))| ≤ C * ε ∧
        (∀ s : ℝ, s ^ 2 = 1 →
          |‖∑ a, star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f a) *
              (initialState H₁ H₂ ξ₁ ξ₂).ofLp a‖ -
            (1 / Real.sqrt 2) * Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
              ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))| ≤ C * ε) := by
  obtain ⟨_, _, ε₀, hε₀, C_w, hCw, hsetup⟩ :=
    perturbed_walk_theta_setup H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
  have ha₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  let a₁ : ℝ := (Fintype.card H₁.Dart : ℝ); let a₂ : ℝ := (Fintype.card H₂.Dart : ℝ)
  let r : ℝ := 1 / a₁ + 1 / a₂; have hr : 0 < r := by positivity
  let C_θ := (Real.pi ^ 4 * r ^ 2 / 12 + 2 * C_w) / Real.sqrt (2 * r)
  let C_sin := (2 * C_w + (3 * r / 2) ^ 2) / (2 * r * Real.sqrt r)
  let C_stat := 1 / (a₁ + a₂) ^ (3 / 2 : ℝ) + 1; let C_l1 := 2 * C_w / Real.sqrt r
  let C_le := C_sin * Real.sqrt r + (2 * C_w + Real.pi * Real.sqrt r * (1 + C_w)) / Real.sqrt r
  let C_ov1 := Real.sqrt a₁ / (a₁ + a₂) ^ (3 / 2 : ℝ) + 1
  let C_ov2 := (3 * r / 2) * (1 + Real.sqrt a₁ * C_w) + Real.sqrt a₁ * C_w
  let C := max (max C_w C_θ) (max (max C_stat C_l1) (max C_le (max C_ov1 C_ov2)))
  refine ⟨ε₀, hε₀, C, lt_of_lt_of_le hCw (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun ε hε hε_lt ↦ ?_⟩
  obtain ⟨hε1, θ, f, ⟨hθ0, hθ1⟩, ⟨h1m_lo, h1m_hi⟩, hWf, hnorm, hcos_approx, hf_diff, _⟩ :=
    hsetup ε hε hε_lt
  obtain ⟨_, hθ_hi, hθ_diff, _, hsin_lo, hinv_sin⟩ :=
    theta_pert_bounds hr hCw.le hε hθ0 hθ1 h1m_lo h1m_hi hcos_approx
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hinv_M := inv_sqrt_add_eps_sub_le (by positivity : 0 < a₁ + a₂) hε
  have hC_stat : C_stat ≤ C := by simp [C, le_max_of_le_left, le_max_of_le_right]
  have hC_l1 : C_l1 ≤ C := by simp [C, le_max_of_le_right]
  have hC_le : C_le ≤ C := by simp [C, le_max_of_le_right]
  have hC_ov1 : C_ov1 ≤ C := by simp [C, le_max_of_le_right]
  have hC_ov2 : C_ov2 ≤ C := by simp [C, le_max_of_le_right]
  refine ⟨θ, f, ⟨hθ0, hθ1⟩, hWf, hnorm,
    hcos_approx.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_left _ _)) (sq_nonneg ε)),
    hθ_diff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hε.le)
      (Real.sqrt_nonneg ε)),
    ⟨⟨sum_normSq_stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hε.le,
        bridgeEvolution_mulVec_stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε⟩,
      ⟨sum_normSq_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε hsin_pos.ne' (s := 1) (by norm_num) f hWf hnorm,
        by simpa using bridgeEvolution_mulVec_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε
            (s := 1) (by norm_num) f hWf⟩,
      ⟨sum_normSq_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε hsin_pos.ne' (s := -1) (by norm_num) f hWf
          hnorm,
        by simpa using bridgeEvolution_mulVec_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε
            (s := -1) (by norm_num) f hWf⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hw : bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a = 1 := by
      rcases ha with hl | ⟨d₂, hdr⟩
      · cases hda : bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with
        | inl d₁ => rw [show a = (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁) by
            rw [← hda, Equiv.symm_apply_apply], bridgeWeight_symm_inl]
        | inr y => simp [hda] at hl
      · rw [show a = (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)) by
          rw [← hdr, Equiv.symm_apply_apply], bridgeWeight_symm_inr_inl]
    rw [stationaryEvolutionVec_apply, hw, Real.sqrt_one, Complex.ofReal_one,
      show (1 : ℂ) / (Real.sqrt (a₁ + a₂ + 2 * ε) : ℂ) - (1 / (Real.sqrt (a₁ + a₂) : ℂ)) =
        ((1 / Real.sqrt (a₁ + a₂ + 2 * ε) - 1 / Real.sqrt (a₁ + a₂) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    exact (hinv_M.trans (by nlinarith)).trans (mul_le_mul_of_nonneg_right hC_stat hε.le)
  · intro s hs
    have hr1 : Real.sqrt (2 * a₁ * a₂ * (a₁ + a₂)) =
        Real.sqrt 2 * Real.sqrt (a₁ * a₂ * (a₁ + a₂)) := by
      rw [show 2 * a₁ * a₂ * (a₁ + a₂) = 2 * (a₁ * a₂ * (a₁ + a₂)) by ring,
        Real.sqrt_mul zero_le_two]
    have htg_eq (c : ℝ) : (1 - Complex.exp ((s : ℂ) * Complex.I * θ)) /
          (Real.sqrt (2 * a₁ * a₂ * (a₁ + a₂)) * Real.sin θ : ℂ) * (c : ℂ) =
        (1 - Complex.exp ((s : ℂ) * Complex.I * θ)) *
          ((c / Real.sqrt (a₁ * a₂ * (a₁ + a₂)) : ℝ) : ℂ) /
          ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) := by
      push_cast [hr1]; field_simp [(Real.sqrt_pos.mpr two_pos).ne', hsin_pos.ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < a₁ * a₂ * (a₁ + a₂))).ne']
    have ⟨hinl, hinr, hjump_fn, hf0_abs⟩ :=
      unperturbedDiffMode_side_eq H₁ H₂ hconn₁ h2₁ hconn₂ h2₂
    have hf_bd (x : V₁ ⊕ V₂) : |f x| ≤ 1 + C_w := by
      have hf0 := hf0_abs x
      have hfx := hf_diff x; have hCε : C_w * ε ≤ C_w := mul_le_of_le_one_right hCw.le hε1
      linarith [abs_sub_abs_le_abs_sub (f x) (unperturbedDiffMode H₁ H₂ x)]
    refine ⟨fun d₁ ↦ ?_, fun d₂ ↦ ?_, ?_, ?_⟩
    · rw [show -(Fintype.card H₂.Dart : ℂ) = ((-a₂ : ℝ) : ℂ) by push_cast [a₂]; ring, htg_eq (-a₂)]
      exact (liftedEvolutionVec_sub_target_of_unitWeight H₁ H₂ ξ₁ ξ₂ hr hCw.le hε hsin_pos hsin_lo
        hf_diff _ (bridgeWeight_symm_inl _ _ _ _ _ d₁) (hinl d₁.fst) (hinl d₁.snd)).trans
          (mul_le_mul_of_nonneg_right hC_l1 (Real.sqrt_nonneg ε))
    · rw [show (Fintype.card H₁.Dart : ℂ) = (a₁ : ℂ) by push_cast [a₁]; rfl, htg_eq a₁]
      exact (liftedEvolutionVec_sub_target_of_unitWeight H₁ H₂ ξ₁ ξ₂ hr hCw.le hε hsin_pos hsin_lo
        hf_diff _ (bridgeWeight_symm_inr_inl _ _ _ _ _ d₂) (hinr d₂.fst) (hinr d₂.snd)).trans
          (mul_le_mul_of_nonneg_right hC_l1 (Real.sqrt_nonneg ε))
    · simpa using (liftedEvolutionVec_bridge_sub_le H₁ H₂ ξ₁ ξ₂ hr hCw.le (by positivity) hε hε1
        hθ0 hθ_hi hsin_pos hsin_lo hinv_sin hs hf_diff hf_bd (hjump_fn ξ₁ ξ₂) true).trans
        (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg ε))
    · simpa using (liftedEvolutionVec_bridge_sub_le H₁ H₂ ξ₁ ξ₂ hr hCw.le (by positivity) hε hε1
        hθ0 hθ_hi hsin_pos hsin_lo hinv_sin hs hf_diff hf_bd (hjump_fn ξ₁ ξ₂) false).trans
        (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg ε))
  · rw [inner_stationaryEvolutionVec_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hε.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change |Real.sqrt (a₁ / (a₁ + a₂ + 2 * ε)) - Real.sqrt (a₁ / (a₁ + a₂))| ≤ _
    rw [Real.sqrt_div ha₁.le, Real.sqrt_div ha₁.le,
      show Real.sqrt a₁ / Real.sqrt (a₁ + a₂ + 2 * ε) - Real.sqrt a₁ / Real.sqrt (a₁ + a₂) =
        Real.sqrt a₁ * (1 / Real.sqrt (a₁ + a₂ + 2 * ε) - 1 / Real.sqrt (a₁ + a₂)) by ring,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg a₁)]
    have hbd : Real.sqrt a₁ * |1 / Real.sqrt (a₁ + a₂ + 2 * ε) - 1 / Real.sqrt (a₁ + a₂)| ≤
        C_ov1 * ε := by
      calc _ ≤ Real.sqrt a₁ * ((1 / (a₁ + a₂) ^ (3 / 2 : ℝ)) * ε) :=
            mul_le_mul_of_nonneg_left hinv_M (Real.sqrt_nonneg a₁)
        _ ≤ _ := by dsimp [C_ov1]; rw [add_mul, one_mul, ← mul_assoc, mul_one_div]; linarith [hε.le]
    exact hbd.trans (mul_le_mul_of_nonneg_right hC_ov1 hε.le)
  · intro s hs
    have hbd := norm_inner_liftedEvolutionVec_sub_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
      hε hε1 hθ0 hθ1 hs (fun _ ↦ rfl) hf_diff
    rw [abs_of_nonneg hCw.le] at hbd
    have hmul := mul_le_mul_of_nonneg_right h1m_hi (by positivity : 0 ≤ 1 + Real.sqrt a₁ * C_w)
    have hsum : (3 * r / 2 * ε) * (1 + Real.sqrt a₁ * C_w) + Real.sqrt a₁ * C_w * ε =
        C_ov2 * ε := by dsimp [C_ov2]; ring
    exact (hbd.trans (add_le_add hmul le_rfl)).trans
      (hsum ▸ mul_le_mul_of_nonneg_right hC_ov2 hε.le)

end PerturbedEigenpairs

/-! ### 2. Section 5 `K₂ ⋈ K₂` Errata Witnesses -/

section K2Section5Witnesses

private abbrev k2Join := bridgeGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0
private abbrev k2Equiv := bridgeDartEquiv (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0
private def k2Da₁ : k2Join.Dart := k2Equiv.symm (.inl ⟨(0, 1), by decide⟩)
private def k2Da₂ : k2Join.Dart := k2Equiv.symm (.inl ⟨(1, 0), by decide⟩)
private def k2Db₁ : k2Join.Dart := k2Equiv.symm (.inr (.inl ⟨(0, 1), by decide⟩))
private def k2Db₂ : k2Join.Dart := k2Equiv.symm (.inr (.inl ⟨(1, 0), by decide⟩))
private def k2De₁ : k2Join.Dart := k2Equiv.symm (.inr (.inr true))
private def k2De₂ : k2Join.Dart := k2Equiv.symm (.inr (.inr false))

private lemma sum_k2JoinDart {α : Type*} [AddCommMonoid α] (f : k2Join.Dart → α) :
    (∑ d : k2Join.Dart, f d) =
      f k2Da₁ + f k2Da₂ + (f k2Db₁ + f k2Db₂ + (f k2De₁ + f k2De₂)) := by
  have h2 (g : (⊤ : SimpleGraph (Fin 2)).Dart → α) :
      (∑ d : (⊤ : SimpleGraph (Fin 2)).Dart, g d) =
        g ⟨(0, 1), by decide⟩ + g ⟨(1, 0), by decide⟩ := by
    have hu : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 2)).Dart) =
        {⟨(0, 1), by decide⟩, ⟨(1, 0), by decide⟩} := by
      ext ⟨⟨u, v⟩, h⟩; fin_cases u <;> fin_cases v <;> first | exact absurd rfl h | simp
    rw [hu, Finset.sum_pair (by decide)]
  rw [Fintype.sum_equiv k2Equiv f (fun y ↦ f (k2Equiv.symm y)) (fun _ ↦ by simp),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool, h2, h2]; rfl

private lemma k2_deg (u : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree u = 1 := by
  fin_cases u <;> decide

private lemma k2U_mulVec_eqs {ε : ℝ} (hε : 0 ≤ ε) (ψ : k2Join.Dart → ℂ) :
    (bridgeEvolution _ _ 0 0 ε *ᵥ ψ) k2Da₂ = ψ k2Da₁ ∧
    (bridgeEvolution _ _ 0 0 ε *ᵥ ψ) k2Db₂ = ψ k2Db₁ ∧
    (bridgeEvolution _ _ 0 0 ε *ᵥ ψ) k2Da₁ = (((1 - ε) / (1 + ε) : ℝ) : ℂ) * ψ k2Da₂ +
      ((2 * Real.sqrt ε / (1 + ε) : ℝ) : ℂ) * ψ k2De₂ ∧
    (bridgeEvolution _ _ 0 0 ε *ᵥ ψ) k2De₁ = ((2 * Real.sqrt ε / (1 + ε) : ℝ) : ℂ) * ψ k2Da₂ -
      (((1 - ε) / (1 + ε) : ℝ) : ℂ) * ψ k2De₂ ∧
    (bridgeEvolution _ _ 0 0 ε *ᵥ ψ) k2De₂ = -(((1 - ε) / (1 + ε) : ℝ) : ℂ) * ψ k2De₁ +
      ((2 * Real.sqrt ε / (1 + ε) : ℝ) : ℂ) * ψ k2Db₂ := by
  have hw := bridgeWeight_nonneg (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 hε
  have tp_a1 : k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) k2Da₁ = 1 / (1 + ε) := by
    rw [← bridgeTransProb_def, k2Da₁, bridgeTransProb_symm_inl]; simp
  have tp_a2 : k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) k2Da₂ = 1 := by
    rw [← bridgeTransProb_def, k2Da₂, bridgeTransProb_symm_inl]; simp
  have tp_b1 : k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) k2Db₁ = 1 / (1 + ε) := by
    rw [← bridgeTransProb_def, k2Db₁, bridgeTransProb_symm_inr_inl]; simp
  have tp_e1 : k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) k2De₁ = ε / (1 + ε) := by
    rw [← bridgeTransProb_def, k2De₁, bridgeTransProb_symm_inr_inr_true, k2_deg]; simp
  have tp_e2 : k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) k2De₂ = ε / (1 + ε) := by
    rw [← bridgeTransProb_def, k2De₂, bridgeTransProb_symm_inr_inr_false, k2_deg]; simp
  have hz {a b : k2Join.Dart} (hne : b.snd ≠ a.fst) :
      bridgeEvolution (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε a b = 0 := by
    rw [bridgeEvolution_def, SimpleGraph.weightedGroverMatrix_apply,
      SimpleGraph.weightedGroverRealMatrix_apply]
    simp [show a ≠ b.symm from fun h ↦ hne (by rw [h]; rfl), hne]
  have hs {a b : k2Join.Dart} (h : a = b.symm) :
      bridgeEvolution (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε a b =
        ((2 * k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) a - 1 : ℝ) : ℂ) := by
    rw [bridgeEvolution_def, SimpleGraph.weightedGroverMatrix_apply,
      SimpleGraph.weightedGroverRealMatrix_apply]; simp only [h, ↓reduceIte]
    rw [← h, mul_assoc, Real.mul_self_sqrt (k2Join.weightedTransProb_nonneg _ hw a)]
  have ho {a b : k2Join.Dart} (hne : a ≠ b.symm) (hsnd : b.snd = a.fst) :
      bridgeEvolution (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε a b =
        ((2 * Real.sqrt (k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) a) *
            Real.sqrt (k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) b.symm) : ℝ) : ℂ) := by
    rw [bridgeEvolution_def, SimpleGraph.weightedGroverMatrix_apply,
      SimpleGraph.weightedGroverRealMatrix_apply]; simp only [hne, hsnd, ↓reduceIte]
  have hcross : 2 * Real.sqrt (1 / (1 + ε)) * Real.sqrt (ε / (1 + ε)) =
      2 * Real.sqrt ε / (1 + ε) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div hε,
      show 2 * (1 / Real.sqrt (1 + ε)) * (Real.sqrt ε / Real.sqrt (1 + ε)) =
        2 * Real.sqrt ε / (Real.sqrt (1 + ε) * Real.sqrt (1 + ε)) by ring,
      Real.mul_self_sqrt (by linarith)]
  have ha12 : k2Da₁ = k2Da₂.symm := rfl; have ha21 : k2Da₂ = k2Da₁.symm := rfl
  have hb21 : k2Db₂ = k2Db₁.symm := rfl; have he12 : k2De₁ = k2De₂.symm := rfl
  have he21 : k2De₂ = k2De₁.symm := rfl
  have h1m : 2 * (1 / (1 + ε)) - 1 = (1 - ε) / (1 + ε) := by
    field_simp [(by linarith : 1 + ε ≠ 0)]; ring
  have h2e : 2 * (ε / (1 + ε)) - 1 = -((1 - ε) / (1 + ε)) := by
    field_simp [(by linarith : 1 + ε ≠ 0)]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct, sum_k2JoinDart, hs ha21, tp_a2,
      hz (by decide), hz (by decide), hz (by decide), hz (by decide), hz (by decide)]; norm_num
  · rw [Matrix.mulVec, dotProduct, sum_k2JoinDart, hs hb21,
      show k2Join.weightedTransProb (bridgeWeight _ _ 0 0 ε) k2Db₂ = 1 from by
        rw [← bridgeTransProb_def, k2Db₂, bridgeTransProb_symm_inr_inl]; simp,
      hz (by decide), hz (by decide), hz (by decide), hz (by decide), hz (by decide)]; norm_num
  · rw [Matrix.mulVec, dotProduct, sum_k2JoinDart, hz (b := k2Da₁) (by decide), hs ha12,
      hz (b := k2Db₁) (by decide), hz (b := k2Db₂) (by decide), hz (b := k2De₁) (by decide),
      ho (a := k2Da₁) (b := k2De₂) (by decide) rfl, ← he12, tp_a1, tp_e1, hcross, h1m]; ring
  · rw [Matrix.mulVec, dotProduct, sum_k2JoinDart, hz (b := k2Da₁) (by decide),
      ho (a := k2De₁) (b := k2Da₂) (by decide) rfl, hz (b := k2Db₁) (by decide),
      hz (b := k2Db₂) (by decide), hz (b := k2De₁) (by decide), hs he12, ← ha12, tp_e1, tp_a1,
      mul_assoc, mul_comm (Real.sqrt (ε / (1 + ε))), ← mul_assoc, hcross, h2e]; simp; ring
  · rw [Matrix.mulVec, dotProduct, sum_k2JoinDart, hz (b := k2Da₁) (by decide),
      hz (b := k2Da₂) (by decide), hz (b := k2Db₁) (by decide),
      ho (a := k2De₂) (b := k2Db₂) (by decide) rfl, hs he21, hz (b := k2De₂) (by decide),
      show k2Db₂.symm = k2Db₁ from rfl, tp_e2, tp_b1, mul_assoc,
      mul_comm (Real.sqrt (ε / (1 + ε))), ← mul_assoc, hcross, h2e]; simp; ring

/-- On `K₂ ⋈ K₂`, for every `0 < ε` with `ε ≠ 1` and every `c ≠ 0`, the constant vector
`fun _ ↦ c` is not a `1`-eigenvector of `bridgeEvolution`. -/
theorem const_vec_not_bridgeEvolution_one_eigenvector_k2
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≠ 1) {c : ℂ} (hc : c ≠ 0) :
    bridgeEvolution (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε *ᵥ (fun _ ↦ c) ≠
      (fun _ ↦ c) := by
  intro heq; have h1 := congrFun heq k2Da₁; rw [(k2U_mulVec_eqs hε.le _).2.2.1] at h1
  have hreal := Complex.ofReal_inj.mp (show (((1 - ε) / (1 + ε) +
      2 * Real.sqrt ε / (1 + ε) : ℝ) : ℂ) = 1 from
    mul_right_cancel₀ hc (by push_cast at h1 ⊢; rw [one_mul, add_mul]; exact h1))
  field_simp [(by linarith : (1 : ℝ) + ε ≠ 0)] at hreal
  have hsq2 : ε ^ 2 = ε := (congrArg (· ^ 2) (by linarith : ε = Real.sqrt ε)).trans
    (Real.sq_sqrt hε.le)
  exact hε1 (by nlinarith)

/-- On `K₂ ⋈ K₂`, every unit-norm `1`-eigenvector `ψ` of `bridgeEvolution` (`0 < ε`) has
initial-state overlap magnitude `√(2 / (4 + 2 ε)) < √(2 / (2 + 2))`. -/
theorem unit_one_eigenvector_overlap_ne_k2 {ε : ℝ} (hε : 0 < ε)
    {ψ : (bridgeGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).Dart → ℂ}
    (hnorm : (∑ a, Complex.normSq (ψ a)) = 1)
    (heig : bridgeEvolution (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε *ᵥ ψ =
      ψ) :
    ‖∑ a, star (ψ a) *
        (initialState (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).ofLp a‖ =
      Real.sqrt (2 / (4 + 2 * ε)) ∧
    ‖∑ a, star (ψ a) *
        (initialState (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).ofLp a‖ <
      Real.sqrt (2 / (2 + 2)) := by
  obtain ⟨hm_a2, hm_b2, hm_a1, hm_e1, hm_e2⟩ := k2U_mulVec_eqs hε.le ψ
  have h1p : (1 : ℝ) + ε ≠ 0 := by linarith
  have h2sq : ((2 * Real.sqrt ε : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hε).ne')
  have hmul_1p (x : ℝ) : ((1 + ε : ℝ) : ℂ) * ((x / (1 + ε) : ℝ) : ℂ) = (x : ℂ) :=
    mod_cast mul_div_cancel₀ x h1p
  have ha2 : ψ k2Da₁ = ψ k2Da₂ := by have h := congrFun heig k2Da₂; rwa [hm_a2] at h
  have hb2 : ψ k2Db₁ = ψ k2Db₂ := by have h := congrFun heig k2Db₂; rwa [hm_b2] at h
  have he2 : ψ k2De₂ = (Real.sqrt ε : ℂ) * ψ k2Da₂ := by
    have h := congrFun heig k2Da₁; rw [hm_a1, ha2] at h
    have h' := congrArg (((1 + ε : ℝ) : ℂ) * ·) h; simp only [mul_add, ← mul_assoc, hmul_1p] at h'
    have hsq : ((2 * ε : ℝ) : ℂ) = ((2 * Real.sqrt ε : ℝ) : ℂ) * (Real.sqrt ε : ℂ) :=
      mod_cast (by rw [mul_assoc, Real.mul_self_sqrt hε.le])
    apply mul_left_cancel₀ h2sq; rw [← mul_assoc, ← hsq]; push_cast at h' ⊢; linear_combination h'
  have he1 : ψ k2De₁ = (Real.sqrt ε : ℂ) * ψ k2Da₂ := by
    have h := congrFun heig k2De₁; rw [hm_e1, he2] at h
    have hr : 2 * Real.sqrt ε / (1 + ε) - (1 - ε) / (1 + ε) * Real.sqrt ε = Real.sqrt ε := by
      field_simp [h1p]; ring
    rw [← mul_assoc, ← Complex.ofReal_mul, ← sub_mul, ← Complex.ofReal_sub, hr] at h; exact h.symm
  have hb_eq : ψ k2Db₂ = ψ k2Da₂ := by
    have h := congrFun heig k2De₂; rw [hm_e2, he1, he2] at h
    have h' := congrArg (((1 + ε : ℝ) : ℂ) * ·) h
    have hc1 : ((1 + ε : ℝ) : ℂ) * -(((1 - ε) / (1 + ε) : ℝ) : ℂ) = -((1 - ε : ℝ) : ℂ) :=
      mod_cast (by rw [mul_neg, mul_div_cancel₀ _ h1p])
    simp only [mul_add, ← mul_assoc, hc1, hmul_1p] at h'
    exact mul_left_cancel₀ h2sq (by push_cast at h' ⊢; linear_combination h')
  have hnorm_a2 : Complex.normSq (ψ k2Da₂) = 1 / (4 + 2 * ε) := by
    rw [sum_k2JoinDart, ha2, hb2, hb_eq, he1, he2, Complex.normSq_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt hε.le] at hnorm
    field_simp [(by linarith : (4 : ℝ) + 2 * ε ≠ 0)]; linarith
  have hinit : (∑ a, star (ψ a) *
      (initialState (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).ofLp a) =
      2 * star (ψ k2Da₂) / (Real.sqrt 2 : ℂ) := by
    have hcard : Fintype.card (⊤ : SimpleGraph (Fin 2)).Dart = 2 := by
      rw [← sum_degrees_eq_card_dart_nat, Fin.sum_univ_two, k2_deg 0, k2_deg 1]
    rw [sum_k2JoinDart]; simp only [k2Da₁, k2Da₂, k2Db₁, k2Db₂, k2De₁, k2De₂,
      initialState_symm_inl, initialState_symm_inr_inl, initialState_symm_inr_inr, hcard,
      Nat.cast_ofNat, mul_zero, add_zero]
    rw [show k2Equiv.symm (.inl ⟨(0, 1), by decide⟩) = k2Da₁ from rfl,
      show k2Equiv.symm (.inl ⟨(1, 0), by decide⟩) = k2Da₂ from rfl, ha2]; ring
  have heq : ‖∑ a, star (ψ a) *
      (initialState (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).ofLp a‖ =
      Real.sqrt (2 / (4 + 2 * ε)) := by
    rw [hinit, Complex.norm_def, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofNat,
      Complex.star_def, Complex.normSq_conj, hnorm_a2, Complex.normSq_ofReal,
      Real.mul_self_sqrt zero_le_two]; congr 1; ring
  refine ⟨heq, heq ▸ Real.sqrt_lt_sqrt (by positivity) ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- On `K₂ ⋈ K₂`, for every `0 < θ < π / 2`, the unweighted piecewise vector of Section 5 has
squared Euclidean norm `3 / (2 (1 + cos θ))`, which is strictly less than `1` whenever
`θ < π / 3`. -/
theorem unweighted_eigenpairU_normSq_lt_one_k2 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    let ψ_raw :
        (bridgeGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).Dart → ℂ :=
      fun a ↦ (1 - Complex.exp (Complex.I * θ)) /
        (Real.sqrt (2 * 2 * 2 * (2 + 2)) * Real.sin θ : ℂ) *
        (match a.snd with | .inl _ => -(2 : ℂ) | .inr _ => (2 : ℂ))
    (∑ a, Complex.normSq (ψ_raw a)) = 3 / (2 * (1 + Real.cos θ)) ∧
      (θ < Real.pi / 3 → ∑ a, Complex.normSq (ψ_raw a) < 1) := by
  intro ψ_raw
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have h1m : 1 - Real.cos θ ≠ 0 := fun h0 ↦
    hsin_pos.ne' (sq_eq_zero_iff.mp (by have := Real.sin_sq_add_cos_sq θ; nlinarith))
  have h1p : 1 + Real.cos θ ≠ 0 := by linarith
  have hterm (a : k2Join.Dart) : Complex.normSq (ψ_raw a) = 1 / (4 * (1 + Real.cos θ)) := by
    have hnum : Complex.normSq (1 - Complex.exp (Complex.I * θ)) = 2 * (1 - Real.cos θ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show (1 : ℂ) - ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
          ((1 - Real.cos θ : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.normSq_add_mul_I]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hden : Complex.normSq ((Real.sqrt (2 * 2 * 2 * (2 + 2)) * Real.sin θ : ℝ) : ℂ) =
        32 * (1 - Real.cos θ) * (1 + Real.cos θ) := by
      rw [Complex.normSq_ofReal, ← sq, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsnd : Complex.normSq (match a.snd with | .inl _ => -(2 : ℂ) | .inr _ => (2 : ℂ)) = 4 := by
      cases a.snd <;> norm_num
    dsimp only [ψ_raw]
    rw [← Complex.ofReal_mul (Real.sqrt _), Complex.normSq_mul, Complex.normSq_div, hnum, hden,
      hsnd]; field_simp [h1m, h1p]; ring
  have hsum : (∑ a : k2Join.Dart, Complex.normSq (ψ_raw a)) = 3 / (2 * (1 + Real.cos θ)) := by
    simp_rw [hterm, sum_k2JoinDart]; field_simp [h1p]; ring
  refine ⟨hsum, fun hlt ↦ ?_⟩; rw [hsum, div_lt_one (by linarith)]
  have hcos_gt : 1 / 2 < Real.cos θ := Real.cos_pi_div_three ▸ Real.strictAntiOn_cos
    ⟨hθ0.le, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
  linarith

end K2Section5Witnesses

/-! ### 3. Main Theorems: Pulsation Asymptotics, Periodicity Window, and Equal Arc Counts -/

section MainTheorems

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

private lemma asympPeakTime_angle_and_peak
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε θ C₁ C_pi : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ0 : 0 < θ) (hCpi : 0 ≤ C_pi)
    (hθ_hi : θ ≤ Real.pi * Real.sqrt (1 / (Fintype.card H₁.Dart : ℝ) +
      1 / (Fintype.card H₂.Dart : ℝ)) * Real.sqrt ε)
    (hpi_diff : |Real.pi / θ - Real.pi / Real.sqrt (2 * (1 / (Fintype.card H₁.Dart : ℝ) +
      1 / (Fintype.card H₂.Dart : ℝ)) * ε)| ≤ C_pi * Real.sqrt ε)
    (hprob_t0 : |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 (asympPeakTime H₁ H₂ ε) -
      (Real.sqrt ((Fintype.card H₁.Dart : ℝ) * (Fintype.card H₂.Dart : ℝ)) /
        ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)) *
        (1 - Real.cos ((asympPeakTime H₁ H₂ ε : ℝ) * θ))) ^ 2| ≤ C₁ * ε) :
    let a₁ : ℝ := Fintype.card H₁.Dart; let a₂ : ℝ := Fintype.card H₂.Dart
    let r : ℝ := 1 / a₁ + 1 / a₂; let C_t0 : ℝ := Real.pi * Real.sqrt r * (C_pi + 1)
    let t₀ : ℕ := asympPeakTime H₁ H₂ ε
    (Real.pi / Real.sqrt 2 * Real.sqrt (parallelResistance a₁ a₂) * ε ^ (-(1 / 2 : ℝ)) =
        Real.pi / Real.sqrt (2 * r * ε)) ∧
      ((t₀ : ℝ) ≤ Real.pi / Real.sqrt (2 * r * ε) ∧
        Real.pi / Real.sqrt (2 * r * ε) - 1 < (t₀ : ℝ)) ∧
      |Real.pi / θ - (t₀ : ℝ)| ≤ C_pi * Real.sqrt ε + 1 ∧
      |(t₀ : ℝ) * θ - Real.pi| ≤ C_t0 * Real.sqrt ε ∧
      |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t₀ - 4 * a₁ * a₂ / (a₁ + a₂) ^ 2| ≤
        (C₁ + C_t0 ^ 2 / 2) * ε := by
  intro a₁ a₂ r C_t0 t₀
  have ha₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  have hr : 0 < r := by positivity
  have heq : Real.pi * Real.sqrt (parallelResistance a₁ a₂) / Real.sqrt (2 * ε) =
      Real.pi / Real.sqrt (2 * r * ε) := by
    rw [show parallelResistance a₁ a₂ = r⁻¹ by rw [parallelResistance_def]; simp [r], Real.sqrt_inv,
      Real.sqrt_mul zero_le_two, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hr).ne',
      (Real.sqrt_pos.mpr hε).ne']
  have hReff_eq : Real.pi / Real.sqrt 2 * Real.sqrt (parallelResistance a₁ a₂) *
      ε ^ (-(1 / 2 : ℝ)) = Real.pi / Real.sqrt (2 * r * ε) := by
    rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow, ← heq, Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hε).ne']
  have ht0_eq : (t₀ : ℝ) ≤ Real.pi / Real.sqrt (2 * r * ε) ∧
      Real.pi / Real.sqrt (2 * r * ε) - 1 < (t₀ : ℝ) := by
    have hf : t₀ = Nat.floor (Real.pi / Real.sqrt (2 * r * ε)) := by
      dsimp [t₀]; rw [asympPeakTime_eq_div_sqrt _ _ hε]; exact congrArg Nat.floor heq
    rw [hf]; exact ⟨Nat.floor_le (by positivity), Nat.sub_one_lt_floor _⟩
  have ht0_pi : |Real.pi / θ - (t₀ : ℝ)| ≤ C_pi * Real.sqrt ε + 1 := by
    have h1 : |Real.pi / Real.sqrt (2 * r * ε) - (t₀ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ht0_eq.1])]; linarith [ht0_eq.2]
    rw [show Real.pi / θ - (t₀ : ℝ) = (Real.pi / θ - Real.pi / Real.sqrt (2 * r * ε)) +
        (Real.pi / Real.sqrt (2 * r * ε) - (t₀ : ℝ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hpi_diff h1)
  have ht0_angle : |(t₀ : ℝ) * θ - Real.pi| ≤ C_t0 * Real.sqrt ε := by
    rw [show (t₀ : ℝ) * θ - Real.pi = -(θ * (Real.pi / θ - (t₀ : ℝ))) by
        field_simp [hθ0.ne']; ring, abs_neg, abs_mul, abs_of_pos hθ0]
    have hsq1 : Real.sqrt ε ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε1
    have hpi_bd : |Real.pi / θ - (t₀ : ℝ)| ≤ C_pi + 1 := by
      nlinarith [mul_le_of_le_one_right hCpi hsq1]
    exact (mul_le_mul hθ_hi hpi_bd (abs_nonneg _) (by positivity)).trans_eq (by
      change Real.pi * Real.sqrt r * Real.sqrt ε * (C_pi + 1) = C_t0 * Real.sqrt ε
      dsimp [C_t0]; ring)
  have h1p : 1 + Real.cos ((t₀ : ℝ) * θ) ≤ (C_t0 ^ 2 / 2) * ε := by
    have h1 : 1 + Real.cos ((t₀ : ℝ) * θ) = 1 - Real.cos ((t₀ : ℝ) * θ - Real.pi) := by
      rw [Real.cos_sub_pi]; ring
    have h2 := Real.one_sub_sq_div_two_le_cos (x := (t₀ : ℝ) * θ - Real.pi)
    have h3 : ((t₀ : ℝ) * θ - Real.pi) ^ 2 ≤ (C_t0 * Real.sqrt ε) ^ 2 := by
      rw [← sq_abs ((t₀ : ℝ) * θ - Real.pi)]; exact pow_le_pow_left₀ (abs_nonneg _) ht0_angle 2
    rw [mul_pow, Real.sq_sqrt hε.le] at h3; linarith
  have h2 : |(Real.sqrt (a₁ * a₂) / (a₁ + a₂) * (1 - Real.cos ((t₀ : ℝ) * θ))) ^ 2 -
      4 * a₁ * a₂ / (a₁ + a₂) ^ 2| ≤ (C_t0 ^ 2 / 2) * ε := by
    have h_amgm : a₁ * a₂ / (a₁ + a₂) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (a₁ - a₂)]
    have hc1 := Real.neg_one_le_cos ((t₀ : ℝ) * θ); have hc2 := Real.cos_le_one ((t₀ : ℝ) * θ)
    rw [show (Real.sqrt (a₁ * a₂) / (a₁ + a₂) * (1 - Real.cos ((t₀ : ℝ) * θ))) ^ 2 -
        4 * a₁ * a₂ / (a₁ + a₂) ^ 2 = -(a₁ * a₂ / (a₁ + a₂) ^ 2) *
          (1 + Real.cos ((t₀ : ℝ) * θ)) * (3 - Real.cos ((t₀ : ℝ) * θ)) by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a₁ * a₂ / (a₁ + a₂) ^ 2),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact (mul_le_mul (mul_le_mul h_amgm h1p (by linarith) (by norm_num))
      (by linarith : 3 - Real.cos ((t₀ : ℝ) * θ) ≤ 4) (by linarith) (by positivity)).trans_eq
        (by ring)
  have hpeak : |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t₀ - 4 * a₁ * a₂ / (a₁ + a₂) ^ 2| ≤
      (C₁ + C_t0 ^ 2 / 2) * ε := by
    rw [show findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t₀ - 4 * a₁ * a₂ / (a₁ + a₂) ^ 2 =
        (findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t₀ -
          (Real.sqrt (a₁ * a₂) / (a₁ + a₂) * (1 - Real.cos ((t₀ : ℝ) * θ))) ^ 2) +
        ((Real.sqrt (a₁ * a₂) / (a₁ + a₂) * (1 - Real.cos ((t₀ : ℝ) * θ))) ^ 2 -
          4 * a₁ * a₂ / (a₁ + a₂) ^ 2) by ring]
    exact ((abs_add_le _ _).trans (add_le_add hprob_t0 h2)).trans_eq (by ring)
  exact ⟨hReff_eq, ht0_eq, ht0_pi, ht0_angle, hpeak⟩

private lemma peak_window_loc_bound {a₁ a₂ r ε θ C₁ C_peak C_pi : ℝ} {t t₀ : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr : 0 < r) (hε : 0 < ε) (hθ0 : 0 < θ)
    (hC_peak : 0 ≤ C_peak) (hC1 : 0 ≤ C₁)
    (hθ_lo : Real.sqrt r * Real.sqrt ε ≤ θ) (ht0_pi : |Real.pi / θ - (t₀ : ℝ)| ≤ C_pi + 1)
    (htN : t ≤ Nat.floor (3 * Real.pi / (2 * θ))) {val_t val_t0 : ℝ} (hge : val_t0 ≤ val_t)
    (hpeak_lo : 4 * a₁ * a₂ / (a₁ + a₂) ^ 2 - C_peak * ε ≤ val_t0)
    (hprob_t : |val_t - (Real.sqrt (a₁ * a₂) / (a₁ + a₂) *
      (1 - Real.cos ((t : ℝ) * θ))) ^ 2| ≤ C₁ * ε) :
    |(t : ℝ) - (t₀ : ℝ)| ≤ Real.pi *
      Real.sqrt (((C_peak + C₁) * (a₁ + a₂) ^ 2 / (a₁ * a₂)) / 4) / Real.sqrt r + (C_pi + 1) := by
  set K₀ := (C_peak + C₁) * (a₁ + a₂) ^ 2 / (a₁ * a₂)
  have hprob_t' : 4 * a₁ * a₂ / (a₁ + a₂) ^ 2 - (C_peak + C₁) * ε ≤
      (a₁ * a₂ / (a₁ + a₂) ^ 2) * (1 - Real.cos ((t : ℝ) * θ)) ^ 2 := by
    have h2 := (abs_le.mp hprob_t).2; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  have h4_sub : 4 - (1 - Real.cos ((t : ℝ) * θ)) ^ 2 ≤ K₀ * ε := by
    rw [show 4 * a₁ * a₂ / (a₁ + a₂) ^ 2 - (C_peak + C₁) * ε =
        (a₁ * a₂ / (a₁ + a₂) ^ 2) * (4 - K₀ * ε) by
      dsimp [K₀]; field_simp [ha₁.ne', ha₂.ne', (by positivity : a₁ + a₂ ≠ 0)]] at hprob_t'
    linarith [le_of_mul_le_mul_left hprob_t' (by positivity : 0 < a₁ * a₂ / (a₁ + a₂) ^ 2)]
  have h1p_le : 1 + Real.cos ((t : ℝ) * θ) ≤ (K₀ / 2) * ε := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [Real.cos_le_one ((t : ℝ) * θ)] : (2 : ℝ) ≤ 3 - Real.cos ((t : ℝ) * θ))
      (by linarith [Real.neg_one_le_cos ((t : ℝ) * θ)] : 0 ≤ 1 + Real.cos ((t : ℝ) * θ))
    rw [show (3 - Real.cos ((t : ℝ) * θ)) * (1 + Real.cos ((t : ℝ) * θ)) =
      4 - (1 - Real.cos ((t : ℝ) * θ)) ^ 2 by ring] at hmul
    linarith
  have hcos_half_abs : |Real.cos ((t : ℝ) * θ / 2)| ≤ Real.sqrt (K₀ / 4) * Real.sqrt ε := by
    have hc := Real.cos_two_mul ((t : ℝ) * θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hc
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity : 0 ≤ K₀ / 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu_bd : |(Real.pi - (t : ℝ) * θ) / 2| ≤ Real.pi / 2 := by
    have ht_le : (t : ℝ) * θ ≤ 3 * Real.pi / 2 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * θ)).mp
        ((Nat.cast_le.mpr htN).trans (Nat.floor_le (by positivity)))
      linarith
    rw [abs_le]; constructor <;> linarith [mul_nonneg (Nat.cast_nonneg t) hθ0.le]
  have hjordan := Real.mul_abs_le_abs_sin hu_bd
  rw [abs_div, abs_two, show (Real.pi - (t : ℝ) * θ) / 2 = Real.pi / 2 - (t : ℝ) * θ / 2 by ring,
    Real.sin_pi_div_two_sub] at hjordan
  have h_angle : |Real.pi - (t : ℝ) * θ| ≤ Real.pi * Real.sqrt (K₀ / 4) * Real.sqrt ε := by
    have h2 := mul_le_mul_of_nonneg_left (hjordan.trans hcos_half_abs) Real.pi_pos.le
    rw [show Real.pi * (2 / Real.pi * (|Real.pi - (t : ℝ) * θ| / 2)) = |Real.pi - (t : ℝ) * θ| by
      field_simp [Real.pi_pos.ne']] at h2
    exact h2.trans_eq (by ring)
  have ht_pi_diff : |Real.pi / θ - (t : ℝ)| ≤ Real.pi * Real.sqrt (K₀ / 4) / Real.sqrt r := by
    rw [show Real.pi / θ - (t : ℝ) = (Real.pi - (t : ℝ) * θ) / θ by field_simp [hθ0.ne'],
      abs_div, abs_of_pos hθ0]
    calc _ ≤ (Real.pi * Real.sqrt (K₀ / 4) * Real.sqrt ε) / (Real.sqrt r * Real.sqrt ε) :=
          div_le_div₀ (by positivity) h_angle (by positivity) hθ_lo
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hε).ne']
  rw [show (t : ℝ) - (t₀ : ℝ) = (Real.pi / θ - (t₀ : ℝ)) - (Real.pi / θ - (t : ℝ)) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- For connected finite simple graphs `H₁`, `H₂` with `2 ≤ |V₁|, |V₂|`, there exist `γ, ε₀, C > 0`
such that for all `0 < ε < ε₀`, `bridgeEvolution` has eigenvalues `exp (±i θ)` (`0 < θ < π/2`)
maximizing `Re μ` over `Spec(U(ε)) \ {1}` with spectral gap `μ.re ≤ 1 - γ / 2` for all remaining
eigenvalues, `cos θ = 1 - (1/|A₁| + 1/|A₂|) ε + O(ε²)`, and uniformly for all `t : ℕ`, `μ_t(H₁)`,
`μ_t(H₂)`, and `μ_t(H₀)` agree with their pulsation profiles up to `C ε`. -/
theorem pulsation_findingProb_asymptotics
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    ∃ γ > 0, ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ θ : ℝ, (0 < θ ∧ θ < Real.pi / 2) ∧
        (∃ ψp ψm : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ,
          ψp ≠ 0 ∧ ψm ≠ 0 ∧
          bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψp = Complex.exp (Complex.I * (θ : ℂ)) • ψp ∧
          bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψm = Complex.exp (-Complex.I * (θ : ℂ)) • ψm) ∧
        (∀ (μ : ℂ) (ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ),
          ψ ≠ 0 → bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = μ • ψ → μ ≠ 1 →
          μ.re ≤ Real.cos θ ∧
            (μ ≠ Complex.exp (Complex.I * (θ : ℂ)) →
              μ ≠ Complex.exp (-Complex.I * (θ : ℂ)) → μ.re ≤ 1 - γ / 2)) ∧
        |Real.cos θ - (1 - (1 / (Fintype.card H₁.Dart : ℝ) +
          1 / (Fintype.card H₂.Dart : ℝ)) * ε)| ≤ C * ε ^ 2 ∧
        ∀ t : ℕ,
          |findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t -
            (((Fintype.card H₁.Dart : ℝ) +
              (Fintype.card H₂.Dart : ℝ) * Real.cos ((t : ℝ) * θ)) /
              ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ))) ^ 2| ≤ C * ε ∧
          |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t -
            (Real.sqrt ((Fintype.card H₁.Dart : ℝ) * (Fintype.card H₂.Dart : ℝ)) /
              ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)) *
              (1 - Real.cos ((t : ℝ) * θ))) ^ 2| ≤ C * ε ∧
          |findingProb H₁ H₂ ξ₁ ξ₂ ε 0 t -
            ((Fintype.card H₂.Dart : ℝ) /
              ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)) *
              Real.sin ((t : ℝ) * θ) ^ 2)| ≤ C * ε := by
  obtain ⟨γ, hγ, ε₀, hε₀, C_w, hCw, hsetup⟩ :=
    perturbed_walk_theta_setup H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
  obtain ⟨C_prob, _, hprob⟩ := findingProb_sub_approx_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ C_w C_w
  have ha₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  set a₁ : ℝ := (Fintype.card H₁.Dart : ℝ); set a₂ : ℝ := (Fintype.card H₂.Dart : ℝ)
  set C : ℝ := max C_w (2 * C_prob)
  refine ⟨γ, hγ, ε₀, hε₀, C, lt_of_lt_of_le hCw (le_max_left _ _), fun ε hε hε_lt ↦ ?_⟩
  obtain ⟨hε1, θ, f, ⟨hθ0, hθ1⟩, _, hWf, hnorm, hcos_approx, hf_diff, hspec⟩ := hsetup ε hε hε_lt
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  let ψp := liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f
  let ψm := liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f
  have hψ_ne (s : ℝ) (hs : s ^ 2 = 1) : liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f ≠ 0 := fun h0 ↦ by
    have h1 := sum_normSq_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε hsin_pos.ne' hs f hWf hnorm
    simp only [h0, Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero] at h1; norm_num at h1
  refine ⟨θ, ⟨hθ0, hθ1⟩, ⟨ψp, ψm, hψ_ne 1 (by norm_num), hψ_ne (-1) (by norm_num),
      by simpa [ψp] using
        bridgeEvolution_mulVec_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε (s := 1) (by norm_num) f hWf,
      by simpa [ψm] using
        bridgeEvolution_mulVec_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε (s := -1) (by norm_num) f hWf⟩,
    hspec, hcos_approx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)),
    fun t ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ :=
    hprob hε hε1 hθ0 hθ1 hWf hnorm hcos_approx (fun _ ↦ rfl) (fun _ ↦ rfl) hf_diff t
  have hC2 : C_prob ≤ C := by linarith [le_max_right C_w (2 * C_prob)]
  have halg : 1 - ((a₁ + a₂ * Real.cos ((t : ℝ) * θ)) / (a₁ + a₂)) ^ 2 -
      (Real.sqrt (a₁ * a₂) / (a₁ + a₂) * (1 - Real.cos ((t : ℝ) * θ))) ^ 2 =
      a₂ / (a₁ + a₂) * Real.sin ((t : ℝ) * θ) ^ 2 := by
    have hsin2 : Real.sin ((t : ℝ) * θ) ^ 2 = 1 - Real.cos ((t : ℝ) * θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ((t : ℝ) * θ)]
    rw [hsin2, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [(by positivity : a₁ + a₂ ≠ 0)]; ring
  have hp0 : |findingProb H₁ H₂ ξ₁ ξ₂ ε 0 t - a₂ / (a₁ + a₂) * Real.sin ((t : ℝ) * θ) ^ 2| ≤
      C * ε := by
    rw [findingProb_zero_eq_one_sub H₁ H₂ ξ₁ ξ₂ hε.le hconn₁ h2₁ t, ← halg]
    set p₁ := ((a₁ + a₂ * Real.cos ((t : ℝ) * θ)) / (a₁ + a₂)) ^ 2
    set p₂ := (Real.sqrt (a₁ * a₂) / (a₁ + a₂) * (1 - Real.cos ((t : ℝ) * θ))) ^ 2
    rw [show (1 - findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t - findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t) - (1 - p₁ - p₂) =
        -(findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t - p₁) - (findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t - p₂) by ring]
    exact ((abs_sub _ _).trans (by rw [abs_neg]; linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
  exact ⟨hp1.trans (mul_le_mul_of_nonneg_right hC2 hε.le),
    hp2.trans (mul_le_mul_of_nonneg_right hC2 hε.le), hp0⟩

/-- For connected finite simple graphs `H₁`, `H₂` with `2 ≤ |V₁|, |V₂|`, there exist `ε₀ > 0`
and `C > 0` such that for all `0 < ε < ε₀`, the half-period `π / θ` agrees with
`(π / √2) √(R_eff(|A₁|, |A₂|)) ε^{-1/2}` up to `O(√ε)`, `μ_t(H₂) ≤ p_max + O(ε)` uniformly,
`|μ_{asympPeakTime}(H₂) - p_max| ≤ O(ε)`, and every near-peak time `t ≤ ⌊3π / (2 θ)⌋` (including
the first maximizer `τ` on `[0, ⌊3π / (2 θ)⌋]`) lies within `O(1)` steps of `asympPeakTime`. -/
theorem pulsation_periodicity_window
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ θ : ℝ, (0 < θ ∧ θ < Real.pi / 2) ∧
        (∃ ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ, ψ ≠ 0 ∧
          bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = Complex.exp (Complex.I * (θ : ℂ)) • ψ) ∧
        (∀ μ : ℂ, μ ≠ 1 →
          (∃ ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ, ψ ≠ 0 ∧
            bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = μ • ψ) →
          μ.re ≤ Real.cos θ) ∧
        let p_max : ℝ := 4 * (Fintype.card H₁.Dart : ℝ) * (Fintype.card H₂.Dart : ℝ) /
          ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)) ^ 2
        |Real.pi / θ - (Real.pi / Real.sqrt 2) *
          Real.sqrt (parallelResistance (Fintype.card H₁.Dart : ℝ)
            (Fintype.card H₂.Dart : ℝ)) * ε ^ (-(1 / 2 : ℝ))| ≤ C * Real.sqrt ε ∧
        (∀ t : ℕ, findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t ≤ p_max + C * ε) ∧
        |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 (asympPeakTime H₁ H₂ ε) - p_max| ≤ C * ε ∧
        (∀ t : ℕ, t ≤ Nat.floor (3 * Real.pi / (2 * θ)) →
          findingProb H₁ H₂ ξ₁ ξ₂ ε 2 (asympPeakTime H₁ H₂ ε) ≤
            findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t →
          |(t : ℝ) - (asympPeakTime H₁ H₂ ε : ℝ)| ≤ C) ∧
        ∃ τ : ℕ, τ ≤ Nat.floor (3 * Real.pi / (2 * θ)) ∧
          (∀ s : ℕ, s ≤ Nat.floor (3 * Real.pi / (2 * θ)) →
            findingProb H₁ H₂ ξ₁ ξ₂ ε 2 s ≤ findingProb H₁ H₂ ξ₁ ξ₂ ε 2 τ) ∧
          (∀ s : ℕ, s < τ →
            findingProb H₁ H₂ ξ₁ ξ₂ ε 2 s < findingProb H₁ H₂ ξ₁ ξ₂ ε 2 τ) ∧
          |(τ : ℝ) - (asympPeakTime H₁ H₂ ε : ℝ)| ≤ C ∧
          |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 τ - p_max| ≤ C * ε := by
  classical
  obtain ⟨_, _, ε₀', hε₀', C₁, hC₁, hp⟩ :=
    pulsation_findingProb_asymptotics H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
  have ha₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  set a₁ : ℝ := (Fintype.card H₁.Dart : ℝ); set a₂ : ℝ := (Fintype.card H₂.Dart : ℝ)
  set r : ℝ := 1 / a₁ + 1 / a₂; have hr : 0 < r := by positivity
  set p_max : ℝ := 4 * a₁ * a₂ / (a₁ + a₂) ^ 2
  let C_θ := (Real.pi ^ 4 * r ^ 2 / 12 + 2 * C₁) / Real.sqrt (2 * r)
  let C_pi := Real.pi * ((Real.pi ^ 4 * r ^ 2 / 12 + 2 * C₁) / (r * Real.sqrt (2 * r)))
  let C_t0 := Real.pi * Real.sqrt r * (C_pi + 1); let C_peak := C₁ + C_t0 ^ 2 / 2
  let K₀ := (C_peak + C₁) * (a₁ + a₂) ^ 2 / (a₁ * a₂)
  let C_loc := Real.pi * Real.sqrt (K₀ / 4) / Real.sqrt r + (C_pi + 1)
  let C := max (max C₁ C_pi) (max C_peak C_loc)
  set ε₀ : ℝ := min ε₀' (min 1 (min (r / (2 * (C₁ + 1))) (r / (2 * (C_θ ^ 2 + 1)))))
  refine ⟨ε₀, lt_min hε₀' (lt_min zero_lt_one (lt_min (by positivity) (by positivity))),
    C, lt_of_lt_of_le hC₁ (le_trans (le_max_left _ _) (le_max_left _ _)), fun ε hε hε_lt ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC1_ε2 : C₁ * ε ^ 2 ≤ (r / 2) * ε := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (C₁ + 1))).mp
      (hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) hε.le
  have hCθ_ε : C_θ * ε ≤ Real.sqrt (2 * r) / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (C_θ ^ 2 + 1))).mp
      (hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h2 : (C_θ * ε) ^ 2 ≤ (Real.sqrt (2 * r) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), mul_pow]
      have hε2 : ε ^ 2 ≤ ε := (sq ε).symm ▸ mul_le_of_le_one_right hε.le hε1
      have hCθ_le : C_θ ^ 2 ≤ r / (2 * ε) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact (mul_le_mul hCθ_le hε2 (sq_nonneg ε) (by positivity)).trans_eq
        (by field_simp [hε.ne'])
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C_θ * ε),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * r) / 2)]; exact Real.sqrt_le_sqrt h2
  obtain ⟨θ, ⟨hθ0, hθ1⟩, ⟨ψp, _, hψp_ne, _, hψp_eig, _⟩, hspec_max, hcos_approx, hprob⟩ :=
    hp ε hε (hε_lt.trans_le (min_le_left _ _))
  obtain ⟨hθ_lo, hθ_hi, hθ_diff, hpi_diff, _, _⟩ := theta_pert_bounds hr hC₁.le hε hθ0 hθ1
    (by linarith [(abs_le.mp hcos_approx).2, hC1_ε2])
    (by linarith [(abs_le.mp hcos_approx).1, hC1_ε2]) hcos_approx
  have hub (t : ℕ) : findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t ≤ p_max + C₁ * ε := by
    have h1 := Real.neg_one_le_cos ((t : ℝ) * θ); have h2 := Real.cos_le_one ((t : ℝ) * θ)
    have hbd : (1 - Real.cos ((t : ℝ) * θ)) ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (by linarith) (by linarith : 1 - Real.cos ((t : ℝ) * θ) ≤ 2) 2).trans_eq
        (by norm_num)
    have hcos_le :
        (Real.sqrt (a₁ * a₂) / (a₁ + a₂) * (1 - Real.cos ((t : ℝ) * θ))) ^ 2 ≤ p_max := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by dsimp [p_max]; ring)
    linarith [(abs_le.mp (hprob t).2.1).2]
  set t₀ : ℕ := asympPeakTime H₁ H₂ ε
  obtain ⟨hReff_eq, ht0_eq, _, _, hpeak⟩ := asympPeakTime_angle_and_peak H₁ H₂ ξ₁ ξ₂
    hconn₁ h2₁ hconn₂ h2₂ hε hε1 hθ0 (by positivity) hθ_hi hpi_diff (hprob t₀).2.1
  have hpeak' : |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t₀ - p_max| ≤ C_peak * ε := by
    simpa [p_max, a₁, a₂, r, C_peak, C_t0, C_pi] using hpeak
  set N : ℕ := Nat.floor (3 * Real.pi / (2 * θ))
  have ht0_le_N : t₀ ≤ N := by
    have hθ_ub : θ ≤ (3 / 2) * Real.sqrt (2 * r * ε) := by
      have h1 := (abs_le.mp hθ_diff).2
      have h2 := mul_le_mul_of_nonneg_right hCθ_ε (Real.sqrt_nonneg ε)
      rw [Real.sqrt_mul (by positivity) ε] at *; linarith
    have hpi_le : Real.pi / Real.sqrt (2 * r * ε) ≤ 3 * Real.pi / (2 * θ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
      exact (by gcongr : Real.pi * (2 * θ) ≤
        Real.pi * (2 * ((3 / 2) * Real.sqrt (2 * r * ε)))).trans_eq (by ring)
    exact Nat.le_floor (ht0_eq.1.trans hpi_le)
  have ht0_pi_1 : |Real.pi / θ - (t₀ : ℝ)| ≤ C_pi + 1 := by
    have hsq1 : Real.sqrt ε ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε1
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ C_pi) hsq1]
  have hloc (t : ℕ) (htN : t ≤ N)
      (hge : findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t₀ ≤ findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t) :
      |(t : ℝ) - (t₀ : ℝ)| ≤ C_loc :=
    peak_window_loc_bound ha₁ ha₂ hr hε hθ0 (by positivity) hC₁.le hθ_lo ht0_pi_1 htN hge
      (by have := (abs_le.mp hpeak').1; linarith) (hprob t).2.1
  have hex_max : ∃ s : ℕ, s ≤ N ∧
      ∀ u : ℕ, u ≤ N → findingProb H₁ H₂ ξ₁ ξ₂ ε 2 u ≤ findingProb H₁ H₂ ξ₁ ξ₂ ε 2 s := by
    obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image (Finset.range (N + 1))
      (findingProb H₁ H₂ ξ₁ ξ₂ ε 2) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    exact ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem),
      fun u hu ↦ hs_max u (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))⟩
  let τ : ℕ := Nat.find hex_max; obtain ⟨hτ_le, hτ_max⟩ := Nat.find_spec hex_max
  have hτ_strict : ∀ s : ℕ, s < τ →
      findingProb H₁ H₂ ξ₁ ξ₂ ε 2 s < findingProb H₁ H₂ ξ₁ ξ₂ ε 2 τ := fun s hs_lt ↦ by
    by_contra hle; push Not at hle
    exact Nat.find_min hex_max hs_lt ⟨hs_lt.le.trans hτ_le, fun u hu ↦ (hτ_max u hu).trans hle⟩
  have hτ_peak : |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 τ - p_max| ≤ C_peak * ε := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [(abs_le.mp hpeak').1, hτ_max t₀ ht0_le_N]
    · have hhi : C₁ ≤ C_peak := le_add_of_nonneg_right (by positivity)
      linarith [hub τ, mul_le_mul_of_nonneg_right hhi hε.le]
  have hC1_le : C₁ ≤ C := by simp [C, le_max_of_le_left]
  have hCpi_le : C_pi ≤ C := by simp [C, le_max_of_le_left]
  have hCpeak_le : C_peak ≤ C := by simp [C, le_max_of_le_right]
  have hCloc_le : C_loc ≤ C := by simp [C, le_max_of_le_right]
  refine ⟨θ, ⟨hθ0, hθ1⟩, ⟨ψp, hψp_ne, hψp_eig⟩,
    fun μ hμ1 ⟨ψ, hψ, heig⟩ ↦ (hspec_max μ ψ hψ heig hμ1).1, ?_,
    fun t ↦ (hub t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hC1_le hε.le) p_max),
    hpeak'.trans (mul_le_mul_of_nonneg_right hCpeak_le hε.le),
    fun t htN hge ↦ (hloc t htN hge).trans hCloc_le,
    ⟨τ, hτ_le, hτ_max, hτ_strict, (hloc τ hτ_le (hτ_max t₀ ht0_le_N)).trans hCloc_le,
      hτ_peak.trans (mul_le_mul_of_nonneg_right hCpeak_le hε.le)⟩⟩
  rw [hReff_eq]; exact hpi_diff.trans (mul_le_mul_of_nonneg_right hCpi_le (Real.sqrt_nonneg ε))

/-- When `|A₁| = |A₂|`, the asymptotic finding probabilities simplify to `cos⁴(t θ / 2)` and
`sin⁴(t θ / 2)`, with `μ_{asympPeakTime}(H₂) = 1 + O(ε)` and `μ_{asympPeakTime}(H₁) = O(ε)`. -/
theorem pulsation_same_arc_card
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    (hcard : Fintype.card H₁.Dart = Fintype.card H₂.Dart) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ θ : ℝ, (0 < θ ∧ θ < Real.pi / 2) ∧
        (∃ ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ, ψ ≠ 0 ∧
          bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = Complex.exp (Complex.I * (θ : ℂ)) • ψ) ∧
        (∀ μ : ℂ, μ ≠ 1 →
          (∃ ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ, ψ ≠ 0 ∧
            bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = μ • ψ) →
          μ.re ≤ Real.cos θ) ∧
        |Real.cos θ - (1 - (2 / (Fintype.card H₁.Dart : ℝ)) * ε)| ≤ C * ε ^ 2 ∧
        (∀ t : ℕ,
          |findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t - Real.cos ((t : ℝ) * θ / 2) ^ 4| ≤ C * ε ∧
          |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t - Real.sin ((t : ℝ) * θ / 2) ^ 4| ≤ C * ε) ∧
        |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 (asympPeakTime H₁ H₂ ε) - 1| ≤ C * ε ∧
        findingProb H₁ H₂ ξ₁ ξ₂ ε 1 (asympPeakTime H₁ H₂ ε) ≤ C * ε := by
  obtain ⟨_, _, ε₀', hε₀', C₁, hC₁, hp⟩ :=
    pulsation_findingProb_asymptotics H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
  have ha₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  set a₁ : ℝ := (Fintype.card H₁.Dart : ℝ)
  have ha₂_eq : (Fintype.card H₂.Dart : ℝ) = a₁ := Nat.cast_inj.mpr hcard.symm
  set r : ℝ := 2 / a₁; have hr : 0 < r := by positivity
  let C_pi := Real.pi * ((Real.pi ^ 4 * r ^ 2 / 12 + 2 * C₁) / (r * Real.sqrt (2 * r)))
  let C_t0 := Real.pi * Real.sqrt r * (C_pi + 1); let C_peak := C₁ + C_t0 ^ 2 / 2
  set C : ℝ := max C₁ C_peak; set ε₀ : ℝ := min ε₀' (min 1 (r / (2 * (C₁ + 1))))
  refine ⟨ε₀, lt_min hε₀' (lt_min zero_lt_one (by positivity)),
    C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun ε hε hε_lt ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC1_ε : C₁ * ε ≤ r / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (C₁ + 1))).mp
      (hε_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  obtain ⟨θ, ⟨hθ0, hθ1⟩, ⟨ψp, _, hψp_ne, _, hψp_eig, _⟩, hspec_max, hcos_approx, hprob⟩ :=
    hp ε hε (hε_lt.trans_le (min_le_left _ _))
  have hr_eq : 1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ) = r := by
    rw [ha₂_eq]; dsimp [r]; ring
  rw [hr_eq] at hcos_approx
  obtain ⟨_, hθ_hi, _, hpi_diff, _, _⟩ := theta_pert_bounds hr hC₁.le hε hθ0 hθ1
    (by nlinarith [(abs_le.mp hcos_approx).2])
    (by nlinarith [(abs_le.mp hcos_approx).1]) hcos_approx
  set t₀ : ℕ := asympPeakTime H₁ H₂ ε
  obtain ⟨_, _, _, _, hpeak⟩ := asympPeakTime_angle_and_peak H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
    hε hε1 hθ0 (by positivity) (hr_eq.symm ▸ hθ_hi) (hr_eq.symm ▸ hpi_diff) (hprob t₀).2.1
  have hpmax_one : 4 * a₁ * (Fintype.card H₂.Dart : ℝ) /
      (a₁ + (Fintype.card H₂.Dart : ℝ)) ^ 2 = 1 := by rw [ha₂_eq]; field_simp [ha₁.ne']; ring
  rw [hpmax_one, hr_eq] at hpeak
  have hpeak' : |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t₀ - 1| ≤ C_peak * ε := by
    simpa [C_peak, C_t0, C_pi] using hpeak
  have hpeak1 : findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t₀ ≤ C_peak * ε := by
    have hsum := findingProb_sum_eq_one H₁ H₂ ξ₁ ξ₂ hε.le hconn₁ h2₁ t₀
    have h0 := findingProb_nonneg H₁ H₂ ξ₁ ξ₂ ε 0 t₀; linarith [(abs_le.mp hpeak').1]
  refine ⟨θ, ⟨hθ0, hθ1⟩, ⟨ψp, hψp_ne, hψp_eig⟩,
    fun μ hμ1 ⟨ψ, hψ, heig⟩ ↦ (hspec_max μ ψ hψ heig hμ1).1,
    hcos_approx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)), fun t ↦ ?_,
    hpeak'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le),
    hpeak1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)⟩
  obtain ⟨hp1, hp2, _⟩ := hprob t; rw [ha₂_eq] at hp1 hp2
  have hc := Real.cos_two_mul ((t : ℝ) * θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hc
  have hcos4 : ((a₁ + a₁ * Real.cos ((t : ℝ) * θ)) / (a₁ + a₁)) ^ 2 =
      Real.cos ((t : ℝ) * θ / 2) ^ 4 := by rw [hc]; field_simp [ha₁.ne']; ring
  have hsin4 : (Real.sqrt (a₁ * a₁) / (a₁ + a₁) * (1 - Real.cos ((t : ℝ) * θ))) ^ 2 =
      Real.sin ((t : ℝ) * θ / 2) ^ 4 := by
    have hsc := Real.sin_sq_add_cos_sq ((t : ℝ) * θ / 2)
    rw [show 1 - Real.cos ((t : ℝ) * θ) = 2 * Real.sin ((t : ℝ) * θ / 2) ^ 2 by linarith,
      mul_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [ha₁.ne']; ring
  rw [hcos4] at hp1; rw [hsin4] at hp2
  exact ⟨hp1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le),
    hp2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)⟩

end MainTheorems

/-! ### 4. Concrete Non-Vacuity Intended-Domain Witnesses -/

section ConcreteWitnesses

private lemma card_cycleGraph_dart_three_le (n : ℕ) :
    Fintype.card (SimpleGraph.cycleGraph (n + 3)).Dart = 2 * (n + 3) := by
  rw [← sum_degrees_eq_card_dart_nat]; simp [SimpleGraph.cycleGraph_degree_three_le]; ring

/-- Unconditional pulsation witness on `C₄ ⋈ C₅` (`|A₁| = 8`, `|A₂| = 10`) at `(0, 0)`,
instantiating `pulsation_findingProb_asymptotics` and `pulsation_periodicity_window`. -/
theorem c4_c5_pulsation_witness :
    let C₄ := SimpleGraph.cycleGraph 4; let C₅ := SimpleGraph.cycleGraph 5
    Fintype.card C₄.Dart = 8 ∧ Fintype.card C₅.Dart = 10 ∧
    (∃ γ > 0, ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ θ : ℝ, (0 < θ ∧ θ < Real.pi / 2) ∧
        (∃ ψp ψm : (bridgeGraph C₄ C₅ 0 0).Dart → ℂ, ψp ≠ 0 ∧ ψm ≠ 0 ∧
          bridgeEvolution C₄ C₅ 0 0 ε *ᵥ ψp = Complex.exp (Complex.I * (θ : ℂ)) • ψp ∧
          bridgeEvolution C₄ C₅ 0 0 ε *ᵥ ψm = Complex.exp (-Complex.I * (θ : ℂ)) • ψm) ∧
        (∀ (μ : ℂ) (ψ : (bridgeGraph C₄ C₅ 0 0).Dart → ℂ),
          ψ ≠ 0 → bridgeEvolution C₄ C₅ 0 0 ε *ᵥ ψ = μ • ψ → μ ≠ 1 →
          μ.re ≤ Real.cos θ ∧ (μ ≠ Complex.exp (Complex.I * (θ : ℂ)) →
            μ ≠ Complex.exp (-Complex.I * (θ : ℂ)) → μ.re ≤ 1 - γ / 2)) ∧
        |Real.cos θ - (1 - (1 / (Fintype.card C₄.Dart : ℝ) +
          1 / (Fintype.card C₅.Dart : ℝ)) * ε)| ≤ C * ε ^ 2 ∧
        ∀ t : ℕ,
          |findingProb C₄ C₅ 0 0 ε 1 t - (((Fintype.card C₄.Dart : ℝ) +
            (Fintype.card C₅.Dart : ℝ) * Real.cos ((t : ℝ) * θ)) /
            ((Fintype.card C₄.Dart : ℝ) + (Fintype.card C₅.Dart : ℝ))) ^ 2| ≤ C * ε ∧
          |findingProb C₄ C₅ 0 0 ε 2 t -
            (Real.sqrt ((Fintype.card C₄.Dart : ℝ) * (Fintype.card C₅.Dart : ℝ)) /
            ((Fintype.card C₄.Dart : ℝ) + (Fintype.card C₅.Dart : ℝ)) *
            (1 - Real.cos ((t : ℝ) * θ))) ^ 2| ≤ C * ε ∧
          |findingProb C₄ C₅ 0 0 ε 0 t - ((Fintype.card C₅.Dart : ℝ) /
            ((Fintype.card C₄.Dart : ℝ) + (Fintype.card C₅.Dart : ℝ)) *
            Real.sin ((t : ℝ) * θ) ^ 2)| ≤ C * ε) ∧
    (∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ θ : ℝ, (0 < θ ∧ θ < Real.pi / 2) ∧
        (∃ ψ : (bridgeGraph C₄ C₅ 0 0).Dart → ℂ, ψ ≠ 0 ∧
          bridgeEvolution C₄ C₅ 0 0 ε *ᵥ ψ = Complex.exp (Complex.I * (θ : ℂ)) • ψ) ∧
        (∀ μ : ℂ, μ ≠ 1 → (∃ ψ : (bridgeGraph C₄ C₅ 0 0).Dart → ℂ, ψ ≠ 0 ∧
          bridgeEvolution C₄ C₅ 0 0 ε *ᵥ ψ = μ • ψ) → μ.re ≤ Real.cos θ) ∧
        let p_max : ℝ := 4 * (Fintype.card C₄.Dart : ℝ) * (Fintype.card C₅.Dart : ℝ) /
          ((Fintype.card C₄.Dart : ℝ) + (Fintype.card C₅.Dart : ℝ)) ^ 2
        |Real.pi / θ - (Real.pi / Real.sqrt 2) * Real.sqrt (parallelResistance
          (Fintype.card C₄.Dart : ℝ) (Fintype.card C₅.Dart : ℝ)) * ε ^ (-(1 / 2 : ℝ))| ≤
          C * Real.sqrt ε ∧
        (∀ t : ℕ, findingProb C₄ C₅ 0 0 ε 2 t ≤ p_max + C * ε) ∧
        |findingProb C₄ C₅ 0 0 ε 2 (asympPeakTime C₄ C₅ ε) - p_max| ≤ C * ε ∧
        (∀ t : ℕ, t ≤ Nat.floor (3 * Real.pi / (2 * θ)) →
          findingProb C₄ C₅ 0 0 ε 2 (asympPeakTime C₄ C₅ ε) ≤
            findingProb C₄ C₅ 0 0 ε 2 t →
          |(t : ℝ) - (asympPeakTime C₄ C₅ ε : ℝ)| ≤ C) ∧
        ∃ τ : ℕ, τ ≤ Nat.floor (3 * Real.pi / (2 * θ)) ∧
          (∀ s : ℕ, s ≤ Nat.floor (3 * Real.pi / (2 * θ)) →
            findingProb C₄ C₅ 0 0 ε 2 s ≤ findingProb C₄ C₅ 0 0 ε 2 τ) ∧
          (∀ s : ℕ, s < τ → findingProb C₄ C₅ 0 0 ε 2 s < findingProb C₄ C₅ 0 0 ε 2 τ) ∧
          |(τ : ℝ) - (asympPeakTime C₄ C₅ ε : ℝ)| ≤ C ∧
          |findingProb C₄ C₅ 0 0 ε 2 τ - p_max| ≤ C * ε) := by
  intro C₄ C₅; exact ⟨card_cycleGraph_dart_three_le 1, card_cycleGraph_dart_three_le 2,
    pulsation_findingProb_asymptotics C₄ C₅ 0 0 (SimpleGraph.connected_cycleGraph_add_one (n := 3))
      (by decide) (SimpleGraph.connected_cycleGraph_add_one (n := 4)) (by decide),
    pulsation_periodicity_window C₄ C₅ 0 0 (SimpleGraph.connected_cycleGraph_add_one (n := 3))
      (by decide) (SimpleGraph.connected_cycleGraph_add_one (n := 4)) (by decide)⟩

/-- Unconditional equal-arc-count witness on `K₆ ⋈ C₁₅` (`|A₁| = |A₂| = 30`) at `(0, 0)`,
instantiating `pulsation_same_arc_card`. -/
theorem k6_c15_same_arc_witness :
    let K₆ := (⊤ : SimpleGraph (Fin 6)); let C₁₅ := SimpleGraph.cycleGraph 15
    Fintype.card K₆.Dart = 30 ∧ Fintype.card C₁₅.Dart = 30 ∧
    (∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ θ : ℝ, (0 < θ ∧ θ < Real.pi / 2) ∧
        (∃ ψ : (bridgeGraph K₆ C₁₅ 0 0).Dart → ℂ, ψ ≠ 0 ∧
          bridgeEvolution K₆ C₁₅ 0 0 ε *ᵥ ψ = Complex.exp (Complex.I * (θ : ℂ)) • ψ) ∧
        (∀ μ : ℂ, μ ≠ 1 → (∃ ψ : (bridgeGraph K₆ C₁₅ 0 0).Dart → ℂ, ψ ≠ 0 ∧
          bridgeEvolution K₆ C₁₅ 0 0 ε *ᵥ ψ = μ • ψ) → μ.re ≤ Real.cos θ) ∧
        |Real.cos θ - (1 - (2 / (Fintype.card K₆.Dart : ℝ)) * ε)| ≤ C * ε ^ 2 ∧
        (∀ t : ℕ, |findingProb K₆ C₁₅ 0 0 ε 1 t - Real.cos ((t : ℝ) * θ / 2) ^ 4| ≤ C * ε ∧
          |findingProb K₆ C₁₅ 0 0 ε 2 t - Real.sin ((t : ℝ) * θ / 2) ^ 4| ≤ C * ε) ∧
        |findingProb K₆ C₁₅ 0 0 ε 2 (asympPeakTime K₆ C₁₅ ε) - 1| ≤ C * ε ∧
        findingProb K₆ C₁₅ 0 0 ε 1 (asympPeakTime K₆ C₁₅ ε) ≤ C * ε) := by
  intro K₆ C₁₅
  have hk6 : Fintype.card K₆.Dart = 30 := by
    rw [← sum_degrees_eq_card_dart_nat]; simp [show ∀ v : Fin 6, K₆.degree v = 5 from by decide]
  have hc15 : Fintype.card C₁₅.Dart = 30 := card_cycleGraph_dart_three_le 12
  have hconn6 : K₆.Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ .refl _ else SimpleGraph.Adj.reachable h⟩
  exact ⟨hk6, hc15, pulsation_same_arc_card K₆ C₁₅ 0 0 hconn6 (by decide)
    (SimpleGraph.connected_cycleGraph_add_one (n := 14)) (by decide) (hk6.trans hc15.symm)⟩

end ConcreteWitnesses

end Papers.arxiv_2511_12872
