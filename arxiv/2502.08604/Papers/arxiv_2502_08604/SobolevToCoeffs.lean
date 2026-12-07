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
public import Papers.arxiv_2502_08604.IsolatedPoleDecay
public import Papers.arxiv_2502_08604.LaxPair
public import Papers.arxiv_2502_08604.SobolevBridges
public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev

import Papers.arxiv_2502_08604.ScatteringConditions
import Papers.arxiv_2502_08604.SobolevScattering
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Sobolev Convergence Implies Coefficient Convergence (Appendix C)

Formalization under standard Lean axioms of the main coefficient-convergence and spins-to-zero
theorems of Appendix C ("Convergence in Sobolev norm implies convergence in coefficients") of
Gaspard Ohlmann, "Scattering of Rational Solutions to the Half-Wave Maps Equation"
(`arXiv:2502.08604`), building on `IsolatedPoleDecay`:
1. Main coefficient-convergence theorems for distinct-speed (`Case I`) and equal-speed
   (`Case II`) asymptotic regimes, together with the Lax-spectrum variant via Rouché's theorem.
2. Exact $\dot{H}^{1/2}(\mathbb{R})$ norm conservation along rational HWM solutions
   (`homSobolevNorm_ratSolPerturb_half_const`), the obstruction to $\dot{H}^{1/2}$ decay for
   nontrivial rational HWM solutions (`not_tendsto_sobolev_zero_of_pos`), and the spins-to-zero
   theorems for general rational functions with separated poles or distinct real eigenvalues
   (`theorem_sobolevToZero_implies_spinsToZero_of_sep`,
   `theorem_sobolevToZero_implies_spinsToZero_of_sep_ratSolPerturb`,
   `theorem_sobolevToZero_implies_spinsToZero_of_distinctRealEigenvalues`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open MeasureTheory Filter Topology Finset FourierTransform
open scoped ComplexConjugate

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (u : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ u, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ u, f i t) atTop (𝓝 (∑ i ∈ u, a i)) := by
  classical induction u using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x u hx ih =>
    simp only [sum_insert hx]
    exact (hf x (mem_insert_self x u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ r, f (σ r) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hinf : (Set.ofPred (fun n ↦ f n = a)).Infinite := Set.infinite_coe_iff.mp ha
  exact ⟨a, Nat.nth (fun n ↦ f n = a), Nat.nth_strictMono hinf, Nat.nth_mem_of_infinite hinf⟩

private lemma vec2_im_pos {z₁ z₂ : ℂ} (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im) (j : Fin 2) :
    0 < (![z₁, z₂] j).im := by fin_cases j <;> simpa

private def offDiagSep {N : ℕ} {α : Type*} [PseudoMetricSpace α] (f : Fin N → α) : ℝ :=
  if h : (univ : Finset (Fin N)).offDiag.Nonempty then
    univ.offDiag.inf' h (fun p ↦ dist (f p.1) (f p.2)) else 1

private lemma offDiagSep_pos {N : ℕ} {α : Type*} [MetricSpace α] {f : Fin N → α}
    (hf : Function.Injective f) : 0 < offDiagSep f := by
  dsimp only [offDiagSep]; split_ifs with h
  · exact (lt_inf'_iff h).mpr fun p hp ↦ dist_pos.mpr fun heq ↦ (mem_offDiag.mp hp).2.2 (hf heq)
  · exact one_pos

private lemma offDiagSep_le {N : ℕ} {α : Type*} [PseudoMetricSpace α] (f : Fin N → α)
    {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) : offDiagSep f ≤ dist (f j₁) (f j₂) := by
  have hmem : (j₁, j₂) ∈ (univ : Finset (Fin N)).offDiag :=
    mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hne⟩
  dsimp only [offDiagSep]; split_ifs with h
  · exact inf'_le (f := fun p : Fin N × Fin N ↦ dist (f p.1) (f p.2)) hmem
  · exact (h ⟨(j₁, j₂), hmem⟩).elim

private def cauchyTerm (p₁ p₂ : Fin 3 → ℂ) (q₁ q₂ : ℂ) : ℝ :=
  (-2 * Real.pi * dotProduct p₁ (vecConj p₂) / (q₁ - conj q₂) ^ 2).re

private lemma tendsto_cauchyTerm_same_speed {v : ℝ} {p₁ p₂ : ℕ → Fin 3 → ℂ} {P₁ P₂ : Fin 3 → ℂ}
    {q₁ q₂ : ℕ → ℂ} {L₁ L₂ : ℂ} (hL₁ : 0 < L₁.im) (hL₂ : 0 < L₂.im) {t : ℕ → ℝ}
    (hp₁ : Tendsto p₁ atTop (𝓝 P₁)) (hp₂ : Tendsto p₂ atTop (𝓝 P₂))
    (hq₁ : Tendsto (fun r ↦ q₁ r - ((v * t r : ℝ) : ℂ)) atTop (𝓝 L₁))
    (hq₂ : Tendsto (fun r ↦ q₂ r - ((v * t r : ℝ) : ℂ)) atTop (𝓝 L₂)) :
    Tendsto (fun r ↦ cauchyTerm (p₁ r) (p₂ r) (q₁ r) (q₂ r)) atTop
      (𝓝 (cauchyTerm P₁ P₂ L₁ L₂)) := by
  have heq : ∀ r, cauchyTerm (p₁ r) (p₂ r) (q₁ r) (q₂ r) = cauchyTerm (p₁ r) (p₂ r)
      (q₁ r - ((v * t r : ℝ) : ℂ)) (q₂ r - ((v * t r : ℝ) : ℂ)) := fun r ↦ by
    simp only [cauchyTerm, map_sub, Complex.conj_ofReal, sub_sub_sub_cancel_right]
  simp_rw [heq]; refine Complex.continuous_re.continuousAt.tendsto.comp ?_
  have hdot : Tendsto (fun r ↦ dotProduct (p₁ r) (vecConj (p₂ r))) atTop
      (𝓝 (dotProduct P₁ (vecConj P₂))) := by
    simp only [dotProduct, Fin.sum_univ_three]
    have hc : ∀ i : Fin 3, Tendsto (fun r ↦ conj (p₂ r i)) atTop (𝓝 (conj (P₂ i))) := fun i ↦
      Complex.continuous_conj.continuousAt.tendsto.comp
        ((continuous_apply i).continuousAt.tendsto.comp hp₂)
    exact ((((continuous_apply 0).continuousAt.tendsto.comp hp₁).mul (hc 0)).add
      (((continuous_apply 1).continuousAt.tendsto.comp hp₁).mul (hc 1))).add
      (((continuous_apply 2).continuousAt.tendsto.comp hp₁).mul (hc 2))
  have hden_ne : (L₁ - conj L₂) ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ by
    have := congr_arg Complex.im h0; simp at this; linarith
  exact (tendsto_const_nhds.mul hdot).div ((hq₁.sub
    (Complex.continuous_conj.continuousAt.tendsto.comp hq₂)).pow 2) hden_ne

/-! ### 4. Main Coefficient-Convergence Theorems (Appendix C, Cases I & II) -/

private lemma continuous_poles_of_sol {N : ℕ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) : Continuous x :=
  continuous_pi_iff.mpr fun j ↦ continuous_iff_continuousAt.mpr fun t ↦
    (hsol.hasDerivAt_pole t j).continuousAt

private lemma exists_perm_ball_at {N : ℕ} {r : ℝ} {x z : Fin N → ℂ}
    (hdisj : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → 2 * r ≤ ‖z k₁ - z k₂‖)
    (hcov : ∀ k : Fin N, ∃ j : Fin N, x j ∈ Metric.ball (z k) r) :
    ∃ φ : Equiv.Perm (Fin N), ∀ j : Fin N, x j ∈ Metric.ball (z (φ j)) r := by
  choose ψ hψ using hcov
  have hψ_inj : Function.Injective ψ := fun k₁ k₂ heq ↦ by
    by_contra hne
    have h1 : ‖x (ψ k₁) - z k₁‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hψ k₁
    have h2 : ‖x (ψ k₂) - z k₂‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hψ k₂
    have h3 := hdisj k₁ k₂ hne; rw [heq] at h1
    have htri := norm_sub_le (x (ψ k₂) - z k₂) (x (ψ k₂) - z k₁)
    rw [show (x (ψ k₂) - z k₂) - (x (ψ k₂) - z k₁) = z k₁ - z k₂ by ring] at htri
    linarith
  let e := Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
  exact ⟨e.symm, fun j ↦ by
    have hj := hψ (e.symm j); rwa [show ψ (e.symm j) = j from e.apply_symm_apply j] at hj⟩

private lemma exists_perm_matching_ball_of_sep {N : ℕ} {T₀ r : ℝ} (_hr : 0 < r)
    {x z : ℝ → Fin N → ℂ} (hx : Continuous x) (hz : Continuous z)
    (hdisj : ∀ t > T₀, ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → 2 * r ≤ ‖z t k₁ - z t k₂‖)
    (hcov : ∀ t ≥ T₀ + 1, ∀ k : Fin N, ∃ j : Fin N, x t j ∈ Metric.ball (z t k) r) :
    ∃ φ : Equiv.Perm (Fin N),
      ∀ t ≥ T₀ + 1, ∀ j : Fin N, x t j ∈ Metric.ball (z t (φ j)) r := by
  have hbij : ∀ t ≥ T₀ + 1, ∃ φ : Equiv.Perm (Fin N),
      ∀ j : Fin N, x t j ∈ Metric.ball (z t (φ j)) r := fun t ht ↦
    exists_perm_ball_at (hdisj t (by linarith)) (hcov t ht)
  obtain ⟨φ, hφ0⟩ := hbij (T₀ + 1) le_rfl
  let U : Set ℝ := Set.Ioi T₀ ∩ ⋂ j : Fin N, {t : ℝ | ‖x t j - z t (φ j)‖ < r}
  let V : Set ℝ := Set.Ioi T₀ ∩
    ⋃ (p : {p : Fin N × Fin N // p.2 ≠ φ p.1}), {t : ℝ | ‖x t p.1.1 - z t p.1.2‖ < r}
  have hU_open : IsOpen U := isOpen_Ioi.inter <| isOpen_iInter_of_finite fun j ↦
    isOpen_lt (((continuous_apply j).comp hx).sub ((continuous_apply (φ j)).comp hz)).norm
      continuous_const
  have hV_open : IsOpen V := isOpen_Ioi.inter <| isOpen_iUnion fun p ↦
    isOpen_lt (((continuous_apply p.1.1).comp hx).sub ((continuous_apply p.1.2).comp hz)).norm
      continuous_const
  have hUV : Disjoint U V := Set.disjoint_left.mpr fun t ⟨ht_gt, htU⟩ ⟨_, htV⟩ ↦ by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at htU
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at htV
    obtain ⟨⟨⟨j, k⟩, hne⟩, ht_jk⟩ := htV
    have htri := norm_sub_le (x t j - z t k) (x t j - z t (φ j))
    rw [show (x t j - z t k) - (x t j - z t (φ j)) = z t (φ j) - z t k by ring] at htri
    linarith [hdisj t ht_gt (φ j) k hne.symm, htU j, ht_jk]
  have hsub : Set.Ici (T₀ + 1) ⊆ U ∪ V := fun t ht ↦ by
    obtain ⟨φt, hφt⟩ := hbij t ht; have hgt : T₀ < t := by linarith [Set.mem_Ici.mp ht]
    by_cases heq : φt = φ
    · left; exact ⟨hgt, Set.mem_iInter.mpr fun j ↦ by
        simpa [heq, Metric.mem_ball, dist_eq_norm] using hφt j⟩
    · right; obtain ⟨j, hj⟩ : ∃ j, φt j ≠ φ j := by
        by_contra h; push Not at h; exact heq (Equiv.ext h)
      exact ⟨hgt, Set.mem_iUnion.mpr ⟨⟨(j, φt j), hj⟩, by
        simpa [Metric.mem_ball, dist_eq_norm] using hφt j⟩⟩
  have hne : (Set.Ici (T₀ + 1) ∩ U).Nonempty := ⟨T₀ + 1, le_rfl, show T₀ < T₀ + 1 by linarith,
    Set.mem_iInter.mpr fun j ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hφ0 j⟩
  have hres := isPreconnected_Ici.subset_left_of_subset_union hU_open hV_open hUV hsub hne
  refine ⟨φ, fun t ht j ↦ ?_⟩
  simpa [Metric.mem_ball, dist_eq_norm] using Set.mem_iInter.mp (hres ht).2 j

private lemma exists_perm_tendsto_pole_of_sep {N : ℕ} (hN : 0 < N) (s : ℝ → Fin N → Fin 3 → ℂ)
    (x : ℝ → Fin N → ℂ) (hx : Continuous x) (hx_im : ∀ t j, 0 < (x t j).im)
    {S_bd : ℝ} (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd)
    (C : Fin N → Fin 3 → ℂ) (hC_ne : ∀ j, C j ≠ 0) (z : ℝ → Fin N → ℂ) (hz : Continuous z)
    (hz_im : ∀ t j, 0 < (z t j).im) {T_sep M_z δ : ℝ}
    (hMz : ∀ t ≥ T_sep, ∀ j, (z t j).im ≤ M_z) (hδ : 0 < δ)
    (hz_sep : ∀ t ≥ T_sep, ∀ k₁ k₂, k₁ ≠ k₂ → δ ≤ ‖z t k₁ - z t k₂‖)
    (hsob : Tendsto (fun t ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x t) (hx_im t) - ratSolNegLp C (z t) (hz_im t))) atTop (𝓝 0)) :
    ∃ φ : Equiv.Perm (Fin N), ∀ j, Tendsto (fun t ↦ x t j - z t (φ j)) atTop (𝓝 0) := by
  have hcov : ∀ ε > 0, ∃ T ≥ T_sep, ∀ t ≥ T, ∀ k : Fin N, ∃ j : Fin N, ‖x t j - z t k‖ < ε := by
    intro ε hε; by_contra hnot; push Not at hnot
    choose t₀ ht₀_ge hk₀ hdist using fun n : ℕ ↦ hnot (max T_sep (n : ℝ)) (le_max_left _ _)
    have ht₀_T : ∀ n, T_sep ≤ t₀ n := fun n ↦ (le_max_left _ _).trans (ht₀_ge n)
    have ht₀_top : Tendsto t₀ atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (le_max_right T_sep _).trans (ht₀_ge n))
        tendsto_natCast_atTop_atTop
    obtain ⟨k₀, σ, hσ_mono, hσ_eq⟩ := exists_strictMono_const_of_finite hk₀
    have hinf := inf_dist_tendsto_zero_of_isolated hN (fun r ↦ s (t₀ (σ r))) (fun r ↦ x (t₀ (σ r)))
      (fun r ↦ hx_im (t₀ (σ r))) (fun r ↦ hs_bd (t₀ (σ r))) C hC_ne (fun r ↦ z (t₀ (σ r)))
      (fun r ↦ hz_im (t₀ (σ r))) (fun r ↦ hMz _ (ht₀_T (σ r))) hδ
      (fun r ↦ hz_sep _ (ht₀_T (σ r))) (hsob.comp (ht₀_top.comp hσ_mono.tendsto_atTop)) k₀
    have hle : ε ≤ 0 := ge_of_tendsto hinf (.of_forall fun r ↦ by
      rw [le_inf'_iff]; intro j _; rw [norm_sub_rev, ← hσ_eq r]; exact hdist (σ r) j)
    linarith
  obtain ⟨T₀, hT₀_ge, hT₀⟩ := hcov (δ / 3) (by linarith)
  obtain ⟨φ, hφ_ball⟩ := exists_perm_matching_ball_of_sep (T₀ := T₀) (r := δ / 3) (by linarith)
    hx hz (fun t ht k₁ k₂ hne ↦ by linarith [hz_sep t (hT₀_ge.trans ht.le) k₁ k₂ hne])
    (fun t ht k ↦ let ⟨j, hj⟩ := hT₀ t (by linarith) k
      ⟨j, by simpa [Metric.mem_ball, dist_eq_norm] using hj⟩)
  refine ⟨φ, fun j ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨T₁, -, hT₁⟩ := hcov (min ε (δ / 3)) (lt_min hε (by linarith))
  refine ⟨max (T₀ + 1) T₁, fun t ht ↦ ?_⟩
  obtain ⟨j', hj'⟩ := hT₁ t ((le_max_right _ _).trans ht) (φ j)
  have hj'_eq : j' = j := by
    by_contra hne
    have h1 := hφ_ball t ((le_max_left _ _).trans ht) j'; rw [Metric.mem_ball, dist_eq_norm] at h1
    have h2 := hz_sep t (hT₀_ge.trans (by linarith [(le_max_left (T₀ + 1) T₁).trans ht]))
      (φ j') (φ j) (fun h ↦ hne (φ.injective h))
    have htri := norm_sub_le (x t j' - z t (φ j)) (x t j' - z t (φ j'))
    rw [show (x t j' - z t (φ j)) - (x t j' - z t (φ j')) = z t (φ j') - z t (φ j) by ring] at htri
    linarith [min_le_right ε (δ / 3)]
  rw [hj'_eq] at hj'; simpa only [dist_zero_right] using hj'.trans_le (min_le_left _ _)

/-- Appendix C Theorem (`arXiv:2502.08604`, L2662–2689), Case II: equal asymptotic speeds
$v_j = v$ and pairwise distinct limiting poles $y_j$ with $C_j \ne 0$. -/
theorem theorem_sobolevToCoeffs_caseII {N : ℕ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) {S_bd : ℝ}
    (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd) (v : ℝ) (C : Fin N → Fin 3 → ℂ)
    (hC_ne : ∀ j, C j ≠ 0) (y : Fin N → ℂ) (hy_im : ∀ j, 0 < (y j).im)
    (hy_inj : Function.Injective y)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) -
        ratSolPerturbLp C (fun j ↦ y j + ((v * t : ℝ) : ℂ)) (fun j ↦ by simpa using hy_im j)))
      atTop (𝓝 0)) :
    ∃ φ : Equiv.Perm (Fin N),
      (∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v * t : ℝ) : ℂ)) atTop (𝓝 (y (φ j)))) ∧
      (∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (C (φ j)))) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨Equiv.refl _, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hsob_neg := (homSobolevNorm_ratSolPerturb_sub_tendsto_zero_iff _ _ _ _ _ _).mp hsob
  let x' : ℝ → Fin N → ℂ := fun t j ↦ x t j - ((v * t : ℝ) : ℂ)
  have hx'_im : ∀ t j, 0 < (x' t j).im := fun t j ↦ by
    simpa [x'] using (hsol.constraints t (Set.mem_univ t)).2.1 j
  have hsob' : Tendsto (fun t ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x' t) (hx'_im t) - ratSolNegLp C y hy_im)) atTop (𝓝 0) :=
    hsob_neg.congr fun t ↦ homSobolevNorm_ratSolNeg_half_shift_sub _ _ _ _ _ _ (v * t)
  have hx'_cont : Continuous x' := (continuous_poles_of_sol hsol).sub
    (continuous_pi fun _ ↦ Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  obtain ⟨φ, hx_sub⟩ := exists_perm_tendsto_pole_of_sep hNpos s x' hx'_cont hx'_im hs_bd C hC_ne
    (fun _ ↦ y) continuous_const (fun _ ↦ hy_im) (T_sep := 0) (M_z := ∑ j : Fin N, (y j).im)
    (fun _ _ j ↦ single_le_sum (fun i _ ↦ (hy_im i).le) (mem_univ j)) (offDiagSep_pos hy_inj)
    (fun _ _ k₁ k₂ hne ↦ by simpa only [dist_eq_norm] using offDiagSep_le y hne) hsob'
  have hx_tendsto : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v * t : ℝ) : ℂ)) atTop (𝓝 (y (φ j))) :=
    fun j ↦ by
      simpa only [x', sub_add_cancel, zero_add] using
        (hx_sub j).add (tendsto_const_nhds (x := y (φ j)))
  have hs_tendsto : ∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (C (φ j))) := by
    intro j; by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨η, hη, hfreq⟩ := hnot
    choose t₀ ht₀_ge ht₀_η using fun n : ℕ ↦ hfreq (n : ℝ)
    have ht₀_top : Tendsto t₀ atTop atTop :=
      tendsto_atTop_mono ht₀_ge tendsto_natCast_atTop_atTop
    obtain ⟨σ, φ', hσ_mono, hx_sub', hs_sub⟩ := corollary_bij_of_seq (fun n ↦ s (t₀ n))
      (fun n ↦ x (t₀ n)) (fun n k ↦ (hsol.constraints (t₀ n) (Set.mem_univ _)).2.1 k)
      (fun n ↦ hs_bd (t₀ n)) v C hC_ne y hy_im hy_inj t₀ (hsob_neg.comp ht₀_top)
    have hφ'_eq : φ' j = φ j := hy_inj <| tendsto_nhds_unique (hx_sub' j)
      ((hx_tendsto j).comp (ht₀_top.comp hσ_mono.tendsto_atTop))
    have hlim : Tendsto (fun r ↦ ‖s (t₀ (σ r)) j - C (φ j)‖) atTop (𝓝 0) := by
      have hs' : Tendsto (fun r ↦ s (t₀ (σ r)) j) atTop (𝓝 (C (φ j))) := hφ'_eq ▸ hs_sub j
      simpa [sub_self] using (hs'.sub_const (C (φ j))).norm
    have hle : η ≤ 0 := ge_of_tendsto hlim
      (.of_forall fun r ↦ by simpa [dist_eq_norm] using ht₀_η (σ r))
    linarith
  exact ⟨φ, hx_tendsto, hs_tendsto⟩

private lemma twoPole_eq_of_tendsto_zero {c₁ c₂ : Fin 3 → ℂ} {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (hnorm : MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp ![c₁, -c₂] ![z₁, z₂] (vec2_im_pos hz₁ hz₂)) = 0)
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) : z₁ = z₂ ∧ c₁ = c₂ := by
  have hz12 : z₁ = z₂ := by
    by_contra hdz
    have hδ : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdz)
    have hc_bd : ∀ (_ : ℕ) (j : Fin 2), spinNorm (![c₁, -c₂] j) ≤
        max (spinNorm c₁) (spinNorm c₂) := fun _ j ↦ by
      fin_cases j <;> simp [spinNorm_neg]
    have hsob : Tendsto (fun _ : ℕ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp ![c₁, -c₂] ![z₁, z₂] (vec2_im_pos hz₁ hz₂))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr fun _ ↦ hnorm.symm
    rcases hne with hc1 | hc2
    · exact hc1 (tendsto_nhds_unique tendsto_const_nhds (lemma_isolated (fun _ ↦ ![c₁, -c₂])
        (fun _ ↦ ![z₁, z₂]) (fun _ ↦ vec2_im_pos hz₁ hz₂) hc_bd 0 (fun _ ↦ le_rfl) hδ
        (fun _ j hj ↦ by fin_cases j <;> [exact (hj rfl).elim; simp]) hsob))
    · exact hc2 (neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (lemma_isolated
        (fun _ ↦ ![c₁, -c₂]) (fun _ ↦ ![z₁, z₂]) (fun _ ↦ vec2_im_pos hz₁ hz₂) hc_bd 1
        (fun _ ↦ le_rfl) hδ
        (fun _ j hj ↦ by fin_cases j <;> [simp [norm_sub_rev]; exact (hj rfl).elim])
        hsob)))
  subst hz12; refine ⟨rfl, sub_eq_zero.mp ?_⟩
  have h1 : MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (fun _ : Fin 1 ↦ c₁ - c₂) (fun _ : Fin 1 ↦ z₁) (fun _ ↦ hz₁)) = 0 := by
    rw [← hnorm]; congr 1; rw [ratSolNegLp_def, ratSolNegLp_def, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [spanLp_neg, ← sub_eq_add_neg]
    rw [sub_eq_add_neg c₁, spanLp_add, spanLp_neg, ← sub_eq_add_neg]
  exact tendsto_nhds_unique tendsto_const_nhds <| lemma_isolated (fun (_ : ℕ) (_ : Fin 1) ↦ c₁ - c₂)
    (fun (_ : ℕ) (_ : Fin 1) ↦ z₁) (fun _ _ ↦ hz₁) (fun _ _ ↦ le_rfl) 0 (fun _ ↦ le_rfl) one_pos
    (fun _ j hj ↦ by fin_cases j; exact (hj rfl).elim)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun _ ↦ h1.symm)

private lemma tendsto_cauchyTerm_cross_zero {B v₁ v₂ : ℝ} (hv : v₁ ≠ v₂)
    {p₁ p₂ : ℕ → Fin 3 → ℂ} {q₁ q₂ : ℕ → ℂ} {L₁ L₂ : ℂ} {t : ℕ → ℝ}
    (hp₁ : ∀ r, spinNorm (p₁ r) ≤ B) (hp₂ : ∀ r, spinNorm (p₂ r) ≤ B)
    (hq₁ : Tendsto (fun r ↦ q₁ r - ((v₁ * t r : ℝ) : ℂ)) atTop (𝓝 L₁))
    (hq₂ : Tendsto (fun r ↦ q₂ r - ((v₂ * t r : ℝ) : ℂ)) atTop (𝓝 L₂))
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun r ↦ cauchyTerm (p₁ r) (p₂ r) (q₁ r) (q₂ r)) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (spinNorm_nonneg _).trans (hp₁ 0)
  have hdv : 0 < |v₁ - v₂| := abs_pos.mpr (sub_ne_zero.mpr hv)
  have hev_diff : ∀ᶠ r in atTop,
      ‖(q₁ r - ((v₁ * t r : ℝ) : ℂ)) - conj (q₂ r - ((v₂ * t r : ℝ) : ℂ))‖ ≤
        ‖L₁ - conj L₂‖ + 1 :=
    ((hq₁.sub (Complex.continuous_conj.continuousAt.tendsto.comp hq₂)).norm.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hev_t : ∀ᶠ r in atTop, max 1 (2 * (‖L₁ - conj L₂‖ + 1) / |v₁ - v₂|) ≤ t r :=
    (Filter.tendsto_atTop.mp ht) _
  have hbound : Tendsto (fun r ↦ (2 * Real.pi * B ^ 2) / ((|v₁ - v₂| / 2) * t r) ^ 2)
      atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 2 * Real.pi * B ^ 2)).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp (Tendsto.const_mul_atTop (half_pos hdv) ht))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hev_diff, hev_t] with r hdiff ht_ge
  have ht_pos : 0 < t r := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht_ge)
  have hmul : 2 * (‖L₁ - conj L₂‖ + 1) ≤ |v₁ - v₂| * t r := by
    rw [mul_comm |v₁ - v₂| (t r)]
    exact (div_le_iff₀ hdv).mp ((le_max_right 1 _).trans ht_ge)
  have hrew : q₁ r - conj (q₂ r) = (((v₁ - v₂) * t r : ℝ) : ℂ) +
      ((q₁ r - ((v₁ * t r : ℝ) : ℂ)) - conj (q₂ r - ((v₂ * t r : ℝ) : ℂ))) := by
    simp [Complex.conj_ofReal]; ring
  have htri : |v₁ - v₂| * t r ≤ ‖q₁ r - conj (q₂ r)‖ +
      ‖(q₁ r - ((v₁ * t r : ℝ) : ℂ)) - conj (q₂ r - ((v₂ * t r : ℝ) : ℂ))‖ := by
    rw [show |v₁ - v₂| * t r = ‖(((v₁ - v₂) * t r : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos],
      show (((v₁ - v₂) * t r : ℝ) : ℂ) = (q₁ r - conj (q₂ r)) -
        ((q₁ r - ((v₁ * t r : ℝ) : ℂ)) - conj (q₂ r - ((v₂ * t r : ℝ) : ℂ))) by rw [hrew]; ring]
    exact norm_sub_le _ _
  have hden : (|v₁ - v₂| / 2) * t r ≤ ‖q₁ r - conj (q₂ r)‖ := by linarith
  have hden_pos : 0 < (|v₁ - v₂| / 2) * t r := mul_pos (half_pos hdv) ht_pos
  have hdot : ‖dotProduct (p₁ r) (vecConj (p₂ r))‖ ≤ B ^ 2 :=
    (norm_dotProduct_le_spinNorm_mul _ _).trans
      (by rw [spinNorm_conj, sq]; exact mul_le_mul (hp₁ r) (hp₂ r) (spinNorm_nonneg _) hB)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_pow]
  exact div_le_div₀ (by positivity) (by nlinarith [Real.pi_pos]) (sq_pos_of_pos hden_pos)
    (pow_le_pow_left₀ hden_pos.le hden 2)

private lemma tendsto_sum_cauchyTerm_distinct {N : ℕ} {B : ℝ} {v : Fin N → ℝ}
    (hv_inj : Function.Injective v) {p₁ p₂ : ℕ → Fin N → Fin 3 → ℂ} {P₁ P₂ : Fin N → Fin 3 → ℂ}
    {q₁ q₂ : ℕ → Fin N → ℂ} {L₁ L₂ : Fin N → ℂ} (hL₁ : ∀ j, 0 < (L₁ j).im)
    (hL₂ : ∀ j, 0 < (L₂ j).im) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hp₁_bd : ∀ r j, spinNorm (p₁ r j) ≤ B) (hp₂_bd : ∀ r j, spinNorm (p₂ r j) ≤ B)
    (hp₁ : ∀ j, Tendsto (fun r ↦ p₁ r j) atTop (𝓝 (P₁ j)))
    (hp₂ : ∀ j, Tendsto (fun r ↦ p₂ r j) atTop (𝓝 (P₂ j)))
    (hq₁ : ∀ j, Tendsto (fun r ↦ q₁ r j - ((v j * t r : ℝ) : ℂ)) atTop (𝓝 (L₁ j)))
    (hq₂ : ∀ j, Tendsto (fun r ↦ q₂ r j - ((v j * t r : ℝ) : ℂ)) atTop (𝓝 (L₂ j))) :
    Tendsto (fun r ↦ ∑ j : Fin N, ∑ k : Fin N, cauchyTerm (p₁ r j) (p₂ r k) (q₁ r j) (q₂ r k))
      atTop (𝓝 (∑ k : Fin N, cauchyTerm (P₁ k) (P₂ k) (L₁ k) (L₂ k))) := by
  have hrew : ∀ r, ∑ j : Fin N, ∑ k : Fin N, cauchyTerm (p₁ r j) (p₂ r k) (q₁ r j) (q₂ r k) =
      ∑ j : Fin N, (cauchyTerm (p₁ r j) (p₂ r j) (q₁ r j) (q₂ r j) +
        ∑ k ∈ univ.erase j, cauchyTerm (p₁ r j) (p₂ r k) (q₁ r j) (q₂ r k)) := fun r ↦
    sum_congr rfl fun j _ ↦
      (add_sum_erase univ (fun k ↦ cauchyTerm (p₁ r j) (p₂ r k) (q₁ r j) (q₂ r k))
        (mem_univ j)).symm
  simp_rw [hrew]; refine tendsto_sum_finset univ fun j _ ↦ ?_
  simpa using (tendsto_cauchyTerm_same_speed (hL₁ j) (hL₂ j) (hp₁ j) (hp₂ j) (hq₁ j) (hq₂ j)).add
    (tendsto_sum_finset (univ.erase j) fun k hk ↦ tendsto_cauchyTerm_cross_zero
      (fun h ↦ (ne_of_mem_erase hk).symm (hv_inj h)) (hp₁_bd · j) (hp₂_bd · k) (hq₁ j) (hq₂ k)
      ht)

private lemma twoPole_eq_of_distinctSpeed_tendsto {N : ℕ}
    (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) (hx_im : ∀ t j, 0 < (x t j).im)
    {S_bd : ℝ} (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd)
    {v : Fin N → ℝ} (hv_inj : Function.Injective v)
    (C : Fin N → Fin 3 → ℂ) (y : Fin N → ℂ) (hy_im : ∀ j, 0 < (y j).im)
    (φ : Equiv.Perm (Fin N)) (xInf : Fin N → ℂ) (hxInf_im : ∀ j, 0 < (xInf j).im)
    (sInf : Fin N → Fin 3 → ℂ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hx_lim : ∀ j, Tendsto (fun r ↦ x (t r) j - ((v (φ j) * t r : ℝ) : ℂ)) atTop (𝓝 (xInf j)))
    (hs_lim : ∀ j, Tendsto (fun r ↦ s (t r) j) atTop (𝓝 (sInf j)))
    (hsob : Tendsto (fun r ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s (t r)) (x (t r)) (hx_im (t r)) -
        ratSolNegLp C (fun k ↦ y k + ((v k * t r : ℝ) : ℂ)) (fun k ↦ by simpa using hy_im k)))
      atTop (𝓝 0))
    (hne : (∀ j, sInf j ≠ 0) ∨ (∀ j, C j ≠ 0)) :
    (∀ j, xInf j = y (φ j)) ∧ (∀ j, sInf j = C (φ j)) := by
  let ψ := φ.symm; let B := max S_bd (∑ k : Fin N, spinNorm (C k))
  have hsB : ∀ r k, spinNorm (s (t r) (ψ k)) ≤ B := fun r k ↦
    (hs_bd (t r) (ψ k)).trans (le_max_left _ _)
  have hCB : ∀ (_ : ℕ) k, spinNorm (-C k) ≤ B := fun _ k ↦ by
    rw [spinNorm_neg]; exact (single_le_sum (fun i _ ↦ spinNorm_nonneg (C i))
      (mem_univ k)).trans (le_max_right S_bd _)
  let q₁ := fun r k ↦ x (t r) (ψ k); let q₂ := fun r k ↦ y k + ((v k * t r : ℝ) : ℂ)
  have hq₁ : ∀ k, Tendsto (fun r ↦ q₁ r k - ((v k * t r : ℝ) : ℂ)) atTop (𝓝 (xInf (ψ k))) :=
    fun k ↦ by simpa [q₁, ψ] using hx_lim (ψ k)
  have hq₂ : ∀ k, Tendsto (fun r ↦ q₂ r k - ((v k * t r : ℝ) : ℂ)) atTop (𝓝 (y k)) :=
    fun k ↦ by simp [q₂]
  let sqBlock := fun k ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
    (ratSolNegLp ![sInf (ψ k), -C k] ![xInf (ψ k), y k]
      (vec2_im_pos (hxInf_im (ψ k)) (hy_im k))) ^ 2
  have hrew : ∀ r, MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s (t r)) (x (t r)) (hx_im (t r)) -
        ratSolNegLp C (fun k ↦ y k + ((v k * t r : ℝ) : ℂ))
          (fun k ↦ by simpa using hy_im k)) ^ 2 =
      (∑ j, ∑ k, cauchyTerm (s (t r) (ψ j)) (s (t r) (ψ k)) (q₁ r j) (q₁ r k)) +
      (∑ j, ∑ k, cauchyTerm (s (t r) (ψ j)) (-C k) (q₁ r j) (q₂ r k)) +
      (∑ j, ∑ k, cauchyTerm (-C j) (s (t r) (ψ k)) (q₂ r j) (q₁ r k)) +
      (∑ j, ∑ k, cauchyTerm (-C j) (-C k) (q₂ r j) (q₂ r k)) := fun r ↦ by
    rw [← ratSolNegLp_comp_equiv ψ (s (t r)) (x (t r)) (hx_im (t r)),
      ratSolNegLp_sub_eq_append, homSobolevNorm_ratSolNeg_half_sq]
    simp_rw [Complex.re_sum]; rw [Fin.sum_univ_add]
    simp_rw [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sum_add_distrib]
    simp only [cauchyTerm, q₁, q₂, Function.comp_apply]; ring
  have h00 := tendsto_sum_cauchyTerm_distinct hv_inj (fun k ↦ hxInf_im (ψ k))
    (fun k ↦ hxInf_im (ψ k)) ht hsB hsB (fun k ↦ hs_lim (ψ k)) (fun k ↦ hs_lim (ψ k)) hq₁ hq₁
  have h01 := tendsto_sum_cauchyTerm_distinct hv_inj (fun k ↦ hxInf_im (ψ k)) hy_im ht hsB hCB
    (fun k ↦ hs_lim (ψ k)) (fun _ ↦ tendsto_const_nhds) hq₁ hq₂
  have h10 := tendsto_sum_cauchyTerm_distinct hv_inj hy_im (fun k ↦ hxInf_im (ψ k)) ht hCB hsB
    (fun _ ↦ tendsto_const_nhds) (fun k ↦ hs_lim (ψ k)) hq₂ hq₁
  have h11 := tendsto_sum_cauchyTerm_distinct hv_inj hy_im hy_im ht hCB hCB
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) hq₂ hq₂
  have hlim_sum : Tendsto (fun r ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s (t r)) (x (t r)) (hx_im (t r)) -
        ratSolNegLp C (fun k ↦ y k + ((v k * t r : ℝ) : ℂ))
          (fun k ↦ by simpa using hy_im k)) ^ 2)
      atTop (𝓝 (∑ k : Fin N, sqBlock k)) := by
    simp_rw [hrew]; convert ((h00.add h01).add h10).add h11 using 2
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [sqBlock, homSobolevNorm_ratSolNeg_half_sq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, cauchyTerm, Complex.add_re]; ring
  have hsum0 : ∑ k : Fin N, sqBlock k = 0 :=
    tendsto_nhds_unique hlim_sum (by simpa using hsob.pow 2)
  have hpair : ∀ k, xInf (ψ k) = y k ∧ sInf (ψ k) = C k := fun k ↦
    twoPole_eq_of_tendsto_zero (hxInf_im (ψ k)) (hy_im k)
      (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsum0 k
        (mem_univ k))) (hne.imp (fun h ↦ h (ψ k)) (fun h ↦ h k))
  exact ⟨fun j ↦ by simpa [ψ] using (hpair (φ j)).1, fun j ↦ by simpa [ψ] using (hpair (φ j)).2⟩

/-- Appendix C Theorem (`arXiv:2502.08604`, L2662–2689), Case I: distinct asymptotic speeds
$v_j \ne v_k$ with $C_j \ne 0$. -/
theorem theorem_sobolevToCoeffs_caseI {N : ℕ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) {S_bd : ℝ}
    (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd) (v : Fin N → ℝ) (hv_inj : Function.Injective v)
    (C : Fin N → Fin 3 → ℂ) (hC_ne : ∀ j, C j ≠ 0) (y : Fin N → ℂ) (hy_im : ∀ j, 0 < (y j).im)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) -
        ratSolPerturbLp C (fun j ↦ y j + ((v j * t : ℝ) : ℂ)) (fun j ↦ by simpa using hy_im j)))
      atTop (𝓝 0)) :
    ∃ φ : Equiv.Perm (Fin N),
      (∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v (φ j) * t : ℝ) : ℂ)) atTop (𝓝 (y (φ j)))) ∧
      (∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (C (φ j)))) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨Equiv.refl _, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hsob_neg := (homSobolevNorm_ratSolPerturb_sub_tendsto_zero_iff _ _ _ _ _ _).mp hsob
  let z : ℝ → Fin N → ℂ := fun t k ↦ y k + ((v k * t : ℝ) : ℂ)
  have hz_im : ∀ t k, 0 < (z t k).im := fun t k ↦ by simpa [z] using hy_im k
  let δ_v := offDiagSep v; have hδv : 0 < δ_v := offDiagSep_pos hv_inj
  let R_y := ∑ k : Fin N, ‖y k‖; let T_sep := max 1 ((2 * R_y + 2) / δ_v + 1)
  have hz_sep : ∀ t ≥ T_sep, ∀ k₁ k₂, k₁ ≠ k₂ → 2 ≤ ‖z t k₁ - z t k₂‖ := fun t ht k₁ k₂ hne ↦ by
    have hdv : δ_v ≤ |v k₁ - v k₂| := by simpa [Real.dist_eq] using offDiagSep_le v hne
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht)
    have hvt : 2 * R_y + 2 < t * δ_v := (div_lt_iff₀ hδv).mp <| by
      linarith [(le_max_right (1 : ℝ) ((2 * R_y + 2) / δ_v + 1)).trans ht]
    have hnorm : |v k₁ - v k₂| * t = ‖(((v k₁ * t : ℝ) : ℂ) - ((v k₂ * t : ℝ) : ℂ))‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul,
        abs_of_pos ht_pos]
    have htri : ‖((v k₁ * t : ℝ) : ℂ) - ((v k₂ * t : ℝ) : ℂ)‖ ≤
        ‖z t k₁ - z t k₂‖ + ‖y k₁‖ + ‖y k₂‖ := by
      rw [show ((v k₁ * t : ℝ) : ℂ) - ((v k₂ * t : ℝ) : ℂ) = (z t k₁ - z t k₂) - y k₁ + y k₂ by
        simp [z]; ring]
      linarith [norm_add_le ((z t k₁ - z t k₂) - y k₁) (y k₂), norm_sub_le (z t k₁ - z t k₂) (y k₁)]
    have hy1 := single_le_sum (fun i _ ↦ norm_nonneg (y i)) (mem_univ k₁)
    have hy2 := single_le_sum (fun i _ ↦ norm_nonneg (y i)) (mem_univ k₂)
    nlinarith
  have hz_cont : Continuous z := continuous_pi_iff.mpr fun k ↦
    continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  obtain ⟨φ, hz_sub⟩ := exists_perm_tendsto_pole_of_sep hNpos s x (continuous_poles_of_sol hsol)
    (fun t j ↦ (hsol.constraints t (Set.mem_univ _)).2.1 j) hs_bd C hC_ne z hz_cont hz_im
    (T_sep := T_sep) (M_z := ∑ k : Fin N, (y k).im)
    (fun _ _ k ↦ by simpa [z] using single_le_sum (fun i _ ↦ (hy_im i).le) (mem_univ k)) two_pos
    (fun t ht k₁ k₂ hne ↦ hz_sep t ht k₁ k₂ hne) hsob_neg
  have hx_tendsto : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v (φ j) * t : ℝ) : ℂ))
      atTop (𝓝 (y (φ j))) := fun j ↦ by
    have h := (hz_sub j).add (tendsto_const_nhds (x := y (φ j)))
    rw [zero_add] at h
    exact h.congr fun t ↦ by dsimp only [z]; ring
  have hs_tendsto : ∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (C (φ j))) := by
    intro j; by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨η, hη, hfreq⟩ := hnot
    choose t₀ ht₀_ge ht₀_η using fun n : ℕ ↦ hfreq (n : ℝ)
    have hS0 : 0 ≤ S_bd := (spinNorm_nonneg _).trans (hs_bd 0 ⟨0, hNpos⟩)
    have hs_mem : ∀ n : ℕ, s (t₀ n) ∈ Metric.closedBall (0 : Fin N → Fin 3 → ℂ) S_bd := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hS0).mpr fun i ↦ (norm_le_spinNorm _).trans (hs_bd (t₀ n) i)
    obtain ⟨sInf, -, σ, hσ_mono, hs_sub⟩ :=
      (isCompact_closedBall (0 : Fin N → Fin 3 → ℂ) S_bd).tendsto_subseq hs_mem
    let t := t₀ ∘ σ
    have ht_top : Tendsto t atTop atTop :=
      (tendsto_atTop_mono ht₀_ge tendsto_natCast_atTop_atTop).comp hσ_mono.tendsto_atTop
    have hs_sub' : ∀ i, Tendsto (fun r ↦ s (t r) i) atTop (𝓝 (sInf i)) := fun i ↦
      (continuous_apply i).continuousAt.tendsto.comp hs_sub
    have ⟨_, hsEq⟩ := twoPole_eq_of_distinctSpeed_tendsto s x
      (fun τ i ↦ (hsol.constraints τ (Set.mem_univ _)).2.1 i) hs_bd hv_inj C y hy_im φ
      (fun i ↦ y (φ i)) (fun i ↦ hy_im (φ i)) sInf t ht_top
      (fun i ↦ (hx_tendsto i).comp ht_top) hs_sub' (hsob_neg.comp ht_top) (Or.inr hC_ne)
    have hlim : Tendsto (fun r ↦ ‖s (t₀ (σ r)) j - C (φ j)‖) atTop (𝓝 0) := by
      change Tendsto (fun r ↦ ‖s (t r) j - C (φ j)‖) atTop (𝓝 0)
      simpa [hsEq j, sub_self] using ((hs_sub' j).sub_const (C (φ j))).norm
    have hle : η ≤ 0 := ge_of_tendsto hlim
      (.of_forall fun r ↦ by simpa [dist_eq_norm] using ht₀_η (σ r))
    linarith
  exact ⟨φ, hx_tendsto, hs_tendsto⟩

/-- Appendix C Theorem (`arXiv:2502.08604`, L2662–2689), combined Cases I and II. -/
theorem theorem_sobolevToCoeffs_cases {N : ℕ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) {S_bd : ℝ}
    (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd) (v : Fin N → ℝ) (C : Fin N → Fin 3 → ℂ)
    (hC_ne : ∀ j, C j ≠ 0) (y : Fin N → ℂ) (hy_im : ∀ j, 0 < (y j).im)
    (hcases : Function.Injective v ∨ ((∃ v₀ : ℝ, ∀ j, v j = v₀) ∧ Function.Injective y))
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) -
        ratSolPerturbLp C (fun j ↦ y j + ((v j * t : ℝ) : ℂ)) (fun j ↦ by simpa using hy_im j)))
      atTop (𝓝 0)) :
    ∃ φ : Equiv.Perm (Fin N),
      (∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v (φ j) * t : ℝ) : ℂ)) atTop (𝓝 (y (φ j)))) ∧
      (∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (C (φ j)))) := by
  rcases hcases with hv_inj | ⟨⟨v₀, hv₀⟩, hy_inj⟩
  · exact theorem_sobolevToCoeffs_caseI hsol hs_bd v hv_inj C hC_ne y hy_im hsob
  · obtain ⟨φ, hx, hs⟩ := theorem_sobolevToCoeffs_caseII hsol hs_bd v₀ C hC_ne y hy_im hy_inj
      (hsob.congr fun t ↦ by simp_rw [hv₀])
    exact ⟨φ, fun j ↦ by simpa [hv₀] using hx j, hs⟩

private lemma det_one_sub_norm_sub_one_lt_one {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_ub : ε ≤ 1 / (4 * (N.factorial : ℝ) * 2 ^ N))
    (hM : ∀ j k, ‖M j k‖ ≤ ε) : ‖(1 - M).det - 1‖ < 1 := by
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) * 2 ^ N := by positivity
  have hε_le1 : ε ≤ 1 := hε_ub.trans <| div_le_one_of_le₀
    (by have : (1 : ℝ) ≤ N.factorial * 2 ^ N := one_le_mul_of_one_le_of_one_le
          (Nat.one_le_cast.mpr (Nat.factorial_pos N)) (one_le_pow₀ one_le_two); linarith)
    (by positivity)
  have hprod : ∀ S : Finset (Fin N),
      ‖∏ j ∈ S, (1 - M j j) - 1‖ ≤ (S.card : ℝ) * ε * 2 ^ S.card := by
    intro S; classical induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
        show (1 - M a a) * ∏ j ∈ S, (1 - M j j) - 1 =
          (1 - M a a) * (∏ j ∈ S, (1 - M j j) - 1) - M a a by ring]
      have h1a : ‖1 - M a a‖ ≤ 2 :=
        (norm_sub_le 1 _).trans (by rw [norm_one]; linarith [(hM a a).trans hε_le1])
      calc ‖(1 - M a a) * (∏ j ∈ S, (1 - M j j) - 1) - M a a‖
          ≤ ‖1 - M a a‖ * ‖∏ j ∈ S, (1 - M j j) - 1‖ + ‖M a a‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ 2 * ((S.card : ℝ) * ε * 2 ^ S.card) + ε * 2 ^ (S.card + 1) :=
            add_le_add (mul_le_mul h1a ih (norm_nonneg _) zero_le_two)
              ((hM a a).trans (le_mul_of_one_le_right hε0 (one_le_pow₀ one_le_two)))
        _ = ((S.card : ℝ) + 1) * ε * 2 ^ (S.card + 1) := by rw [pow_succ]; ring
  rw [Matrix.det_apply', ← add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin N)))]
  have h1term : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) : ℤ) : ℂ) *
      ∏ i : Fin N, (1 - M) ((1 : Equiv.Perm (Fin N)) i) i = ∏ j : Fin N, (1 - M j j) := by
    simp
  rw [h1term, add_sub_right_comm]
  have hdiag : ‖∏ j : Fin N, (1 - M j j) - 1‖ ≤ (N : ℝ) * ε * 2 ^ N := by
    simpa [card_fin] using hprod univ
  have hoff : ‖∑ σ ∈ univ.erase (1 : Equiv.Perm (Fin N)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin N, (1 - M) (σ j) j‖ ≤
        (N.factorial : ℝ) * (ε * 2 ^ N) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ σ ∈ univ.erase (1 : Equiv.Perm (Fin N)),
        ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin N, (1 - M) (σ j) j‖ ≤ ε * 2 ^ N :=
      fun σ hσ ↦ by
        have hsign : ∀ z : ℂ, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * z‖ = ‖z‖ := fun z ↦ by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
        rw [hsign]
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, σ j₀ ≠ j₀ := by
          by_contra h; push Not at h; exact (mem_erase.mp hσ).1 (Equiv.ext h)
        rw [← mul_prod_erase univ (fun j ↦ (1 - M) (σ j) j) (mem_univ j₀), norm_mul]
        have hj₀_le : ‖(1 - M) (σ j₀) j₀‖ ≤ ε := by simpa [hj₀] using hM (σ j₀) j₀
        have hrest_le : ‖∏ j ∈ univ.erase j₀, (1 - M) (σ j) j‖ ≤ 2 ^ N := by
          have hle2 : ∀ j ∈ univ.erase j₀, ‖(1 - M) (σ j) j‖ ≤ (2 : ℝ) := fun j _ ↦ by
            by_cases h : σ j = j
            · rw [h]; simpa using
                (norm_sub_le (1 : ℂ) (M j j)).trans (by
                  rw [norm_one]; linarith [(hM j j).trans hε_le1])
            · simpa [h] using (hM (σ j) j).trans (by linarith)
          refine (Finset.norm_prod_le _ _).trans
            ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hle2).trans ?_)
          rw [prod_const, card_erase_of_mem (mem_univ j₀), card_fin]
          exact pow_le_pow_right₀ one_le_two (Nat.sub_le N 1)
        exact mul_le_mul hj₀_le hrest_le (norm_nonneg _) hε0
    refine (sum_le_sum hterm).trans ?_; rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε0 (pow_nonneg zero_le_two _))
    exact_mod_cast (card_le_card (erase_subset _ _)).trans_eq
      (by rw [card_univ, Fintype.card_perm, Fintype.card_fin])
  have hN_fac : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have htot : ((N : ℝ) + N.factorial) * ε * 2 ^ N ≤ 1 / 2 := calc
    ((N : ℝ) + N.factorial) * ε * 2 ^ N ≤ (2 * N.factorial) * ε * 2 ^ N := by gcongr; linarith
    _ ≤ (2 * N.factorial) * (1 / (4 * (N.factorial : ℝ) * 2 ^ N)) * 2 ^ N := by gcongr
    _ = 1 / 2 := by field_simp [hfac_pos.ne']; norm_num
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma exists_ball_cov_of_charpoly_eq_linear {N : ℕ}
    (x : ℝ → Fin N → ℂ) (X₀ L₀ : Matrix (Fin N) (Fin N) ℂ)
    {v : Fin N → ℝ} (hv_inj : Function.Injective v)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P)
    (hL : L₀ = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹)
    (hchar : ∀ t : ℝ, (Matrix.diagonal (x t)).charpoly = (X₀ + (t : ℂ) • L₀).charpoly) :
    ∃ T₀ R₀ : ℝ, 0 < T₀ ∧ 0 < R₀ ∧
      (∀ t > T₀, ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ →
        3 * R₀ ≤ ‖((v k₁ * t : ℝ) : ℂ) - ((v k₂ * t : ℝ) : ℂ)‖) ∧
      (∀ t ≥ T₀ + 1, ∀ i : Fin N,
        ∃ j : Fin N, x t j ∈ Metric.ball ((v i * t : ℝ) : ℂ) R₀) := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨1, 1, one_pos, one_pos, fun _ _ k₁ _ _ ↦ Fin.elim0 k₁, fun _ _ i ↦ Fin.elim0 i⟩
  let K := P⁻¹ * X₀ * P
  let B : ℝ := 1 + ∑ j : Fin N, ∑ k : Fin N, ‖K j k‖
  have hB : 1 ≤ B :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
  let R₀ : ℝ := 4 * (N.factorial : ℝ) * 2 ^ N * B; have hR₀ : 0 < R₀ := by positivity
  let δ_v := offDiagSep v; have hδv : 0 < δ_v := offDiagSep_pos hv_inj
  let T₀ := max 1 (3 * R₀ / δ_v + 1); have hT₀ : 0 < T₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hdisj : ∀ t > T₀, ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ →
      3 * R₀ ≤ ‖((v k₁ * t : ℝ) : ℂ) - ((v k₂ * t : ℝ) : ℂ)‖ := fun t ht k₁ k₂ hne ↦ by
    have hdv : δ_v ≤ |v k₁ - v k₂| := by simpa [Real.dist_eq] using offDiagSep_le v hne
    have ht_pos : 0 < t := hT₀.trans ht
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul,
      abs_of_pos ht_pos]
    have hgt : 3 * R₀ < t * δ_v := (div_lt_iff₀ hδv).mp <| by
      linarith [(le_max_right (1 : ℝ) (3 * R₀ / δ_v + 1)).trans_lt ht]
    nlinarith
  have hP_det := (Matrix.isUnit_iff_isUnit_det P).mp hP; obtain ⟨u, hu⟩ := hP
  have hcov : ∀ t ≥ T₀ + 1, ∀ i : Fin N,
      ∃ j : Fin N, x t j ∈ Metric.ball ((v i * t : ℝ) : ℂ) R₀ := fun t ht i ↦ by
    let D_t : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun k ↦ ((v k * t : ℝ) : ℂ))
    let f_t := D_t.charpoly; let g_t := (K + D_t).charpoly
    have hg_eq : g_t = (Matrix.diagonal (x t)).charpoly := by
      have h_smul : (t : ℂ) • (P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹) =
          P * D_t * P⁻¹ := by
        rw [← smul_mul_assoc, ← mul_smul_comm]
        congr 2; ext a b; by_cases hab : a = b <;> simp [D_t, hab, mul_comm]
      have hconj : X₀ + (t : ℂ) • L₀ = P * (K + D_t) * P⁻¹ := by
        rw [hL, Matrix.mul_add, Matrix.add_mul, h_smul]
        congr 1
        simp only [K, Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv P hP_det, Matrix.one_mul]
      rw [hchar t, hconj, ← hu]
      exact (Matrix.charpoly_units_conj u (K + D_t)).symm
    have hrouche : ∀ z ∈ Metric.sphere ((v i * t : ℝ) : ℂ) R₀,
        ‖f_t.eval z - g_t.eval z‖ < ‖f_t.eval z‖ := fun z hz ↦ by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hz_all : ∀ k : Fin N, R₀ ≤ ‖z - ((v k * t : ℝ) : ℂ)‖ := fun k ↦ by
        by_cases hki : k = i
        · rw [hki, hz]
        · have hd := hdisj t (by linarith) i k (Ne.symm hki)
          have htri := norm_sub_le (z - ((v k * t : ℝ) : ℂ)) (z - ((v i * t : ℝ) : ℂ))
          rw [show (z - ((v k * t : ℝ) : ℂ)) - (z - ((v i * t : ℝ) : ℂ)) =
            ((v i * t : ℝ) : ℂ) - ((v k * t : ℝ) : ℂ) by ring] at htri
          linarith
      have hzd_ne : ∀ k : Fin N, z - ((v k * t : ℝ) : ℂ) ≠ 0 := fun k h0 ↦ by
        have := hz_all k; rw [h0, norm_zero] at this; linarith
      let A := Matrix.diagonal (fun k ↦ z - ((v k * t : ℝ) : ℂ))
      let Ainv := Matrix.diagonal (fun k ↦ (z - ((v k * t : ℝ) : ℂ))⁻¹)
      have hA_eq : Matrix.scalar (Fin N) z - D_t = A := by
        ext a b; by_cases hab : a = b <;> simp [A, D_t, hab]
      have hAAinv : A * Ainv = 1 := by
        dsimp only [A, Ainv]; rw [Matrix.diagonal_mul_diagonal]
        ext a b; by_cases hab : a = b
        · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
            mul_inv_cancel₀ (hzd_ne a)]
        · simp [hab]
      have hf_z : f_t.eval z = A.det := by rw [Matrix.eval_charpoly, hA_eq]
      have hg_z : g_t.eval z = A.det * (1 - Ainv * K).det := by
        rw [Matrix.eval_charpoly, sub_add_eq_sub_sub_swap, hA_eq, show A - K = A * (1 - Ainv * K)
          by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul],
          Matrix.det_mul]
      have hft_ne : f_t.eval z ≠ 0 := by
        rw [hf_z, Matrix.det_diagonal]; exact prod_ne_zero_iff.mpr fun k _ ↦ hzd_ne k
      rw [hg_z, ← hf_z, show f_t.eval z - f_t.eval z * (1 - Ainv * K).det =
          f_t.eval z * (1 - (1 - Ainv * K).det) by ring, norm_mul]
      refine mul_lt_of_lt_one_right (norm_pos_iff.mpr hft_ne) ?_; rw [norm_sub_rev]
      refine det_one_sub_norm_sub_one_lt_one (Ainv * K)
        (ε := 1 / (4 * (N.factorial : ℝ) * 2 ^ N)) (by positivity) le_rfl fun j k ↦ ?_
      have hAk : ‖(Ainv * K) j k‖ = ‖(z - ((v j * t : ℝ) : ℂ))⁻¹‖ * ‖K j k‖ := by simp [Ainv]
      have hK_le : ‖K j k‖ ≤ B := ((single_le_sum (fun b _ ↦ norm_nonneg (K j b))
        (mem_univ k)).trans (single_le_sum (fun a _ ↦ sum_nonneg fun b _ ↦ norm_nonneg (K a b))
        (mem_univ j))).trans (le_add_of_nonneg_left zero_le_one)
      rw [hAk, norm_inv]
      exact (mul_le_mul (inv_anti₀ hR₀ (hz_all j)) hK_le (norm_nonneg _)
        (inv_nonneg.mpr hR₀.le)).trans_eq (by
          have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
          dsimp only [R₀]; field_simp [hB_pos.ne'])
    have hex_f : ∃ z ∈ Metric.ball ((v i * t : ℝ) : ℂ) R₀, f_t.eval z = 0 :=
      ⟨((v i * t : ℝ) : ℂ), Metric.mem_ball_self hR₀, by
        simp only [f_t, D_t, Matrix.charpoly_diagonal, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        exact prod_eq_zero (mem_univ i) (sub_self _)⟩
    obtain ⟨z₀, hz₀_ball, hz₀_root⟩ := (TauCeti.rouche_exists_eq_zero_iff
      ((AnalyticOnNhd.eval_polynomial f_t).mono (Set.subset_univ _))
      ((AnalyticOnNhd.eval_polynomial g_t).mono (Set.subset_univ _)) hrouche).mp hex_f
    rw [hg_eq, Matrix.charpoly_diagonal, Polynomial.eval_prod] at hz₀_root
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz₀_root
    exact ⟨j, (sub_eq_zero.mp (by simpa using hj)) ▸ hz₀_ball⟩
  exact ⟨T₀, R₀, hT₀, hR₀, hdisj, hcov⟩

private lemma exists_perm_ball_of_distinctEigenvalues {N : ℕ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) {v : Fin N → ℝ} (hv_inj : Function.Injective v)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹) :
    ∃ (T₀ R₀ : ℝ) (φ : Equiv.Perm (Fin N)), 0 < T₀ ∧ 0 < R₀ ∧
      ∀ t ≥ T₀, ∀ j : Fin N, ‖x t j - ((v (φ j) * t : ℝ) : ℂ)‖ < R₀ := by
  obtain ⟨T₀, R₀, hT₀, hR₀, hdisj, hcov⟩ := exists_ball_cov_of_charpoly_eq_linear x (laxX x 0)
    (laxL hsol 0) hv_inj hP hL (fun t ↦ by rw [← laxX_def, charpoly_laxX_eq hsol t])
  obtain ⟨φ, hφ⟩ := exists_perm_matching_ball_of_sep (z := fun t k ↦ ((v k * t : ℝ) : ℂ)) hR₀
    (continuous_poles_of_sol hsol)
    (continuous_pi_iff.mpr fun k ↦
      Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
    (fun t ht k₁ k₂ hne ↦ by linarith [hdisj t ht k₁ k₂ hne]) hcov
  exact ⟨T₀ + 1, R₀, φ, by linarith, hR₀, fun t ht j ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hφ t ht j⟩

private lemma exists_c3_and_spin_ne_zero_of_distinctEigenvalues {N : ℕ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) {S_bd : ℝ}
    (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd)
    {v : Fin N → ℝ} (hv_inj : Function.Injective v)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹) :
    ∃ (φ : Equiv.Perm (Fin N)) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ) (t₁ η : ℝ),
      0 < η ∧ (∀ j, 0 < (xInf j).im) ∧ (∀ j, sInf j ≠ 0) ∧
      (∀ t > t₁, ∀ j k, j ≠ k → η * t ≤ ‖x t j - x t k‖) ∧
      (∀ j, Tendsto (fun t ↦ x t j - ((v (φ j) * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
      (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) := by
  obtain ⟨T₀, R₀, φ, hT₀, -, hball⟩ := exists_perm_ball_of_distinctEigenvalues hsol hv_inj hP hL
  have hC2 : ScatteringConditionC2Distinct s x := (scatteringConditionC2Distinct_def s x).mpr
    ⟨fun j ↦ v (φ j), T₀, R₀, S_bd, hv_inj.comp φ.injective, hT₀,
      fun t ht j ↦ (hball t ht.le j).le, fun t _ j ↦ hs_bd t j⟩
  have hC1 := scatteringConditionC2Distinct_imp_C1 hC2
  obtain ⟨t₀, η, Sb, hη, hsep, hs_b⟩ := (scatteringConditionC1_def s x).mp hC1
  obtain ⟨v', xInf, sInf, -, hxInf_im, hx_lim, hs_lim, -⟩ :=
    (scatteringConditionC3Distinct_def m₀ s x).mp
      (scattering_conditionC1_imp_C3Distinct (hsol.on_Ici 0) hC1)
  have hv'_eq : ∀ j, v' j = v (φ j) := fun j ↦ by
    by_contra hne
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (((hx_lim j).norm).eventually (gt_mem_nhds (lt_add_one _)))
    let dv := |v' j - v (φ j)|; have hdv : 0 < dv := abs_pos.mpr (sub_ne_zero.mpr hne)
    let t := max (max T₀ T₁) ((‖xInf j‖ + 1 + R₀) / dv + 1)
    have h1 := hball t (le_trans (le_max_left _ _) (le_max_left _ _)) j
    have h2 := hT₁ t (le_trans (le_max_right _ _) (le_max_left _ _))
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀ (le_trans (le_max_left _ _) (le_max_left _ _))
    have hmul : ‖xInf j‖ + 1 + R₀ < t * dv := (div_lt_iff₀ hdv).mp <| by
      linarith [le_max_right (max T₀ T₁) ((‖xInf j‖ + 1 + R₀) / dv + 1)]
    have htri := norm_sub_le (x t j - ((v' j * t : ℝ) : ℂ)) (x t j - ((v (φ j) * t : ℝ) : ℂ))
    rw [show (x t j - ((v' j * t : ℝ) : ℂ)) - (x t j - ((v (φ j) * t : ℝ) : ℂ)) =
      (((v (φ j) - v' j) * t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, abs_sub_comm] at htri
    linarith
  have hsInf_ne : ∀ j, sInf j ≠ 0 := fun j ↦ by
    let T₁ := max t₀ 0 + 1; let S := max Sb 0; have hS : 0 ≤ S := le_max_right _ _
    have hT₁_pos : 0 < T₁ := by linarith [le_max_right t₀ (0 : ℝ)]
    have hT₁_t₀ : t₀ < T₁ := by linarith [le_max_left t₀ (0 : ℝ)]
    let Ck := 2 * (N : ℝ) * S / η ^ 2
    have hge := ge_of_tendsto (continuous_spinNorm.continuousAt.tendsto.comp (hs_lim j)) <| by
      filter_upwards [eventually_ge_atTop T₁] with t ht
      simpa only [zero_add, one_mul, Function.comp_def] using spinNorm_ge_of_deriv_le_inv_sq_mul
        (C := Ck) (D := 0) (η := 1) ht (by positivity : 0 ≤ Ck) one_pos (by linarith)
        (fun τ _ ↦ hsol.spin_ne_zero τ (Set.mem_univ _) j)
        (fun τ _ ↦ (hsol.hasDerivAt_spin τ j).hasDerivWithinAt)
        (fun τ hτ ↦ (spinNorm_spinODERhs_le hS (mul_pos hη (hT₁_pos.trans_le hτ.1))
          (fun k ↦ (hs_b τ (hT₁_t₀.trans_le hτ.1) k).trans (le_max_left _ _))
          (hsep τ (hT₁_t₀.trans_le hτ.1)) j).trans_eq <| by
            dsimp only [Ck]; simp only [zero_add, one_mul]
            field_simp [hη.ne', (hT₁_pos.trans_le hτ.1).ne'])
    exact (spinNorm_pos_iff _).mp (lt_of_lt_of_le (mul_pos
      ((spinNorm_pos_iff _).mpr (hsol.spin_ne_zero T₁ (Set.mem_univ _) j)) (Real.exp_pos _)) hge)
  exact ⟨φ, xInf, sInf, t₀, η, hη, hxInf_im, hsInf_ne, hsep,
    fun j ↦ by simpa [hv'_eq j] using hx_lim j, hs_lim⟩

/-- Appendix C Theorem (`arXiv:2502.08604`, L2698–2788): distinct-eigenvalues Lax-spectrum
variant without assuming $C_j \ne 0$. -/
theorem theorem_sobolevToCoeffs_distinctEigenvalues {N : ℕ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) {S_bd : ℝ}
    (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd)
    {v : Fin N → ℝ} (hv_inj : Function.Injective v)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹)
    (C : Fin N → Fin 3 → ℂ) (y : Fin N → ℂ) (hy_im : ∀ j, 0 < (y j).im)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) -
        ratSolPerturbLp C (fun j ↦ y j + ((v j * t : ℝ) : ℂ)) (fun j ↦ by simpa using hy_im j)))
      atTop (𝓝 0)) :
    ∃ φ : Equiv.Perm (Fin N),
      (∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v (φ j) * t : ℝ) : ℂ)) atTop (𝓝 (y (φ j)))) ∧
      (∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (C (φ j)))) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨Equiv.refl _, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  obtain ⟨φ, xInf, sInf, _, _, _, hxInf_im, hsInf_ne, _, hx_lim, hs_lim⟩ :=
    exists_c3_and_spin_ne_zero_of_distinctEigenvalues hsol hs_bd hv_inj hP hL
  have hsob_neg := (homSobolevNorm_ratSolPerturb_sub_tendsto_zero_iff _ _ _ _ _ _).mp hsob
  have ⟨hx_eq, hs_eq⟩ := twoPole_eq_of_distinctSpeed_tendsto s x
    (fun t j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) hs_bd hv_inj C y hy_im φ xInf
    hxInf_im sInf (fun n : ℕ ↦ (n : ℝ)) tendsto_natCast_atTop_atTop
    (fun j ↦ (hx_lim j).comp tendsto_natCast_atTop_atTop)
    (fun j ↦ (hs_lim j).comp tendsto_natCast_atTop_atTop)
    (hsob_neg.comp tendsto_natCast_atTop_atTop) (Or.inl hsInf_ne)
  exact ⟨φ, fun j ↦ hx_eq j ▸ hx_lim j, fun j ↦ hs_eq j ▸ hs_lim j⟩

/-! ### 5. $\dot{H}^{1/2}$ Conservation and Spins-to-Zero Theorems -/

private lemma integral_inv_sub_mul_inv_sub_conj_sq {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    ∫ x : ℝ, ((x : ℂ) - a)⁻¹ * (((x : ℂ) - conj b) ^ 2)⁻¹ =
      (2 * Real.pi * Complex.I) / (a - conj b) ^ 2 := by
  let ua := invSubLp 0 ha.ne'
  let ub := invSubLp 1 hb.ne'
  have hpl : inner ℂ (𝓕 ub) (𝓕 ua) = inner ℂ ub ua :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map ub ua
  have hL : inner ℂ ub ua = ∫ x : ℝ, ((x : ℂ) - a)⁻¹ * (((x : ℂ) - conj b) ^ 2)⁻¹ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_invSubLp 0 ha.ne', coeFn_invSubLp 1 hb.ne'] with x hxa hxb
    rw [hxa, hxb, RCLike.inner_apply, map_inv₀, map_pow, map_sub, Complex.conj_ofReal, zero_add,
      pow_one, mul_comm]
  let c : ℂ := -2 * Real.pi * Complex.I * (a - conj b)
  have hcre : 0 < c.re := by simp [c, Complex.mul_re, Complex.mul_im]; nlinarith [Real.pi_pos]
  have hpt : (fun ξ : ℝ ↦ inner ℂ ((𝓕 ub : Lp ℂ 2 volume) ξ) ((𝓕 ua : Lp ℂ 2 volume) ξ)) =ᵐ[volume]
      Set.indicator (Set.Iio 0) (fun ξ : ℝ ↦
        -(8 * (Real.pi : ℂ) ^ 3 * Complex.I) * ((-(ξ : ℂ)) ^ 1 * Complex.exp (c * (ξ : ℂ)))) := by
    filter_upwards [fourier_invSubLp_zero ha ▸ (memLp_cauchyFourier ha).coeFn_toLp,
      fourier_invSubLp_of_pos 1 hb] with ξ hξa hξb
    rw [RCLike.inner_apply, hξa, hξb, Set.indicator_apply]
    by_cases h : ξ < 0
    · have hexp : Complex.exp (-2 * Real.pi * Complex.I * a * (ξ : ℂ)) *
          starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * b * (ξ : ℂ))) =
          Complex.exp (c * (ξ : ℂ)) := by
        rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        dsimp only [c]; ring
      simp only [h, ↓reduceIte, Set.mem_Iio, cauchyFourier_def, pow_one, Nat.factorial_one,
        Nat.cast_one, mul_one]
      rw [show (-1 : ℂ)⁻¹ = -1 by norm_num, neg_one_mul]
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      calc _ = -(8 * (Real.pi : ℂ) ^ 3 * Complex.I ^ 3) * ((ξ : ℂ) *
              (Complex.exp (-2 * Real.pi * Complex.I * a * (ξ : ℂ)) *
                starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * b * (ξ : ℂ))))) := by
            ring
        _ = _ := by rw [hI3, hexp]; ring
    · simp [cauchyFourier_def, h]
  have hcomp : ∫ ξ in Set.Iic (0 : ℝ), (-(ξ : ℂ)) ^ 1 * Complex.exp (c * (ξ : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ 1 * Complex.exp (-c * (u : ℂ)) := by
    have h0 := integral_comp_neg_Iic (0 : ℝ)
      (fun u : ℝ ↦ (u : ℂ) ^ 1 * Complex.exp (-c * (u : ℂ)))
    simpa only [neg_zero, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using h0
  have hR : inner ℂ (𝓕 ub) (𝓕 ua) = (2 * Real.pi * Complex.I) / (a - conj b) ^ 2 := by
    rw [L2.inner_def, integral_congr_ae hpt, integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_Iic_eq_integral_Iio, integral_const_mul, hcomp,
      integral_pow_mul_exp_neg_complex_Ioi 1 hcre]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hab : a - conj b ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp at this; linarith
    have hc2 : c ^ 2 = -4 * (Real.pi : ℂ) ^ 2 * (a - conj b) ^ 2 := by
      dsimp only [c]; rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]; ring
    rw [Nat.factorial_one, Nat.cast_one, one_add_one_eq_two, hc2]; field_simp [hpi, hab]; ring
  rw [← hL, ← hpl, hR]

private lemma inner_spanLp (w₁ w₂ : Fin 3 → ℂ) (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (spanLp w₁ f₁) (spanLp w₂ f₂) = dotProduct w₂ (vecConj w₁) * inner ℂ f₁ f₂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul, spanLp_def, spanLp_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 w₁)).coeFn_compLp f₁,
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 w₂)).coeFn_compLp f₂] with u h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
    PiLp.inner_apply, RCLike.inner_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, dotProduct, vecConj_apply, map_mul,
    Fin.sum_univ_three]
  ring

private lemma inner_conjVecCLM_compLp
    (g₁ g₂ : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) :
    inner ℂ (conjVecCLM.compLp g₁) (conjVecCLM.compLp g₂) = star (inner ℂ g₁ g₂) := by
  rw [L2.inner_def, L2.inner_def]
  change _ = Complex.conjCLE (∫ u : ℝ, inner ℂ (g₁ u) (g₂ u))
  rw [← ContinuousLinearEquiv.integral_comp_comm Complex.conjCLE]
  refine integral_congr_ae ?_
  filter_upwards [conjVecCLM.coeFn_compLp g₁, conjVecCLM.coeFn_compLp g₂] with u h₁ h₂
  rw [h₁, h₂, conjVecCLM_apply, conjVecCLM_apply, PiLp.inner_apply, PiLp.inner_apply,
    Complex.conjCLE_apply]
  simp only [RCLike.inner_apply, vecConj_apply, RingHomCompTriple.comp_apply, RingHom.id_apply,
    map_add, map_mul, Fin.sum_univ_three, mul_comm]

private lemma ae_zero_of_nonneg_fourier_spanLp (k : ℕ) (w : Fin 3 → ℂ) {a : ℂ} (ha : 0 < a.im) :
    ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 (spanLp w (invSubLp k ha.ne')) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ = 0 := by
  rw [spanLp_def, fourier_compLp_linear]
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 w)).coeFn_compLp _,
    fourier_invSubLp_of_pos k ha] with ξ h₁ h₂ hge
  rw [h₁, ContinuousLinearMap.toSpanSingleton_apply, h₂, cauchyFourier_def,
    ite_eq_right (fun h ↦ (not_lt.mpr hge h).elim), mul_zero, mul_zero, zero_smul]

private lemma ae_zero_of_nonneg_fourier_finsetSum {ι : Type*} (s : Finset ι)
    (g : ι → Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ))
    (hg : ∀ i ∈ s, ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 (g i) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ = 0) :
    ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 (∑ i ∈ s, g i) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ = 0 := by
  classical induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, FourierTransform.fourier_zero]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin 3)) 2 volume] with ξ hξ _
    rw [hξ, Pi.zero_apply]
  | @insert i s hi ih =>
    rw [sum_insert hi, FourierTransform.fourier_add]
    filter_upwards [Lp.coeFn_add (𝓕 (g i)) (𝓕 (∑ j ∈ s, g j)), hg i (mem_insert_self i s),
      ih (fun j hj ↦ hg j (mem_insert_of_mem hj))] with ξ hadd h1 h2 hge
    rw [hadd, Pi.add_apply, h1 hge, h2 hge, add_zero]

private lemma inner_hardyNeg_conjVecCLM
    (g₁ g₂ : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ))
    (hg₁ : ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 g₁ : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ = 0)
    (hg₂ : ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 g₂ : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ = 0) :
    inner ℂ g₁ (conjVecCLM.compLp g₂) = 0 := by
  rw [← (Lp.fourierTransformₗᵢ ℝ (EuclideanSpace ℂ (Fin 3))).inner_map_map, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hg₂
  filter_upwards [hg₁, hneg, fourier_conjLinear_compLp conjVecCLM conjVecCLM_smul g₂] with
    ξ h1 h2 h3
  change inner ℂ ((𝓕 g₁ : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ)
    ((𝓕 (conjVecCLM.compLp g₂) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ) = 0
  rw [h3]; rcases lt_or_ge ξ 0 with hlt | hge
  · rw [h2 (by linarith), map_zero, inner_zero_right]
  · rw [h1 hge, inner_zero_left]

private lemma re_inner_crossProduct_halfLaplacian_eq_zero {N : ℕ} {m₀ : Fin 3 → ℝ}
    {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ}
    (hcons : SatisfiesConstraints m₀ s x) (hsne : ∀ j, s j ≠ 0) :
    let ds := spinODERhs s x
    let dx := poleVelocity m₀ s x
    (∑ j : Fin N, ∑ k : Fin N,
      (-2 * Real.pi * dotProduct (ds j) (vecConj (s k)) / (x j - conj (x k)) ^ 2 +
        4 * Real.pi * dx j * dotProduct (s j) (vecConj (s k)) / (x j - conj (x k)) ^ 3)).re =
      0 := by
  intro ds dx
  have him := hcons.2.1
  let A_neg : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ) :=
    ∑ j : Fin N, (spanLp (ds j) (invSubLp 0 (him j).ne') +
      spanLp (dx j • s j) (invSubLp 1 (him j).ne'))
  let B_neg : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ) :=
    ∑ k : Fin N, spanLp ((-Complex.I) • s k) (invSubLp 1 (him k).ne')
  have hA_fou : ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 A_neg : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ = 0 := by
    refine ae_zero_of_nonneg_fourier_finsetSum univ _ fun j _ ↦ ?_
    rw [FourierTransform.fourier_add]
    filter_upwards [Lp.coeFn_add (𝓕 (spanLp (ds j) (invSubLp 0 (him j).ne')))
        (𝓕 (spanLp (dx j • s j) (invSubLp 1 (him j).ne'))),
      ae_zero_of_nonneg_fourier_spanLp 0 (ds j) (him j),
      ae_zero_of_nonneg_fourier_spanLp 1 (dx j • s j) (him j)] with ξ hadd h1 h2 hge
    rw [hadd, Pi.add_apply, h1 hge, h2 hge, add_zero]
  have hB_fou : ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 B_neg : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ = 0 :=
    ae_zero_of_nonneg_fourier_finsetSum univ _ fun k _ ↦
      ae_zero_of_nonneg_fourier_spanLp 1 ((-Complex.I) • s k) (him k)
  have hA_ae : ((A_neg + conjVecCLM.compLp A_neg :
      Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume]
      fun u : ℝ ↦ WithLp.toLp 2
        (crossProduct (ratSolSpin m₀ s x u) (halfLaplacianRatSpin s x u)) := by
    have hA_neg_ae : (A_neg : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume] fun u : ℝ ↦
        WithLp.toLp 2 (∑ j : Fin N,
          (((u : ℂ) - x j)⁻¹ • ds j + (dx j / ((u : ℂ) - x j) ^ 2) • s j)) := by
      filter_upwards [Lp.coeFn_fun_finsetSum univ (fun j ↦
          spanLp (ds j) (invSubLp 0 (him j).ne') +
          spanLp (dx j • s j) (invSubLp 1 (him j).ne')),
        eventually_all.2 fun j ↦ Lp.coeFn_add (spanLp (ds j) (invSubLp 0 (him j).ne'))
          (spanLp (dx j • s j) (invSubLp 1 (him j).ne')),
        eventually_all.2 fun j ↦ coeFn_spanInvSub 0 (ds j) (him j).ne',
        eventually_all.2 fun j ↦ coeFn_spanInvSub 1 (dx j • s j) (him j).ne'] with
        u hsum hadd h1 h2
      rw [hsum, WithLp.toLp_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [hadd j, Pi.add_apply, h1 j, h2 j, ← WithLp.toLp_add]
      congr 1; simp only [zero_add, pow_one, div_eq_mul_inv, smul_smul, mul_comm]
    filter_upwards [Lp.coeFn_add A_neg (conjVecCLM.compLp A_neg), hA_neg_ae,
      conjVecCLM.coeFn_compLp A_neg] with u hadd h1 h2
    rw [hadd, Pi.add_apply, h2, h1, conjVecCLM_apply, ← WithLp.toLp_add,
      crossProduct_ratSolSpin_halfLaplacian hcons hsne u]
    congr 2; ext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecConj_apply,
      map_sum, map_add, map_mul, map_inv₀, map_div₀, map_pow, map_sub, Complex.conj_ofReal]
    rfl
  have hB_ae : ((B_neg + conjVecCLM.compLp B_neg :
      Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume]
      fun u : ℝ ↦ WithLp.toLp 2 (halfLaplacianRatSpin s x u) := by
    have hB_neg_ae : (B_neg : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume] fun u : ℝ ↦
        WithLp.toLp 2 (∑ k : Fin N, (-Complex.I / ((u : ℂ) - x k) ^ 2) • s k) := by
      filter_upwards [Lp.coeFn_fun_finsetSum univ (fun k ↦
          spanLp ((-Complex.I) • s k) (invSubLp 1 (him k).ne')),
        eventually_all.2 fun k ↦ coeFn_spanInvSub 1 ((-Complex.I) • s k) (him k).ne'] with
        u hsum ht
      rw [hsum, WithLp.toLp_sum]; refine sum_congr rfl fun k _ ↦ ?_
      rw [ht k]; congr 1; simp only [smul_smul, div_eq_mul_inv, mul_comm]
    filter_upwards [Lp.coeFn_add B_neg (conjVecCLM.compLp B_neg), hB_neg_ae,
      conjVecCLM.coeFn_compLp B_neg] with u hadd h1 h2
    rw [hadd, Pi.add_apply, h2, h1, conjVecCLM_apply, ← WithLp.toLp_add, halfLaplacianRatSpin_def]
    congr 2; ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecConj_apply, map_sum, map_mul,
      map_div₀, map_neg, Complex.conj_I, map_pow, map_sub, Complex.conj_ofReal, neg_neg]
  have hzero : inner ℂ (B_neg + conjVecCLM.compLp B_neg) (A_neg + conjVecCLM.compLp A_neg) = 0 := by
    rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hA_ae, hB_ae] with u ha hb
    rw [ha, hb, PiLp.inner_apply]
    have hre : vecConj (halfLaplacianRatSpin s x u) = halfLaplacianRatSpin s x u :=
      vecConj_halfLaplacianRatSpin s x u
    have hperp : ∑ i : Fin 3,
        halfLaplacianRatSpin s x u i *
          crossProduct (ratSolSpin m₀ s x u) (halfLaplacianRatSpin s x u) i = 0 := by
      simp [Fin.sum_univ_three, cross_apply]; ring
    have hconj : ∀ i, starRingEnd ℂ (halfLaplacianRatSpin s x u i) =
        halfLaplacianRatSpin s x u i := fun i ↦ congr_fun hre i
    refine (sum_congr rfl fun i _ ↦ ?_).trans hperp
    rw [RCLike.inner_apply]; dsimp only; rw [hconj i, mul_comm]
  have h12 : inner ℂ B_neg (conjVecCLM.compLp A_neg) = 0 :=
    inner_hardyNeg_conjVecCLM B_neg A_neg hB_fou hA_fou
  have h21 : inner ℂ (conjVecCLM.compLp B_neg) A_neg = 0 := by
    rw [← inner_conj_symm, inner_hardyNeg_conjVecCLM A_neg B_neg hA_fou hB_fou, map_zero]
  have hre_inner : (inner ℂ B_neg A_neg).re = 0 := by
    have hsplit : inner ℂ (B_neg + conjVecCLM.compLp B_neg) (A_neg + conjVecCLM.compLp A_neg) =
        inner ℂ B_neg A_neg + star (inner ℂ B_neg A_neg) := by
      rw [inner_add_left, inner_add_right, inner_add_right, h12, h21,
        inner_conjVecCLM_compLp, add_zero, zero_add]
    have hre := congr_arg Complex.re hzero
    rw [hsplit, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith
  have heval : inner ℂ B_neg A_neg = ∑ j : Fin N, ∑ k : Fin N,
      (-2 * Real.pi * dotProduct (ds j) (vecConj (s k)) / (x j - conj (x k)) ^ 2 +
        4 * Real.pi * dx j * dotProduct (s j) (vecConj (s k)) / (x j - conj (x k)) ^ 3) := by
    dsimp only [B_neg, A_neg]
    rw [inner_sum]; refine sum_congr rfl fun j _ ↦ ?_
    rw [inner_add_right, sum_inner, sum_inner, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [inner_spanLp, inner_spanLp]
    have hi0 : inner ℂ (invSubLp 1 (him k).ne') (invSubLp 0 (him j).ne') =
        (2 * Real.pi * Complex.I) / (x j - conj (x k)) ^ 2 := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans (integral_inv_sub_mul_inv_sub_conj_sq (him j) (him k))
      filter_upwards [coeFn_invSubLp 1 (him k).ne', coeFn_invSubLp 0 (him j).ne'] with u h1 h0
      rw [h1, h0, RCLike.inner_apply, map_inv₀, map_pow, map_sub, Complex.conj_ofReal, zero_add,
        pow_one, mul_comm]
    have hi1 : inner ℂ (invSubLp 1 (him k).ne') (invSubLp 1 (him j).ne') =
        (-4 * Real.pi * Complex.I) / (x j - conj (x k)) ^ 3 := by
      rw [L2.inner_def]
      have hspec := integral_inv_sub_pow_mul_inv_sub_conj_pow 1 (him j) (him k)
      refine ((integral_congr_ae ?_).trans hspec).trans ?_
      · filter_upwards [coeFn_invSubLp 1 (him k).ne', coeFn_invSubLp 1 (him j).ne'] with u h1 h0
        rw [h1, h0, RCLike.inner_apply, map_inv₀, map_pow, map_sub, Complex.conj_ofReal, mul_comm]
      · norm_num; ring
    have hdot1 : dotProduct (ds j) (vecConj ((-Complex.I) • s k)) =
        Complex.I * dotProduct (ds j) (vecConj (s k)) := by
      rw [vecConj_smul, dotProduct_smul, smul_eq_mul, map_neg, Complex.conj_I, neg_neg]
    have hdot2 : dotProduct (dx j • s j) (vecConj ((-Complex.I) • s k)) =
        Complex.I * dx j * dotProduct (s j) (vecConj (s k)) := by
      rw [vecConj_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, map_neg,
        Complex.conj_I, neg_neg]; ring
    rw [hi0, hi1, hdot1, hdot2]
    calc _ = Complex.I ^ 2 * (2 * (Real.pi : ℂ) * dotProduct (ds j) (vecConj (s k)) /
            (x j - conj (x k)) ^ 2 -
          4 * (Real.pi : ℂ) * dx j * dotProduct (s j) (vecConj (s k)) /
            (x j - conj (x k)) ^ 3) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rwa [← heval]

/-- Exact conservation of the $\dot{H}^{1/2}(\mathbb{R})$ norm along any global rational
solution to the Half-Wave Maps equation. -/
theorem homSobolevNorm_ratSolPerturb_half_const {N : ℕ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j)) =
      MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s 0) (x 0)
          (fun j ↦ (hsol.constraints 0 (Set.mem_univ 0)).2.1 j)) := by
  let E : ℝ → ℝ := fun τ ↦
    2 * (∑ j : Fin N, ∑ k : Fin N,
      (-2 * Real.pi * dotProduct (s τ j) (vecConj (s τ k)) /
        (x τ j - conj (x τ k)) ^ 2)).re
  have hE_eq : ∀ τ : ℝ, MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s τ) (x τ)
        (fun j ↦ (hsol.constraints τ (Set.mem_univ τ)).2.1 j)) ^ 2 = E τ := fun τ ↦ by
    rw [homSobolevNorm_ratSolPerturb_half_sq, homSobolevNorm_ratSolNeg_half_sq]
  have hE_deriv : ∀ τ : ℝ, HasDerivAt E 0 τ := fun τ ↦ by
    let ds := spinODERhs (s τ) (x τ)
    let dx := poleVelocity m₀ (s τ) (x τ)
    have hcons := hsol.constraints τ (Set.mem_univ τ)
    have him := hcons.2.1
    have hterm : ∀ j k : Fin N, HasDerivAt
        (fun u : ℝ ↦ (-2 * (Real.pi : ℂ) * dotProduct (s u j) (vecConj (s u k)) /
          (x u j - conj (x u k)) ^ 2))
        ((-2 * Real.pi * dotProduct (ds j) (vecConj (s τ k)) / (x τ j - conj (x τ k)) ^ 2 +
          4 * Real.pi * dx j * dotProduct (s τ j) (vecConj (s τ k)) / (x τ j - conj (x τ k)) ^ 3) +
          (-2 * Real.pi * dotProduct (s τ j) (vecConj (ds k)) / (x τ j - conj (x τ k)) ^ 2 -
          4 * Real.pi * conj (dx k) * dotProduct (s τ j) (vecConj (s τ k)) /
            (x τ j - conj (x τ k)) ^ 3)) τ := fun j k ↦ by
      have hsj : HasDerivAt (fun u ↦ s u j) (ds j) τ := hsol.hasDerivAt_spin τ j
      have hsk : HasDerivAt (fun u ↦ vecConj (s u k)) (vecConj (ds k)) τ :=
        hasDerivAt_pi.mpr fun i ↦ by
          simpa only [vecConj_apply, Complex.star_def] using
            (hasDerivAt_pi.mp (hsol.hasDerivAt_spin τ k) i).star
      have hdot : HasDerivAt (fun u ↦ dotProduct (s u j) (vecConj (s u k)))
          (dotProduct (ds j) (vecConj (s τ k)) + dotProduct (s τ j) (vecConj (ds k))) τ := by
        refine (HasDerivAt.fun_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) ↦
          (hasDerivAt_pi.mp hsj i).fun_mul (hasDerivAt_pi.mp hsk i)).congr_deriv ?_
        simp only [dotProduct, sum_add_distrib]
      have hnum : HasDerivAt (fun u ↦ -2 * (Real.pi : ℂ) * dotProduct (s u j) (vecConj (s u k)))
          (-2 * (Real.pi : ℂ) *
            (dotProduct (ds j) (vecConj (s τ k)) + dotProduct (s τ j) (vecConj (ds k)))) τ :=
        hdot.const_mul _
      have hxj : HasDerivAt (fun u ↦ x u j) (dx j) τ := hsol.hasDerivAt_pole τ j
      have hxk : HasDerivAt (fun u ↦ conj (x u k)) (conj (dx k)) τ := by
        simpa only [Complex.star_def] using (hsol.hasDerivAt_pole τ k).star
      have hden : HasDerivAt (fun u ↦ (x u j - conj (x u k)) ^ 2)
          (2 * (x τ j - conj (x τ k)) * (dx j - conj (dx k))) τ := by
        simpa [pow_one] using (hxj.sub hxk).fun_pow 2
      have hne : x τ j - conj (x τ k) ≠ 0 := fun h0 ↦ by
        have := congr_arg Complex.im h0; simp at this; linarith [him j, him k]
      refine (hnum.fun_div hden (pow_ne_zero 2 hne)).congr_deriv ?_
      field_simp [hne]; ring
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ univ) ↦
      HasDerivAt.fun_sum fun k (_ : k ∈ univ) ↦
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hterm j k)
    have hE' := hsum.const_mul (2 : ℝ)
    simp only [Function.comp_def, Complex.reCLM_apply] at hE'
    let a : Fin N → Fin N → ℂ := fun j k ↦
      -2 * Real.pi * dotProduct (ds j) (vecConj (s τ k)) / (x τ j - conj (x τ k)) ^ 2 +
        4 * Real.pi * dx j * dotProduct (s τ j) (vecConj (s τ k)) / (x τ j - conj (x τ k)) ^ 3
    let b : Fin N → Fin N → ℂ := fun j k ↦
      -2 * Real.pi * dotProduct (s τ j) (vecConj (ds k)) / (x τ j - conj (x τ k)) ^ 2 -
        4 * Real.pi * conj (dx k) * dotProduct (s τ j) (vecConj (s τ k)) /
          (x τ j - conj (x τ k)) ^ 3
    have hsym : (∑ j : Fin N, ∑ k : Fin N, (a j k + b j k).re) =
        2 * (∑ j : Fin N, ∑ k : Fin N, a j k).re := by
      have hsplit : (∑ j : Fin N, ∑ k : Fin N, (a j k + b j k).re) =
          (∑ j : Fin N, ∑ k : Fin N, (a j k).re) + ∑ j : Fin N, ∑ k : Fin N, (b j k).re := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ Complex.add_re _ _
      have hflip : (∑ j : Fin N, ∑ k : Fin N, (b j k).re) =
          ∑ j : Fin N, ∑ k : Fin N, (a j k).re := by
        rw [Finset.sum_comm]; refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
        rw [← Complex.conj_re]; congr 1
        simp only [a, b, map_sub, map_div₀, map_mul, map_neg, map_ofNat, map_pow,
          Complex.conj_ofReal, Complex.conj_conj, star_dotProduct, vecConj_vecConj]
        rw [dotProduct_comm (vecConj (s τ k)) (ds j), dotProduct_comm (vecConj (s τ k)) (s τ j),
          show (conj (x τ k) - x τ j) ^ 2 = (x τ j - conj (x τ k)) ^ 2 by ring,
          show (conj (x τ k) - x τ j) ^ 3 = -((x τ j - conj (x τ k)) ^ 3) by ring, div_neg]
        ring
      rw [hsplit, hflip, ← two_mul]; simp_rw [← Complex.re_sum]
    have htot :=
      re_inner_crossProduct_halfLaplacian_eq_zero hcons (hsol.spin_ne_zero τ (Set.mem_univ _))
    change HasDerivAt _ (2 * ∑ j : Fin N, ∑ k : Fin N, (a j k + b j k).re) _ at hE'
    rw [hsym, htot, mul_zero, mul_zero] at hE'
    simpa [E, Complex.re_sum] using hE'
  have hconst : E t = E 0 := is_const_of_deriv_eq_zero (fun τ ↦ (hE_deriv τ).differentiableAt)
    (fun τ ↦ (hE_deriv τ).deriv) t 0
  have hsq : MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j)) ^ 2 =
      MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s 0) (x 0) (fun j ↦ (hsol.constraints 0 (Set.mem_univ 0)).2.1 j)) ^ 2 := by
    rw [hE_eq t, hE_eq 0, hconst]
  nlinarith [MeasureTheory.Lp.homSobolevNorm_nonneg (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j)),
    MeasureTheory.Lp.homSobolevNorm_nonneg (1 / 2)
      (ratSolPerturbLp (s 0) (x 0) (fun j ↦ (hsol.constraints 0 (Set.mem_univ 0)).2.1 j))]

/-- Strictly positive $\dot{H}^{1/2}(\mathbb{R})$ norm for any nontrivial ($N > 0$) rational
solution to the Half-Wave Maps equation. -/
theorem homSobolevNorm_ratSolPerturb_half_pos {N : ℕ} (hN : 0 < N) {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ) :
    0 < MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t)
        (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j)) := by
  rw [homSobolevNorm_ratSolPerturb_half_const hsol t]
  refine lt_of_le_of_ne (MeasureTheory.Lp.homSobolevNorm_nonneg _ _) (fun h0 ↦ ?_)
  have hneg0 : MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s 0) (x 0) (fun j ↦ (hsol.constraints 0 (Set.mem_univ 0)).2.1 j)) = 0 := by
    have hsq := homSobolevNorm_ratSolPerturb_half_sq (s 0) (x 0)
      (fun j ↦ (hsol.constraints 0 (Set.mem_univ 0)).2.1 j)
    rw [← h0, zero_pow two_ne_zero] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  let j₀ : Fin N := ⟨0, hN⟩
  have hlim := lemma_isolated (fun _ : ℕ ↦ s 0) (fun _ : ℕ ↦ x 0)
    (fun _ j ↦ (hsol.constraints 0 (Set.mem_univ 0)).2.1 j)
    (C_bd := ∑ k : Fin N, spinNorm (s 0 k))
    (fun _ j ↦ single_le_sum (fun k _ ↦ spinNorm_nonneg (s 0 k)) (mem_univ j)) j₀
    (M := (x 0 j₀).im) (fun _ ↦ le_rfl) (offDiagSep_pos (hsol.constraints 0 (Set.mem_univ 0)).2.2.1)
    (fun _ k hkj₀ ↦ by
      simpa only [dist_eq_norm, norm_sub_rev] using offDiagSep_le (x 0) hkj₀)
    (by simp only [hneg0]; exact tendsto_const_nhds)
  exact hsol.spin_ne_zero 0 (Set.mem_univ 0) j₀ (tendsto_nhds_unique tendsto_const_nhds hlim)

private lemma homSobolevNorm_ratSolNeg_tendsto_zero_of_perturb {N : ℕ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ} {hx_im : ∀ t j, 0 < (x t j).im}
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (hx_im t))) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x t) (hx_im t))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x t) (hx_im t)) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s t) (x t) (hx_im t)) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (hsob.pow 2).div_const (2 : ℝ)
    exact h0.congr fun t ↦ by rw [homSobolevNorm_ratSolPerturb_half_sq]; ring
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _)

private lemma tendsto_spins_zero_of_eventually_sep {N : ℕ}
    (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) (hx_im : ∀ t j, 0 < (x t j).im)
    {S_bd t₀ M δ : ℝ} (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd) (hδ : 0 < δ)
    (hM : ∀ t ≥ t₀, ∀ j, (x t j).im ≤ M)
    (hsep : ∀ t ≥ t₀, ∀ j k, j ≠ k → δ ≤ ‖x t j - x t k‖)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x t) (hx_im t))) atTop (𝓝 0)) :
    ∀ j : Fin N, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 0) := by
  intro j; by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose t ht_ge ht_eps using fun n : ℕ ↦ hfreq (max t₀ (n : ℝ))
  have ht_t₀ : ∀ n, t₀ ≤ t n := fun n ↦ (le_max_left _ _).trans (ht_ge n)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right t₀ _).trans (ht_ge n)) tendsto_natCast_atTop_atTop
  have hlim := lemma_isolated (fun n ↦ s (t n)) (fun n ↦ x (t n)) (fun n ↦ hx_im (t n))
    (fun n ↦ hs_bd (t n)) j (fun n ↦ hM (t n) (ht_t₀ n) j) hδ
    (fun n k hkj ↦ hsep (t n) (ht_t₀ n) j k hkj.symm) (hsob.comp ht_top)
  have hle : ε ≤ 0 := ge_of_tendsto (by simpa using hlim.norm) (.of_forall fun n ↦ by
    simpa [dist_zero_right] using ht_eps n)
  linarith

/-- General separated-pole spins-to-zero theorem (`arXiv:2502.08604`, Appendix C, L2934–2947,
for arbitrary rational functions at $t \to \infty$ with pole separation and bounded
$\mathrm{Im}(x_j)$). -/
theorem theorem_sobolevToZero_implies_spinsToZero_of_sep {N : ℕ}
    (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) (hx_im : ∀ t j, 0 < (x t j).im)
    {S_bd M : ℝ} (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd) (hM : ∀ t j, (x t j).im ≤ M)
    (hsep : ∃ t₀ δ : ℝ, 0 < δ ∧ ∀ t ≥ t₀, ∀ j k, j ≠ k → δ ≤ ‖x t j - x t k‖)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x t) (hx_im t))) atTop (𝓝 0)) :
    ∀ j : Fin N, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 0) := by
  obtain ⟨t₀, δ, hδ, hsep_le⟩ := hsep
  exact tendsto_spins_zero_of_eventually_sep s x hx_im hs_bd hδ (fun t _ j ↦ hM t j) hsep_le hsob

/-- Separated-pole spins-to-zero theorem for real-valued rational perturbations `ratSolPerturbLp`
with bounded spins, bounded pole imaginary parts, and eventual pairwise pole separation. -/
theorem theorem_sobolevToZero_implies_spinsToZero_of_sep_ratSolPerturb {N : ℕ}
    (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) (hx_im : ∀ t j, 0 < (x t j).im)
    {S_bd M : ℝ} (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd) (hM : ∀ t j, (x t j).im ≤ M)
    (hsep : ∃ t₀ δ : ℝ, 0 < δ ∧ ∀ t ≥ t₀, ∀ j k, j ≠ k → δ ≤ ‖x t j - x t k‖)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (hx_im t))) atTop (𝓝 0)) :
    ∀ j : Fin N, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 0) :=
  theorem_sobolevToZero_implies_spinsToZero_of_sep s x hx_im hs_bd hM hsep
    (homSobolevNorm_ratSolNeg_tendsto_zero_of_perturb hsob)

/-- Sharp non-vacuous spins-to-zero theorem of Appendix C for general rational functions whose
poles are eigenvalues of $X_0 + t L_0$ with $L_0$ diagonalizable and pairwise distinct real
eigenvalues: convergence to $0$ in $\dot{H}^{1/2}(\mathbb{R})$ as $t \to +\infty$ forces every
spin residue $s_j(t)$ to converge to $0$. -/
theorem theorem_sobolevToZero_implies_spinsToZero_of_distinctRealEigenvalues {N : ℕ}
    (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) (hx_im : ∀ t j, 0 < (x t j).im)
    {S_bd : ℝ} (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd)
    (X₀ L₀ : Matrix (Fin N) (Fin N) ℂ) (U : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ t, IsUnit (U t))
    (hX : ∀ t, Matrix.diagonal (x t) = U t * (X₀ + (t : ℂ) • L₀) * (U t)⁻¹)
    {v : Fin N → ℝ} (hv_inj : Function.Injective v)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P)
    (hL : L₀ = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (hx_im t))) atTop (𝓝 0)) :
    ∀ j : Fin N, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 0) := by
  have hchar : ∀ t : ℝ, (Matrix.diagonal (x t)).charpoly = (X₀ + (t : ℂ) • L₀).charpoly :=
    fun t ↦ by
      obtain ⟨u, hu⟩ := hU t; rw [hX t, ← hu]
      exact Matrix.charpoly_units_conj u (X₀ + (t : ℂ) • L₀)
  obtain ⟨T₀, R₀, -, hR₀, hdisj, hcov⟩ :=
    exists_ball_cov_of_charpoly_eq_linear x X₀ L₀ hv_inj hP hL hchar
  have hmatch : ∀ t ≥ T₀ + 1, ∃ φ : Equiv.Perm (Fin N),
      ∀ j : Fin N, ‖x t j - ((v (φ j) * t : ℝ) : ℂ)‖ < R₀ := fun t ht ↦ by
    obtain ⟨φ, hφ⟩ := exists_perm_ball_at (x := x t) (z := fun k ↦ ((v k * t : ℝ) : ℂ))
      (fun k₁ k₂ hne ↦ by linarith [hdisj t (by linarith) k₁ k₂ hne]) (hcov t ht)
    exact ⟨φ, fun j ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hφ j⟩
  have hM : ∀ t ≥ T₀ + 1, ∀ j : Fin N, (x t j).im ≤ R₀ := fun t ht j ↦ by
    obtain ⟨φ, hφ⟩ := hmatch t ht
    have him : (x t j).im = (x t j - ((v (φ j) * t : ℝ) : ℂ)).im := by simp
    rw [him]
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hφ j).le
  have hsep : ∀ t ≥ T₀ + 1, ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → R₀ ≤ ‖x t j₁ - x t j₂‖ :=
    fun t ht j₁ j₂ hne ↦ by
      obtain ⟨φ, hφ⟩ := hmatch t ht
      have h3 := hdisj t (by linarith) (φ j₁) (φ j₂) (fun h ↦ hne (φ.injective h))
      have htri : ‖((v (φ j₁) * t : ℝ) : ℂ) - ((v (φ j₂) * t : ℝ) : ℂ)‖ ≤
          ‖x t j₁ - ((v (φ j₁) * t : ℝ) : ℂ)‖ + ‖x t j₁ - x t j₂‖ +
            ‖x t j₂ - ((v (φ j₂) * t : ℝ) : ℂ)‖ := by
        rw [show ((v (φ j₁) * t : ℝ) : ℂ) - ((v (φ j₂) * t : ℝ) : ℂ) =
          (x t j₁ - x t j₂) - (x t j₁ - ((v (φ j₁) * t : ℝ) : ℂ)) +
            (x t j₂ - ((v (φ j₂) * t : ℝ) : ℂ)) by ring]
        linarith [norm_add_le ((x t j₁ - x t j₂) - (x t j₁ - ((v (φ j₁) * t : ℝ) : ℂ)))
          (x t j₂ - ((v (φ j₂) * t : ℝ) : ℂ)),
          norm_sub_le (x t j₁ - x t j₂) (x t j₁ - ((v (φ j₁) * t : ℝ) : ℂ))]
      linarith [hφ j₁, hφ j₂]
  exact tendsto_spins_zero_of_eventually_sep s x hx_im hs_bd hR₀ hM hsep
    (homSobolevNorm_ratSolNeg_tendsto_zero_of_perturb hsob)

/-- Unconditional non-vacuity witness for
`theorem_sobolevToZero_implies_spinsToZero_of_distinctRealEigenvalues`: for every $N \in \mathbb{N}$
there exist everywhere-nonvanishing spins, upper-half-plane poles, and diagonalizable Lax data
satisfying every hypothesis of the theorem. -/
theorem exists_nonvacuous_sobolevToZero_distinctRealEigenvalues (N : ℕ) :
    ∃ (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) (hx_im : ∀ t j, 0 < (x t j).im)
      (S_bd : ℝ) (X₀ L₀ : Matrix (Fin N) (Fin N) ℂ) (U : ℝ → Matrix (Fin N) (Fin N) ℂ)
      (v : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℂ),
      (∀ t j, s t j ≠ 0) ∧
      (∀ t j, spinNorm (s t j) ≤ S_bd) ∧
      (∀ t, IsUnit (U t)) ∧
      (∀ t, Matrix.diagonal (x t) = U t * (X₀ + (t : ℂ) • L₀) * (U t)⁻¹) ∧
      Function.Injective v ∧
      IsUnit P ∧
      L₀ = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹ ∧
      Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s t) (x t) (hx_im t))) atTop (𝓝 0) := by
  let w : Fin 3 → ℂ := ![1, Complex.I, 0]
  let s : ℝ → Fin N → Fin 3 → ℂ := fun t _ ↦ (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) • w
  let x : ℝ → Fin N → ℂ := fun t j ↦ (((j : ℝ) * t : ℝ) : ℂ) + Complex.I
  have hx_im : ∀ t j, 0 < (x t j).im := fun t j ↦ by simp [x]
  let X₀ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun _ ↦ Complex.I)
  let L₀ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j ↦ ((j : ℝ) : ℂ))
  let U : ℝ → Matrix (Fin N) (Fin N) ℂ := fun _ ↦ 1
  let v : Fin N → ℝ := fun j ↦ (j : ℝ)
  let P : Matrix (Fin N) (Fin N) ℂ := 1
  refine ⟨s, x, hx_im, spinNorm w, X₀, L₀, U, v, P, ?_, ?_, fun _ ↦ isUnit_one, ?_,
    fun a b h ↦ Fin.ext (Nat.cast_injective h), isUnit_one, by simp [L₀, P, v], ?_⟩
  · intro t j h0
    have h00 := congr_fun h0 0
    simp only [s, w, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one,
      Pi.zero_apply, Complex.ofReal_eq_zero, inv_eq_zero] at h00
    linarith [sq_nonneg t]
  · intro t j
    rw [spinNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle1 : (1 + t ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
    simpa using mul_le_mul_of_nonneg_right hle1 (spinNorm_nonneg w)
  · intro t; ext a b
    by_cases hab : a = b
    · subst hab; simp [U, X₀, L₀, x, add_comm, mul_comm]
    · simp [U, X₀, L₀, hab]
  · have hdot : ∀ t j k, dotProduct (s t j) (vecConj (s t k)) =
        2 * (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) ^ 2 := fun t j k ↦ by
      simp only [s, w, dotProduct, vecConj_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, Complex.conj_ofReal,
        map_one, Complex.conj_I, map_zero, mul_zero, add_zero]
      calc _ = (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) ^ 2 * (1 - Complex.I ^ 2) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have hsq_le : ∀ t : ℝ, MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s t) (x t) (hx_im t)) ^ 2 ≤
        2 * (N : ℝ) ^ 2 * Real.pi * ((1 + t ^ 2)⁻¹) ^ 2 := fun t ↦ by
      rw [homSobolevNorm_ratSolPerturb_half_sq, homSobolevNorm_ratSolNeg_half_sq]
      have hterm : ∀ j k : Fin N,
          (-2 * Real.pi * dotProduct (s t j) (vecConj (s t k)) /
            (x t j - conj (x t k)) ^ 2).re ≤ Real.pi * ((1 + t ^ 2)⁻¹) ^ 2 := fun j k ↦ by
        refine (Complex.re_le_norm _).trans ?_
        have him2 : (x t j - conj (x t k)).im = 2 := by simp [x]; ring
        have hden : (2 : ℝ) ≤ ‖x t j - conj (x t k)‖ := by
          have := Complex.abs_im_le_norm (x t j - conj (x t k))
          rw [him2, abs_of_pos two_pos] at this; exact this
        rw [hdot t j k, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_mul, Complex.norm_ofNat,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
        have h4 : (4 : ℝ) ≤ ‖x t j - conj (x t k)‖ ^ 2 := by nlinarith
        calc 2 * Real.pi * (2 * ((1 + t ^ 2)⁻¹) ^ 2) / ‖x t j - conj (x t k)‖ ^ 2
            ≤ 2 * Real.pi * (2 * ((1 + t ^ 2)⁻¹) ^ 2) / 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h4
          _ = Real.pi * ((1 + t ^ 2)⁻¹) ^ 2 := by ring
      have hsum : (∑ j : Fin N, ∑ k : Fin N,
          (-2 * Real.pi * dotProduct (s t j) (vecConj (s t k)) /
            (x t j - conj (x t k)) ^ 2)).re ≤ (N : ℝ) ^ 2 * (Real.pi * ((1 + t ^ 2)⁻¹) ^ 2) := by
        simp_rw [Complex.re_sum]
        refine (sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ hterm j k).trans ?_
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf; rfl
      linarith
    have hinv0 : Tendsto (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
        (tendsto_pow_atTop two_ne_zero))
    have hupper : Tendsto (fun t : ℝ ↦ 2 * (N : ℝ) ^ 2 * Real.pi * ((1 + t ^ 2)⁻¹) ^ 2)
        atTop (𝓝 0) := by simpa using (hinv0.pow 2).const_mul (2 * (N : ℝ) ^ 2 * Real.pi)
    have hsq0 : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s t) (x t) (hx_im t)) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hupper
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _)

/-- Any nontrivial ($N > 0$) rational HWM solution cannot converge to `0` in
$\dot{H}^{1/2}(\mathbb{R})$. -/
theorem not_tendsto_sobolev_zero_of_pos {N : ℕ} (hN : 0 < N) {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) :
    ¬ Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j)))
      atTop (𝓝 0) := by
  intro hsob
  have hconst : (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j))) =
      fun _ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s 0) (x 0) (fun j ↦ (hsol.constraints 0 (Set.mem_univ 0)).2.1 j)) :=
    funext (homSobolevNorm_ratSolPerturb_half_const hsol)
  rw [hconst] at hsob
  exact (homSobolevNorm_ratSolPerturb_half_pos hN hsol 0).ne'
    (tendsto_nhds_unique tendsto_const_nhds hsob)

end Papers.arxiv_2502_08604
