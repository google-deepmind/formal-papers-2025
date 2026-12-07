module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2506_16420.CriticalPointUHFEnergies
public import Papers.arxiv_2506_16420.FockExcitation
public import Papers.arxiv_2506_16420.LinearResponseUHF
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Weakly-Interacting Comparison: FCI, LR-UHF, and CP-UHF (Section 4.2)

Formalization under standard Lean axioms of the Section 4.2 comparison between Full
Configuration Interaction (`FCI`), Linear-Response UHF (`LR-UHF`), and Critical-Point UHF (`CP-UHF`)
in the weakly-interacting limit `\eta \to 0^+` (`LR_Kahler_v2.tex`, Section 4.2, lines 798–809):

* `lrUHF_homoLumo_slopes`: exact first-order identification of the `LR-UHF` minus/plus HOMO–LUMO
  branches with `\omega_T^{\mathrm{FCI},(1)}` and `\omega_S^{\mathrm{FCI},(1)}`, together with
  `\omega^{\mathrm{CP-UHF},(1)}_{\mathrm{HOMO-LUMO}} - \omega_T^{\mathrm{FCI},(1)} = (ia|ai)`.
* `lrUHF_homoLumo_eq_fciTriplet_lt_cpUHF`: quantitative `\mathcal{O}(\eta^2)` coincidence between
  the lowest `LR-UHF` frequency and the `FCI` triplet excitation energy, and strict ordering
  `\omega^{\mathrm{LR-UHF}}_{\mathrm{HOMO-LUMO},-}(\eta), \omega_T^{\mathrm{FCI}}(\eta) <`
  `\omega^{\mathrm{CP-UHF}}_{\mathrm{HOMO-LUMO}}(\eta)` for small `\eta > 0` whenever
  `(ia|ai) > 0`.
* `uhfComparisonWitness_Np2_Nb3`: concrete non-vacuity witness on `N_p = 2, N_b = 3` (`4`
  electrons in `3` spatial orbitals) jointly instantiating Assumption `(H)`, `O(N_b)`
  diagonalization, nonvanishing exchange on every `(i, a)` pair, strict symplectic splitting, and
  strict separation `LR-UHF ≈ FCI-T < CP-UHF < FCI-S ≈ LR-UHF(+)` (`-3/4 < -1/2 < -1/4`).

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (lines 772–809) and Appendix A.1–A.3 (lines 1016–1212).

## Formalization Notes

None (see `FockSlaterCondon` and `CriticalPointUHFEnergies`).
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

section UHFComparisonTheorems

private lemma occBelow_pred_eq_erase' {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    occBelow (Np - 1) Nb = (occBelow Np Nb).erase ⟨Np - 1, by omega⟩ := by
  ext k; simp only [mem_occBelow, Finset.mem_erase, ne_eq, Fin.ext_iff]; omega

private lemma analyticAt_right_taylor_order_two' {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ K > 0, ∃ δ > 0, ∀ η ∈ Set.Ico (0 : ℝ) δ,
      |f η - (f 0 + η * deriv f 0)| ≤ K * η ^ 2 := by
  obtain ⟨r₁, hr₁, hball₁⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hball₂⟩ := hf.deriv.exists_ball_analyticOnNhd
  have hcont : ContinuousAt (fun t ↦ ‖deriv (deriv f) t‖) 0 := hf.deriv.deriv.continuousAt.norm
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds (lt_add_one ‖deriv (deriv f) 0‖)))
  let K : ℝ := ‖deriv (deriv f) 0‖ + 1
  let δ : ℝ := min r₁ (min r₂ r₃)
  refine ⟨K, by positivity, δ, lt_min hr₁ (lt_min hr₂ hr₃), fun η hη ↦ ?_⟩
  have hs : ∀ t ∈ Set.Icc (0 : ℝ) η, t ∈ Metric.ball (0 : ℝ) δ := fun t ht ↦ by
    have hlt : t < δ := lt_of_le_of_lt ht.2 hη.2
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht.1] using hlt
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) η, HasDerivAt f (deriv f t) t := fun t ht ↦
    (hball₁ t (Metric.ball_subset_ball (min_le_left _ _) (hs t ht))).differentiableAt.hasDerivAt
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) η,
      HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t ht ↦
    (hball₂ t (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) (hs t ht))).differentiableAt.hasDerivAt
  have hbd2 : ∀ t ∈ Set.Icc (0 : ℝ) η, ‖deriv (deriv f) t‖ ≤ K := fun t ht ↦
    (hball₃ (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) (hs t ht))).le
  have hfp_mvt : ∀ t ∈ Set.Icc (0 : ℝ) η, ‖deriv f t - deriv f 0‖ ≤ K * η := fun t ht ↦ by
    have hm := (convex_Icc (0 : ℝ) η).norm_image_sub_le_of_norm_deriv_le
      (fun s hs' ↦ (hd2 s hs').differentiableAt)
      (fun s hs' ↦ by rw [(hd2 s hs').deriv]; exact hbd2 s hs')
      ⟨le_rfl, hη.1⟩ ht
    refine hm.trans ?_
    have htn : ‖t - 0‖ ≤ η := by simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    exact mul_le_mul_of_nonneg_left htn (by positivity)
  let g : ℝ → ℝ := fun t ↦ f t - (f 0 + t * deriv f 0)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) η, HasDerivAt g (deriv f t - deriv f 0) t := fun t ht ↦ by
    have h1 := (hasDerivAt_id t).mul_const (deriv f 0)
    rw [one_mul] at h1
    exact (hd1 t ht).sub (h1.const_add (f 0))
  have hm := (convex_Icc (0 : ℝ) η).norm_image_sub_le_of_norm_deriv_le
    (fun s hs' ↦ (hg_deriv s hs').differentiableAt)
    (fun s hs' ↦ by rw [(hg_deriv s hs').deriv]; exact hfp_mvt s hs')
    ⟨le_rfl, hη.1⟩ ⟨hη.1, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg hη.1] at hm
  simpa only [g, sq, mul_assoc] using hm

private lemma blockSumEquiv_homo {Np m Nb : ℕ} (hdim : Np + m = Nb) (hNp : 1 ≤ Np)
    (hNb' : Np + 1 ≤ Nb) :
    blockSumEquiv hdim (Sum.inl ⟨Np - 1, by omega⟩) = ⟨Np - 1, by omega⟩ ∧
    blockSumEquiv hdim (Sum.inr ⟨0, by omega⟩) = ⟨Np, hNb'⟩ :=
  ⟨Fin.ext rfl, Fin.ext (Nat.add_zero Np)⟩

/-- Exact first-order identity on the HOMO–LUMO pair `(i, a) = (N_p - 1, N_p)`: under
`(a i | i a) \ge 0`, the `LR-UHF` minus/plus slopes equal `\omega_T^{\mathrm{FCI},(1)}` and
`\omega_S^{\mathrm{FCI},(1)}`, while `\omega^{\mathrm{CP-UHF},(1)}_{\mathrm{HOMO-LUMO}}`
exceeds `\omega_T^{\mathrm{FCI},(1)}` by `(ia|ai)`. -/
theorem lrUHF_homoLumo_slopes {Np m Nb : ℕ} (hdim : Np + m = Nb) (hNp : 1 ≤ Np)
    (hNb' : Np + 1 ≤ Nb) (V : TwoElectronIntegrals Nb) :
    let i' := blockSumEquiv hdim (Sum.inl ⟨Np - 1, by omega⟩)
    let a' := blockSumEquiv hdim (Sum.inr ⟨0, by omega⟩)
    let c₁ := (∑ j ∈ occBelow Np Nb, (V.antisym a' a' j j + V a' a' j j)) -
      (∑ j ∈ occBelow Np Nb, (V.antisym i' i' j j + V i' i' j j)) + V.antisym a' i' i' a'
    V a' i' i' a' = V ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩ ∧
    (0 ≤ V a' i' i' a' →
      c₁ - |V a' i' i' a'| = fciTripletFirstOrder hNp hNb' V ∧
      c₁ + |V a' i' i' a'| = fciSingletFirstOrder hNp hNb' V ∧
      cpUHFHLFirstOrder hNp hNb' V - (c₁ - |V a' i' i' a'|) =
        V ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩) := by
  intro i' a' c₁
  obtain ⟨hi_eq, ha_eq⟩ := blockSumEquiv_homo hdim hNp hNb'
  have hv : V a' i' i' a' = V ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩ := by
    dsimp only [a', i']; rw [hi_eq, ha_eq, V.symm_left, V.symm_right]
  refine ⟨hv, fun hnn ↦ ?_⟩
  have hc₁ := lrUHF_firstOrder_center_eq hdim V ⟨Np - 1, by omega⟩ ⟨0, by omega⟩
  dsimp only at hc₁
  change c₁ = _ at hc₁
  rw [hi_eq, ha_eq, ← occBelow_pred_eq_erase' hNp hNb'] at hc₁
  have habs : |V a' i' i' a'| =
      V ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩ := by
    rw [abs_of_nonneg hnn, hv]
  have hT : c₁ - |V a' i' i' a'| = fciTripletFirstOrder hNp hNb' V := by
    rw [hc₁, habs, fciTripletFirstOrder_def]
  have hS : c₁ + |V a' i' i' a'| = fciSingletFirstOrder hNp hNb' V := by
    rw [hc₁, habs, fciSingletFirstOrder_def]
  refine ⟨hT, hS, ?_⟩
  rw [hT]
  exact cpUHFHLFirstOrder_sub_fciTripletFirstOrder hNp hNb' V

private lemma homoLumo_sort_zero {Np m Nb : ℕ} (hdim : Np + m = Nb) (hNp : 1 ≤ Np)
    (hNb' : Np + 1 ≤ Nb) {ε₀ : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε₀) :
    let ω₀ : Fin (Np * m) → ℝ := fun idx ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
    let σ := Tuple.sort ω₀
    let p₀ : Fin Np × Fin m := (⟨Np - 1, by omega⟩, ⟨0, by omega⟩)
    σ.symm (finProdFinEquiv p₀) = ⟨0, Nat.mul_pos hNp (by omega)⟩ ∧
      ∀ k : Fin (Np * m), k ≠ ⟨0, Nat.mul_pos hNp (by omega)⟩ →
        ω₀ (σ ⟨0, Nat.mul_pos hNp (by omega)⟩) < ω₀ (σ k) := by
  intro ω₀ σ p₀
  have hH_mono : StrictMono ε₀ := (hasNonDegenerateOrbitalSums_iff Np Nb ε₀).mp hH |>.1
  have hlt : ∀ idx : Fin (Np * m), idx ≠ finProdFinEquiv p₀ →
      ω₀ (finProdFinEquiv p₀) < ω₀ idx := fun idx hne ↦ by
    let p := finProdFinEquiv.symm idx
    have hp_ne : p ≠ p₀ := fun h ↦ hne (by
      dsimp [p] at h; rw [← h, finProdFinEquiv.apply_symm_apply])
    have hi_le : (blockSumEquiv hdim (Sum.inl p.1) : Fin Nb) ≤
        blockSumEquiv hdim (Sum.inl p₀.1) := by
      change p.1.1 ≤ Np - 1; omega
    have ha_le : (blockSumEquiv hdim (Sum.inr p₀.2) : Fin Nb) ≤
        blockSumEquiv hdim (Sum.inr p.2) := by
      change Np + 0 ≤ Np + p.2.1; omega
    have hεi : ε₀ (blockSumEquiv hdim (Sum.inl p.1)) ≤
        ε₀ (blockSumEquiv hdim (Sum.inl p₀.1)) := hH_mono.monotone hi_le
    have hεa : ε₀ (blockSumEquiv hdim (Sum.inr p₀.2)) ≤
        ε₀ (blockSumEquiv hdim (Sum.inr p.2)) := hH_mono.monotone ha_le
    have hstrict : (blockSumEquiv hdim (Sum.inl p.1) : Fin Nb) <
          blockSumEquiv hdim (Sum.inl p₀.1) ∨
        (blockSumEquiv hdim (Sum.inr p₀.2) : Fin Nb) <
          blockSumEquiv hdim (Sum.inr p.2) := by
      by_contra hcon; push Not at hcon
      have h1 : p.1 = p₀.1 := Fin.ext (by
        have h1' : (blockSumEquiv hdim (Sum.inl p₀.1)).1 ≤
            (blockSumEquiv hdim (Sum.inl p.1)).1 := hcon.1
        change p₀.1.1 ≤ p.1.1 at h1'
        dsimp only [p₀] at h1' ⊢
        omega)
      have h2 : p.2 = p₀.2 := Fin.ext (by
        have h2' : (blockSumEquiv hdim (Sum.inr p.2)).1 ≤
            (blockSumEquiv hdim (Sum.inr p₀.2)).1 := hcon.2
        change Np + p.2.1 ≤ Np + p₀.2.1 at h2'
        dsimp only [p₀] at h2' ⊢
        omega)
      exact hp_ne (Prod.ext h1 h2)
    have hgoal : ω₀ (finProdFinEquiv p₀) =
        ε₀ (blockSumEquiv hdim (Sum.inr p₀.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p₀.1)) := by
      dsimp only [ω₀]; rw [finProdFinEquiv.symm_apply_apply]
    have hgoal2 : ω₀ idx =
        ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1)) := rfl
    rw [hgoal, hgoal2]
    rcases hstrict with hlt1 | hlt2
    · have := hH_mono hlt1; linarith
    · have := hH_mono hlt2; linarith
  have hk0 : σ.symm (finProdFinEquiv p₀) = ⟨0, Nat.mul_pos hNp (by omega)⟩ := by
    by_contra hne
    have h0_lt : (⟨0, Nat.mul_pos hNp (by omega)⟩ : Fin (Np * m)) ≤
        σ.symm (finProdFinEquiv p₀) := Fin.mk_le_mk.mpr (Nat.zero_le _)
    have hmono := Tuple.monotone_sort ω₀ h0_lt
    simp only [Function.comp_apply] at hmono
    rw [show Tuple.sort ω₀ = σ from rfl, σ.apply_symm_apply] at hmono
    have hσ_ne : σ ⟨0, Nat.mul_pos hNp (by omega)⟩ ≠ finProdFinEquiv p₀ := fun h ↦ hne (by
      rw [← h, σ.symm_apply_apply])
    linarith [hlt _ hσ_ne]
  refine ⟨hk0, fun k hk ↦ ?_⟩
  have hσ_ne : σ k ≠ finProdFinEquiv p₀ := fun h ↦ hk (by
    rw [← hk0, ← h, σ.symm_apply_apply])
  have h0 := hlt (σ k) hσ_ne
  have heq : σ ⟨0, Nat.mul_pos hNp (by omega)⟩ = finProdFinEquiv p₀ := by
    rw [← hk0, σ.apply_symm_apply]
  rw [heq]; exact h0

private def pairSlopeCenter {Np m Nb : ℕ} (hdim : Np + m = Nb) (V' : TwoElectronIntegrals Nb)
    (p : Fin Np × Fin m) : ℝ :=
  let i' := blockSumEquiv hdim (Sum.inl p.1)
  let a' := blockSumEquiv hdim (Sum.inr p.2)
  (∑ j ∈ occBelow Np Nb, (V'.antisym a' a' j j + V' a' a' j j)) -
    (∑ j ∈ occBelow Np Nb, (V'.antisym i' i' j j + V' i' i' j j)) + V'.antisym a' i' i' a'

private def pairSlopeBound {Np m Nb : ℕ} (hdim : Np + m = Nb) (V' : TwoElectronIntegrals Nb)
    (p : Fin Np × Fin m) : ℝ :=
  let i' := blockSumEquiv hdim (Sum.inl p.1)
  let a' := blockSumEquiv hdim (Sum.inr p.2)
  |pairSlopeCenter hdim V' p| + |V' a' i' i' a'|

private lemma exists_pairSlopeBound_top {Np m Nb : ℕ} (hdim : Np + m = Nb) (hNp : 1 ≤ Np)
    (hm : 0 < m) (V' : TwoElectronIntegrals Nb) :
    ∃ cMax > 0, 1 ≤ cMax ∧ ∀ p : Fin Np × Fin m, pairSlopeBound hdim V' p ≤ cMax := by
  have hn_pos : 0 < Np * m := Nat.mul_pos hNp hm
  have hne : (Finset.univ : Finset (Fin (Np * m))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩
  let f : Fin (Np * m) → ℝ := fun q ↦ pairSlopeBound hdim V' (finProdFinEquiv.symm q)
  refine ⟨1 + Finset.univ.sup' hne f, ?_, ?_, fun p ↦ ?_⟩
  · have hnn : 0 ≤ f ⟨0, hn_pos⟩ := by dsimp only [f, pairSlopeBound]; positivity
    have hsup : 0 ≤ Finset.univ.sup' hne f := le_trans hnn (Finset.le_sup' f (Finset.mem_univ _))
    linarith
  · have hnn : 0 ≤ f ⟨0, hn_pos⟩ := by dsimp only [f, pairSlopeBound]; positivity
    have hsup : 0 ≤ Finset.univ.sup' hne f := le_trans hnn (Finset.le_sup' f (Finset.mem_univ _))
    linarith
  · have hle := Finset.le_sup' f (Finset.mem_univ (finProdFinEquiv p))
    dsimp only [f] at hle
    rw [finProdFinEquiv.symm_apply_apply] at hle
    linarith

private lemma pair_slope_abs_le {Np m Nb : ℕ} (hdim : Np + m = Nb) (V' : TwoElectronIntegrals Nb)
    (p : Fin Np × Fin m) {cMax : ℝ} (hc : pairSlopeBound hdim V' p ≤ cMax) :
    let i' := blockSumEquiv hdim (Sum.inl p.1)
    let a' := blockSumEquiv hdim (Sum.inr p.2)
    |pairSlopeCenter hdim V' p - (|V' a' i' i' a'|)| ≤ cMax ∧
      |pairSlopeCenter hdim V' p + (|V' a' i' i' a'|)| ≤ cMax := by
  intro i' a'
  dsimp only [pairSlopeBound] at hc
  have h1 := abs_sub (pairSlopeCenter hdim V' p) |V' a' i' i' a'|
  have h2 := abs_add_le (pairSlopeCenter hdim V' p) |V' a' i' i' a'|
  rw [abs_abs] at h1 h2
  exact ⟨h1.trans hc, h2.trans hc⟩

private lemma exists_min_orbital_gap {Np m Nb : ℕ} (hdim : Np + m = Nb) (hNp : 1 ≤ Np)
    (hNb' : Np + 1 ≤ Nb) {ε₀ : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε₀) :
    let ω₀ : Fin (Np * m) → ℝ := fun idx ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
    let σ := Tuple.sort ω₀
    ∃ minGap > 0, minGap ≤ 1 ∧
      ∀ k : Fin (Np * m), k ≠ ⟨0, Nat.mul_pos hNp (by omega)⟩ →
        minGap ≤ ω₀ (σ k) - ω₀ (σ ⟨0, Nat.mul_pos hNp (by omega)⟩) := by
  intro ω₀ σ
  have hm : 0 < m := by omega
  have hn_pos : 0 < Np * m := Nat.mul_pos hNp hm
  have hne : (Finset.univ : Finset (Fin (Np * m))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩
  obtain ⟨_, hω_gap⟩ := homoLumo_sort_zero hdim hNp hNb' hH
  let fGap : Fin (Np * m) → ℝ := fun k ↦
    if k.1 = 0 then (1 : ℝ) else ω₀ (σ k) - ω₀ (σ ⟨0, hn_pos⟩)
  refine ⟨Finset.univ.inf' hne fGap, ?_, ?_, fun k hk ↦ ?_⟩
  · change 0 < Finset.univ.inf' hne fGap
    rw [Finset.lt_inf'_iff]; intro k _; dsimp only [fGap]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, sub_pos]; exact hω_gap k (fun h ↦ hk0 (congrArg Fin.val h))
  · have hle := Finset.inf'_le fGap (Finset.mem_univ ⟨0, hn_pos⟩)
    exact hle.trans_eq (by dsimp only [fGap]; simp)
  · have hkne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
    have hle := Finset.inf'_le fGap (Finset.mem_univ k)
    exact hle.trans_eq (by dsimp only [fGap]; simp [hkne])

private lemma lrUHF_eig0_lt_non_homo {Np m Nb : ℕ} (hdim : Np + m = Nb) (hNp : 1 ≤ Np)
    (hNb' : Np + 1 ≤ Nb) {ε₀ : Fin Nb → ℝ}
    (V' : TwoElectronIntegrals Nb) {C cMax minGap : ℝ} (hC_pos : 0 < C) (hcMax_pos : 0 < cMax)
    (hcMax_one : 1 ≤ cMax) (hminGap_le : minGap ≤ 1)
    (hcMax : ∀ p : Fin Np × Fin m, pairSlopeBound hdim V' p ≤ cMax)
    {ω₀ : Fin (Np * m) → ℝ}
    (hω₀_def : ω₀ = fun idx ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1)))
    (hminGap : ∀ k : Fin (Np * m), k ≠ ⟨0, Nat.mul_pos hNp (by omega)⟩ →
      minGap ≤ ω₀ (Tuple.sort ω₀ k) - ω₀ (Tuple.sort ω₀ ⟨0, Nat.mul_pos hNp (by omega)⟩))
    (hk0 : (Tuple.sort ω₀).symm (finProdFinEquiv (⟨Np - 1, by omega⟩, ⟨0, by omega⟩)) =
      ⟨0, Nat.mul_pos hNp (by omega)⟩)
    {η : ℝ} (hη0 : 0 < η) (hη_gap : η < minGap / (2 * (C + 2 * cMax)))
    {lam : Fin (2 * (Np * m)) → ℝ}
    (hlr : ∀ p : Fin Np × Fin m,
      let i' := blockSumEquiv hdim (Sum.inl p.1)
      let a' := blockSumEquiv hdim (Sum.inr p.2)
      let k := (Tuple.sort ω₀).symm (finProdFinEquiv p)
      |lam ⟨2 * k.1, by omega⟩ -
        (ε₀ a' - ε₀ i' + η * (pairSlopeCenter hdim V' p - (|V' a' i' i' a'|)))| ≤ C * η ^ 2 ∧
      |lam ⟨2 * k.1 + 1, by omega⟩ -
        (ε₀ a' - ε₀ i' + η * (pairSlopeCenter hdim V' p + (|V' a' i' i' a'|)))| ≤ C * η ^ 2)
    (hsplit0 : lam ⟨0, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ <
      lam ⟨1, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩)
    (j : Fin (2 * (Np * m)))
    (hj : j ≠ ⟨0, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩) :
    lam ⟨0, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ < lam j := by
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < Np * m := Nat.mul_pos hNp hm_pos
  let σ := Tuple.sort ω₀
  let p₀ : Fin Np × Fin m := (⟨Np - 1, by omega⟩, ⟨0, hm_pos⟩)
  let k : Fin (Np * m) := ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩
  by_cases hk0' : k = ⟨0, hn_pos⟩
  · have hj1 : j = ⟨1, by omega⟩ := by
      have hk_val : j.1 / 2 = 0 := by simpa [k] using congrArg Fin.val hk0'
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      exact Fin.ext (by dsimp only; omega)
    rw [hj1]; exact hsplit0
  · let p' := finProdFinEquiv.symm (σ k)
    have hk'_eq : σ.symm (finProdFinEquiv p') = k := by
      dsimp only [p']; rw [finProdFinEquiv.apply_symm_apply, σ.symm_apply_apply]
    have hη_small : η ≤ 1 := by
      have h2c : 1 ≤ 2 * (C + 2 * cMax) := by linarith only [hC_pos, hcMax_one]
      have hdiv : minGap / (2 * (C + 2 * cMax)) ≤ 1 :=
        div_le_one_of_le₀ (hminGap_le.trans h2c) (by positivity)
      linarith only [hη_gap, hdiv]
    have hquad : 2 * C * η ^ 2 + 2 * cMax * η < ω₀ (σ k) - ω₀ (σ ⟨0, hn_pos⟩) := by
      have hη_sq : η ^ 2 ≤ η := by nlinarith only [hη0, hη_small]
      have h1 : 2 * C * η ^ 2 + 2 * cMax * η ≤ 2 * (C + 2 * cMax) * η := by
        nlinarith only [hC_pos, hcMax_pos, hη0, hη_sq]
      have h2 : 2 * (C + 2 * cMax) * η < minGap := by
        rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * (C + 2 * cMax))] at hη_gap
      linarith only [h1, h2, hminGap k hk0']
    have hω0_val : ω₀ (σ ⟨0, hn_pos⟩) =
        ε₀ (blockSumEquiv hdim (Sum.inr p₀.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p₀.1)) := by
      rw [← hk0, σ.apply_symm_apply, hω₀_def]
      dsimp only; rw [finProdFinEquiv.symm_apply_apply]
    have hωk_val : ω₀ (σ k) =
        ε₀ (blockSumEquiv hdim (Sum.inr p'.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p'.1)) := by
      rw [hω₀_def]
    have hm0_pair := (hlr p₀).1
    have hfin0 : (⟨2 * (σ.symm (finProdFinEquiv p₀)).1, by omega⟩ : Fin (2 * (Np * m))) =
        ⟨0, by omega⟩ := Fin.ext (by dsimp only [σ, p₀]; exact congrArg (2 * Fin.val ·) hk0)
    rw [hfin0] at hm0_pair
    have hupper0 := (abs_le.mp hm0_pair).2
    have hslope0 := (pair_slope_abs_le hdim V' p₀ (hcMax p₀)).1
    have hslope0_le : pairSlopeCenter hdim V' p₀ -
        (|V' (blockSumEquiv hdim (Sum.inr p₀.2)) (blockSumEquiv hdim (Sum.inl p₀.1))
          (blockSumEquiv hdim (Sum.inl p₀.1)) (blockSumEquiv hdim (Sum.inr p₀.2))|) ≤ cMax :=
      (abs_le.mp hslope0).2
    have hkm_pair := hlr p'
    have hfin_e : (⟨2 * (σ.symm (finProdFinEquiv p')).1, by omega⟩ : Fin (2 * (Np * m))) =
        ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp only [σ]; exact congrArg (2 * Fin.val ·) hk'_eq)
    have hfin_o : (⟨2 * (σ.symm (finProdFinEquiv p')).1 + 1, by omega⟩ : Fin (2 * (Np * m))) =
        ⟨2 * k.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp only [σ]; exact congrArg (fun x ↦ 2 * x.1 + 1) hk'_eq)
    have hkm := hkm_pair.1
    have hkp := hkm_pair.2
    rw [hfin_e] at hkm
    rw [hfin_o] at hkp
    have hslopek := pair_slope_abs_le hdim V' p' (hcMax p')
    have hlow_m : -cMax ≤ pairSlopeCenter hdim V' p' -
        (|V' (blockSumEquiv hdim (Sum.inr p'.2)) (blockSumEquiv hdim (Sum.inl p'.1))
          (blockSumEquiv hdim (Sum.inl p'.1)) (blockSumEquiv hdim (Sum.inr p'.2))|) :=
      (abs_le.mp hslopek.1).1
    have hlow_p : -cMax ≤ pairSlopeCenter hdim V' p' +
        (|V' (blockSumEquiv hdim (Sum.inr p'.2)) (blockSumEquiv hdim (Sum.inl p'.1))
          (blockSumEquiv hdim (Sum.inl p'.1)) (blockSumEquiv hdim (Sum.inr p'.2))|) :=
      (abs_le.mp hslopek.2).1
    rcases Nat.even_or_odd j.1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hj_eq : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [hj_eq]
      have hlower := (abs_le.mp hkm).1
      nlinarith only [hη0, hquad, hω0_val, hωk_val, hupper0, hslope0_le, hlow_m, hlower]
    · have hj_eq : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [hj_eq]
      have hlower := (abs_le.mp hkp).1
      nlinarith only [hη0, hquad, hω0_val, hωk_val, hupper0, hslope0_le, hlow_p, hlower]


private lemma exists_ball_analyticOnNhd_forall {α E : Type*} [Finite α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (c₀ : α) {f : α → ℝ → E}
    (hf : ∀ c, AnalyticAt ℝ (f c) 0) :
    ∃ r > 0, ∀ c, AnalyticOnNhd ℝ (f c) (Metric.ball 0 r) := by
  have : Fintype α := Fintype.ofFinite α
  let rad : α → ℝ := fun c ↦ Classical.choose (hf c).exists_ball_analyticOnNhd
  have hrad : ∀ c, 0 < rad c ∧ AnalyticOnNhd ℝ (f c) (Metric.ball 0 (rad c)) :=
    fun c ↦ Classical.choose_spec (hf c).exists_ball_analyticOnNhd
  have hne : (Finset.univ : Finset α).Nonempty := ⟨c₀, Finset.mem_univ c₀⟩
  refine ⟨Finset.univ.inf' hne rad,
    (Finset.lt_inf'_iff hne).mpr fun c _ ↦ (hrad c).1,
    fun c ↦ (hrad c).2.mono (Metric.ball_subset_ball (Finset.inf'_le rad (Finset.mem_univ c)))⟩

/-- **Section 4.2 Weakly-Interacting UHF Excitation Comparison** (`LR_Kahler_v2.tex` Section 4.2,
lines 772–809; Appendix A.1–A.3, lines 1016–1212):
Under Assumption `(H)` and diagonalization of real Hermitian `h` by `\Phi_0 \in O(N_b)` with
`1 \le N_p` and `N_p + 1 \le N_b`, assuming `(ia|ai) \ge 0` on the HOMO–LUMO pair
`(i, a) = (N_p - 1, N_p)`:
1. The analytic `FCI` (`E_0, E_S, E_T`, sector coordinate curves `c_0, c_S, c_T`), `CP-UHF`
   (`\gamma_\alpha, \gamma_\beta`), and `LR-UHF` (`4 N_p m \times 4 N_p m` symplectic eigenvalues)
   branches exist on a common ball `B(0, \delta)`.
2. The lowest `LR-UHF` symplectic branch coincides with `FCI` triplet at order `0` and `1`
   (`|\omega_{0,-}^{\mathrm{LR-UHF}}(\eta) - (E_T(\eta) - E_0(\eta))| \le K \eta^2`), and its
   paired `+` branch coincides with `FCI` singlet up to `K \eta^2`.
3. Whenever `(ia|ai) > 0`, for all small `\eta > 0`,
   `\omega_{0,-}^{\mathrm{LR-UHF}}(\eta) < \omega_{\mathrm{HOMO-LUMO}}^{\mathrm{CP-UHF}}(\eta)`,
   `E_T(\eta) - E_0(\eta) < \omega_{\mathrm{HOMO-LUMO}}^{\mathrm{CP-UHF}}(\eta)`, and
   `\omega_{0,-}^{\mathrm{LR-UHF}}(\eta)` is strictly the smallest symplectic excitation energy. -/
theorem lrUHF_homoLumo_eq_fciTriplet_lt_cpUHF {Np m Nb : ℕ} (hdim : Np + m = Nb)
    (hNp : 1 ≤ Np) (hNb' : Np + 1 ≤ Nb) (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ))
    (hV_nn : 0 ≤ V.transform Φ₀.1 ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩) :
    let hh := isHermitian_of_orthogonalToUnitary_diag hdiag
    let U₀ := orthogonalToUnitary Φ₀
    let V' := V.transform Φ₀.1
    let hNb : Np ≤ Nb := by omega
    ∃ K > 0, ∃ δ > 0,
      ∃ (E₀ E_S E_T : ℝ → ℝ)
        (c₀ c_S : ℝ → EuclideanSpace ℂ (Fin (fciPlusDim Np Nb)))
        (c_T : ℝ → EuclideanSpace ℂ (Fin (fciMinusDim Np Nb)))
        (Ψ₀ Ψ_S Ψ_T : ℝ → FermionFockSpace Nb)
        (γα γβ : SzZeroConfig Np Nb → ℝ → GrassmannProjector Np Nb)
        (γ : ℝ → GrassmannProjector Np Nb) (ε : ℝ → Fin Nb → ℝ)
        (Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ),
      AnalyticOnNhd ℝ E₀ (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ E_S (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ E_T (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ c₀ (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ c_S (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ c_T (Metric.ball 0 δ) ∧
      (∀ η, Ψ₀ η = fockOrbitalTransform Φ₀.1 (fciPlusLift Np Nb (c₀ η))) ∧
      (∀ η, Ψ_S η = fockOrbitalTransform Φ₀.1 (fciPlusLift Np Nb (c_S η))) ∧
      (∀ η, Ψ_T η = fockOrbitalTransform Φ₀.1 (fciMinusLift Np Nb (c_T η))) ∧
      Ψ₀ 0 = fockOrbitalTransform Φ₀.1 (fciGroundState0 hNb) ∧
      Ψ_S 0 = fockOrbitalTransform Φ₀.1 (fciSinglet0 hNp hNb') ∧
      Ψ_T 0 = fockOrbitalTransform Φ₀.1 (fciTriplet0 hNp hNb') ∧
      (∀ η ∈ Metric.ball 0 δ,
        fockInner (Ψ₀ η) (Ψ₀ η) = 1 ∧ fockInner (Ψ_S η) (Ψ_S η) = 1 ∧
        fockInner (Ψ_T η) (Ψ_T η) = 1 ∧
        fockGeneralHamiltonian h V η (Ψ₀ η) = (E₀ η : ℂ) • Ψ₀ η ∧
        fockGeneralHamiltonian h V η (Ψ_S η) = (E_S η : ℂ) • Ψ_S η ∧
        fockGeneralHamiltonian h V η (Ψ_T η) = (E_T η : ℂ) • Ψ_T η ∧
        fockParity Np (Ψ₀ η) = Ψ₀ η ∧ fockParity Np (Ψ_S η) = Ψ_S η ∧
        fockParity Np (Ψ_T η) = -Ψ_T η) ∧
      (∀ c, AnalyticOnNhd ℝ (fun η ↦ (γα c η).1) (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ (fun η ↦ (γβ c η).1) (Metric.ball 0 δ)) ∧
      (∀ c, (γα c 0, γβ c 0) =
        (unitaryConjProj U₀ (subsetProjector c.1), unitaryConjProj U₀ (subsetProjector c.2))) ∧
      (∀ c, ∀ η ∈ Metric.ball 0 δ,
        matConj (γα c η).1 = (γα c η).1 ∧ matConj (γβ c η).1 = (γβ c η).1 ∧
        commutator (uhfFockAlpha h V η (γα c η).1 (γβ c η).1) (γα c η).1 = 0 ∧
        commutator (uhfFockBeta h V η (γα c η).1 (γβ c η).1) (γβ c η).1 = 0) ∧
      (∀ c, AnalyticOnNhd ℝ (cpUHFExcitationEnergy h V hNb γα γβ c) (Metric.ball 0 δ)) ∧
      AnalyticOnNhd ℝ (fun η ↦ (γ η).1) (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀.1 ∧
      (γ 0).1 = U₀.1 * (ghfAufbauProjector hdim).1 * star U₀.1 ∧
      (∀ η ∈ Metric.ball 0 δ,
        ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ,
        ∃ hγ : (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector hdim).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let B : Fin (2 * (Np * m)) ⊕ Fin (2 * (Np * m)) →
            grassmannTangentSpace (γ η) × grassmannTangentSpace (γ η) :=
          fun idx ↦ tangentConjProd (orthogonalToUnitary ⟨Φ η, hΦ⟩) hγ
            (uhfBaseDarboux hdim idx)
        StrictMono (ε η) ∧
        matConj (γ η).1 = (γ η).1 ∧
        rhfFockMatrix h V η (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
          Matrix.diagonal (fun p ↦ (ε η p : ℂ)) * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 ∧
        commutator (rhfFockMatrix h V η (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockAlpha h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockBeta h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        (∀ p q, uhfMetric (γ η) (B p) (B q) = if p = q then 1 else 0) ∧
        Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ uhfMetric (γ η) (B p) (uhfHessian h hh V η (γ η) (γ η) (B q))) =
          symplecticMatrix4n (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
            (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)) ∧
      E_T 0 - E₀ 0 = ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ ∧
      E_S 0 - E₀ 0 = ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ ∧
      cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') 0 =
        ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ ∧
      HasDerivAt (fun η ↦ E_T η - E₀ η) (fciTripletFirstOrder hNp hNb' V') 0 ∧
      HasDerivAt (fun η ↦ E_S η - E₀ η) (fciSingletFirstOrder hNp hNb' V') 0 ∧
      HasDerivAt (cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb'))
        (cpUHFHLFirstOrder hNp hNb' V') 0 ∧
      cpUHFHLFirstOrder hNp hNb' V' - fciTripletFirstOrder hNp hNb' V' =
        V' ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩ ∧
      (∀ η ∈ Set.Ico 0 δ,
        ∃ hPos : (symplecticMatrix4n
            (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
            (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)).PosDef,
          |hPos.symplecticEigenvalues ⟨0, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ -
            (E_T η - E₀ η)| ≤ K * η ^ 2 ∧
          |hPos.symplecticEigenvalues ⟨1, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ -
            (E_S η - E₀ η)| ≤ K * η ^ 2) ∧
      (0 < V' ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩ →
        ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∀ η ∈ Set.Ioo 0 δ₁,
          ∃ hPos : (symplecticMatrix4n
              (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
              (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)).PosDef,
            hPos.symplecticEigenvalues
                ⟨0, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ <
              cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') η ∧
            E_T η - E₀ η <
              cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') η ∧
            hPos.symplecticEigenvalues
                ⟨0, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ <
              hPos.symplecticEigenvalues
                ⟨1, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ ∧
            E_T η - E₀ η < E_S η - E₀ η ∧
            ∀ j : Fin (2 * (Np * m)),
              j ≠ ⟨0, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ →
              hPos.symplecticEigenvalues
                ⟨0, by have := Nat.mul_pos hNp (by omega : 0 < m); omega⟩ <
                hPos.symplecticEigenvalues j) := by
  intro hh U₀ V' hNb
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < Np * m := Nat.mul_pos hNp hm_pos
  have hOrth : Φ₀.1 * Φ₀.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mp Φ₀.2
  have hDiag : (Φ₀.1ᵀ.map Complex.ofReal) * h * (Φ₀.1.map Complex.ofReal) =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ) := by
    have hst : (orthogonalToUnitary Φ₀).1ᴴ = Φ₀.1ᵀ.map Complex.ofReal := by
      ext r s; simp [Matrix.conjTranspose_apply, coe_orthogonalToUnitary]
    rw [← hst, ← coe_orthogonalToUnitary Φ₀]
    exact hdiag
  obtain ⟨δf, hδf, E₀, E_S, E_T, c₀, c_S, c_T, Ψ₀, Ψ_S, Ψ_T,
      hE₀_ana, hES_ana, hET_ana, hc₀_ana, hcS_ana, hcT_ana, hΨ₀_eq, hΨS_eq, hΨT_eq,
      hE₀0, hES0, hET0, hΨ₀0, hΨS0, hΨT0, hFCI_ball, hDS, hDT, hFCI_strict⟩ :=
    exists_analytic_fci_excitation_branches_general hNp hNb' h V Φ₀.1 ε₀ hOrth hDiag hH
  obtain ⟨ηc, γα, γβ, hηc, hcp_proj_ana, hcp_proj0, hcp_crit, _, _,
      hcp_ana, hcp0, _, hcp_deriv, hcp_hl⟩ :=
    cpUHF_excitation_energies_general h V Φ₀ hNb hH hdiag
  obtain ⟨rα, hrα, hγα_ball⟩ :=
    exists_ball_analyticOnNhd_forall (f := fun c η ↦ (γα c η).1) (gsConfig hNb)
      fun c ↦ (hcp_proj_ana c).1
  obtain ⟨rβ, hrβ, hγβ_ball⟩ :=
    exists_ball_analyticOnNhd_forall (f := fun c η ↦ (γβ c η).1) (gsConfig hNb)
      fun c ↦ (hcp_proj_ana c).2
  obtain ⟨rcp, hrcp, hcp_ball⟩ :=
    exists_ball_analyticOnNhd_forall (f := cpUHFExcitationEnergy h V hNb γα γβ) (gsConfig hNb)
      hcp_ana
  obtain ⟨C, hC_pos, δu, hδu, γ, ε, Φ, hγ_ana, hε_ana, hΦ_ana, hε0, hΦ0, hγ0,
      hlr_frame, hlr_est, _⟩ :=
    lrUHF_excitation_branches_general hdim h V Φ₀ hH hdiag
  obtain ⟨Kt, hKt, δt, hδt, ht_est⟩ :=
    analyticAt_right_taylor_order_two'
      ((hET_ana.sub hE₀_ana) 0 (Metric.mem_ball_self hδf))
  obtain ⟨Ks, hKs, δs, hδs, hs_est⟩ :=
    analyticAt_right_taylor_order_two'
      ((hES_ana.sub hE₀_ana) 0 (Metric.mem_ball_self hδf))
  obtain ⟨Kc, hKc, δc, hδc, hc_est⟩ :=
    analyticAt_right_taylor_order_two' (hcp_ana (betaHLConfig hNp hNb'))
  let r_cp : ℝ := min rα (min rβ rcp)
  have hr_cp : 0 < r_cp := lt_min hrα (lt_min hrβ hrcp)
  let δ_main : ℝ := min δf (min ηc δu)
  have hδ_main : 0 < δ_main := lt_min hδf (lt_min hηc hδu)
  let δ_tay : ℝ := min δt (min δs δc)
  have hδ_tay : 0 < δ_tay := lt_min hδt (lt_min hδs hδc)
  let δ : ℝ := min δ_main (min δ_tay r_cp)
  have hδ : 0 < δ := lt_min hδ_main (lt_min hδ_tay hr_cp)
  have hδ_main_le : δ ≤ δ_main := min_le_left _ _
  have hδ_tay_le : δ ≤ δ_tay := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_rcp_le : δ ≤ r_cp := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_δf : δ ≤ δf := hδ_main_le.trans (min_le_left _ _)
  have hδ_ηc : δ ≤ ηc := hδ_main_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_δu : δ ≤ δu := hδ_main_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_δt : δ ≤ δt := hδ_tay_le.trans (min_le_left _ _)
  have hδ_δs : δ ≤ δs := hδ_tay_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_δc : δ ≤ δc := hδ_tay_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_rα : δ ≤ rα := hδ_rcp_le.trans (min_le_left _ _)
  have hδ_rβ : δ ≤ rβ := hδ_rcp_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_rcp : δ ≤ rcp := hδ_rcp_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hball_Ioo : ∀ η ∈ Metric.ball (0 : ℝ) δ, η ∈ Set.Ioo (-ηc) ηc := fun η hη ↦ by
    have hlt : |η| < ηc := by
      have h1 := Metric.mem_ball.mp hη
      rw [Real.dist_eq, sub_zero] at h1
      exact lt_of_lt_of_le h1 hδ_ηc
    exact abs_lt.mp hlt
  let K := C + max Kt (max Ks Kc)
  have hK : 0 < K := add_pos hC_pos (lt_of_lt_of_le hKt (le_max_left _ _))
  have hET0' : E_T 0 - E₀ 0 = ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ := by
    rw [hET0, fciFirstExcitationEnergy0_def]
  have hES0' : E_S 0 - E₀ 0 = ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ := by
    rw [hES0, fciFirstExcitationEnergy0_def]
  have hcp0' : cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') 0 =
      ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ := by
    rw [hcp0 (betaHLConfig hNp hNb')]
    let O := occBelow Np Nb
    let O' := occBelow (Np - 1) Nb
    let i : Fin Nb := ⟨Np - 1, by omega⟩
    let a : Fin Nb := ⟨Np, hNb'⟩
    have hiO' : i ∉ O' := by simp [O', i]
    have haO' : a ∉ O' := by simp [O', a]
    have hia : i ≠ a := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp only [i, a] at hv; omega
    have hO_eq : O = insert i O' := by
      ext k; simp only [O, O', mem_occBelow, Finset.mem_insert, Fin.ext_iff, i]; omega
    have hA1 : (betaHLConfig hNp hNb').1.1 \ occBelow Np Nb = ∅ := by
      simp [betaHLConfig_def, swapConfig_def, alphaHLConfig_def]
    have hI1 : occBelow Np Nb \ (betaHLConfig hNp hNb').1.1 = ∅ := by
      simp [betaHLConfig_def, swapConfig_def, alphaHLConfig_def]
    have hSβ : (betaHLConfig hNp hNb').2.1 = insert a O' := by
      have ha : (betaHLConfig hNp hNb').2.1 = insert a (O.erase i) := by
        simp [betaHLConfig_def, swapConfig_def, alphaHLConfig_def, O, a, i]
      rw [ha, hO_eq, Finset.erase_insert hiO']
    have hA2 : (betaHLConfig hNp hNb').2.1 \ occBelow Np Nb = {a} := by
      rw [hSβ, show occBelow Np Nb = insert i O' from hO_eq]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hx, hnot⟩
        · rfl
        · exact False.elim (hnot (Or.inr hx))
      · rintro rfl; refine ⟨Or.inl rfl, ?_⟩
        rintro (h | h)
        · exact hia h.symm
        · exact haO' h
    have hI2 : occBelow Np Nb \ (betaHLConfig hNp hNb').2.1 = {i} := by
      rw [hSβ, show occBelow Np Nb = insert i O' from hO_eq]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hx, hnot⟩
        · rfl
        · exact False.elim (hnot (Or.inr hx))
      · rintro rfl; refine ⟨Or.inl rfl, ?_⟩
        rintro (h | h)
        · exact hia h
        · exact hiO' h
    rw [hA1, hI1, hA2, hI2]
    simp [a, i]
  have hβ_deriv := (hcp_hl hNp hNb').1
  let p₀ : Fin Np × Fin m := (⟨Np - 1, by omega⟩, ⟨0, hm_pos⟩)
  let ω₀ : Fin (Np * m) → ℝ := fun idx ↦
    let p := finProdFinEquiv.symm idx
    ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
  let σ := Tuple.sort ω₀
  obtain ⟨hk0, hω_gap⟩ := homoLumo_sort_zero hdim hNp hNb' hH
  obtain ⟨hv_eq, hslopes⟩ := lrUHF_homoLumo_slopes hdim hNp hNb' V'
  have hV_nn' : 0 ≤ V' (blockSumEquiv hdim (Sum.inr p₀.2))
      (blockSumEquiv hdim (Sum.inl p₀.1)) (blockSumEquiv hdim (Sum.inl p₀.1))
      (blockSumEquiv hdim (Sum.inr p₀.2)) := by
    change 0 ≤ V' (blockSumEquiv hdim (Sum.inr ⟨0, hm_pos⟩))
      (blockSumEquiv hdim (Sum.inl ⟨Np - 1, by omega⟩))
      (blockSumEquiv hdim (Sum.inl ⟨Np - 1, by omega⟩))
      (blockSumEquiv hdim (Sum.inr ⟨0, hm_pos⟩))
    rw [hv_eq]; exact hV_nn
  obtain ⟨hSlT, hSlS, hSlGap⟩ := hslopes hV_nn'
  obtain ⟨hi_eq, ha_eq⟩ := blockSumEquiv_homo hdim hNp hNb'
  dsimp only [V'] at hSlT hSlS hSlGap
  rw [hi_eq, ha_eq] at hSlT hSlS
  have hSlGap' : cpUHFHLFirstOrder hNp hNb' V' - fciTripletFirstOrder hNp hNb' V' =
      V' ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩ := by
    dsimp only [V']; rw [← hSlT]; exact hSlGap
  have hT_bound : ∀ η ∈ Set.Ico 0 δ,
      |(E_T η - E₀ η) - (ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ +
        η * fciTripletFirstOrder hNp hNb' V')| ≤ Kt * η ^ 2 := fun η hη ↦ by
    have ht := ht_est η ⟨hη.1, lt_of_lt_of_le hη.2 hδ_δt⟩
    simp only [Pi.sub_apply] at ht
    change |(E_T η - E₀ η) - (E_T 0 - E₀ 0 + η * deriv (fun x ↦ E_T x - E₀ x) 0)| ≤
      Kt * η ^ 2 at ht
    rwa [hET0', hDT.deriv] at ht
  have hS_bound : ∀ η ∈ Set.Ico 0 δ,
      |(E_S η - E₀ η) - (ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ +
        η * fciSingletFirstOrder hNp hNb' V')| ≤ Ks * η ^ 2 := fun η hη ↦ by
    have hs := hs_est η ⟨hη.1, lt_of_lt_of_le hη.2 hδ_δs⟩
    simp only [Pi.sub_apply] at hs
    change |(E_S η - E₀ η) - (E_S 0 - E₀ 0 + η * deriv (fun x ↦ E_S x - E₀ x) 0)| ≤
      Ks * η ^ 2 at hs
    rwa [hES0', hDS.deriv] at hs
  have hcp_bound : ∀ η ∈ Set.Ico 0 δ,
      |cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') η -
        (ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ +
          η * cpUHFHLFirstOrder hNp hNb' V')| ≤ Kc * η ^ 2 := fun η hη ↦ by
    have hc := hc_est η ⟨hη.1, lt_of_lt_of_le hη.2 hδ_δc⟩
    rwa [hcp0', hβ_deriv.deriv] at hc
  have hfin0 : (⟨2 * (σ.symm (finProdFinEquiv p₀)).1, by omega⟩ : Fin (2 * (Np * m))) =
      ⟨0, by omega⟩ := Fin.ext (by dsimp only [σ, p₀, ω₀]; exact congrArg (2 * Fin.val ·) hk0)
  have hfin1 : (⟨2 * (σ.symm (finProdFinEquiv p₀)).1 + 1, by omega⟩ : Fin (2 * (Np * m))) =
      ⟨1, by omega⟩ :=
    Fin.ext (by dsimp only [σ, p₀, ω₀]; exact congrArg (fun x ↦ 2 * x.1 + 1) hk0)
  refine ⟨K, hK, δ, hδ, E₀, E_S, E_T, c₀, c_S, c_T, Ψ₀, Ψ_S, Ψ_T, γα, γβ, γ, ε, Φ,
    hE₀_ana.mono (Metric.ball_subset_ball hδ_δf),
    hES_ana.mono (Metric.ball_subset_ball hδ_δf),
    hET_ana.mono (Metric.ball_subset_ball hδ_δf),
    hc₀_ana.mono (Metric.ball_subset_ball hδ_δf),
    hcS_ana.mono (Metric.ball_subset_ball hδ_δf),
    hcT_ana.mono (Metric.ball_subset_ball hδ_δf),
    hΨ₀_eq, hΨS_eq, hΨT_eq,
    hΨ₀0, hΨS0, hΨT0,
    fun η hη ↦ hFCI_ball η (Metric.ball_subset_ball hδ_δf hη),
    fun c ↦ ⟨(hγα_ball c).mono (Metric.ball_subset_ball hδ_rα),
      (hγβ_ball c).mono (Metric.ball_subset_ball hδ_rβ)⟩,
    hcp_proj0,
    fun c η hη ↦ hcp_crit c η (hball_Ioo η hη),
    fun c ↦ (hcp_ball c).mono (Metric.ball_subset_ball hδ_rcp),
    hγ_ana.mono (Metric.ball_subset_ball hδ_δu),
    hε_ana.mono (Metric.ball_subset_ball hδ_δu),
    hΦ_ana.mono (Metric.ball_subset_ball hδ_δu),
    hε0, hΦ0, hγ0,
    fun η hη ↦ hlr_frame η (Metric.ball_subset_ball hδ_δu hη),
    hET0', hES0', hcp0', hDT, hDS, hβ_deriv, hSlGap', ?_, ?_⟩
  · intro η hη
    obtain ⟨hPos, hlr⟩ := hlr_est η ⟨hη.1, lt_of_lt_of_le hη.2 hδ_δu⟩
    obtain ⟨hm0, hp0⟩ := hlr p₀
    rw [hfin0] at hm0
    rw [hfin1] at hp0
    dsimp only [p₀] at hm0 hp0
    rw [hi_eq, ha_eq] at hm0 hp0
    change |hPos.symplecticEigenvalues ⟨0, by omega⟩ -
      (ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ + η * _)| ≤ C * η ^ 2 at hm0
    change |hPos.symplecticEigenvalues ⟨1, by omega⟩ -
      (ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ + η * _)| ≤ C * η ^ 2 at hp0
    rw [hSlT] at hm0
    rw [hSlS] at hp0
    have hm' : |hPos.symplecticEigenvalues ⟨0, by omega⟩ - (E_T η - E₀ η)| ≤
        K * η ^ 2 := by
      have h1 := abs_le.mp hm0
      have h2 := abs_le.mp (hT_bound η hη)
      have hKt_le : Kt ≤ max Kt (max Ks Kc) := le_max_left _ _
      rw [abs_le]
      constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hKt_le, sq_nonneg η]
    have hp' : |hPos.symplecticEigenvalues ⟨1, by omega⟩ - (E_S η - E₀ η)| ≤
        K * η ^ 2 := by
      have h1 := abs_le.mp hp0
      have h2 := abs_le.mp (hS_bound η hη)
      have hKs_le : Ks ≤ max Kt (max Ks Kc) := (le_max_left _ _).trans (le_max_right _ _)
      rw [abs_le]
      constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hKs_le, sq_nonneg η]
    exact ⟨hPos, hm', hp'⟩
  · intro hV_pos
    let v : ℝ := V' ⟨Np - 1, by omega⟩ ⟨Np, hNb'⟩ ⟨Np, hNb'⟩ ⟨Np - 1, by omega⟩
    have hv_pos : 0 < v := hV_pos
    obtain ⟨δf', hδf', hδf'_le, hFCI_lt⟩ := hFCI_strict hV_pos
    obtain ⟨cMax, hcMax_pos, hcMax_one, hcMax⟩ := exists_pairSlopeBound_top hdim hNp hm_pos V'
    obtain ⟨minGap, hminGap_pos, hminGap_le, hminGap⟩ := exists_min_orbital_gap hdim hNp hNb' hH
    let δ₀_gap : ℝ := minGap / (2 * (C + 2 * cMax))
    have hδ_gap_pos : 0 < δ₀_gap := div_pos hminGap_pos (by positivity)
    let δ₁ := min δ (min δf' (min (v / (2 * K)) (min (v / (2 * C)) δ₀_gap)))
    have hδ₁ : 0 < δ₁ := lt_min hδ (lt_min hδf' (lt_min (div_pos hv_pos (by positivity))
      (lt_min (div_pos hv_pos (by positivity)) hδ_gap_pos)))
    refine ⟨δ₁, hδ₁, min_le_left _ _, fun η hη ↦ ?_⟩
    have hη_δ : η ∈ Set.Ico 0 δ := ⟨hη.1.le, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩
    obtain ⟨hPos, hlr⟩ := hlr_est η ⟨hη.1.le, lt_of_lt_of_le hη.2 ((min_le_left _ _).trans hδ_δu)⟩
    have hm_lr := (hlr p₀).1
    have hp_lr := (hlr p₀).2
    rw [hfin0] at hm_lr
    rw [hfin1] at hp_lr
    dsimp only [p₀] at hm_lr hp_lr
    rw [hi_eq, ha_eq] at hm_lr hp_lr
    change |hPos.symplecticEigenvalues ⟨0, by omega⟩ -
      (ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ + η * _)| ≤ C * η ^ 2 at hm_lr
    change |hPos.symplecticEigenvalues ⟨1, by omega⟩ -
      (ε₀ ⟨Np, hNb'⟩ - ε₀ ⟨Np - 1, by omega⟩ + η * _)| ≤ C * η ^ 2 at hp_lr
    rw [hSlT] at hm_lr
    rw [hSlS] at hp_lr
    have hK_lt : K * η ^ 2 < (v / 2) * η := by
      have h1 : η < v / (2 * K) := lt_of_lt_of_le hη.2
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * K)] at h1
      nlinarith only [hη.1, h1]
    have hC_lt : C * η ^ 2 < (v / 2) * η := by
      have h1 : η < v / (2 * C) := lt_of_lt_of_le hη.2
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      rw [lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * C)] at h1
      nlinarith only [hη.1, h1]
    have hKc_le : Kc ≤ K := le_add_of_nonneg_of_le hC_pos.le
      ((le_max_right Ks Kc).trans (le_max_right Kt _))
    have hKt_le : Kt ≤ K := le_add_of_nonneg_of_le hC_pos.le (le_max_left Kt _)
    have hcp_b := hcp_bound η hη_δ
    have ht_b := hT_bound η hη_δ
    have hgap_η : η * cpUHFHLFirstOrder hNp hNb' V' - η * fciTripletFirstOrder hNp hNb' V' =
        η * v := by
      rw [← mul_sub, hSlGap']
    have hlr_lt_cp : hPos.symplecticEigenvalues ⟨0, by omega⟩ <
        cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') η := by
      have h1 := (abs_le.mp hm_lr).2
      have h2 := (abs_le.mp hcp_b).1
      have h5 : (C + Kc) * η ^ 2 < η * v := by
        have h3 : C + Kc ≤ K := by
          have : Kc ≤ max Kt (max Ks Kc) := (le_max_right _ _).trans (le_max_right _ _)
          linarith only [this]
        nlinarith only [h3, hK_lt, hη.1, hv_pos, sq_nonneg η]
      linarith only [h1, h2, hgap_η, h5]
    have hfci_lt_cp : E_T η - E₀ η <
        cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') η := by
      have h1 := (abs_le.mp ht_b).2
      have h2 := (abs_le.mp hcp_b).1
      have h5 : (Kt + Kc) * η ^ 2 < η * v := by
        nlinarith only [hKt_le, hKc_le, hK_lt, sq_nonneg η]
      linarith only [h1, h2, hgap_η, h5]
    have hlr_split0 : hPos.symplecticEigenvalues ⟨0, by omega⟩ <
        hPos.symplecticEigenvalues ⟨1, by omega⟩ := by
      have h1 := (abs_le.mp hm_lr).2
      have h2 := (abs_le.mp hp_lr).1
      have h3 := fciSingletFirstOrder_sub_fciTripletFirstOrder hNp hNb' V'
      have h3' : η * fciSingletFirstOrder hNp hNb' V' -
          η * fciTripletFirstOrder hNp hNb' V' = 2 * (η * v) := by
        rw [← mul_sub, h3]; ring
      have h4 : (2 * C) * η ^ 2 < 2 * (η * v) := by nlinarith only [hC_lt, hη.1, hv_pos]
      linarith only [h1, h2, h3', h4]
    have hfci_split0 : E_T η - E₀ η < E_S η - E₀ η :=
      hFCI_lt η ⟨hη.1, lt_of_lt_of_le hη.2
        ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hη_gap : η < minGap / (2 * (C + 2 * cMax)) := lt_of_lt_of_le hη.2
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hlr' : ∀ p : Fin Np × Fin m,
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let k := (Tuple.sort ω₀).symm (finProdFinEquiv p)
        |hPos.symplecticEigenvalues ⟨2 * k.1, by omega⟩ -
          (ε₀ a' - ε₀ i' + η * (pairSlopeCenter hdim V' p - (|V' a' i' i' a'|)))| ≤ C * η ^ 2 ∧
        |hPos.symplecticEigenvalues ⟨2 * k.1 + 1, by omega⟩ -
          (ε₀ a' - ε₀ i' + η * (pairSlopeCenter hdim V' p + (|V' a' i' i' a'|)))| ≤ C * η ^ 2 :=
      fun p ↦ by simpa only [pairSlopeCenter] using hlr p
    refine ⟨hPos, hlr_lt_cp, hfci_lt_cp, hlr_split0, hfci_split0, fun j hj ↦ ?_⟩
    exact lrUHF_eig0_lt_non_homo hdim hNp hNb' V' hC_pos hcMax_pos hcMax_one
      hminGap_le hcMax rfl hminGap hk0 hη.1 hη_gap hlr' hlr_split0 j hj

end UHFComparisonTheorems

/-! ### Joint `N_p = 2, N_b = 3` Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessCode3 (p q r s : Fin 3) : ℕ :=
  if p == q && r == s then (if p == r then 4 else 2)
  else if (p == r && q == s) || (p == s && q == r) then 1
  else 0

/-- Non-trivial two-electron integral tensor on `N_b = 3` spatial orbitals with
`(p p | p p) = 1`, `(p p | q q) = 1/2` (`p \ne q`), and exchange `(p q | p q) = (p q | q p) = 1/4`
(`p \ne q`). -/
def uhfComparisonWitnessV : TwoElectronIntegrals 3 where
  val p q r s := (witnessCode3 p q r s : ℝ) / 4
  symm_left p q r s := by congr 2; revert p q r s; decide
  symm_right p q r s := by congr 2; revert p q r s; decide
  symm_pair p q r s := by congr 2; revert p q r s; decide

@[simp]
theorem uhfComparisonWitnessV_apply (p q r s : Fin 3) :
    uhfComparisonWitnessV p q r s =
      (if p = q ∧ r = s then (if p = r then (1 : ℝ) else 1 / 2)
       else if (p = r ∧ q = s) ∨ (p = s ∧ q = r) then 1 / 4
       else 0) := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [uhfComparisonWitnessV, witnessCode3] <;> norm_num

private lemma uhfComparisonWitnessV_val (p q r s : Fin 3) :
    uhfComparisonWitnessV.val p q r s =
      (if p = q ∧ r = s then (if p = r then (1 : ℝ) else 1 / 2)
       else if (p = r ∧ q = s) ∨ (p = s ∧ q = r) then 1 / 4
       else 0) :=
  uhfComparisonWitnessV_apply p q r s

/-- Joint non-vacuity witness on `N_p = 2, N_b = 3` (`4` electrons in `3` spatial orbitals)
satisfying Assumption `(H)`, nonvanishing `(a i | i a) = 1/4 > 0` for all `i < 2 \le a`, strict
symplectic splitting across all `LR-UHF` branches, exact first-order slopes
`(-3/4, -1/2, -1/4)` for `(FCI-T / LR-UHF-, CP-UHF, FCI-S / LR-UHF+)`, and strict separation
`\omega_{0,-}^{\mathrm{LR-UHF}}(\eta), E_T(\eta) - E_0(\eta) <`
`\omega_{\mathrm{HL}}^{\mathrm{CP-UHF}}(\eta)` for small `\eta > 0`. -/
theorem uhfComparisonWitness_Np2_Nb3 :
    let hdim : 2 + 1 = 3 := rfl
    let hNp : 1 ≤ 2 := by omega
    let hNb : 2 ≤ 3 := by omega
    let hNb' : 2 + 1 ≤ 3 := le_rfl
    let ε₀ : Fin 3 → ℝ := ![1, 2, 4]
    let h : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 : ℂ), 2, 4]
    let hh : h.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [h]
    let V := uhfComparisonWitnessV
    let Φ₀ : Matrix.orthogonalGroup (Fin 3) ℝ := 1
    let U₀ := orthogonalToUnitary Φ₀
    HasNonDegenerateOrbitalSums 2 3 ε₀ ∧
    ((orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) ∧
    fciTripletFirstOrder hNp hNb' (V.transform Φ₀.1) = -(3 / 4 : ℝ) ∧
    cpUHFHLFirstOrder hNp hNb' (V.transform Φ₀.1) = -(1 / 2 : ℝ) ∧
    fciSingletFirstOrder hNp hNb' (V.transform Φ₀.1) = -(1 / 4 : ℝ) ∧
    (∃ δ₁ > 0, ∃ (E₀ E_S E_T : ℝ → ℝ)
        (c₀ c_S : ℝ → EuclideanSpace ℂ (Fin (fciPlusDim 2 3)))
        (c_T : ℝ → EuclideanSpace ℂ (Fin (fciMinusDim 2 3)))
        (Ψ₀ Ψ_S Ψ_T : ℝ → FermionFockSpace 3)
        (γα γβ : SzZeroConfig 2 3 → ℝ → GrassmannProjector 2 3)
        (γ : ℝ → GrassmannProjector 2 3)
        (ε : ℝ → Fin 3 → ℝ) (Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      AnalyticOnNhd ℝ E₀ (Metric.ball 0 δ₁) ∧ AnalyticOnNhd ℝ E_S (Metric.ball 0 δ₁) ∧
      AnalyticOnNhd ℝ E_T (Metric.ball 0 δ₁) ∧
      AnalyticOnNhd ℝ c₀ (Metric.ball 0 δ₁) ∧ AnalyticOnNhd ℝ c_S (Metric.ball 0 δ₁) ∧
      AnalyticOnNhd ℝ c_T (Metric.ball 0 δ₁) ∧
      (∀ η, Ψ₀ η = fockOrbitalTransform Φ₀.1 (fciPlusLift 2 3 (c₀ η))) ∧
      (∀ η, Ψ_S η = fockOrbitalTransform Φ₀.1 (fciPlusLift 2 3 (c_S η))) ∧
      (∀ η, Ψ_T η = fockOrbitalTransform Φ₀.1 (fciMinusLift 2 3 (c_T η))) ∧
      Ψ₀ 0 = fockOrbitalTransform Φ₀.1 (fciGroundState0 hNb) ∧
      Ψ_S 0 = fockOrbitalTransform Φ₀.1 (fciSinglet0 hNp hNb') ∧
      Ψ_T 0 = fockOrbitalTransform Φ₀.1 (fciTriplet0 hNp hNb') ∧
      (∀ η ∈ Metric.ball 0 δ₁,
        fockInner (Ψ₀ η) (Ψ₀ η) = 1 ∧ fockInner (Ψ_S η) (Ψ_S η) = 1 ∧
        fockInner (Ψ_T η) (Ψ_T η) = 1 ∧
        fockGeneralHamiltonian h V η (Ψ₀ η) = (E₀ η : ℂ) • Ψ₀ η ∧
        fockGeneralHamiltonian h V η (Ψ_S η) = (E_S η : ℂ) • Ψ_S η ∧
        fockGeneralHamiltonian h V η (Ψ_T η) = (E_T η : ℂ) • Ψ_T η ∧
        fockParity 2 (Ψ₀ η) = Ψ₀ η ∧ fockParity 2 (Ψ_S η) = Ψ_S η ∧
        fockParity 2 (Ψ_T η) = -Ψ_T η) ∧
      (∀ c, AnalyticOnNhd ℝ (fun η ↦ (γα c η).1) (Metric.ball 0 δ₁) ∧
        AnalyticOnNhd ℝ (fun η ↦ (γβ c η).1) (Metric.ball 0 δ₁)) ∧
      (∀ c, (γα c 0, γβ c 0) =
        (unitaryConjProj U₀ (subsetProjector c.1), unitaryConjProj U₀ (subsetProjector c.2))) ∧
      (∀ c, ∀ η ∈ Metric.ball 0 δ₁,
        matConj (γα c η).1 = (γα c η).1 ∧ matConj (γβ c η).1 = (γβ c η).1 ∧
        commutator (uhfFockAlpha h V η (γα c η).1 (γβ c η).1) (γα c η).1 = 0 ∧
        commutator (uhfFockBeta h V η (γα c η).1 (γβ c η).1) (γβ c η).1 = 0) ∧
      (∀ c, AnalyticOnNhd ℝ (cpUHFExcitationEnergy h V hNb γα γβ c) (Metric.ball 0 δ₁)) ∧
      AnalyticOnNhd ℝ (fun η ↦ (γ η).1) (Metric.ball 0 δ₁) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ₁) ∧
      AnalyticOnNhd ℝ Φ (Metric.ball 0 δ₁) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀.1 ∧
      (γ 0).1 = U₀.1 * (ghfAufbauProjector hdim).1 * star U₀.1 ∧
      (∀ η ∈ Metric.ball 0 δ₁,
        ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        ∃ hγ : (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector hdim).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let B : Fin (2 * (2 * 1)) ⊕ Fin (2 * (2 * 1)) →
            grassmannTangentSpace (γ η) × grassmannTangentSpace (γ η) :=
          fun idx ↦ tangentConjProd (orthogonalToUnitary ⟨Φ η, hΦ⟩) hγ
            (uhfBaseDarboux hdim idx)
        StrictMono (ε η) ∧
        matConj (γ η).1 = (γ η).1 ∧
        rhfFockMatrix h V η (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
          Matrix.diagonal (fun p ↦ (ε η p : ℂ)) * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 ∧
        commutator (rhfFockMatrix h V η (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockAlpha h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockBeta h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        (∀ p q, uhfMetric (γ η) (B p) (B q) = if p = q then 1 else 0) ∧
        Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ uhfMetric (γ η) (B p) (uhfHessian h hh V η (γ η) (γ η) (B q))) =
          symplecticMatrix4n (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
            (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)) ∧
      HasDerivAt (fun η ↦ E_T η - E₀ η) (-(3 / 4 : ℝ)) 0 ∧
      HasDerivAt (fun η ↦ E_S η - E₀ η) (-(1 / 4 : ℝ)) 0 ∧
      HasDerivAt (cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb')) (-(1 / 2 : ℝ)) 0 ∧
      (∃ K > 0, ∀ η ∈ Set.Ico (0 : ℝ) δ₁,
        ∃ hPos : (symplecticMatrix4n
            (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
            (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)).PosDef,
          |hPos.symplecticEigenvalues ⟨0, by positivity⟩ - (E_T η - E₀ η)| ≤ K * η ^ 2 ∧
          |hPos.symplecticEigenvalues ⟨1, by omega⟩ - (E_S η - E₀ η)| ≤ K * η ^ 2) ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) δ₁,
        ∃ hPos : (symplecticMatrix4n
            (uhfHessianAPlus hdim (ε η) (V.transform (Φ η)) η)
            (uhfHessianAMinus hdim (ε η) (V.transform (Φ η)) η)).PosDef,
          hPos.symplecticEigenvalues ⟨0, by positivity⟩ <
            cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') η ∧
          E_T η - E₀ η <
            cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb') η ∧
          hPos.symplecticEigenvalues ⟨0, by positivity⟩ <
            hPos.symplecticEigenvalues ⟨1, by omega⟩ ∧
          E_T η - E₀ η < E_S η - E₀ η) := by
  intro hdim hNp hNb hNb' ε₀ h hh V Φ₀ U₀
  have hH : HasNonDegenerateOrbitalSums 2 3 ε₀ := by
    rw [hasNonDegenerateOrbitalSums_iff]
    have h01 : ε₀ 0 < ε₀ 1 := by norm_num [ε₀]
    have h02 : ε₀ 0 < ε₀ 2 := by norm_num [ε₀]
    have h12 : ε₀ 1 < ε₀ 2 := by norm_num [ε₀]
    refine ⟨fun i j hij ↦ ?_, fun s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact h01 | exact h02 | exact h12
    have hvals : ∀ s : Finset (Fin 3), s.card = 2 →
        s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := fun s hs ↦ by
      have hm := Finset.card_eq_two.mp hs
      rcases hm with ⟨x, y, hxy, rfl⟩
      fin_cases x <;> fin_cases y <;> simp_all
        [Finset.pair_comm (0 : Fin 3) 1, Finset.pair_comm (0 : Fin 3) 2,
          Finset.pair_comm (1 : Fin 3) 2]
    rcases hvals s₁ hs₁ with rfl | rfl | rfl <;> rcases hvals s₂ hs₂ with rfl | rfl | rfl
    · rfl
    · simp [ε₀] at hsum
    · simp [ε₀] at hsum; norm_num at hsum
    · simp [ε₀] at hsum
    · rfl
    · simp [ε₀] at hsum
    · simp [ε₀] at hsum; norm_num at hsum
    · simp [ε₀] at hsum
    · rfl
  have hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ) := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [Φ₀, coe_orthogonalToUnitary, h, ε₀]
  have hVtr : V.transform Φ₀.1 = V := by
    ext p q r s
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp [Φ₀]
  have hocc1 : occBelow 1 3 = {0} := by ext k; fin_cases k <;> simp [occBelow_def]
  have hocc2 : occBelow 2 3 = {0, 1} := by ext k; fin_cases k <;> simp [occBelow_def]
  have hT_val : fciTripletFirstOrder hNp hNb' (V.transform Φ₀.1) = -(3 / 4 : ℝ) := by
    dsimp only [V] at hVtr ⊢
    rw [hVtr, fciTripletFirstOrder_def, hocc1, hocc2]
    simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      TwoElectronIntegrals.antisym_apply, uhfComparisonWitnessV_val]
    norm_num
  have hcp_val : cpUHFHLFirstOrder hNp hNb' (V.transform Φ₀.1) = -(1 / 2 : ℝ) := by
    dsimp only [V] at hVtr ⊢
    rw [hVtr, cpUHFHLFirstOrder_def, hocc1, hocc2]
    simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      TwoElectronIntegrals.antisym_apply, uhfComparisonWitnessV_val]
    norm_num
  have hS_val : fciSingletFirstOrder hNp hNb' (V.transform Φ₀.1) = -(1 / 4 : ℝ) := by
    dsimp only [V] at hVtr ⊢
    rw [hVtr, fciSingletFirstOrder_def, hocc1, hocc2]
    simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      TwoElectronIntegrals.antisym_apply, uhfComparisonWitnessV_val]
    norm_num
  have hv_pos : 0 < (V.transform Φ₀.1) ⟨2 - 1, by omega⟩ ⟨2, hNb'⟩ ⟨2, hNb'⟩
      ⟨2 - 1, by omega⟩ := by
    dsimp only [V] at hVtr ⊢
    rw [hVtr, uhfComparisonWitnessV_val]; norm_num
  obtain ⟨K, hK, δ, _, E₀, E_S, E_T, c₀, c_S, c_T, Ψ₀, Ψ_S, Ψ_T, γα, γβ, γ, ε, Φ,
      hE₀_ana, hES_ana, hET_ana, hc₀_ana, hcS_ana, hcT_ana, hΨ₀_eq, hΨS_eq, hΨT_eq,
      hΨ₀0, hΨS0, hΨT0, hFCI_ball,
      hcp_proj_ana, hcp_proj0, hcp_crit, hcp_ana,
      hγ_ana, hε_ana, hΦ_ana, hε0, hΦ0, hγ0, hlr_frame,
      _, _, _, hDT, hDS, hβ_deriv, _, hquad, hstrict⟩ :=
    lrUHF_homoLumo_eq_fciTriplet_lt_cpUHF hdim hNp hNb' h V Φ₀ hH hdiag hv_pos.le
  obtain ⟨δ₁, hδ₁, hδ₁_le, hres⟩ := hstrict hv_pos
  have hsub : Metric.ball (0 : ℝ) δ₁ ⊆ Metric.ball 0 δ := Metric.ball_subset_ball hδ₁_le
  refine ⟨hH, hdiag, hT_val, hcp_val, hS_val, δ₁, hδ₁,
    E₀, E_S, E_T, c₀, c_S, c_T, Ψ₀, Ψ_S, Ψ_T, γα, γβ, γ, ε, Φ,
    hE₀_ana.mono hsub, hES_ana.mono hsub, hET_ana.mono hsub,
    hc₀_ana.mono hsub, hcS_ana.mono hsub, hcT_ana.mono hsub,
    hΨ₀_eq, hΨS_eq, hΨT_eq,
    hΨ₀0, hΨS0, hΨT0, fun η hη ↦ hFCI_ball η (hsub hη),
    fun c ↦ ⟨(hcp_proj_ana c).1.mono hsub, (hcp_proj_ana c).2.mono hsub⟩,
    hcp_proj0, fun c η hη ↦ hcp_crit c η (hsub hη), fun c ↦ (hcp_ana c).mono hsub,
    hγ_ana.mono hsub, hε_ana.mono hsub, hΦ_ana.mono hsub,
    hε0, hΦ0, hγ0, fun η hη ↦ hlr_frame η (hsub hη),
    by rwa [hT_val] at hDT, by rwa [hS_val] at hDS, by rwa [hcp_val] at hβ_deriv,
    ⟨K, hK, fun η hη ↦ hquad η ⟨hη.1, lt_of_lt_of_le hη.2 hδ₁_le⟩⟩,
    fun η hη ↦ ?_⟩
  obtain ⟨hPos, h1, h2, h3, h4, _⟩ := hres η hη
  exact ⟨hPos, h1, h2, h3, h4⟩

end NonVacuityWitness

end Papers.arxiv_2506_16420
