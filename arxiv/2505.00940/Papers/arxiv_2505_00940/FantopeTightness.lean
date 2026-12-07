module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2505_00940.OperatorNorms

import Mathlib.Analysis.Convex.Continuous

/-!
# Dual Eigenvalue-Sum Objective, Eigengap Uniqueness, and Fantope Tightness

This module formalizes Section 5, Appendix B.5, and Appendix C.1 of Wang, Liu, Lei, Bach, and Guo
(`arXiv:2505.00940v3`):

1. **Dual eigenvalue-sum objective $\phi(\omega)$**: `dualEigenSum`,
   bridging to Ky Fan's top-$k$ eigenvalue sum (`dualEigenSum_eq_sum_top_eigenvalues`) and
   `Optimization.supEnvelope` (`dualEigenSum_eq_supEnvelope`), yielding global convexity and
   continuity (`convexOn_dualEigenSum`, `continuous_dualEigenSum`).
2. **Eigengap uniqueness of the Ky Fan maximizer on $\mathcal{F}^k$**:
   `eq_topKProjector_of_traceInner_eq_sum_top_eigenvalues`,
   `eq_topKProjector_of_traceInner_eq_dualEigenSum`, and `topKProjector_unique_of_eigengap`.
3. **Sion minimax duality, attainment, and Fantope tightness (Theorem 4)**:
   `maximinValue_fantope_eq_minimaxValue`, `iSup_iInf_traceInner_fantope_eq_iInf_dualEigenSum`,
   `iSup_iInf_traceInner_fantope_eq_iInf_dualEigenSum_ereal`, `exists_optimal_fantope_and_dual`,
   and `fantope_tight_of_eigengap`.

## Main declarations

- `Papers.arxiv_2505_00940.dualEigenSum`, `Papers.arxiv_2505_00940.convexOn_dualEigenSum`,
  `Papers.arxiv_2505_00940.continuous_dualEigenSum`: dual top-$k$ eigenvalue sum $\phi(\omega)$,
  convexity, and continuity.
- `Papers.arxiv_2505_00940.eq_topKProjector_of_traceInner_eq_sum_top_eigenvalues`,
  `Papers.arxiv_2505_00940.eq_topKProjector_of_traceInner_eq_dualEigenSum`,
  `Papers.arxiv_2505_00940.topKProjector_unique_of_eigengap`: eigengap uniqueness of the Ky Fan
  maximizer on the Fantope $\mathcal{F}^k$.
- `Papers.arxiv_2505_00940.iSup_iInf_traceInner_fantope_eq_iInf_dualEigenSum`,
  `Papers.arxiv_2505_00940.exists_optimal_fantope_and_dual`,
  `Papers.arxiv_2505_00940.fantope_tight_of_eigengap`: Sion minimax duality, attainment, and
  Fantope relaxation tightness under a dual eigengap (Theorem 4).

## Source correspondence

- `main.tex`:
  - Section 5 (Theorem 4), Appendix B.5 (proof of Theorem 4), and Appendix C.1 (proof of Lemma 1,
    continuity and convexity): all declarations here.

## Formalization notes

- In Theorem 4 (`main.tex:868`), the theorem statement cites `\eqref{eq: fantope MPCA}` instead of
  `\eqref{eq: def diStablePCA}` for the original StablePCA problem, whereas the proof
  (`main.tex:2235`) establishes optimality over $\mathcal{P}^k$ (`rankKProjectors d k`), matching
  `fantope_tight_of_eigengap`.
- In Lemma 1 (`main.tex:1233`), continuity and convexity of $\phi(\omega)$ are stated over
  $\Delta^L$ assuming $0 < k < d$ (via $k > 0$ and $\lambda_{k+1}$), whereas
  `convexOn_dualEigenSum` and `continuous_dualEigenSum` hold globally on `Fin L → ℝ` for all
  `k : ℕ` (and `fantope_tight_of_eigengap` covers `k = 0` and `k = d` via the cut gap condition).
- For the nondifferentiability remark at eigenvalue collisions in the proof of Lemma 1, see
  `DualSubgradient.lean` and `## Formalization Notes` in `Papers/arxiv_2505_00940/README.md`.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Dual Eigenvalue-Sum Objective $\phi(\omega)$ and Variational Properties -/

section DualObjective

/-- The dual objective $\phi(\omega) = \sup_{M \in \mathcal{F}^k} \langle \Sigma(\omega), M \rangle$
(`\label{eq: omega_star}`, Section 5). -/
@[expose] noncomputable def dualEigenSum {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Fin L → ℝ) : ℝ :=
  sSup ((fun M ↦ traceInner (weightedCov Sigma ω) M) '' fantope d k)

/-- Definitional equation for `dualEigenSum`. -/
theorem dualEigenSum_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Fin L → ℝ) :
    dualEigenSum Sigma k ω =
      sSup ((fun M ↦ traceInner (weightedCov Sigma ω) M) '' fantope d k) :=
  rfl

/-- Bridge between `dualEigenSum` and `Optimization.supEnvelope` on `fantope d k`. -/
theorem dualEigenSum_eq_supEnvelope {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Fin L → ℝ) :
    dualEigenSum Sigma k ω =
      Optimization.supEnvelope (fantope d k)
        (fun M ω' ↦ traceInner (weightedCov Sigma ω') M) ω :=
  rfl

/-- By Ky Fan's variational principle, `dualEigenSum Sigma k ω` equals the sum of the top `k`
sorted eigenvalues of `weightedCov Sigma ω`. -/
theorem dualEigenSum_eq_sum_top_eigenvalues {L d k : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {ω : Fin L → ℝ}
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hk : k ≤ d) (heig : Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) lam U) :
    dualEigenSum Sigma k ω = ∑ i : Fin k, lam (Fin.castLE hk i) := by
  rw [dualEigenSum_def]
  exact sSup_traceInner_fantope_eq_sum_top_eigenvalues heig hk

private lemma continuous_sum_univ {α X : Type*} [Fintype α] [TopologicalSpace X]
    (f : α → X → ℝ) (hf : ∀ a, Continuous (f a)) :
    Continuous (fun x : X ↦ ∑ a : α, f a x) := by
  classical
  have h : ∀ s : Finset α, Continuous (fun x : X ↦ ∑ a ∈ s, f a x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x : X ↦ ∑ b ∈ insert a s, f b x) =
          (fun x : X ↦ f a x + ∑ b ∈ s, f b x) := by
        ext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuous_traceInner_weightedCov_right {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ traceInner (weightedCov Sigma ω) M) := by
  have heq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ traceInner (weightedCov Sigma ω) M) =
      fun M ↦ ∑ i : Fin d, ∑ j : Fin d, weightedCov Sigma ω i j * M i j := by
    ext M
    rw [traceInner_apply]
  rw [heq]
  exact continuous_sum_univ _ fun i ↦ continuous_sum_univ _ fun j ↦
    continuous_const.mul (continuous_id.matrix_elem i j)

private lemma continuous_traceInner_weightedCov_left {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun ω : Fin L → ℝ ↦ traceInner (weightedCov Sigma ω) M) := by
  have heq : (fun ω : Fin L → ℝ ↦ traceInner (weightedCov Sigma ω) M) =
      fun ω ↦ ∑ l : Fin L, ω l * traceInner (Sigma l) M := by
    ext ω
    rw [traceInner_weightedCov_left]
  rw [heq]
  exact continuous_sum_univ _ fun l ↦ (continuous_apply l).mul continuous_const

private noncomputable def traceInnerWeightedCovLinear {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (Fin L → ℝ) →ₗ[ℝ] ℝ where
  toFun ω := traceInner (weightedCov Sigma ω) M
  map_add' ω₁ ω₂ := by
    simp only [traceInner_weightedCov_left, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c ω := by
    simp only [traceInner_weightedCov_left, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, RingHom.id_apply]

/-- For every `M ∈ fantope d k`, `traceInner (weightedCov Sigma ω) M ≤ dualEigenSum Sigma k ω`. -/
theorem traceInner_weightedCov_le_dualEigenSum {L d k : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    traceInner (weightedCov Sigma ω) M ≤ dualEigenSum Sigma k ω := by
  rw [dualEigenSum_eq_supEnvelope]
  exact Optimization.le_supEnvelope (Φ := fun M ω' ↦ traceInner (weightedCov Sigma ω') M)
    (isCompact_fantope d k) (continuous_traceInner_weightedCov_right Sigma ω).continuousOn hM

/-- Global convexity of `dualEigenSum Sigma k` on `Fin L → ℝ`
(`\label{lemma: eigenvalue function}`). -/
theorem convexOn_dualEigenSum {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    ConvexOn ℝ Set.univ (dualEigenSum Sigma k) := by
  by_cases hk : k ≤ d
  · have hne : (fantope d k).Nonempty := (fantope_nonempty_iff d k).mpr hk
    have hconv : ∀ M ∈ fantope d k,
        ConvexOn ℝ Set.univ (fun ω : Fin L → ℝ ↦ traceInner (weightedCov Sigma ω) M) :=
      fun M _ ↦ (traceInnerWeightedCovLinear Sigma M).convexOn convex_univ
    have hcont : ∀ ω : Fin L → ℝ,
        ContinuousOn (fun M ↦ traceInner (weightedCov Sigma ω) M) (fantope d k) :=
      fun ω ↦ (continuous_traceInner_weightedCov_right Sigma ω).continuousOn
    have h := Optimization.convexOn_supEnvelope convex_univ hne (isCompact_fantope d k) hconv
      fun ω _ ↦ hcont ω
    exact ⟨convex_univ, fun ω₁ h₁ ω₂ h₂ a b ha hb hab ↦ by
      simpa only [dualEigenSum_eq_supEnvelope] using h.2 h₁ h₂ ha hb hab⟩
  · have hemp : fantope d k = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp ((fantope_nonempty_iff d k).not.mpr hk)
    have hzero : dualEigenSum Sigma k = fun _ ↦ (0 : ℝ) := by
      ext ω
      simp [dualEigenSum_def, hemp]
    rw [hzero]
    exact convexOn_const 0 convex_univ

/-- Global continuity of `dualEigenSum Sigma k` on `Fin L → ℝ`
(`\label{lemma: eigenvalue function}`). -/
theorem continuous_dualEigenSum {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    Continuous (dualEigenSum Sigma k) :=
  (convexOn_dualEigenSum Sigma k).locallyLipschitz.continuous

end DualObjective

/-! ### 2. Eigengap Uniqueness of the Ky Fan Maximizer on $\mathcal{F}^k$ -/

section EigengapUniqueness

/-- Conversion from the adjacent eigenvalue gap `lam k < lam (k - 1)` (for `0 < k < d`) and
monotonicity `Antitone lam` to the pairwise eigengap condition across the cut `k`. -/
theorem forall_lt_of_antitone_of_eigengap {d k : ℕ} {lam : Fin d → ℝ}
    (hanti : Antitone lam) (hk0 : 0 < k) (hkd : k < d)
    (hlt : lam ⟨k, hkd⟩ < lam ⟨k - 1, by omega⟩) :
    ∀ i j : Fin d, i.1 < k → k ≤ j.1 → lam j < lam i := by
  intro i j hi hj
  have hle₁ : i ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  have hle₂ : ⟨k, hkd⟩ ≤ j := Fin.mk_le_mk.mpr hj
  exact (hanti hle₂).trans_lt (hlt.trans_le (hanti hle₁))

private lemma topKDiag_eq_of_mem_fantope_of_traceInner_eq {d k : ℕ}
    {A U M : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hk : k ≤ d) (heig : Matrix.IsSortedEigenDecomp A lam U) (hM : M ∈ fantope d k)
    (hgap : ∀ i j : Fin d, i.1 < k → k ≤ j.1 → lam j < lam i)
    (heq : traceInner A M = ∑ i : Fin k, lam (Fin.castLE hk i)) :
    Uᵀ * M * U = topKDiag d k := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hanti : Antitone lam := (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
  let D : Matrix (Fin d) (Fin d) ℝ := Uᵀ * M * U
  have hD : D ∈ fantope d k := orthogonal_conj_mem_fantope hM hU
  have hD_psd : D.PosSemidef := posSemidef_of_mem_fantope hD
  have h1D_psd : (1 - D).PosSemidef := one_sub_posSemidef_of_mem_fantope hD
  have hD_nn : ∀ i : Fin d, 0 ≤ D i i := diag_nonneg_of_mem_fantope hD
  have hD_le1 : ∀ i : Fin d, D i i ≤ 1 := diag_le_one_of_mem_fantope hD
  have hD_tr : ∑ i : Fin d, D i i = (k : ℝ) := trace_of_mem_fantope hD
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.cast_zero] at hD_tr
    have hdiag0 : ∀ i : Fin d, D i i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hD_nn r).mp hD_tr i (Finset.mem_univ i)
    ext i j
    have hij := (hD_psd.apply_eq_zero_of_diag_eq_zero (hdiag0 i) j).1
    change D i j = topKDiag d 0 i j
    rw [hij, topKDiag_def]
    simp
  rcases hk.eq_or_lt with hkd_eq | hkd
  · subst hkd_eq
    have h1D_tr : ∑ i : Fin k, (1 - D) i i = 0 := by
      have hsub : ∑ i : Fin k, (1 - D) i i = (∑ _ : Fin k, (1 : ℝ)) - ∑ i : Fin k, D i i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change (1 : Matrix (Fin k) (Fin k) ℝ) i i - D i i = 1 - D i i
          rw [Matrix.one_apply_eq]
      rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hD_tr, sub_self]
    have h1D_nn : ∀ i : Fin k, 0 ≤ (1 - D) i i := fun i ↦ by
      change 0 ≤ (1 : Matrix (Fin k) (Fin k) ℝ) i i - D i i
      rw [Matrix.one_apply_eq]
      exact sub_nonneg.mpr (hD_le1 i)
    have hdiag0 : ∀ i : Fin k, (1 - D) i i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ h1D_nn r).mp h1D_tr i (Finset.mem_univ i)
    ext i j
    have hij : (1 - D) i j = 0 := (h1D_psd.apply_eq_zero_of_diag_eq_zero (hdiag0 i) j).1
    have hsub0 : (1 : Matrix (Fin k) (Fin k) ℝ) i j - D i j = 0 := hij
    have hDeq : D i j = (1 : Matrix (Fin k) (Fin k) ℝ) i j := (sub_eq_zero.mp hsub0).symm
    change D i j = topKDiag k k i j
    rw [hDeq, topKDiag_def]
    by_cases heqij : i = j
    · subst heqij
      simp [Matrix.one_apply_eq]
    · simp [Matrix.diagonal_apply_ne, heqij, Matrix.one_apply_ne heqij]
  let i₀ : Fin d := ⟨k - 1, by omega⟩
  let j₀ : Fin d := ⟨k, hkd⟩
  have hlt : lam j₀ < lam i₀ := hgap i₀ j₀ (by dsimp [i₀]; omega) le_rfl
  let c : ℝ := (lam i₀ + lam j₀) / 2
  let Fk : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 < k)
  have himg : Finset.univ.image (Fin.castLE hk) = Fk := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fk, Finset.mem_filter]
    exact ⟨by rintro ⟨i, rfl⟩; exact i.2, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
  have hcard : (Fk.card : ℝ) = (k : ℝ) := by
    rw [← himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
      Fintype.card_fin]
  have hsum_top : ∑ i : Fin k, lam (Fin.castLE hk i) = ∑ i ∈ Fk, lam i := by
    rw [← himg, Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hk hab]
  have htr_exp : traceInner A M = ∑ i : Fin d, lam i * D i i :=
    traceInner_eq_sum_eigenvalues_mul_diag_of_isSortedEigenDecomp heig
  rw [htr_exp, hsum_top] at heq
  have hzero_sum :
      (∑ i ∈ Fk, (lam i - c) * (1 - D i i)) +
        ∑ i ∈ Fkᶜ, (c - lam i) * D i i = 0 := by
    have hsplit : ∑ i : Fin d, (lam i - c) * D i i =
        (∑ i ∈ Fk, (lam i - c) * D i i) + ∑ i ∈ Fkᶜ, (lam i - c) * D i i :=
      (Finset.sum_add_sum_compl Fk (fun i ↦ (lam i - c) * D i i)).symm
    have hD_shift : ∑ i : Fin d, (lam i - c) * D i i =
        (∑ i : Fin d, lam i * D i i) - (k : ℝ) * c := by
      rw [← hD_tr, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hFk_shift : ∑ i ∈ Fk, (lam i - c) = (∑ i ∈ Fk, lam i) - (k : ℝ) * c := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have h1 : ∑ i ∈ Fk, (lam i - c) * (1 - D i i) =
        (∑ i ∈ Fk, (lam i - c)) - ∑ i ∈ Fk, (lam i - c) * D i i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i ∈ Fkᶜ, (c - lam i) * D i i = -∑ i ∈ Fkᶜ, (lam i - c) * D i i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hpos_left : ∀ i ∈ Fk, 0 < lam i - c := by
    intro i hi
    have hilt : i.1 < k := (Finset.mem_filter.mp hi).2
    have hli : lam i₀ ≤ lam i := hanti (Fin.mk_le_mk.mpr (by omega))
    dsimp only [c]
    linarith
  have hpos_right : ∀ i ∈ Fkᶜ, 0 < c - lam i := by
    intro i hi
    have hge : k ≤ i.1 := by
      have hnot := Finset.mem_compl.mp hi
      simp only [Fk, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    have hlj : lam i ≤ lam j₀ := hanti (Fin.mk_le_mk.mpr hge)
    dsimp only [c]
    linarith
  have hsum_left_nn : 0 ≤ ∑ i ∈ Fk, (lam i - c) * (1 - D i i) :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hpos_left i hi).le (sub_nonneg.mpr (hD_le1 i))
  have hsum_right_nn : 0 ≤ ∑ i ∈ Fkᶜ, (c - lam i) * D i i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hpos_right i hi).le (hD_nn i)
  have hsum_left_zero : ∑ i ∈ Fk, (lam i - c) * (1 - D i i) = 0 := by linarith
  have hsum_right_zero : ∑ i ∈ Fkᶜ, (c - lam i) * D i i = 0 := by linarith
  have h1D_diag : ∀ i : Fin d, i.1 < k → (1 - D) i i = 0 := by
    intro i hi
    have hmem : i ∈ Fk := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
      mul_nonneg (hpos_left r hr).le (sub_nonneg.mpr (hD_le1 r))).mp hsum_left_zero i hmem
    have h0 := (mul_eq_zero.mp hterm).resolve_left (hpos_left i hmem).ne'
    change (1 : Matrix (Fin d) (Fin d) ℝ) i i - D i i = 0
    simpa [Matrix.one_apply_eq] using h0
  have hD_diag : ∀ i : Fin d, k ≤ i.1 → D i i = 0 := by
    intro i hi
    have hmem : i ∈ Fkᶜ := by
      rw [Finset.mem_compl]
      simp [Fk, hi]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
      mul_nonneg (hpos_right r hr).le (hD_nn r)).mp hsum_right_zero i hmem
    exact (mul_eq_zero.mp hterm).resolve_left (hpos_right i hmem).ne'
  ext i j
  by_cases hi : i.1 < k
  · have hij : (1 - D) i j = 0 := (h1D_psd.apply_eq_zero_of_diag_eq_zero (h1D_diag i hi) j).1
    have hsub0 : (1 : Matrix (Fin d) (Fin d) ℝ) i j - D i j = 0 := hij
    have hDeq : D i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := (sub_eq_zero.mp hsub0).symm
    change D i j = topKDiag d k i j
    rw [hDeq, topKDiag_def]
    by_cases heqij : i = j
    · subst heqij
      simp [hi]
    · simp [Matrix.diagonal_apply_ne, heqij, Matrix.one_apply_ne heqij]
  · have hij : D i j = 0 :=
      (hD_psd.apply_eq_zero_of_diag_eq_zero (hD_diag i (Nat.le_of_not_lt hi)) j).1
    change D i j = topKDiag d k i j
    rw [hij, topKDiag_def]
    by_cases heqij : i = j
    · subst heqij
      simp [hi]
    · simp [Matrix.diagonal_apply_ne, heqij]

/-- **Eigengap uniqueness of the Ky Fan maximizer on $\mathcal{F}^k$**: if `lam` satisfies the
eigengap across `k` (`lam j < lam i` for `i < k ≤ j`), then any `M ∈ fantope d k` attaining the
top-`k` eigenvalue sum equals `topKProjector k U`. -/
theorem eq_topKProjector_of_traceInner_eq_sum_top_eigenvalues {d k : ℕ}
    {A U M : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hk : k ≤ d) (heig : Matrix.IsSortedEigenDecomp A lam U) (hM : M ∈ fantope d k)
    (hgap : ∀ i j : Fin d, i.1 < k → k ≤ j.1 → lam j < lam i)
    (heq : traceInner A M = ∑ i : Fin k, lam (Fin.castLE hk i)) :
    M = topKProjector k U := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hD : Uᵀ * M * U = topKDiag d k :=
    topKDiag_eq_of_mem_fantope_of_traceInner_eq hk heig hM hgap heq
  calc M
    _ = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᵀ * M * U) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = topKProjector k U := by rw [hD, topKProjector_def]

/-- **Eigengap uniqueness at `dualEigenSum Sigma k ω`**: any `M ∈ fantope d k` attaining
`traceInner (weightedCov Sigma ω) M = dualEigenSum Sigma k ω` under an eigengap equals
`topKProjector k U`. -/
theorem eq_topKProjector_of_traceInner_eq_dualEigenSum {L d k : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {ω : Fin L → ℝ}
    {lam : Fin d → ℝ} {U M : Matrix (Fin d) (Fin d) ℝ}
    (hk : k ≤ d) (heig : Matrix.IsSortedEigenDecomp (weightedCov Sigma ω) lam U)
    (hM : M ∈ fantope d k) (hgap : ∀ i j : Fin d, i.1 < k → k ≤ j.1 → lam j < lam i)
    (heq : traceInner (weightedCov Sigma ω) M = dualEigenSum Sigma k ω) :
    M = topKProjector k U := by
  rw [dualEigenSum_eq_sum_top_eigenvalues hk heig] at heq
  exact eq_topKProjector_of_traceInner_eq_sum_top_eigenvalues hk heig hM hgap heq

/-- **Uniqueness of the top-`k` eigenprojector under an eigengap**: any two sorted
eigendecompositions `(lam₁, U₁)` and `(lam₂, U₂)` of the same matrix `A` with an eigengap at `k`
yield the identical rank-`k` projector `topKProjector k U₁ = topKProjector k U₂`. -/
theorem topKProjector_unique_of_eigengap {d k : ℕ} {A U₁ U₂ : Matrix (Fin d) (Fin d) ℝ}
    {lam₁ lam₂ : Fin d → ℝ} (hk : k ≤ d)
    (heig₁ : Matrix.IsSortedEigenDecomp A lam₁ U₁)
    (heig₂ : Matrix.IsSortedEigenDecomp A lam₂ U₂)
    (hgap : ∀ i j : Fin d, i.1 < k → k ≤ j.1 → lam₁ j < lam₁ i) :
    topKProjector k U₁ = topKProjector k U₂ := by
  have hlam : lam₁ = lam₂ := heig₁.lam_unique heig₂
  have hU₂ : U₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig₂).1
  have hP₂_mem : topKProjector k U₂ ∈ fantope d k :=
    rankKProjectors_subset_fantope d k (topKProjector_mem_rankKProjectors hk hU₂)
  have htr : traceInner A (topKProjector k U₂) = ∑ i : Fin k, lam₁ (Fin.castLE hk i) := by
    rw [traceInner_topKProjector_eq_sum_top_eigenvalues heig₂ hk, hlam]
  exact (eq_topKProjector_of_traceInner_eq_sum_top_eigenvalues hk heig₁ hP₂_mem hgap htr).symm

end EigengapUniqueness

/-! ### 3. Sion Minimax Duality, Attainment, and Theorem 4 (`\label{thm: fantope tight}`) -/

section SionAndTightness

private lemma continuousOn_traceInner_weightedCov_simplex {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ContinuousOn (fun ω : Fin L → ℝ ↦ traceInner (weightedCov Sigma ω) M) (probSimplex L) :=
  (continuous_traceInner_weightedCov_left Sigma M).continuousOn

private lemma convexOn_traceInner_weightedCov_simplex {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ConvexOn ℝ (probSimplex L) (fun ω : Fin L → ℝ ↦ traceInner (weightedCov Sigma ω) M) :=
  (traceInnerWeightedCovLinear Sigma M).convexOn (convex_probSimplex L)

private lemma continuousOn_traceInner_weightedCov_fantope {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) (k : ℕ) :
    ContinuousOn (fun M : Matrix (Fin d) (Fin d) ℝ ↦ traceInner (weightedCov Sigma ω) M)
      (fantope d k) :=
  (continuous_traceInner_weightedCov_right Sigma ω).continuousOn

private lemma concaveOn_traceInner_weightedCov_fantope {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) (k : ℕ) :
    ConcaveOn ℝ (fantope d k)
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦ traceInner (weightedCov Sigma ω) M) := by
  let L_M : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ traceInner (weightedCov Sigma ω) M
      map_add' := fun M₁ M₂ ↦ traceInner_add_right _ M₁ M₂
      map_smul' := fun c M ↦ by simpa using traceInner_smul_right c (weightedCov Sigma ω) M }
  exact L_M.concaveOn (convex_fantope d k)

private lemma bddBelow_traceInner_weightedCov_simplex {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    BddBelow ((fun ω ↦ traceInner (weightedCov Sigma ω) M) '' probSimplex L) := by
  refine ⟨worstCaseExplainedVar Sigma M, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  exact worstCaseExplainedVar_le_traceInner_weightedCov Sigma M hω

private lemma iInf_simplex_eq_sInf {L : ℕ} (f : (Fin L → ℝ) → ℝ) :
    (⨅ ω : probSimplex L, f ω.1) = sInf (f '' probSimplex L) :=
  sInf_image'.symm

/-- **Game-theoretic minimax equality for Fantope-relaxed StablePCA**:
$\max_{M \in \mathcal{F}^k} \min_{\omega \in \Delta^L} \langle \Sigma(\omega), M \rangle =
\min_{\omega \in \Delta^L} \phi(\omega)$. -/
theorem maximinValue_fantope_eq_minimaxValue {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    GameTheory.maximinValue (probSimplex L) (fantope d k)
        (fun ω M ↦ traceInner (weightedCov Sigma ω) M) =
      sInf (dualEigenSum Sigma k '' probSimplex L) := by
  have hX_ne : (probSimplex L).Nonempty := ⟨uniformWeights L, uniformWeights_mem_probSimplex hL⟩
  have hY_ne : (fantope d k).Nonempty := (fantope_nonempty_iff d k).mpr hk
  have hEq := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn hX_ne hY_ne
    (isCompact_fantope d k)
    (fun M _ ↦ bddBelow_traceInner_weightedCov_simplex Sigma M)
    (fun M _ ↦ continuousOn_traceInner_weightedCov_simplex Sigma M)
    (fun M _ ↦ convexOn_traceInner_weightedCov_simplex Sigma M)
    (fun ω _ ↦ continuousOn_traceInner_weightedCov_fantope Sigma ω k)
    (fun ω _ ↦ concaveOn_traceInner_weightedCov_fantope Sigma ω k)
  simpa only [GameTheory.minimaxValue_def, ← dualEigenSum_def] using hEq

/-- **Sion minimax duality (real subtype form)** for Fantope-relaxed StablePCA (Section 5). -/
theorem iSup_iInf_traceInner_fantope_eq_iInf_dualEigenSum {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    (⨆ M : fantope d k, ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M.1) =
      ⨅ ω : probSimplex L, dualEigenSum Sigma k ω.1 := by
  have hLHS : (⨆ M : fantope d k,
      ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M.1) =
      GameTheory.maximinValue (probSimplex L) (fantope d k)
        (fun ω M ↦ traceInner (weightedCov Sigma ω) M) := by
    rw [GameTheory.maximinValue_def, sSup_image']
    exact iSup_congr fun M ↦ iInf_simplex_eq_sInf fun ω ↦ traceInner (weightedCov Sigma ω) M.1
  rw [hLHS, iInf_simplex_eq_sInf (dualEigenSum Sigma k)]
  exact maximinValue_fantope_eq_minimaxValue hL hk Sigma

/-- **Sion minimax duality (`EReal` form)** for Fantope-relaxed StablePCA (Section 5). -/
theorem iSup_iInf_traceInner_fantope_eq_iInf_dualEigenSum_ereal {L d k : ℕ} (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    (⨆ M ∈ fantope d k, ⨅ ω ∈ probSimplex L, (traceInner (weightedCov Sigma ω) M : EReal)) =
      ⨅ ω ∈ probSimplex L, (dualEigenSum Sigma k ω : EReal) := by
  have hY_ne : (fantope d k).Nonempty := (fantope_nonempty_iff d k).mpr hk
  have hEq := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    hY_ne (convex_fantope d k) (isCompact_fantope d k)
    (fun M _ ↦ continuousOn_traceInner_weightedCov_simplex Sigma M)
    (fun M _ ↦ convexOn_traceInner_weightedCov_simplex Sigma M)
    (fun ω _ ↦ continuousOn_traceInner_weightedCov_fantope Sigma ω k)
    (fun ω _ ↦ concaveOn_traceInner_weightedCov_fantope Sigma ω k)
  refine hEq.trans (iInf_congr fun ω ↦ iInf_congr fun _ ↦ ?_)
  have hbdd : BddAbove ((fun M ↦ traceInner (weightedCov Sigma ω) M) '' fantope d k) :=
    ((isCompact_fantope d k).image_of_continuousOn
      (continuousOn_traceInner_weightedCov_fantope Sigma ω k)).bddAbove
  apply le_antisymm
  · refine iSup₂_le fun M hM ↦ EReal.coe_le_coe_iff.mpr ?_
    exact traceInner_weightedCov_le_dualEigenSum Sigma ω hM
  · obtain ⟨M₀, hM₀, hmax⟩ := (isCompact_fantope d k).exists_isMaxOn hY_ne
      (continuousOn_traceInner_weightedCov_fantope Sigma ω k)
    have hsup_eq : dualEigenSum Sigma k ω = traceInner (weightedCov Sigma ω) M₀ := by
      rw [dualEigenSum_def]
      refine le_antisymm (csSup_le (hY_ne.image _) ?_) (le_csSup hbdd ⟨M₀, hM₀, rfl⟩)
      rintro _ ⟨M, hM, rfl⟩
      exact hmax hM
    rw [hsup_eq]
    exact le_iSup₂_of_le M₀ hM₀ le_rfl

/-- **Existence of primal and dual optimizers with zero duality gap** for Fantope-relaxed
StablePCA (`\label{eq: omega_star}`, Section 5). -/
theorem exists_optimal_fantope_and_dual {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    ∃ MStar ∈ fantope d k, ∃ ωStar ∈ probSimplex L,
      (∀ M ∈ fantope d k,
        (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M) ≤
          ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar) ∧
      (∀ ω ∈ probSimplex L, dualEigenSum Sigma k ωStar ≤ dualEigenSum Sigma k ω) ∧
      (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar) =
        dualEigenSum Sigma k ωStar := by
  have hX_ne : (probSimplex L).Nonempty := ⟨uniformWeights L, uniformWeights_mem_probSimplex hL⟩
  have hY_ne : (fantope d k).Nonempty := (fantope_nonempty_iff d k).mpr hk
  obtain ⟨MStar, hMStar, hMStar_sInf, hmaximin_eq⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn hX_ne hY_ne
      (isCompact_fantope d k)
      (fun M _ ↦ bddBelow_traceInner_weightedCov_simplex Sigma M)
      (fun M _ ↦ (continuousOn_traceInner_weightedCov_simplex Sigma M).lowerSemicontinuousOn)
      (fun M _ ↦ (convexOn_traceInner_weightedCov_simplex Sigma M).quasiconvexOn)
      (fun ω _ ↦ (continuousOn_traceInner_weightedCov_fantope Sigma ω k).upperSemicontinuousOn)
      (fun ω _ ↦ (concaveOn_traceInner_weightedCov_fantope Sigma ω k).quasiconcaveOn)
  obtain ⟨ωStar, hωStar, hωStar_min⟩ := (isCompact_probSimplex L).exists_isMinOn hX_ne
    (continuous_dualEigenSum Sigma k).continuousOn
  have hMStar_opt : ∀ M ∈ fantope d k,
      (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M) ≤
        ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar := by
    intro M hM
    rw [iInf_simplex_eq_sInf (fun ω ↦ traceInner (weightedCov Sigma ω) M),
      iInf_simplex_eq_sInf (fun ω ↦ traceInner (weightedCov Sigma ω) MStar),
      hMStar_sInf, ← hmaximin_eq, GameTheory.maximinValue_def]
    refine le_csSup ?_ ⟨M, hM, rfl⟩
    refine ⟨GameTheory.minimaxValue (probSimplex L) (fantope d k)
      (fun ω M' ↦ traceInner (weightedCov Sigma ω) M'), ?_⟩
    rintro _ ⟨M', hM', rfl⟩
    rw [← hmaximin_eq]
    have hbdd_outer : BddAbove ((fun N ↦ sInf ((fun ω ↦
        traceInner (weightedCov Sigma ω) N) '' probSimplex L)) '' fantope d k) := by
      refine ⟨dualEigenSum Sigma k (uniformWeights L), ?_⟩
      rintro _ ⟨N, hN, rfl⟩
      exact (csInf_le (bddBelow_traceInner_weightedCov_simplex Sigma N)
        ⟨uniformWeights L, uniformWeights_mem_probSimplex hL, rfl⟩).trans
        (traceInner_weightedCov_le_dualEigenSum Sigma (uniformWeights L) hN)
    exact le_csSup hbdd_outer ⟨M', hM', rfl⟩
  have hωStar_val : sInf (dualEigenSum Sigma k '' probSimplex L) = dualEigenSum Sigma k ωStar := by
    refine le_antisymm (csInf_le ?_ ⟨ωStar, hωStar, rfl⟩) (le_csInf (hX_ne.image _) ?_)
    · exact ⟨dualEigenSum Sigma k ωStar, by rintro _ ⟨ω, hω, rfl⟩; exact hωStar_min hω⟩
    · rintro _ ⟨ω, hω, rfl⟩
      exact hωStar_min hω
  have hgap_eq : (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar) =
      dualEigenSum Sigma k ωStar := by
    rw [iInf_simplex_eq_sInf (fun ω ↦ traceInner (weightedCov Sigma ω) MStar), hMStar_sInf,
      ← hωStar_val]
    simp only [GameTheory.minimaxValue_def, ← dualEigenSum_def]
  exact ⟨MStar, hMStar, ωStar, hωStar, hMStar_opt, fun ω hω ↦ hωStar_min hω, hgap_eq⟩

/-- **Tightness of the Fantope relaxation (`\label{thm: fantope tight}`, Theorem 4)**:
if `MStar ∈ fantope d k` solves the relaxed StablePCA problem and `ωStar ∈ probSimplex L` solves
the dual problem `\label{eq: omega_star}` with an eigengap `λ_k(Σ(ω*)) > λ_{k+1}(Σ(ω*))`, then
`MStar` equals the top-`k` eigenprojector `topKProjector k U`, lies in `rankKProjectors d k`,
closes the relaxation gap between $\mathcal{P}^k$ and $\mathcal{F}^k$, and is an optimal solution
to the original nonconvex StablePCA problem. -/
theorem fantope_tight_of_eigengap {L d k : ℕ} (hL : 0 < L) (hk : k ≤ d)
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    {MStar : Matrix (Fin d) (Fin d) ℝ} (hMStar : MStar ∈ fantope d k)
    (hMStar_opt : ∀ M ∈ fantope d k,
      (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M) ≤
        ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar)
    {ωStar : Fin L → ℝ} (hωStar : ωStar ∈ probSimplex L)
    (hωStar_opt : ∀ ω ∈ probSimplex L, dualEigenSum Sigma k ωStar ≤ dualEigenSum Sigma k ω)
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (weightedCov Sigma ωStar) lam U)
    (hgap : ∀ i j : Fin d, i.1 < k → k ≤ j.1 → lam j < lam i) :
    MStar = topKProjector k U ∧
      MStar ∈ rankKProjectors d k ∧
      (⨆ P : rankKProjectors d k,
        ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) P.1) =
        (⨆ M : fantope d k,
          ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M.1) ∧
      (∀ P ∈ rankKProjectors d k,
        worstCaseExplainedVar Sigma P ≤ worstCaseExplainedVar Sigma MStar) ∧
      (∀ P ∈ rankKProjectors d k,
        (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) P) ≤
          ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar) := by
  have : Nonempty (probSimplex L) := ⟨⟨uniformWeights L, uniformWeights_mem_probSimplex hL⟩⟩
  have : Nonempty (fantope d k) := ⟨⟨MStar, hMStar⟩⟩
  have hprimal_val :
      (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar) =
        ⨆ M : fantope d k, ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M.1 := by
    refine le_antisymm ?_ (ciSup_le fun (M : fantope d k) ↦ hMStar_opt M.1 M.2)
    have hbdd : BddAbove (Set.range fun M : fantope d k ↦
        ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M.1) :=
      ⟨⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar, by
        rintro _ ⟨M, rfl⟩
        exact hMStar_opt M.1 M.2⟩
    exact le_ciSup hbdd ⟨MStar, hMStar⟩
  have hdual_val : dualEigenSum Sigma k ωStar = ⨅ ω : probSimplex L, dualEigenSum Sigma k ω.1 := by
    refine le_antisymm (le_ciInf fun ω ↦ hωStar_opt ω.1 ω.2) ?_
    have hbdd : BddBelow (Set.range fun ω : probSimplex L ↦ dualEigenSum Sigma k ω.1) :=
      ⟨dualEigenSum Sigma k ωStar, by rintro _ ⟨ω, rfl⟩; exact hωStar_opt ω.1 ω.2⟩
    exact ciInf_le hbdd ⟨ωStar, hωStar⟩
  have hminimax_val :
      (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar) =
        dualEigenSum Sigma k ωStar := by
    rw [hprimal_val, hdual_val]
    exact iSup_iInf_traceInner_fantope_eq_iInf_dualEigenSum hL hk Sigma
  have hbdd_MStar : BddBelow
      (Set.range fun ω : probSimplex L ↦ traceInner (weightedCov Sigma ω.1) MStar) := by
    have hrange :
        (Set.range fun ω : probSimplex L ↦ traceInner (weightedCov Sigma ω.1) MStar) =
          (fun ω ↦ traceInner (weightedCov Sigma ω) MStar) '' probSimplex L := by
      ext y
      simp
    rw [hrange]
    exact bddBelow_traceInner_weightedCov_simplex Sigma MStar
  have hlow : (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar) ≤
      traceInner (weightedCov Sigma ωStar) MStar :=
    ciInf_le hbdd_MStar ⟨ωStar, hωStar⟩
  have hup : traceInner (weightedCov Sigma ωStar) MStar ≤ dualEigenSum Sigma k ωStar :=
    traceInner_weightedCov_le_dualEigenSum Sigma ωStar hMStar
  have heq_inner : traceInner (weightedCov Sigma ωStar) MStar = dualEigenSum Sigma k ωStar := by
    linarith
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hM_eq : MStar = topKProjector k U :=
    eq_topKProjector_of_traceInner_eq_dualEigenSum hk heig hMStar hgap heq_inner
  have hM_rk : MStar ∈ rankKProjectors d k := by
    rw [hM_eq]
    exact topKProjector_mem_rankKProjectors hk hU
  have : Nonempty (rankKProjectors d k) := ⟨⟨MStar, hM_rk⟩⟩
  have hopt_iInf : ∀ P ∈ rankKProjectors d k,
      (⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) P) ≤
        ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar :=
    fun P hP ↦ hMStar_opt P (rankKProjectors_subset_fantope d k hP)
  have hopt_wc : ∀ P ∈ rankKProjectors d k,
      worstCaseExplainedVar Sigma P ≤ worstCaseExplainedVar Sigma MStar := by
    intro P hP
    rw [← iInf_traceInner_weightedCov_eq_worstCaseExplainedVar hL Sigma P,
      ← iInf_traceInner_weightedCov_eq_worstCaseExplainedVar hL Sigma MStar]
    exact hopt_iInf P hP
  have htight :
      (⨆ P : rankKProjectors d k,
        ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) P.1) =
        ⨆ M : fantope d k, ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) M.1 := by
    rw [← hprimal_val]
    refine le_antisymm (ciSup_le fun (P : rankKProjectors d k) ↦ hopt_iInf P.1 P.2) ?_
    have hbdd : BddAbove (Set.range fun P : rankKProjectors d k ↦
        ⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) P.1) :=
      ⟨⨅ ω : probSimplex L, traceInner (weightedCov Sigma ω.1) MStar, by
        rintro _ ⟨P, rfl⟩
        exact hopt_iInf P.1 P.2⟩
    exact le_ciSup hbdd ⟨MStar, hM_rk⟩
  exact ⟨hM_eq, hM_rk, htight, hopt_wc, hopt_iInf⟩

end SionAndTightness

end Papers.arxiv_2505_00940
