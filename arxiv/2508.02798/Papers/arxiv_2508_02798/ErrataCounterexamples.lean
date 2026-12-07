module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai A. Shirokov, Andrei V. Vasin, "On
   harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$",
   arXiv:2508.02798, https://arxiv.org/abs/2508.02798v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NewtonianDerivatives
public import Papers.arxiv_2508_02798.Preliminaries

/-!
# Counterexamples to Source Discrepancies in `arXiv:2508.02798`

This module formalizes explicit counterexamples on genuine carriers for the two source discrepancies
documented in `README.md#formalization-notes`:
1. **`erratum_sec2_1_whitney_compact_support_constant`** (`AP_RD.tex:189-192`,
   Section 2.1 items (1)–(3)): for the non-singleton porous compact set
   $K = \{0, e_0\} \subseteq \mathbb{R}^3$, $\omega(t) = t$, and the constant function
   $f(x) \equiv 1$ on $K$, no compactly supported extension
   $\widetilde{f} : \mathbb{R}^3 \to \mathbb{R}$ matching $f$ on $K$ can satisfy
   $\|\widetilde{f}\|_\omega \le C \|f\|_{\omega, K}$, since $\|f\|_{\omega, K} = 0$ genuinely
   via difference quotients, forcing $\widetilde{f} \equiv 1$ everywhere and contradicting compact
   support.
2. **`erratum_lemma_ldif_efe_at_zero`** (`AP_RD.tex:536-542`, Lemma `\ref{ldif}`,
   equation `\eqref{efe}` at line 540): for $\alpha = 0$ and $t = e_0 \in \mathbb{R}^3$, the factor
   $|\alpha|^{(d-1)/2}$ vanishes so the stated upper bound evaluates to $0$, whereas
   $|\partial^0 |t|^{2-d}| = |t|^{2-d} = 1 > 0$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Metric Set Topology

namespace Papers.arxiv_2508_02798

/-- The two-point set $\{0, e_0\} \subseteq \mathbb{R}^3$ is a non-singleton porous compact
subset of $\mathbb{R}^3$. -/
theorem twoPoint_isPorousCompact :
    IsPorousCompact ({0, EuclideanSpace.basisFun (Fin 3) ℝ 0} :
      Set (EuclideanSpace ℝ (Fin 3))) := by
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ (0 : Fin 3)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ ({e₀} : Set _)
  have hlt : V < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hfin : Module.finrank ℝ V ≤ 1 := finrank_span_le_card ({e₀} : Set _)
    have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    have hV : Module.finrank ℝ V = 3 := by
      rw [htop]
      exact (LinearEquiv.finrank_eq Submodule.topEquiv).trans h3
    omega
  have hV_por : Metric.IsVolumePorous (V : Set (EuclideanSpace ℝ (Fin 3))) :=
    (Submodule.isVolumePorous_iff V).mpr hlt
  have hsub : ({0, e₀} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ V := by
    intro x hx
    rcases hx with rfl | rfl
    · exact V.zero_mem
    · exact Submodule.subset_span (Set.mem_singleton e₀)
  exact ⟨(Set.toFinite _).isCompact, hV_por.subset hsub⟩

/-- **Counterexample to Section 2.1 (1)–(3) (`AP_RD.tex:189-192`)**: for the non-singleton
porous compact set $K = \{0, e_0\} \subseteq \mathbb{R}^3$, the modulus of continuity
$\omega(t) = t$, and the constant function $f(x) = 1$, there is no constant $C > 0$ and compactly
supported function $\widetilde{f} : \mathbb{R}^3 \to \mathbb{R}$ matching $f$ on $K$ with
$\|\widetilde{f}\|_\omega \le C \|f\|_{\omega, K}$. -/
theorem erratum_sec2_1_whitney_compact_support_constant :
    ¬ ∃ (C : ℝ) (f_tilde : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < C ∧
      (∀ x ∈ ({0, EuclideanSpace.basisFun (Fin 3) ℝ 0} :
        Set (EuclideanSpace ℝ (Fin 3))), f_tilde x = (1 : ℝ)) ∧
      HasCompactSupport f_tilde ∧
      Metric.IsModulusLipschitz (fun t ↦ t) f_tilde ∧
      Metric.modulusLipSeminorm (fun t ↦ t) f_tilde ≤
        C * lipOmegaSeminormOn (fun t ↦ t) (fun _ ↦ (1 : ℝ))
          ({0, EuclideanSpace.basisFun (Fin 3) ℝ 0} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rintro ⟨C, f_tilde, _, hf0, hcf, hlip, hsem⟩
  have hsem_K :
      lipOmegaSeminormOn (fun t ↦ t) (fun _ ↦ (1 : ℝ))
        ({0, EuclideanSpace.basisFun (Fin 3) ℝ 0} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    refine le_antisymm ?_ (lipOmegaSeminormOn_nonneg _ _ _)
    exact Metric.modulusLipSeminormOn_le_of_forall le_rfl fun _ _ _ _ ↦ by simp
  rw [hsem_K, mul_zero] at hsem
  have hsem_zero : Metric.modulusLipSeminorm (fun t ↦ t) f_tilde = 0 :=
    le_antisymm hsem (Metric.modulusLipSeminorm_nonneg _ _)
  have hf_const : ∀ y : EuclideanSpace ℝ (Fin 3), f_tilde y = 1 := by
    intro y
    have hdist := Metric.dist_le_modulusLipSeminorm_mul hlip (0 : EuclideanSpace ℝ (Fin 3)) y
    rw [hsem_zero, zero_mul, dist_le_zero] at hdist
    have h0 : f_tilde 0 = 1 := hf0 0 (by simp)
    linarith
  obtain ⟨R, hR⟩ := hcf.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  let y : EuclideanSpace ℝ (Fin 3) :=
    (max R 0 + 1) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hy_norm : ‖y‖ = max R 0 + 1 := by
    dsimp [y]
    rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_of_nonneg (by positivity)]
  have hy_not_tsupp : y ∉ tsupport f_tilde := by
    intro hy
    have hball := Metric.mem_ball.mp (hR hy)
    rw [dist_zero_right, hy_norm] at hball
    linarith [le_max_left R 0]
  have hy_zero : f_tilde y = 0 := image_eq_zero_of_notMem_tsupport hy_not_tsupp
  have hy_one : f_tilde y = 1 := hf_const y
  linarith

/-- **Counterexample to Lemma `\ref{ldif}` equation `\eqref{efe}` (`AP_RD.tex:536-542`, line
540) at $\alpha = 0$**: for $d = 3$, $t = e_0 \in \mathbb{R}^3$, and $\alpha = 0$, the stated
inequality $|\partial^\alpha |t|^{2-d}| \le C_d \alpha!\,|\alpha|^{(d-1)/2}
(2d/|t|)^{|\alpha|+d-2}$ fails for every $C_d \in \mathbb{R}$. -/
theorem erratum_lemma_ldif_efe_at_zero (C_d : ℝ) :
    ¬ (|PotentialTheory.euclideanPartialDeriv (0 : MultiIndex 3)
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (2 - (3 : ℝ)))
          (EuclideanSpace.basisFun (Fin 3) ℝ 0)| ≤
        C_d * ((0 : MultiIndex 3).factorial : ℝ) *
          (((0 : MultiIndex 3).degree : ℝ) ^ (((3 : ℝ) - 1) / 2)) *
          (2 * (3 : ℝ) / ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖) ^
            ((0 : MultiIndex 3).degree + 3 - 2)) := by
  have hx : EuclideanSpace.basisFun (Fin 3) ℝ 0 ≠ 0 := by
    intro h0
    have h1 := congrArg norm h0
    simp at h1
  have h := PotentialTheory.not_norm_euclideanPartialDeriv_rpow_two_sub_le_at_zero
    (d := 3) (by decide) hx C_d
  simp only [Real.norm_eq_abs, Nat.cast_ofNat] at h
  norm_num at h ⊢

end Papers.arxiv_2508_02798
