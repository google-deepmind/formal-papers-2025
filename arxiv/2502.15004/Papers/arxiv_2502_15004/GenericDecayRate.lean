module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Getter, "Digital implementations of
   deep feature extractors are intrinsically informative", arXiv:2502.15004 (v3),
   https://arxiv.org/abs/2502.15004, DOI: https://doi.org/10.1109/SampTA64769.2025.11133552.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2502_15004.GeneralModel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
/-!
# Generic Rate for Energy Decay, Discrete Measure Spaces, and Cone-Invariance Counterexample
This module formalizes Section II.C, Appendices A and B, and Remark III.3 of Max Getter,
*"Digital implementations of deep feature extractors are intrinsically informative"*
(`arXiv:2502.15004v3`):
* `FeatureExtractor.pointSpectrum` ($E^{(\ell)}$), Appendix A orthogonality and Pythagorean bound
  (Eqs. (11)–(12)), `FeatureExtractor.pointSpectrumSup`, ray-normalized `decayConstant`
  ($C^{(\ell)}$), literal unit-sphere `unitDecayConstant`, Remark II.5, and Theorem II.4.
* Explicit counterexample on $\mathbb{C}^2 = L^2(\mathrm{Fin}\ 2, \mu_{\mathrm{count}})$ when
  $\mathcal{R}^{(1)}$ is not cone-invariant.
* `minPosMeasure` ($C_{\mathcal{M}^{(\ell)}}$), Remark II.7, the $L^1 \hookrightarrow L^2$
  embedding (Appendix B, Eq. (13)), Corollary II.6, and Remark III.3.
-/
public section
open scoped ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory
namespace Papers.arxiv_2502_15004
noncomputable section
universe u v
namespace FeatureExtractor
variable {M : ℕ → Type u} [∀ ℓ, MeasurableSpace (M ℓ)] {μ : ∀ ℓ, Measure (M ℓ)}
variable {ι : ℕ → Type v} [∀ ℓ, Countable (ι ℓ)]
/-! ### Section II.C & Appendix A: Point Spectrum $E^{(\ell)}$ and Pythagorean Lower Bound -/
/-- The point spectrum pair set $E^{(\ell)} := \{(\lambda, \eta) \in [0, 1] \times
\mathcal{H}^{(\ell)} \mid (A^{(\ell)})^* A^{(\ell)} \eta = \lambda \eta,\ \|\eta\| = 1\}$
(Section II.C, line 242). -/
def pointSpectrum (F : FeatureExtractor M μ ι) (ℓ : ℕ) : Set (ℝ × Lp ℂ 2 (μ ℓ)) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (F.A ℓ).adjoint (F.A ℓ p.2) = (p.1 : ℂ) • p.2 ∧ ‖p.2‖ = 1}
@[simp] theorem mem_pointSpectrum_iff (F : FeatureExtractor M μ ι) (ℓ : ℕ)
    (lam : ℝ) (η : Lp ℂ 2 (μ ℓ)) : (lam, η) ∈ F.pointSpectrum ℓ ↔
      0 ≤ lam ∧ lam ≤ 1 ∧ (F.A ℓ).adjoint (F.A ℓ η) = (lam : ℂ) • η ∧ ‖η‖ = 1 := by rfl
/-- For any unit vector $\eta$ satisfying $(A^{(\ell)})^* A^{(\ell)} \eta = \lambda \eta$,
$\|A^{(\ell)} \eta\|^2 = \lambda$ (Appendix A, line 418). -/
theorem norm_A_sq_of_adjoint_A_eq (F : FeatureExtractor M μ ι) (ℓ : ℕ) {lam : ℝ}
    {η : Lp ℂ 2 (μ ℓ)} (hadj : (F.A ℓ).adjoint (F.A ℓ η) = (lam : ℂ) • η) (hnorm : ‖η‖ = 1) :
    ‖F.A ℓ η‖ ^ 2 = lam := by
  have h1 := ContinuousLinearMap.adjoint_inner_left (F.A ℓ) η (F.A ℓ η)
  rw [hadj, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hnorm] at h1
  have hre := congrArg RCLike.re h1; rw [inner_self_eq_norm_sq] at hre; simpa using hre.symm
/-- For every $(\lambda, \eta) \in E^{(\ell)}$, $\|A^{(\ell)} \eta\|^2 = \lambda$. -/
theorem norm_A_sq_of_mem_pointSpectrum (F : FeatureExtractor M μ ι) (ℓ : ℕ)
    {lam : ℝ} {η : Lp ℂ 2 (μ ℓ)} (h : (lam, η) ∈ F.pointSpectrum ℓ) : ‖F.A ℓ η‖ ^ 2 = lam :=
  F.norm_A_sq_of_adjoint_A_eq ℓ h.2.2.1 h.2.2.2
/-- **Remark II.5, part 1**: Under Assumption II.1, any unit eigenvector of
$(A^{(\ell)})^* A^{(\ell)}$ automatically has eigenvalue $\lambda \in [0, 1]$. -/
theorem mem_pointSpectrum_iff_of_isEnergyConserving {F : FeatureExtractor M μ ι}
    (hF : F.IsEnergyConserving) (ℓ : ℕ) (lam : ℝ) (η : Lp ℂ 2 (μ ℓ)) :
    (lam, η) ∈ F.pointSpectrum ℓ ↔ (F.A ℓ).adjoint (F.A ℓ η) = (lam : ℂ) • η ∧ ‖η‖ = 1 := by
  refine ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun ⟨hadj, hnorm⟩ ↦ ?_⟩
  have hsq := F.norm_A_sq_of_adjoint_A_eq ℓ hadj hnorm
  have hle := hF.norm_A_sq_le ℓ η; rw [hsq, hnorm, one_pow] at hle
  exact ⟨by rw [← hsq]; exact sq_nonneg _, hle, hadj, hnorm⟩
/-- **Appendix A, Equation (11)**:
If $(\lambda, \eta) \in E^{(\ell)}$ and $\langle \eta, \upsilon \rangle = 0$, then
$\langle A^{(\ell)} \eta, A^{(\ell)} \upsilon \rangle = 0$. -/
theorem inner_A_eq_zero_of_mem_pointSpectrum_of_inner_eq_zero (F : FeatureExtractor M μ ι) (ℓ : ℕ)
    {lam : ℝ} {η υ : Lp ℂ 2 (μ ℓ)} (h : (lam, η) ∈ F.pointSpectrum ℓ) (horth : ⟪η, υ⟫_ℂ = 0) :
    ⟪F.A ℓ η, F.A ℓ υ⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left (F.A ℓ) υ (F.A ℓ η),
    h.2.2.1, inner_smul_left, horth, mul_zero]
/-- **Appendix A, Equation (12), part 1**: Orthogonal decomposition and Pythagorean identity
$\|A^{(\ell)} g\|^2 = \|\langle \eta, g \rangle A^{(\ell)} \eta\|^2 +
\|A^{(\ell)}(g - \langle \eta, g \rangle \eta)\|^2$ for $(\lambda, \eta) \in E^{(\ell)}$. -/
theorem norm_A_sq_eq_add_of_mem_pointSpectrum (F : FeatureExtractor M μ ι) (ℓ : ℕ)
    {lam : ℝ} {η : Lp ℂ 2 (μ ℓ)} (h : (lam, η) ∈ F.pointSpectrum ℓ) (g : Lp ℂ 2 (μ ℓ)) :
    ‖F.A ℓ g‖ ^ 2 = ‖⟪η, g⟫_ℂ • F.A ℓ η‖ ^ 2 + ‖F.A ℓ (g - ⟪η, g⟫_ℂ • η)‖ ^ 2 := by
  have horth : ⟪η, g - ⟪η, g⟫_ℂ • η⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.2.2.2]; simp
  have hAorth : ⟪⟪η, g⟫_ℂ • F.A ℓ η, F.A ℓ (g - ⟪η, g⟫_ℂ • η)⟫_ℂ = 0 := by
    rw [inner_smul_left, F.inner_A_eq_zero_of_mem_pointSpectrum_of_inner_eq_zero ℓ h horth,
      mul_zero]
  have hdecomp : F.A ℓ g = ⟪η, g⟫_ℂ • F.A ℓ η + F.A ℓ (g - ⟪η, g⟫_ℂ • η) := by
    rw [← map_smul, ← map_add, add_sub_cancel]
  rw [hdecomp]; simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (⟪η, g⟫_ℂ • F.A ℓ η) (F.A ℓ (g - ⟪η, g⟫_ℂ • η)) hAorth
/-- **Appendix A, Equation (12), part 2**:
For every $(\lambda, \eta) \in E^{(\ell)}$ and $g \in \mathcal{H}^{(\ell)}$,
$|\langle g, \eta \rangle|^2 \cdot \lambda \le \|A^{(\ell)} g\|^2$. -/
theorem norm_A_sq_ge_norm_inner_sq_mul_of_mem_pointSpectrum (F : FeatureExtractor M μ ι) (ℓ : ℕ)
    {lam : ℝ} {η : Lp ℂ 2 (μ ℓ)} (h : (lam, η) ∈ F.pointSpectrum ℓ) (g : Lp ℂ 2 (μ ℓ)) :
    ‖⟪g, η⟫_ℂ‖ ^ 2 * lam ≤ ‖F.A ℓ g‖ ^ 2 := by
  rw [F.norm_A_sq_eq_add_of_mem_pointSpectrum ℓ h g, norm_smul, mul_pow,
    F.norm_A_sq_of_mem_pointSpectrum ℓ h, norm_inner_symm η g]
  linarith [sq_nonneg ‖F.A ℓ (g - ⟪η, g⟫_ℂ • η)‖]
/-! ### Section II.C: Constant $C^{(\ell)}$, Remark II.5, and Theorem II.4 -/
/-- The inner supremum $\sup_{(\lambda, \eta) \in E^{(\ell)}} |\langle g, \eta \rangle|^2 \lambda$
appearing in Eq. (6). -/
def pointSpectrumSup (F : FeatureExtractor M μ ι) (ℓ : ℕ) (g : Lp ℂ 2 (μ ℓ)) : ℝ :=
  sSup ((fun p : ℝ × Lp ℂ 2 (μ ℓ) ↦ ‖⟪g, p.2⟫_ℂ‖ ^ 2 * p.1) '' F.pointSpectrum ℓ)
theorem bddAbove_pointSpectrum_image (F : FeatureExtractor M μ ι) (ℓ : ℕ) (g : Lp ℂ 2 (μ ℓ)) :
    BddAbove ((fun p : ℝ × Lp ℂ 2 (μ ℓ) ↦ ‖⟪g, p.2⟫_ℂ‖ ^ 2 * p.1) '' F.pointSpectrum ℓ) := by
  refine ⟨‖F.A ℓ g‖ ^ 2, ?_⟩
  rintro _ ⟨⟨lam, η⟩, hp, rfl⟩; exact F.norm_A_sq_ge_norm_inner_sq_mul_of_mem_pointSpectrum ℓ hp g
theorem le_pointSpectrumSup_of_mem_pointSpectrum (F : FeatureExtractor M μ ι) (ℓ : ℕ)
    {lam : ℝ} {η : Lp ℂ 2 (μ ℓ)} (h : (lam, η) ∈ F.pointSpectrum ℓ) (g : Lp ℂ 2 (μ ℓ)) :
    ‖⟪g, η⟫_ℂ‖ ^ 2 * lam ≤ F.pointSpectrumSup ℓ g :=
  le_csSup (F.bddAbove_pointSpectrum_image ℓ g) ⟨(lam, η), h, rfl⟩
theorem pointSpectrumSup_nonneg (F : FeatureExtractor M μ ι) (ℓ : ℕ) (g : Lp ℂ 2 (μ ℓ)) :
    0 ≤ F.pointSpectrumSup ℓ g := by
  rw [pointSpectrumSup]; refine Real.sSup_nonneg ?_
  rintro _ ⟨⟨lam, η⟩, hp, rfl⟩; exact mul_nonneg (sq_nonneg _) hp.1
theorem pointSpectrumSup_le_norm_A_sq (F : FeatureExtractor M μ ι) (ℓ : ℕ) (g : Lp ℂ 2 (μ ℓ)) :
    F.pointSpectrumSup ℓ g ≤ ‖F.A ℓ g‖ ^ 2 := by
  rw [pointSpectrumSup]
  by_cases hne : (F.pointSpectrum ℓ).Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨⟨lam, η⟩, hp, rfl⟩; exact F.norm_A_sq_ge_norm_inner_sq_mul_of_mem_pointSpectrum ℓ hp g
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]; exact sq_nonneg _
/-- **Equation (6)**: The layer-$\ell$ spectral decay constant:
$C^{(\ell)} := 1$ if $\mathcal{R}^{(\ell)} = \{0\} \subseteq \mathcal{H}^{(\ell)}$ and else
$C^{(\ell)} := \inf_{g \in \mathcal{R}^{(\ell)} \setminus \{0\}}
\sup_{(\lambda, \eta) \in E^{(\ell)}} |\langle g / \|g\|, \eta \rangle|^2 \lambda$. -/
def decayConstant (F : FeatureExtractor M μ ι) (ℓ : ℕ) : ℝ :=
  if F.layerRange ℓ = {0} then 1
  else sInf (F.pointSpectrumSup ℓ '' F.normalizedLayerRange ℓ)
/-- The literal unit-sphere version of Eq. (6), taking $1$ if $\mathcal{R}^{(\ell)} = \{0\}$
and otherwise the infimum over $\{g \in \mathcal{R}^{(\ell)} : \|g\| = 1\}$. -/
def unitDecayConstant (F : FeatureExtractor M μ ι) (ℓ : ℕ) : ℝ :=
  if F.layerRange ℓ = {0} then 1
  else sInf (F.pointSpectrumSup ℓ '' F.unitLayerRange ℓ)
/-- When $\mathcal{R}^{(\ell)}$ is cone-invariant, `decayConstant` equals `unitDecayConstant`. -/
theorem decayConstant_eq_unitDecayConstant_of_coneInvariant (F : FeatureExtractor M μ ι) (ℓ : ℕ)
    (hcone : ∀ g ∈ F.layerRange ℓ, ∀ c : ℝ, 0 < c → (c : ℂ) • g ∈ F.layerRange ℓ) :
    F.decayConstant ℓ = F.unitDecayConstant ℓ := by
  by_cases hR : F.layerRange ℓ = {0}
  · simp [decayConstant, unitDecayConstant, hR]
  · simp [decayConstant, unitDecayConstant, hR,
      F.normalizedLayerRange_eq_unitLayerRange_of_coneInvariant ℓ hcone]
/-- **Remark II.5**: $C^{(\ell)} \ge 0$. -/
theorem decayConstant_nonneg (F : FeatureExtractor M μ ι) (ℓ : ℕ) : 0 ≤ F.decayConstant ℓ := by
  by_cases hR : F.layerRange ℓ = {0}
  · simp [decayConstant, hR]
  · simp only [decayConstant, hR, ↓reduceIte]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨u, _, rfl⟩; exact F.pointSpectrumSup_nonneg ℓ u
theorem unitDecayConstant_nonneg (F : FeatureExtractor M μ ι) (ℓ : ℕ) :
    0 ≤ F.unitDecayConstant ℓ := by
  by_cases hR : F.layerRange ℓ = {0}
  · simp [unitDecayConstant, hR]
  · simp only [unitDecayConstant, hR, ↓reduceIte]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨u, _, rfl⟩; exact F.pointSpectrumSup_nonneg ℓ u
/-- When $\mathcal{R}^{(\ell)} = \{0\}$, $C^{(\ell)} = 1$ (Theorem 2.4 & Corollary 2.6). -/
theorem decayConstant_eq_one_of_layerRange_eq_singleton_zero
    (F : FeatureExtractor M μ ι) (ℓ : ℕ) (hR : F.layerRange ℓ = {0}) :
    F.decayConstant ℓ = 1 := by
  rw [show F.decayConstant ℓ = if F.layerRange ℓ = {0} then 1 else
    sInf ((F.pointSpectrumSup ℓ) '' F.normalizedLayerRange ℓ) from rfl]
  simp [hR]
/-- When $E^{(\ell)} = \emptyset$ and $\mathcal{R}^{(\ell)} \ne \{0\}$, $C^{(\ell)} = 0$
(Section 2.3 & Appendix A). -/
theorem decayConstant_eq_zero_of_pointSpectrum_eq_empty
    (F : FeatureExtractor M μ ι) (ℓ : ℕ) (hE : F.pointSpectrum ℓ = ∅)
    (hR : F.layerRange ℓ ≠ {0}) : F.decayConstant ℓ = 0 := by
  have hsup : ∀ u, F.pointSpectrumSup ℓ u = 0 := fun u ↦ by simp [pointSpectrumSup, hE]
  simp only [decayConstant, hR, ↓reduceIte]
  by_cases hne : (F.normalizedLayerRange ℓ).Nonempty
  · rcases hne with ⟨u, hu⟩
    refine le_antisymm (le_trans (csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩) (by rw [hsup])) ?_
    · rintro _ ⟨v, _, rfl⟩; exact F.pointSpectrumSup_nonneg ℓ v
    · refine Real.sInf_nonneg ?_; rintro _ ⟨v, _, rfl⟩; exact F.pointSpectrumSup_nonneg ℓ v
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]
/-- When $\mathcal{R}^{(\ell)} = \emptyset$, $C^{(\ell)} = 0$. -/
theorem decayConstant_eq_zero_of_layerRange_eq_empty
    (F : FeatureExtractor M μ ι) (ℓ : ℕ) (hR : F.layerRange ℓ = ∅) :
    F.decayConstant ℓ = 0 := by
  simp [decayConstant, normalizedLayerRange_def, hR, Set.empty_ne_singleton]
/-- When $\mathcal{R}^{(\ell)} \setminus \{0\} = \emptyset$ and $\mathcal{R}^{(\ell)} \ne \{0\}$,
$C^{(\ell)} = 0$. -/
theorem decayConstant_eq_zero_of_layerRange_sdiff_zero_eq_empty
    (F : FeatureExtractor M μ ι) (ℓ : ℕ) (hR : F.layerRange ℓ \ {0} = ∅)
    (hR_ne : F.layerRange ℓ ≠ {0}) :
    F.decayConstant ℓ = 0 := by simp [decayConstant, normalizedLayerRange_def, hR, hR_ne]
/-- **Appendix A, core inequality**: $C^{(\ell)} \le \iota_\ell$ whenever
$\mathcal{R}^{(\ell)} \ne \{0\}$. -/
theorem decayConstant_le_iotaRatio (F : FeatureExtractor M μ ι) (ℓ : ℕ)
    (hR : F.layerRange ℓ ≠ {0}) :
    F.decayConstant ℓ ≤ F.iotaRatio ℓ := by
  simp only [decayConstant, hR, ↓reduceIte]
  rw [F.iotaRatio_eq_sInf_normalizedLayerRange ℓ]
  by_cases hne : (F.normalizedLayerRange ℓ).Nonempty
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩) (F.pointSpectrumSup_le_norm_A_sq ℓ u)
    rintro _ ⟨v, _, rfl⟩; exact F.pointSpectrumSup_nonneg ℓ v
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]
/-- **Remark II.5**: Under Assumption II.1, $C^{(\ell)} \le 1$. -/
theorem decayConstant_le_one {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (ℓ : ℕ) :
    F.decayConstant ℓ ≤ 1 := by
  by_cases hR : F.layerRange ℓ = {0}
  · simp [decayConstant, hR]
  · exact le_trans (F.decayConstant_le_iotaRatio ℓ hR) (F.iotaRatio_le_one hF ℓ)
/-- **Remark II.5**: Under Assumption II.1, $C^{(\ell)} \in [0, 1]$. -/
theorem decayConstant_mem_Icc {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (ℓ : ℕ) :
    F.decayConstant ℓ ∈ Set.Icc 0 1 := ⟨F.decayConstant_nonneg ℓ, F.decayConstant_le_one hF ℓ⟩
/-- **Theorem II.4**:
Under Assumption II.1, for every $f \in \mathcal{H}$ and $N \ge 1$,
$W_N(f) \le (\|f\|^2 - \|A^{(0)} f\|^2) \cdot \prod_{\ell=1}^{N-1} (1 - C^{(\ell)})$. -/
theorem layerEnergy_le_sub_norm_A_zero_mul_prod_one_sub_decayConstant
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) {N : ℕ} (hN : 1 ≤ N)
    (f : Lp ℂ 2 (μ 0)) : F.layerEnergy N f ≤
      (‖f‖ ^ 2 - ‖F.A 0 f‖ ^ 2) * ∏ ℓ ∈ Finset.Ico 1 N, (1 - F.decayConstant ℓ) := by
  by_cases hzero : ∃ ℓ ∈ Finset.Ico 1 N, F.layerRange ℓ = {0}
  · rcases hzero with ⟨ℓ, hℓ, hRℓ⟩
    have hℓ_le : ℓ ≤ N := (Finset.mem_Ico.mp hℓ).2.le
    have hp0 : ∀ p : Path ι ℓ, F.propagate p f = 0 := fun p ↦ by
      have hp_mem : F.propagate p f ∈ ({0} : Set (Lp ℂ 2 (μ ℓ))) :=
        hRℓ ▸ F.propagate_mem_layerRange p f
      exact Set.mem_singleton_iff.mp hp_mem
    have hWℓ : F.layerEnergy ℓ f = 0 := by simp [layerEnergy_def, hp0]
    have hWN_le : ∀ m, ℓ ≤ m → F.layerEnergy m f ≤ F.layerEnergy ℓ f := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ k _ ih => exact le_trans (F.layerEnergy_succ_le hF k f) ih
    have hWN : F.layerEnergy N f = 0 :=
      le_antisymm (hWℓ ▸ hWN_le N hℓ_le) (F.layerEnergy_nonneg N f)
    rw [hWN]
    exact mul_nonneg (sub_nonneg.mpr (hF.norm_A_sq_le 0 f))
      (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (F.decayConstant_le_one hF k))
  · have hne_R : ∀ k ∈ Finset.Ico 1 N, F.layerRange k ≠ {0} :=
      fun k hk hRk ↦ hzero ⟨k, hk, hRk⟩
    refine le_trans (F.layerEnergy_le_sub_norm_A_zero_mul_prod_one_sub_iotaRatio hF hN f) ?_
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hF.norm_A_sq_le 0 f))
    have hprod : ∀ M, 1 ≤ M → M ≤ N →
        ∏ ℓ ∈ Finset.Ico 1 M, (1 - F.iotaRatio ℓ) ≤
          ∏ ℓ ∈ Finset.Ico 1 M, (1 - F.decayConstant ℓ) := by
      intro M hM hMN
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hkN : k ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hk, Nat.lt_of_succ_le hMN⟩
        rw [Finset.prod_Ico_succ_top hk, Finset.prod_Ico_succ_top hk]
        exact mul_le_mul (ih (Nat.le_of_succ_le hMN))
          (by linarith [F.decayConstant_le_iotaRatio k (hne_R k hkN)])
          (sub_nonneg.mpr (F.iotaRatio_le_one hF k))
          (Finset.prod_nonneg fun ℓ _ ↦ sub_nonneg.mpr (F.decayConstant_le_one hF ℓ))
    exact hprod N hN le_rfl
/-- **Theorem II.4 (cone-invariant form)**: When $\mathcal{R}^{(\ell)}$ is cone-invariant for each
$1 \le \ell < N$, Theorem II.4 holds with the literal unit-sphere constant `unitDecayConstant`. -/
theorem layerEnergy_le_sub_norm_A_zero_mul_prod_one_sub_unitDecayConstant_of_coneInvariant
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) {N : ℕ} (hN : 1 ≤ N)
    (hcone : ∀ ℓ ∈ Finset.Ico 1 N, ∀ g ∈ F.layerRange ℓ,
      ∀ c : ℝ, 0 < c → (c : ℂ) • g ∈ F.layerRange ℓ) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy N f ≤
      (‖f‖ ^ 2 - ‖F.A 0 f‖ ^ 2) * ∏ ℓ ∈ Finset.Ico 1 N, (1 - F.unitDecayConstant ℓ) := by
  have hprod : ∏ ℓ ∈ Finset.Ico 1 N, (1 - F.decayConstant ℓ) =
      ∏ ℓ ∈ Finset.Ico 1 N, (1 - F.unitDecayConstant ℓ) :=
    Finset.prod_congr rfl fun ℓ hℓ ↦ by
      rw [F.decayConstant_eq_unitDecayConstant_of_coneInvariant ℓ (hcone ℓ hℓ)]
  rw [← hprod]; exact F.layerEnergy_le_sub_norm_A_zero_mul_prod_one_sub_decayConstant hF hN f
end FeatureExtractor
/-! ### Section II.C & Corollary II.6: Minimum Positive Measure and $L^1 \hookrightarrow L^2$ -/
/-- The minimum positive measure constant
$C_{\mathcal{M}} := \inf \{\mu(m) : m \in \mathfrak{M},\ 0 < \mu(m) < \infty\}$
(Section II.C, Corollary II.6, line 272). -/
def minPosMeasure {X : Type*} [MeasurableSpace X] (ν : Measure X) : ℝ :=
  sInf ((fun m : Set X ↦ (ν m).toReal) '' {m : Set X | MeasurableSet m ∧ 0 < ν m ∧ ν m < ∞})
theorem minPosMeasure_eq_sInf_of_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] : minPosMeasure ν =
      sInf ((fun m : Set X ↦ (ν m).toReal) '' {m : Set X | MeasurableSet m ∧ 0 < ν m}) := by
  unfold minPosMeasure; congr 1; ext x; simp [measure_lt_top]
theorem minPosMeasure_nonneg {X : Type*} [MeasurableSpace X] (ν : Measure X) :
    0 ≤ minPosMeasure ν := by
  rw [minPosMeasure]; refine Real.sInf_nonneg ?_; rintro _ ⟨m, _, rfl⟩; exact ENNReal.toReal_nonneg
theorem minPosMeasure_le_toReal {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {m : Set X} (hm : MeasurableSet m) (hpos : 0 < ν m) (hfin : ν m < ∞) :
    minPosMeasure ν ≤ (ν m).toReal :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ ENNReal.toReal_nonneg⟩ ⟨m, ⟨hm, hpos, hfin⟩, rfl⟩
theorem minPosMeasure_eq_of_forall_singleton {X : Type*} [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {ν : Measure X} {c : ℝ≥0∞} (hc0 : 0 < c) (hcfin : c < ∞)
    (hsing : ∀ x : X, ν {x} = c) : minPosMeasure ν = c.toReal := by
  have hmem : c.toReal ∈ (fun m : Set X ↦ (ν m).toReal) ''
      {m : Set X | MeasurableSet m ∧ 0 < ν m ∧ ν m < ∞} := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨{x₀}, ⟨MeasurableSet.singleton x₀, ?_, ?_⟩, ?_⟩ <;> simp [hsing x₀, hc0, hcfin]
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ ENNReal.toReal_nonneg⟩ hmem) ?_
  refine le_csInf ⟨c.toReal, hmem⟩ ?_
  rintro _ ⟨m, ⟨_, hpos, hfin⟩, rfl⟩
  obtain ⟨x, hx⟩ : m.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hpos
  have h1 : c ≤ ν m := by rw [← hsing x]; exact measure_mono (Set.singleton_subset_iff.mpr hx)
  exact (ENNReal.toReal_le_toReal hcfin.ne hfin.ne).mpr h1
/-- **Remark II.7, part 2** (line 292): For the counting measure on any nonempty measurable
space with discrete $\sigma$-algebra, $C_{\mathcal{M}} = 1$. -/
theorem minPosMeasure_count {X : Type*} [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] : minPosMeasure (Measure.count : Measure X) = 1 := by
  simpa using minPosMeasure_eq_of_forall_singleton zero_lt_one ENNReal.one_lt_top
    (Measure.count_singleton (α := X))
open scoped Pointwise in
/-- **Remark II.7, measure rescaling** (line 289): Scaling a measure by $0 < a < \infty$ scales
$C_{\mathcal{M}}$ by $a$, leaving the Corollary II.6 product $C_{\mathcal{M}} C_A$ invariant. -/
theorem minPosMeasure_smul {X : Type*} [MeasurableSpace X] (ν : Measure X) {a : ℝ≥0∞}
    (ha0 : 0 < a) (hafin : a < ∞) : minPosMeasure (a • ν) = a.toReal * minPosMeasure ν := by
  have hset : {m : Set X | MeasurableSet m ∧ 0 < (a • ν) m ∧ (a • ν) m < ∞} =
      {m : Set X | MeasurableSet m ∧ 0 < ν m ∧ ν m < ∞} := by
    ext m; simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul]
    exact and_congr_right fun _ ↦ and_congr
      ⟨fun h ↦ pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at h,
       fun h ↦ ENNReal.mul_pos ha0.ne' h.ne'⟩
      ⟨fun h ↦ lt_top_iff_ne_top.mpr fun htop ↦ by simp [htop, ha0.ne'] at h,
       fun h ↦ ENNReal.mul_lt_top hafin h⟩
  unfold minPosMeasure; rw [hset]
  have himg : (fun m : Set X ↦ ((a • ν) m).toReal) ''
        {m : Set X | MeasurableSet m ∧ 0 < ν m ∧ ν m < ∞} =
      a.toReal • ((fun m : Set X ↦ (ν m).toReal) ''
        {m : Set X | MeasurableSet m ∧ 0 < ν m ∧ ν m < ∞}) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨(ν m).toReal, ⟨m, hm, rfl⟩, h⟩,
      fun ⟨_, ⟨m, hm, rfl⟩, h⟩ ↦ ⟨m, hm, h⟩⟩
  rw [himg, Real.sInf_smul_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
private lemma integrable_norm_sq_Lp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (g : Lp ℂ 2 ν) : Integrable (fun x ↦ ‖g x‖ ^ 2) ν :=
  ((RCLike.reCLM (K := ℂ)).integrable_comp (L2.integrable_inner g g)).congr
    (Filter.Eventually.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))
private lemma norm_sq_Lp_eq_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (g : Lp ℂ 2 ν) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂ν := by
  have h := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) g g); rw [inner_self_eq_norm_sq] at h
  have hcomm := RCLike.reCLM (K := ℂ).integral_comp_comm (L2.integrable_inner g g)
  change (∫ x, RCLike.re ⟪g x, g x⟫_ℂ ∂ν) = RCLike.re (∫ x, ⟪g x, g x⟫_ℂ ∂ν) at hcomm
  rw [h, ← hcomm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))
private lemma re_inner_eq_norm_mul_re {z w : ℂ} (hre : 0 ≤ z.re) (him : z.im = 0) :
    RCLike.re ⟪z, w⟫_ℂ = ‖z‖ * w.re := by
  have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
  have hnorm : ‖z‖ = z.re := by
    rw [← hz, Complex.norm_real, Real.norm_of_nonneg hre, Complex.ofReal_re]
  change (⟪z, w⟫_ℂ).re = ‖z‖ * w.re; simp [RCLike.inner_apply, him, hnorm, mul_comm]
private lemma ae_norm_le_div_sqrt_minPosMeasure {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (hν : 0 < minPosMeasure ν) (g : Lp ℂ 2 ν) :
    ∀ᵐ x ∂ν, ‖g x‖ ≤ ‖g‖ / Real.sqrt (minPosMeasure ν) := by
  set h := (Lp.aestronglyMeasurable g).mk g
  have hgh : g =ᵐ[ν] h := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hmeas : Measurable fun x ↦ ‖h x‖ :=
    (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.norm.measurable
  set B := ‖g‖ / Real.sqrt (minPosMeasure ν)
  have hB0 : 0 ≤ B := div_nonneg (norm_nonneg g) (Real.sqrt_nonneg _)
  have hnull : ∀ t : ℝ, B < t → ν {x | t ≤ ‖h x‖} = 0 := by
    intro t ht; set S := {x | t ≤ ‖h x‖}
    have hS : MeasurableSet S := hmeas measurableSet_Ici
    by_contra hne
    have hpos : 0 < ν S := pos_iff_ne_zero.mpr hne
    have hfin : ν S < ∞ := measure_lt_top ν S
    have hint_h : Integrable (fun x ↦ ‖h x‖ ^ 2) ν :=
      (integrable_norm_sq_Lp g).congr (hgh.mono fun x hx ↦ by simp [hx])
    have hint_eq : ∫ x, ‖h x‖ ^ 2 ∂ν = ‖g‖ ^ 2 := by
      rw [norm_sq_Lp_eq_integral g]; exact integral_congr_ae (hgh.mono fun x hx ↦ by simp [hx])
    have hle1 : (ν S).toReal * t ^ 2 ≤ ∫ x in S, ‖h x‖ ^ 2 ∂ν := by
      rw [← smul_eq_mul, ← Measure.real_def, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const hfin.ne) hint_h.integrableOn hS
        fun x hx ↦ pow_le_pow_left₀ (le_trans hB0 ht.le) hx 2
    have hle2 : ∫ x in S, ‖h x‖ ^ 2 ∂ν ≤ ‖g‖ ^ 2 :=
      hint_eq ▸ setIntegral_le_integral hint_h (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hBsq : ‖g‖ ^ 2 = minPosMeasure ν * B ^ 2 := by
      dsimp [B]; rw [div_pow, Real.sq_sqrt hν.le, mul_div_cancel₀ _ hν.ne']
    have htsq : (ν S).toReal * t ^ 2 ≤ (ν S).toReal * B ^ 2 :=
      le_trans (le_trans hle1 hle2) (hBsq.symm ▸
        mul_le_mul_of_nonneg_right (minPosMeasure_le_toReal hS hpos hfin) (sq_nonneg B))
    have htleB : t ^ 2 ≤ B ^ 2 :=
      le_of_mul_le_mul_left htsq (ENNReal.toReal_pos hpos.ne' hfin.ne)
    exact not_lt_of_ge htleB (sq_lt_sq.mpr (by
      rw [abs_of_nonneg hB0, abs_of_pos (lt_of_le_of_lt hB0 ht)]; exact ht))
  have hae_n : ∀ᵐ x ∂ν, ∀ n : ℕ, ‖h x‖ < B + 1 / (n + 1 : ℝ) := by
    rw [ae_all_iff]; intro n
    have h0 := hnull (B + 1 / (n + 1 : ℝ))
      (lt_add_of_pos_right B (one_div_pos.mpr (Nat.cast_add_one_pos n)))
    rw [ae_iff]; convert h0 using 2; ext x; exact not_lt
  filter_upwards [hgh, hae_n] with x hx hlt
  rw [hx]; by_contra! hgt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt); linarith [hlt n]
/-- **Appendix B, Equation (13)**:
If $C_{\mathcal{M}} > 0$ on a finite measure space, then for every $g \in L^2(\nu)$,
$C_{\mathcal{M}} \|g\|_{L^2}^2 \le (\int \|g\| \,\mathrm{d}\nu)^2$. -/
theorem minPosMeasure_mul_norm_sq_le_integral_norm_sq {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (hν : 0 < minPosMeasure ν) (g : Lp ℂ 2 ν) :
    minPosMeasure ν * ‖g‖ ^ 2 ≤ (∫ x, ‖g x‖ ∂ν) ^ 2 := by
  by_cases hg0 : ‖g‖ = 0
  · rw [hg0, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    have hint1 : Integrable (fun x ↦ ‖g x‖) ν := ((Lp.memLp g).integrable one_le_two).norm
    have hle : ‖g‖ ^ 2 ≤ (‖g‖ / Real.sqrt (minPosMeasure ν)) * ∫ x, ‖g x‖ ∂ν := by
      rw [norm_sq_Lp_eq_integral g, ← integral_const_mul]
      refine integral_mono_ae (integrable_norm_sq_Lp g) (hint1.const_mul _) ?_
      filter_upwards [ae_norm_le_div_sqrt_minPosMeasure hν g] with x hx
      rw [sq]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hsqrt : 0 < Real.sqrt (minPosMeasure ν) := Real.sqrt_pos.mpr hν
    have hle2 : Real.sqrt (minPosMeasure ν) * ‖g‖ ≤ ∫ x, ‖g x‖ ∂ν := by
      have hmul := mul_le_mul_of_nonneg_left hle hsqrt.le
      have hrew : Real.sqrt (minPosMeasure ν) *
          ((‖g‖ / Real.sqrt (minPosMeasure ν)) * ∫ x, ‖g x‖ ∂ν) = ‖g‖ * ∫ x, ‖g x‖ ∂ν := by
        rw [← mul_assoc, mul_div_cancel₀ _ hsqrt.ne']
      rw [hrew, sq, ← mul_assoc, mul_comm (Real.sqrt _) ‖g‖, mul_assoc] at hmul
      exact le_of_mul_le_mul_left hmul hgpos
    calc minPosMeasure ν * ‖g‖ ^ 2 = (Real.sqrt (minPosMeasure ν) * ‖g‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hν.le]
      _ ≤ (∫ x, ‖g x‖ ∂ν) ^ 2 := pow_le_pow_left₀ (mul_nonneg hsqrt.le hgpos.le) hle2 2
namespace FeatureExtractor
variable {M : ℕ → Type u} [∀ ℓ, MeasurableSpace (M ℓ)] {μ : ∀ ℓ, Measure (M ℓ)}
variable {ι : ℕ → Type v} [∀ ℓ, Countable (ι ℓ)]
/-- **Remark II.7, part 1** (line 288): If $(\lambda, \eta) \in E^{(\ell)}$ satisfies
$\lambda^{1/2} \mathrm{Re}(\eta(x)) \ge C_A^{1/2}$ $\mu^{(\ell)}$-a.e. for some $C_A > 0$, then
$\mu^{(\ell)}(M^{(\ell)}) < \infty$ and $\mu^{(\ell)}(M^{(\ell)}) \le \lambda / C_A \le 1 / C_A$. -/
theorem measure_univ_lt_top_of_eigenfunction_lower_bound
    (F : FeatureExtractor M μ ι) (ℓ : ℕ) {lam C_A : ℝ} {η : Lp ℂ 2 (μ ℓ)}
    (hE : (lam, η) ∈ F.pointSpectrum ℓ) (hCA : 0 < C_A)
    (hη : ∀ᵐ x ∂(μ ℓ), C_A ^ (1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) * (η x).re) :
    (μ ℓ) Set.univ < ∞ ∧ ((μ ℓ) Set.univ).toReal * C_A ≤ lam ∧
      ((μ ℓ) Set.univ).toReal ≤ 1 / C_A := by
  have hCAsqrt : 0 < C_A ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hCA _
  have hae_sq : ∀ᵐ x ∂(μ ℓ), C_A ≤ lam * ‖η x‖ ^ 2 := by
    filter_upwards [hη] with x hx
    have h1 := pow_le_pow_left₀ hCAsqrt.le hx 2; rw [← Real.rpow_natCast, ← Real.rpow_mul hCA.le,
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hE.1] at h1; norm_num at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by simpa using Complex.abs_re_le_norm (η x))) hE.1)
  have hint : Integrable (fun x ↦ lam * ‖η x‖ ^ 2) (μ ℓ) :=
    (integrable_norm_sq_Lp η).const_mul lam
  have hfin : (μ ℓ) Set.univ < ∞ := by
    have hlt : ∫⁻ _ : M ℓ, ENNReal.ofReal C_A ∂(μ ℓ) < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.2
      filter_upwards [hae_sq] with x hx
      rw [Real.eNorm_eq_ofReal (le_trans hCA.le hx)]; exact ENNReal.ofReal_le_ofReal hx
    rw [lintegral_const] at hlt
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCA).ne'] at hlt; exact lt_irrefl ∞ hlt
  have : IsFiniteMeasure (μ ℓ) := ⟨hfin⟩
  have hle_lam : ((μ ℓ) Set.univ).toReal * C_A ≤ lam := by
    have hc : ∫ _ : M ℓ, C_A ∂(μ ℓ) = ((μ ℓ) Set.univ).toReal * C_A := by
      rw [integral_const, Measure.real_def, smul_eq_mul]
    have h2 : ∫ x, lam * ‖η x‖ ^ 2 ∂(μ ℓ) = lam := by
      rw [integral_const_mul, ← norm_sq_Lp_eq_integral η, hE.2.2.2, one_pow, mul_one]
    rw [← hc, ← h2]; exact integral_mono_ae (integrable_const C_A) hint hae_sq
  exact ⟨hfin, hle_lam, (le_div_iff₀ hCA).mpr (le_trans hle_lam hE.2.1)⟩
/-- **Appendix B, inner product lower bound**: Under the hypotheses of Corollary II.6, for any
$g \in L^2(\mu^{(\ell)})$ that is $\mu^{(\ell)}$-a.e. nonnegative real,
$C_{\mathcal{M}^{(\ell)}} C_{A^{(\ell)}} \|g\|^2 \le |\langle g, \eta \rangle|^2 \lambda$. -/
theorem minPosMeasure_mul_norm_sq_le_norm_inner_sq_mul
    (F : FeatureExtractor M μ ι) (ℓ : ℕ) {lam C_A : ℝ} {η : Lp ℂ 2 (μ ℓ)}
    (hCM : 0 < minPosMeasure (μ ℓ)) (hE : (lam, η) ∈ F.pointSpectrum ℓ) (hCA : 0 < C_A)
    (hη : ∀ᵐ x ∂(μ ℓ), C_A ^ (1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) * (η x).re)
    {g : Lp ℂ 2 (μ ℓ)} (hg : ∀ᵐ x ∂(μ ℓ), 0 ≤ (g x).re ∧ (g x).im = 0) :
    minPosMeasure (μ ℓ) * C_A * ‖g‖ ^ 2 ≤ ‖⟪g, η⟫_ℂ‖ ^ 2 * lam := by
  have huniv := F.measure_univ_lt_top_of_eigenfunction_lower_bound ℓ hE hCA hη
  have : IsFiniteMeasure (μ ℓ) := ⟨huniv.1⟩
  have hre_eq : (⟪g, η⟫_ℂ).re = ∫ x, ‖g x‖ * (η x).re ∂(μ ℓ) := by
    have h := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) g η)
    have hcomm := RCLike.reCLM (K := ℂ).integral_comp_comm (L2.integrable_inner g η)
    change (∫ x, RCLike.re ⟪g x, η x⟫_ℂ ∂(μ ℓ)) = RCLike.re (∫ x, ⟪g x, η x⟫_ℂ ∂(μ ℓ)) at hcomm
    change (⟪g, η⟫_ℂ).re = RCLike.re (∫ x, ⟪g x, η x⟫_ℂ ∂(μ ℓ)) at h
    rw [h, ← hcomm]; refine integral_congr_ae ?_
    filter_upwards [hg] with x ⟨hre, him⟩; exact re_inner_eq_norm_mul_re hre him
  have hint_g : Integrable (fun x ↦ ‖g x‖) (μ ℓ) := ((Lp.memLp g).integrable one_le_two).norm
  have hint_rhs : Integrable (fun x ↦ ‖g x‖ * (lam ^ (1 / 2 : ℝ) * (η x).re)) (μ ℓ) := by
    have hint_inner := (RCLike.reCLM (K := ℂ)).integrable_comp (L2.integrable_inner g η)
    have hint_prod : Integrable (fun x ↦ ‖g x‖ * (η x).re) (μ ℓ) :=
      hint_inner.congr (hg.mono fun x ⟨hre, him⟩ ↦ re_inner_eq_norm_mul_re hre him)
    simpa [mul_left_comm] using hint_prod.const_mul (lam ^ (1 / 2 : ℝ))
  have hlam_re : C_A ^ (1 / 2 : ℝ) * ∫ x, ‖g x‖ ∂(μ ℓ) ≤ lam ^ (1 / 2 : ℝ) * (⟪g, η⟫_ℂ).re := by
    rw [hre_eq, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae (hint_g.const_mul _) (by simpa [mul_left_comm] using hint_rhs) ?_
    filter_upwards [hη] with x hx
    rw [mul_comm (C_A ^ (1 / 2 : ℝ)), mul_left_comm (lam ^ (1 / 2 : ℝ))]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hnonneg : 0 ≤ C_A ^ (1 / 2 : ℝ) * ∫ x, ‖g x‖ ∂(μ ℓ) :=
    mul_nonneg (Real.rpow_nonneg hCA.le _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hsq1 : C_A * (∫ x, ‖g x‖ ∂(μ ℓ)) ^ 2 ≤ ‖⟪g, η⟫_ℂ‖ ^ 2 * lam := by
    have hle_norm : lam ^ (1 / 2 : ℝ) * (⟪g, η⟫_ℂ).re ≤ lam ^ (1 / 2 : ℝ) * ‖⟪g, η⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Real.rpow_nonneg hE.1 _)
    have hpow := pow_le_pow_left₀ hnonneg (le_trans hlam_re hle_norm) 2
    have hCA_sq : (C_A ^ (1 / 2 : ℝ)) ^ 2 = C_A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hCA.le]; norm_num
    have hlam_sq : (lam ^ (1 / 2 : ℝ)) ^ 2 = lam := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hE.1]; norm_num
    rw [mul_pow, mul_pow, hCA_sq, hlam_sq] at hpow; linarith
  nlinarith [minPosMeasure_mul_norm_sq_le_integral_norm_sq hCM g]
private lemma minPosMeasure_mul_le_one
    (F : FeatureExtractor M μ ι) (ℓ : ℕ) {lam C_A : ℝ} {η : Lp ℂ 2 (μ ℓ)}
    (hCM : 0 < minPosMeasure (μ ℓ)) (hE : (lam, η) ∈ F.pointSpectrum ℓ) (hCA : 0 < C_A)
    (hη : ∀ᵐ x ∂(μ ℓ), C_A ^ (1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) * (η x).re) :
    minPosMeasure (μ ℓ) * C_A ≤ 1 := by
  have huniv := F.measure_univ_lt_top_of_eigenfunction_lower_bound ℓ hE hCA hη
  have hpos : 0 < (μ ℓ) Set.univ := by
    by_contra h0
    have he : (μ ℓ) Set.univ = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    have hmin0 : minPosMeasure (μ ℓ) = 0 := by
      unfold minPosMeasure; convert Real.sInf_empty; ext x
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro m ⟨⟨_, hmpos, _⟩, _⟩
      exact hmpos.ne' (nonpos_iff_eq_zero.mp (he ▸ measure_mono (Set.subset_univ m)))
    exact hCM.ne' hmin0
  have hCM_le := minPosMeasure_le_toReal MeasurableSet.univ hpos huniv.1
  exact le_trans (mul_le_mul_of_nonneg_right hCM_le hCA.le) (le_trans huniv.2.1 hE.2.1)
/-- **Corollary II.6, part 1**:
Under the hypotheses of Corollary II.6 at layer $\ell + 1$ with
$\mathcal{R}^{(\ell + 1)} \ne \emptyset$,
$C^{(\ell + 1)} = 1$ if $\mathcal{R}^{(\ell + 1)} = \{0\}$ and otherwise
$C^{(\ell + 1)} \ge C_{\mathcal{M}^{(\ell + 1)}} C_{A^{(\ell + 1)}} > 0$
(so $C^{(\ell + 1)} \ge C_{\mathcal{M}^{(\ell + 1)}} C_{A^{(\ell + 1)}} > 0$ whenever
$\mathcal{R}^{(\ell + 1)} \ne \emptyset$). -/
theorem decayConstant_ge_minPosMeasure_mul
    (F : FeatureExtractor M μ ι) (ℓ : ℕ) {lam C_A : ℝ} {η : Lp ℂ 2 (μ (ℓ + 1))}
    (hCM : 0 < minPosMeasure (μ (ℓ + 1))) (hσ : ∀ h : Lp ℂ 2 (μ (ℓ + 1)),
      ∀ᵐ x ∂(μ (ℓ + 1)), 0 ≤ (F.σ ℓ h x).re ∧ (F.σ ℓ h x).im = 0)
    (hE : (lam, η) ∈ F.pointSpectrum (ℓ + 1)) (hCA : 0 < C_A)
    (hη : ∀ᵐ x ∂(μ (ℓ + 1)), C_A ^ (1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) * (η x).re)
    (hne : (F.layerRange (ℓ + 1)).Nonempty) :
    minPosMeasure (μ (ℓ + 1)) * C_A ≤ F.decayConstant (ℓ + 1) := by
  by_cases hR : F.layerRange (ℓ + 1) = {0}
  · rw [F.decayConstant_eq_one_of_layerRange_eq_singleton_zero (ℓ + 1) hR]
    exact F.minPosMeasure_mul_le_one (ℓ + 1) hCM hE hCA hη
  · have hne_sdiff : (F.layerRange (ℓ + 1) \ {0}).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
      rcases hne with ⟨g0, hg0⟩
      exact hR (le_antisymm h_empty (Set.singleton_subset_iff.mpr (h_empty hg0 ▸ hg0)))
    simp only [decayConstant, hR, ↓reduceIte]
    refine le_csInf ((hne_sdiff.image _).image _) ?_
    rintro _ ⟨u, ⟨g, ⟨hg, hg0⟩, rfl⟩, rfl⟩
    have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr (Set.mem_singleton_iff.not.mp hg0)
    have hg_ae : ∀ᵐ x ∂(μ (ℓ + 1)), 0 ≤ (g x).re ∧ (g x).im = 0 := by
      rcases (F.mem_layerRange_iff (ℓ + 1) g).mp hg with ⟨_ | ⟨q, i⟩, f, rfl⟩
      exact hσ (F.L ℓ i (F.propagate q f))
    have hu_ae : ∀ᵐ x ∂(μ (ℓ + 1)),
        0 ≤ (((‖g‖⁻¹ : ℂ) • g) x).re ∧ (((‖g‖⁻¹ : ℂ) • g) x).im = 0 := by
      filter_upwards [Lp.coeFn_smul (‖g‖⁻¹ : ℂ) g, hg_ae] with x hsmul ⟨hre, him⟩
      rw [hsmul, Pi.smul_apply]; simp [him, mul_nonneg (inv_nonneg.mpr hgnorm.le) hre]
    have hunorm : ‖(‖g‖⁻¹ : ℂ) • g‖ = 1 :=
      F.norm_eq_one_of_mem_normalizedLayerRange (ℓ + 1) ⟨g, ⟨hg, hg0⟩, rfl⟩
    have hlow := F.minPosMeasure_mul_norm_sq_le_norm_inner_sq_mul (ℓ + 1) hCM hE hCA hη hu_ae
    rw [hunorm, one_pow, mul_one] at hlow
    exact le_trans hlow (F.le_pointSpectrumSup_of_mem_pointSpectrum (ℓ + 1) hE _)
/-- **Corollary II.6, part 2**:
Under Assumption II.1 and the hypotheses of Corollary II.6 on layers $\ell = 1, \ldots, N - 1$,
$W_N(f) \le (\|f\|^2 - \|A^{(0)} f\|^2) \cdot \prod_{\ell=1}^{N-1}
(1 - C_{\mathcal{M}^{(\ell)}} C_{A^{(\ell)}})$. -/
theorem layerEnergy_le_of_discrete_measure_assumptions
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) {N : ℕ} (hN : 1 ≤ N) (C_A : ℕ → ℝ)
    (hCM : ∀ ℓ ∈ Finset.Ico 1 N, 0 < minPosMeasure (μ ℓ))
    (hσ : ∀ k : ℕ, k + 1 < N → ∀ h : Lp ℂ 2 (μ (k + 1)),
      ∀ᵐ x ∂(μ (k + 1)), 0 ≤ (F.σ k h x).re ∧ (F.σ k h x).im = 0)
    (hCA : ∀ ℓ ∈ Finset.Ico 1 N, 0 < C_A ℓ)
    (hE : ∀ ℓ ∈ Finset.Ico 1 N, ∃ lam η, (lam, η) ∈ F.pointSpectrum ℓ ∧
      ∀ᵐ x ∂(μ ℓ), (C_A ℓ) ^ (1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) * (η x).re)
    (f : Lp ℂ 2 (μ 0)) : F.layerEnergy N f ≤ (‖f‖ ^ 2 - ‖F.A 0 f‖ ^ 2) *
      ∏ ℓ ∈ Finset.Ico 1 N, (1 - minPosMeasure (μ ℓ) * C_A ℓ) := by
  have hfactor_nonneg : ∀ ℓ ∈ Finset.Ico 1 N, 0 ≤ 1 - minPosMeasure (μ ℓ) * C_A ℓ := by
    intro ℓ hℓ; rcases hE ℓ hℓ with ⟨lam, η, hEℓ, hηℓ⟩
    linarith [F.minPosMeasure_mul_le_one ℓ (hCM ℓ hℓ) hEℓ (hCA ℓ hℓ) hηℓ]
  have hstep : ∀ k, 1 ≤ k → k ≤ N → F.layerEnergy k f ≤
      F.layerEnergy 1 f * ∏ ℓ ∈ Finset.Ico 1 k, (1 - minPosMeasure (μ ℓ) * C_A ℓ) := by
    intro k hk1 hkN
    induction k, hk1 using Nat.le_induction with
    | base => simp
    | succ m hm1 ih =>
      have hmN : m ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hm1, Nat.lt_of_succ_le hkN⟩
      rw [Finset.prod_Ico_succ_top hm1, ← mul_assoc]
      have hrec : F.layerEnergy (m + 1) f ≤
          F.layerEnergy m f * (1 - minPosMeasure (μ m) * C_A m) := by
        by_cases hne : (F.layerRange m \ {0}).Nonempty
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
          rcases hE (j + 1) hmN with ⟨lam, η, hEm, hηm⟩
          have hR_ne : F.layerRange (j + 1) ≠ {0} := by
            rcases hne with ⟨g, hg, hg0⟩
            intro heq; rw [heq] at hg; exact hg0 hg
          have hC := F.decayConstant_ge_minPosMeasure_mul j (hCM (j + 1) hmN)
            (hσ j (Finset.mem_Ico.mp hmN).2) hEm (hCA (j + 1) hmN) hηm
            (hne.mono Set.sdiff_subset)
          have hiota := le_trans hC (F.decayConstant_le_iotaRatio (j + 1) hR_ne)
          refine le_trans (F.layerEnergy_succ_le_one_sub_iotaRatio_mul hF (j + 1) f) ?_
          exact mul_le_mul_of_nonneg_left (by linarith) (F.layerEnergy_nonneg (j + 1) f)
        · have hWm : F.layerEnergy m f = 0 := by
            have hp0 : ∀ p : Path ι m, F.propagate p f = 0 := fun p ↦ by
              by_contra hp; exact hne ⟨F.propagate p f, F.propagate_mem_layerRange p f, hp⟩
            simp [layerEnergy_def, hp0]
          have hWm1 : F.layerEnergy (m + 1) f = 0 :=
            le_antisymm (hWm ▸ F.layerEnergy_succ_le hF m f) (F.layerEnergy_nonneg (m + 1) f)
          simp [hWm, hWm1]
      exact le_trans hrec (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hkN))
        (hfactor_nonneg m hmN))
  exact le_trans (hstep N hN le_rfl)
    (mul_le_mul_of_nonneg_right (F.layerEnergy_one_le hF f) (Finset.prod_nonneg hfactor_nonneg))
/-! ### Remark III.3: Exponential Energy Decay over Finite Groups (Nonabelian or Abelian) -/
/-- The normalized constant function $\eta \equiv \mu_G(G)^{-1/2} \mathds{1}_G \in L^2(G, \mu_G)$
of Remark II.7 and Remark III.3 (lines 293, 350). -/
def constEigenfunction {G : Type u} [MeasurableSpace G] (μG : Measure G) [IsFiniteMeasure μG] :
    Lp ℂ 2 μG :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μG Set.univ)
    ((((μG Set.univ).toReal)⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ)
theorem norm_constEigenfunction {G : Type u} [MeasurableSpace G] (μG : Measure G)
    [IsFiniteMeasure μG] (hpos : 0 < μG Set.univ) : ‖constEigenfunction μG‖ = 1 := by
  have htoReal : 0 < (μG Set.univ).toReal :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top μG Set.univ)
  rw [constEigenfunction, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr htoReal.le) _)]
  rw [Measure.real_def, Real.inv_rpow htoReal.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos htoReal _).ne']
/-- **Remark III.3** (Section III.B):
For a feature extractor over a finite group/set $G$ with uniform finite positive measure $\mu_G$
where $(1, \mu_G(G)^{-1/2} \mathds{1}_G) \in E^{(\ell)}$ and $\sigma^{(\ell)} \ge 0$ a.e.,
$W_N(f) \le (1 - 1 / \#G)^{N-1} \cdot (\|f\|^2 - \|A^{(0)} f\|^2)$. -/
theorem layerEnergy_le_one_sub_inv_card_pow_of_constant_eigenfunction
    {G : Type u} [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {μG : Measure G} [IsFiniteMeasure μG] (hunif : ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ x : G, μG {x} = c)
    {F : FeatureExtractor (fun _ ↦ G) (fun _ ↦ μG) ι} (hF : F.IsEnergyConserving)
    (hσ : ∀ ℓ : ℕ, ∀ h : Lp ℂ 2 μG, ∀ᵐ x ∂μG, 0 ≤ (F.σ ℓ h x).re ∧ (F.σ ℓ h x).im = 0)
    (hE : ∀ ℓ : ℕ, (1, constEigenfunction μG) ∈ F.pointSpectrum (ℓ + 1))
    {N : ℕ} (hN : 1 ≤ N) (f : Lp ℂ 2 μG) : F.layerEnergy N f ≤
      (1 - 1 / (Fintype.card G : ℝ)) ^ (N - 1) * (‖f‖ ^ 2 - ‖F.A 0 f‖ ^ 2) := by
  rcases hunif with ⟨c, hc0, hcfin, hsing⟩
  have huniv_eq : μG Set.univ = (Fintype.card G : ℝ≥0∞) * c := by
    have huniv_set : (Set.univ : Set G) = ⋃ x ∈ (Finset.univ : Finset G), ({x} : Set G) := by
      ext x; simp
    rw [huniv_set, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ MeasurableSet.singleton x)]; simp [hsing]
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hc_toReal : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hcfin.ne
  have huniv_toReal : (μG Set.univ).toReal = (Fintype.card G : ℝ) * c.toReal := by
    rw [huniv_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hmin_eq : minPosMeasure μG = c.toReal :=
    minPosMeasure_eq_of_forall_singleton hc0 hcfin hsing
  set C_A : ℝ := ((μG Set.univ).toReal)⁻¹
  have hCA_pos : 0 < C_A := inv_pos.mpr (by rw [huniv_toReal]; positivity)
  have hη_bound : ∀ᵐ x ∂μG, C_A ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) *
      (constEigenfunction μG x).re := by
    have hcoe : (constEigenfunction μG : G → ℂ) =ᵐ[μG]
        Set.indicator Set.univ (fun _ ↦ ((C_A ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [hcoe] with x hx
    rw [hx, Set.indicator_univ, Real.one_rpow, one_mul, Complex.ofReal_re]
  have hcor := F.layerEnergy_le_of_discrete_measure_assumptions hF hN (fun _ ↦ C_A)
    (fun _ _ ↦ by rw [hmin_eq]; exact hc_toReal) (fun k _ ↦ hσ k) (fun _ _ ↦ hCA_pos)
    (fun ℓ hℓ ↦ ⟨1, constEigenfunction μG, by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hℓ).1; exact hE k, hη_bound⟩) f
  have hprod_eq : minPosMeasure μG * C_A = 1 / (Fintype.card G : ℝ) := by
    dsimp [C_A]; rw [hmin_eq, huniv_toReal, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ hc_toReal.ne', one_mul, one_div]
  rw [hprod_eq, Finset.prod_const, Nat.card_Ico, mul_comm] at hcor; exact hcor
/-- **Remark III.3, nonabelian finite group eigenfunction computation** (line 350):
On any finite (not necessarily abelian) group $G$ with Haar measure $\mu_G$ and filter
$\chi : G \to \mathbb{C}$ satisfying $\|\int_G \chi\,\mathrm{d}\mu_G\| = 1$, the convolution
operator $\mathcal{C}_\chi$ satisfies $\mathcal{C}_\chi^* \mathcal{C}_\chi \eta = \eta$ for the
normalized constant function $\eta = \mu_G(G)^{-1/2} \mathds{1}_G$. -/
theorem finiteGroup_conv_adjoint_conv_constEigenfunction
    {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure] [IsFiniteMeasure μG] [μG.InnerRegularCompactLTTop]
    {χ : G → ℂ} (hχ : Integrable χ μG) (hχ_int : ‖∫ y, χ y ∂μG‖ = 1) :
    let Cχ := MeasureTheory.Lp.convolutionL μG 2 (by norm_num) (hχ.toL1 χ)
    Cχ.adjoint (Cχ (constEigenfunction μG)) = (1 : ℂ) • constEigenfunction μG := by
  intro Cχ
  have htr (y : G) :
      MeasureTheory.Lp.leftTranslation μG 2 ℂ y (constEigenfunction μG) =
        constEigenfunction μG := by
    apply Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_leftTranslation (𝕜 := ℂ) y (constEigenfunction μG),
      (measurePreserving_mul_left μG y⁻¹).quasiMeasurePreserving.ae
        (indicatorConstLp_coeFn : (constEigenfunction μG : G → ℂ) =ᵐ[μG] _),
      (indicatorConstLp_coeFn : (constEigenfunction μG : G → ℂ) =ᵐ[μG] _)] with x h1 h2 h3
    rw [h1]; dsimp only [constEigenfunction]; rw [h2, h3]; simp
  have hCχ_η : Cχ (constEigenfunction μG) = (∫ y, χ y ∂μG) • constEigenfunction μG := by
    change MeasureTheory.Lp.convolutionL μG 2 (by norm_num) (hχ.toL1 χ)
      (constEigenfunction μG) = _
    rw [MeasureTheory.Lp.convolutionL_toL1 hχ (constEigenfunction μG)]
    simp_rw [htr]
    exact integral_smul_const (f := χ) (constEigenfunction μG)
  have hAdj_η : Cχ.adjoint (constEigenfunction μG) =
      star (∫ y, χ y ∂μG) • constEigenfunction μG := by
    refine ext_inner_right ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪constEigenfunction μG,
      MeasureTheory.Lp.convolutionL μG 2 (by norm_num) (hχ.toL1 χ) u⟫_ℂ = _
    rw [MeasureTheory.Lp.convolutionL_toL1 hχ u]
    have hint_tr := MeasureTheory.Lp.integrable_smul_leftTranslation (by norm_num) hχ u
    have hcomm := ((innerSL ℂ (constEigenfunction μG)).integral_comp_comm hint_tr).symm
    change ⟪constEigenfunction μG, ∫ y, χ y •
      MeasureTheory.Lp.leftTranslation μG 2 ℂ y u ∂μG⟫_ℂ = _ at hcomm
    rw [hcomm]
    have hinner_tr (y : G) :
        ⟪constEigenfunction μG, MeasureTheory.Lp.leftTranslation μG 2 ℂ y u⟫_ℂ =
          ⟪constEigenfunction μG, u⟫_ℂ := by
      have h1 := (MeasureTheory.Lp.leftTranslation μG 2 ℂ y).inner_map_map
        (constEigenfunction μG) u
      rw [htr y] at h1; exact h1
    have heq : (∫ y, (innerSL ℂ (constEigenfunction μG))
          (χ y • MeasureTheory.Lp.leftTranslation μG 2 ℂ y u) ∂μG) =
        (∫ y, χ y ∂μG) * ⟪constEigenfunction μG, u⟫_ℂ := by
      calc (∫ y, (innerSL ℂ (constEigenfunction μG))
              (χ y • MeasureTheory.Lp.leftTranslation μG 2 ℂ y u) ∂μG)
          = ∫ y, χ y * ⟪constEigenfunction μG, u⟫_ℂ ∂μG := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            change ⟪constEigenfunction μG,
              χ y • MeasureTheory.Lp.leftTranslation μG 2 ℂ y u⟫_ℂ = _
            rw [inner_smul_right, hinner_tr y]
        _ = (∫ y, χ y ∂μG) * ⟪constEigenfunction μG, u⟫_ℂ := integral_mul_const _ _
    rw [heq, inner_smul_left, RCLike.star_def, starRingEnd_self_apply]
  rw [hCχ_η, map_smul, hAdj_η, smul_smul, RCLike.star_def, Complex.mul_conj',
    hχ_int, Complex.ofReal_one, one_pow]
/-- **Remark III.3, nonabelian finite group scattering CNN** (lines 348–355):
For any energy-conserving feature extractor over a finite (possibly nonabelian) group $G$ with
Haar measure $\mu_G$, nonnegative a.e. nonlinearities $\sigma^{(\ell)}$, and convolution output
operator $A^{(\ell)} = \mathcal{C}_\chi$ with $\|\int_G \chi\,\mathrm{d}\mu_G\| = 1$,
$W_N(f) \le (1 - 1 / \#G)^{N-1} \cdot (\|f\|^2 - \|\mathcal{C}_\chi f\|^2)$. -/
theorem layerEnergy_le_one_sub_inv_card_pow_of_finite_group_conv
    {G : Type u} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {μG : Measure G} [μG.IsHaarMeasure] [IsFiniteMeasure μG]
    {χ : G → ℂ} (hχ : Integrable χ μG) (hχ_int : ‖∫ y, χ y ∂μG‖ = 1)
    {F : FeatureExtractor (fun _ ↦ G) (fun _ ↦ μG) ι} (hF : F.IsEnergyConserving)
    (hA : ∀ ℓ : ℕ, F.A ℓ = MeasureTheory.Lp.convolutionL μG 2 (by norm_num) (hχ.toL1 χ))
    (hσ : ∀ ℓ : ℕ, ∀ h : Lp ℂ 2 μG, ∀ᵐ x ∂μG, 0 ≤ (F.σ ℓ h x).re ∧ (F.σ ℓ h x).im = 0)
    {N : ℕ} (hN : 1 ≤ N) (f : Lp ℂ 2 μG) :
    F.layerEnergy N f ≤ (1 - 1 / (Fintype.card G : ℝ)) ^ (N - 1) *
      (‖f‖ ^ 2 - ‖MeasureTheory.Lp.convolutionL μG 2 (by norm_num) (hχ.toL1 χ) f‖ ^ 2) := by
  have hunif : ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ x : G, μG {x} = c := by
    refine ⟨μG {1}, (isOpen_discrete {1}).measure_pos μG (Set.singleton_nonempty 1),
      measure_lt_top μG {1}, fun x ↦ ?_⟩
    have hpre : ({1} : Set G) = (fun y ↦ x * y) ⁻¹' {x} := by ext y; simp
    rw [hpre, measure_preimage_mul]
  have hpos_univ : 0 < μG Set.univ :=
    (isOpen_discrete {1}).measure_pos μG (Set.singleton_nonempty 1) |>.trans_le
      (measure_mono (Set.subset_univ _))
  have hE : ∀ ℓ : ℕ, (1, constEigenfunction μG) ∈ F.pointSpectrum (ℓ + 1) := fun ℓ ↦ by
    refine ⟨zero_le_one, le_rfl, ?_, norm_constEigenfunction μG hpos_univ⟩
    rw [hA (ℓ + 1)]
    exact finiteGroup_conv_adjoint_conv_constEigenfunction μG hχ hχ_int
  simpa [hA 0] using F.layerEnergy_le_one_sub_inv_card_pow_of_constant_eigenfunction
    hunif hF hσ hE hN f
end FeatureExtractor
/-! ### Compiling Counterexample on $\mathbb{C}^2$ when $\mathcal{R}^{(1)}$ is not Cone-Invariant -/
namespace ConeInvarianceCounterexample
/-- The 2-dimensional complex Hilbert space
$\mathbb{C}^2 = L^2(\mathrm{Fin}\ 2, \mu_{\mathrm{count}})$. -/
abbrev H2 : Type := Lp ℂ 2 (Measure.count : Measure (Fin 2))
/-- First standard basis vector $e_0 = \mathds{1}_{\{0\}} \in \mathbb{C}^2$. -/
def e0 : H2 := indicatorConstLp 2 (MeasurableSet.singleton (0 : Fin 2)) (by simp) (1 : ℂ)
/-- Second standard basis vector $e_1 = \mathds{1}_{\{1\}} \in \mathbb{C}^2$. -/
def e1 : H2 := indicatorConstLp 2 (MeasurableSet.singleton (1 : Fin 2)) (by simp) (1 : ℂ)
@[simp] theorem norm_e0 : ‖e0‖ = 1 := by
  rw [e0, norm_indicatorConstLp (by norm_num) (by norm_num)]; simp
@[simp] theorem norm_e1 : ‖e1‖ = 1 := by
  rw [e1, norm_indicatorConstLp (by norm_num) (by norm_num)]; simp
@[simp] theorem inner_e0_e1 : ⟪e0, e1⟫_ℂ = 0 := by
  rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
  have h0 : (e0 : Fin 2 → ℂ) =ᵐ[Measure.count] Set.indicator {0} (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have h1 : (e1 : Fin 2 → ℂ) =ᵐ[Measure.count] Set.indicator {1} (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h0, h1] with x hx0 hx1
  rw [hx0, hx1]; by_cases hx : x = 0 <;> simp [hx]
@[simp] theorem inner_e1_e0 : ⟪e1, e0⟫_ℂ = 0 := by rw [← inner_conj_symm, inner_e0_e1, map_zero]
theorem inner_e0_self : ⟪e0, e0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_e0]; simp
theorem inner_e1_self : ⟪e1, e1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_e1]; simp
/-- Orthogonal projection onto $\mathbb{C} e_0$. -/
@[expose] def proj0 : H2 →L[ℂ] H2 := (innerSL ℂ e0).smulRight e0
/-- Orthogonal projection onto $\mathbb{C} e_1$. -/
@[expose] def proj1 : H2 →L[ℂ] H2 := (innerSL ℂ e1).smulRight e1
@[simp] theorem proj0_apply (h : H2) : proj0 h = ⟪e0, h⟫_ℂ • e0 := rfl
@[simp] theorem proj1_apply (h : H2) : proj1 h = ⟪e1, h⟫_ℂ • e1 := rfl
theorem norm_linComb_sq (a b : ℝ) : ‖(a : ℂ) • e0 + (b : ℂ) • e1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have horth : ⟪(a : ℂ) • e0, (b : ℂ) • e1⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_e0_e1, mul_zero, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((a : ℂ) • e0) ((b : ℂ) • e1)
    horth
  simp only [sq, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_e0, norm_e1,
    mul_one, abs_mul_abs_self] at hpyth ⊢; exact hpyth
theorem norm_proj0_sq_add_norm_proj1_sq_le (h : H2) : ‖proj0 h‖ ^ 2 + ‖proj1 h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  set r := h - (proj0 h + proj1 h)
  have horth01 : ⟪proj0 h, proj1 h⟫_ℂ = 0 := by
    rw [proj0_apply, proj1_apply, inner_smul_left, inner_smul_right, inner_e0_e1,
      mul_zero, mul_zero]
  have he0r : ⟪e0, r⟫_ℂ = 0 := by
    dsimp [r]; rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_e0_self, inner_e0_e1]; ring
  have he1r : ⟪e1, r⟫_ℂ = 0 := by
    dsimp [r]; rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_e1_e0, inner_e1_self]; ring
  have horth_r : ⟪proj0 h + proj1 h, r⟫_ℂ = 0 := by
    rw [inner_add_left, proj0_apply, proj1_apply, inner_smul_left, inner_smul_left,
      he0r, he1r, mul_zero, mul_zero, add_zero]
  have hdecomp : (proj0 h + proj1 h) + r = h := add_sub_cancel _ _
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (proj0 h + proj1 h) r horth_r
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (proj0 h) (proj1 h) horth01
  rw [hdecomp] at h1; linarith [sq_nonneg ‖r‖]
/-- Clamping function $t \mapsto \max(-1/2, \min(1/2, t))$ on $\mathbb{R}$. -/
def clampHalf (t : ℝ) : ℝ := max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) t)
@[simp] theorem clampHalf_zero : clampHalf 0 = 0 := by simp [clampHalf]
theorem clampHalf_half : clampHalf (1 / 2 : ℝ) = 1 / 2 := by simp [clampHalf]
@[simp] theorem clampHalf_inv_two : clampHalf (2⁻¹ : ℝ) = 2⁻¹ := by norm_num [clampHalf]
theorem clampHalf_sq_le (t : ℝ) : (clampHalf t) ^ 2 ≤ 1 / 4 := by
  have h1 : -(1 / 2 : ℝ) ≤ clampHalf t := le_max_left _ _
  have h2 : clampHalf t ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _); nlinarith
private lemma clampHalf_cases (u : ℝ) : (clampHalf u = -(1 / 2 : ℝ) ∧ u ≤ -(1 / 2 : ℝ)) ∨
    (clampHalf u = u ∧ -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2) ∨ (clampHalf u = 1 / 2 ∧ (1 / 2 : ℝ) ≤ u) := by
  unfold clampHalf; rcases le_total (1 / 2 : ℝ) u with hu1 | hu1
  · right; right; exact ⟨by rw [min_eq_left hu1, max_eq_right (by norm_num)], hu1⟩
  · rcases le_total u (-(1 / 2 : ℝ)) with hu2 | hu2
    · left; exact ⟨by rw [min_eq_right hu1, max_eq_left hu2], hu2⟩
    · right; left; exact ⟨by rw [min_eq_right hu1, max_eq_right hu2], hu2, hu1⟩
theorem clampHalf_sub_sq_le (s t : ℝ) : (clampHalf s - clampHalf t) ^ 2 ≤ (s - t) ^ 2 := by
  rcases clampHalf_cases s with ⟨hs, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _⟩ <;>
    rcases clampHalf_cases t with ⟨ht, _⟩ | ⟨ht, _, _⟩ | ⟨ht, _⟩ <;> rw [hs, ht] <;> nlinarith
/-- Componentwise clamping nonlinearity $\sigma^{(1)}$ on $\mathbb{C}^2$ that clamps the $e_0$
coordinate to $[-1/2, 1/2]$ and projects the $e_1$ coordinate onto $\mathbb{R}$. -/
def clampSigma (h : H2) : H2 :=
  (clampHalf (⟪e0, h⟫_ℂ).re : ℂ) • e0 + ((⟪e1, h⟫_ℂ).re : ℂ) • e1
@[simp] theorem clampSigma_zero : clampSigma 0 = 0 := by simp [clampSigma]
theorem lipschitzWith_one_clampSigma : LipschitzWith 1 clampSigma := by
  refine LipschitzWith.of_dist_le_mul fun h1 h2 ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : clampSigma h1 - clampSigma h2 =
      ((clampHalf (⟪e0, h1⟫_ℂ).re - clampHalf (⟪e0, h2⟫_ℂ).re : ℝ) : ℂ) • e0 +
        (((⟪e1, h1⟫_ℂ).re - (⟪e1, h2⟫_ℂ).re : ℝ) : ℂ) • e1 := by
    unfold clampSigma; rw [Complex.ofReal_sub, Complex.ofReal_sub, sub_smul, sub_smul]; abel
  have hsq : ‖clampSigma h1 - clampSigma h2‖ ^ 2 ≤ ‖h1 - h2‖ ^ 2 := by
    rw [hdiff, norm_linComb_sq]
    have hc := clampHalf_sub_sq_le (⟪e0, h1⟫_ℂ).re (⟪e0, h2⟫_ℂ).re
    have hre0 : ((⟪e0, h1⟫_ℂ).re - (⟪e0, h2⟫_ℂ).re) ^ 2 ≤ ‖proj0 (h1 - h2)‖ ^ 2 := by
      rw [proj0_apply, norm_smul, norm_e0, mul_one, ← Complex.sub_re, ← inner_sub_right]
      exact sq_le_sq.mpr (by simpa using Complex.abs_re_le_norm ⟪e0, h1 - h2⟫_ℂ)
    have hre1 : ((⟪e1, h1⟫_ℂ).re - (⟪e1, h2⟫_ℂ).re) ^ 2 ≤ ‖proj1 (h1 - h2)‖ ^ 2 := by
      rw [proj1_apply, norm_smul, norm_e1, mul_one, ← Complex.sub_re, ← inner_sub_right]
      exact sq_le_sq.mpr (by simpa using Complex.abs_re_le_norm ⟪e1, h1 - h2⟫_ℂ)
    linarith [norm_proj0_sq_add_norm_proj1_sq_le (h1 - h2)]
  simpa using (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
/-- Feedforward feature extractor on $\mathbb{C}^2$ whose layer-1 range $\mathcal{R}^{(1)}$ is not
cone-invariant. -/
def counterexampleExtractor :
    FeatureExtractor (fun _ ↦ Fin 2) (fun _ ↦ Measure.count) (fun _ ↦ PUnit.{1}) :=
  FeatureExtractor.feedforward
    (W := fun ℓ ↦ match ℓ with | 0 => ContinuousLinearMap.id ℂ H2 | _ + 1 => proj0)
    (σ := fun ℓ ↦ match ℓ with | 0 => clampSigma | _ + 1 => id) (lipschitz_σ := fun ℓ ↦ match ℓ with
      | 0 => lipschitzWith_one_clampSigma | _ + 1 => LipschitzWith.id)
    (map_zero_σ := fun ℓ ↦ match ℓ with | 0 => clampSigma_zero | _ + 1 => rfl)
    (A := fun ℓ ↦ match ℓ with | 0 => 0 | _ + 1 => proj1)
/-- `counterexampleExtractor` satisfies Assumption II.1 (`IsEnergyConserving`). -/
theorem isEnergyConserving_counterexampleExtractor :
    counterexampleExtractor.IsEnergyConserving := by
  refine FeatureExtractor.isEnergyConserving_feedforward _ _ _ _ _ fun ℓ h ↦ ?_
  rcases ℓ with _ | _ <;> [simp; simpa [add_comm] using norm_proj0_sq_add_norm_proj1_sq_le h]
/-- The pair $(1, e_1)$ belongs to the layer-1 point spectrum $E^{(1)}$ of
`counterexampleExtractor`. -/
theorem mem_pointSpectrum_one_e1 : (1, e1) ∈ counterexampleExtractor.pointSpectrum 1 := by
  rw [counterexampleExtractor.mem_pointSpectrum_iff_of_isEnergyConserving
    isEnergyConserving_counterexampleExtractor]
  refine ⟨ext_inner_right ℂ fun h ↦ ?_, norm_e1⟩
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪proj1 e1, proj1 h⟫_ℂ = ⟪(1 : ℂ) • e1, h⟫_ℂ; simp [inner_smul_right]
/-- For every unit vector $g \in \mathcal{R}^{(1)}$ (`unitLayerRange 1`),
$\|A^{(1)} g\|^2 \ge 3/4$ and `pointSpectrumSup 1 g ≥ 3/4`. -/
theorem three_quarters_le_of_mem_unitLayerRange_one {g : H2}
    (hg : g ∈ counterexampleExtractor.unitLayerRange 1) :
    (3 / 4 : ℝ) ≤ ‖counterexampleExtractor.A 1 g‖ ^ 2 ∧
      (3 / 4 : ℝ) ≤ counterexampleExtractor.pointSpectrumSup 1 g := by
  rcases hg with ⟨hgR, hgnorm⟩
  rcases (counterexampleExtractor.mem_layerRange_iff 1 g).mp hgR with ⟨_ | ⟨⟨⟩, ⟨⟩⟩, h, rfl⟩
  change ‖clampSigma h‖ = 1 at hgnorm
  have hnorm_sq : (clampHalf (⟪e0, h⟫_ℂ).re) ^ 2 + ((⟪e1, h⟫_ℂ).re) ^ 2 = 1 := by
    have h1 : ‖clampSigma h‖ ^ 2 = 1 := by rw [hgnorm, one_pow]
    rwa [clampSigma, norm_linComb_sq] at h1
  have hclamp : (clampHalf (⟪e0, h⟫_ℂ).re) ^ 2 ≤ 1 / 4 := clampHalf_sq_le _
  have hinner : ‖⟪clampSigma h, e1⟫_ℂ‖ ^ 2 = ((⟪e1, h⟫_ℂ).re) ^ 2 := by
    have heq : ⟪clampSigma h, e1⟫_ℂ = ((⟪e1, h⟫_ℂ).re : ℂ) := by
      rw [clampSigma, inner_add_left, inner_smul_left, inner_smul_left,
        inner_e0_e1, inner_e1_self]; simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hA : ‖counterexampleExtractor.A 1 (clampSigma h)‖ ^ 2 = ((⟪e1, h⟫_ℂ).re) ^ 2 := by
    change ‖proj1 (clampSigma h)‖ ^ 2 = _
    rw [proj1_apply, norm_smul, norm_e1, mul_one, norm_inner_symm, hinner]
  have h34 : (3 / 4 : ℝ) ≤ ((⟪e1, h⟫_ℂ).re) ^ 2 := by linarith
  refine ⟨by change (3 / 4 : ℝ) ≤ ‖counterexampleExtractor.A 1 (clampSigma h)‖ ^ 2; linarith, ?_⟩
  have hsup := counterexampleExtractor.le_pointSpectrumSup_of_mem_pointSpectrum 1
    mem_pointSpectrum_one_e1 (clampSigma h)
  rw [mul_one, hinner] at hsup; exact le_trans h34 hsup
theorem mem_unitLayerRange_one_e1 : e1 ∈ counterexampleExtractor.unitLayerRange 1 := by
  have hprop : counterexampleExtractor.propagate (Path.snoc Path.nil PUnit.unit) e1 = e1 := by
    change clampSigma e1 = e1; simp [clampSigma]
  exact ⟨hprop ▸ counterexampleExtractor.propagate_mem_layerRange
    (Path.snoc Path.nil PUnit.unit) e1, norm_e1⟩
theorem three_quarters_le_sInf_unitLayerRange_one :
    (3 / 4 : ℝ) ≤ sInf ((fun g : H2 ↦ ‖counterexampleExtractor.A 1 g‖ ^ 2) ''
      counterexampleExtractor.unitLayerRange 1) := by
  refine le_csInf ⟨‖counterexampleExtractor.A 1 e1‖ ^ 2, e1, mem_unitLayerRange_one_e1, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩; exact (three_quarters_le_of_mem_unitLayerRange_one hg).1
theorem three_quarters_le_unitDecayConstant_one :
    (3 / 4 : ℝ) ≤ counterexampleExtractor.unitDecayConstant 1 := by
  by_cases hR : counterexampleExtractor.layerRange 1 = {0}
  · simp [FeatureExtractor.unitDecayConstant, hR]; norm_num
  · simp only [FeatureExtractor.unitDecayConstant, hR, ↓reduceIte]
    refine le_csInf ⟨_, e1, mem_unitLayerRange_one_e1, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩; exact (three_quarters_le_of_mem_unitLayerRange_one hg).2
/-- Input signal $f = \frac{1}{2} e_0 \in \mathbb{C}^2$ witnessing the failure of the unnormalized
unit-sphere formula when $\mathcal{R}^{(1)}$ is not cone-invariant. -/
def witnessInput : H2 := ((1 / 2 : ℝ) : ℂ) • e0
@[simp] theorem inner_e0_witnessInput : ⟪e0, witnessInput⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
  rw [witnessInput, inner_smul_right, inner_e0_self, mul_one]
@[simp] theorem inner_e1_witnessInput : ⟪e1, witnessInput⟫_ℂ = 0 := by
  rw [witnessInput, inner_smul_right, inner_e1_e0, mul_zero]
theorem propagate_one_witnessInput :
    counterexampleExtractor.propagate (Path.snoc Path.nil default) witnessInput =
      witnessInput := by
  change clampSigma witnessInput = witnessInput
  rw [clampSigma, inner_e0_witnessInput, inner_e1_witnessInput]; simp [witnessInput]
theorem iotaRatio_one_eq_zero : counterexampleExtractor.iotaRatio 1 = 0 := by
  refine le_antisymm ?_ (counterexampleExtractor.iotaRatio_nonneg 1)
  have hmem : witnessInput ∈ counterexampleExtractor.layerRange 1 \ {0} := by
    refine ⟨propagate_one_witnessInput ▸ counterexampleExtractor.propagate_mem_layerRange
      (Path.snoc Path.nil default) witnessInput, ?_⟩
    simp only [Set.mem_singleton_iff]; intro h0
    have hn : ‖witnessInput‖ = 1 / 2 := by simp [witnessInput, norm_smul, norm_e0]
    rw [h0, norm_zero] at hn; norm_num at hn
  have hA0 : counterexampleExtractor.A 1 witnessInput = 0 := by change proj1 witnessInput = 0; simp
  have hval : ‖counterexampleExtractor.A 1 witnessInput‖ ^ 2 / ‖witnessInput‖ ^ 2 ≤ 0 := by
    rw [hA0, norm_zero, zero_pow two_ne_zero, zero_div]
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨witnessInput, hmem, rfl⟩) hval
  rintro _ ⟨g, _, rfl⟩; exact div_nonneg (sq_nonneg _) (sq_nonneg _)
/-- **Counterexample to the second equality in Equation (4) without cone-invariance**:
$\iota_1 = 0 < 3/4 \le \inf_{g \in \mathcal{R}^{(1)} : \|g\| = 1} \|A^{(1)} g\|^2$. -/
theorem iotaRatio_one_lt_sInf_unitLayerRange : counterexampleExtractor.iotaRatio 1 <
      sInf ((fun g : H2 ↦ ‖counterexampleExtractor.A 1 g‖ ^ 2) ''
        counterexampleExtractor.unitLayerRange 1) := by
  rw [iotaRatio_one_eq_zero]; linarith [three_quarters_le_sInf_unitLayerRange_one]
/-- **Counterexample to Theorem II.4 with literal unit-sphere infimum without cone-invariance**:
At depth $N = 2$ and $f = \frac{1}{2} e_0$,
$W_2(f) = 1/4 > (1/4)(1 - C^{(1)}_{\mathrm{unit}}) = (\|f\|^2 - \|A^{(0)} f\|^2)
\prod_{\ell=1}^1 (1 - C^{(\ell)}_{\mathrm{unit}})$. -/
theorem layerEnergy_two_gt_sub_norm_A_zero_mul_one_sub_unitDecayConstant :
    (‖witnessInput‖ ^ 2 - ‖counterexampleExtractor.A 0 witnessInput‖ ^ 2) *
      (1 - counterexampleExtractor.unitDecayConstant 1) <
      counterexampleExtractor.layerEnergy 2 witnessInput := by
  have hnorm : ‖witnessInput‖ ^ 2 = 1 / 4 := by simp [witnessInput, norm_smul, norm_e0]; norm_num
  have hA0 : ‖counterexampleExtractor.A 0 witnessInput‖ ^ 2 = 0 := by
    change ‖(0 : H2 →L[ℂ] H2) witnessInput‖ ^ 2 = 0; simp
  have hprop2 : counterexampleExtractor.propagate
      (Path.snoc (Path.snoc Path.nil PUnit.unit) PUnit.unit) witnessInput = witnessInput := by
    change id (proj0 (counterexampleExtractor.propagate
      (Path.snoc Path.nil PUnit.unit) witnessInput)) = witnessInput
    rw [propagate_one_witnessInput]; simp [witnessInput]
  have hW2 : counterexampleExtractor.layerEnergy 2 witnessInput = 1 / 4 := by
    have huniq : ∀ p : Path (fun _ ↦ PUnit.{1}) 2,
        p = Path.snoc (Path.snoc Path.nil PUnit.unit) PUnit.unit := by
      rintro (_ | ⟨_ | ⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩); rfl
    rw [FeatureExtractor.layerEnergy_def, tsum_eq_single
      (Path.snoc (Path.snoc Path.nil PUnit.unit) PUnit.unit)
      (fun p hp ↦ (hp (huniq p)).elim), hprop2, hnorm]
  rw [hnorm, hA0, hW2]; nlinarith [three_quarters_le_unitDecayConstant_one]
end ConeInvarianceCounterexample
/-! ### Compiling Counterexample for Corollary II.6 Part 1 when $\mathcal{R}^{(1)} = \emptyset$ -/
namespace EmptyLayerRangeCounterexample
/-- The 1-dimensional Hilbert space $\mathbb{C} = L^2(\mathrm{Fin}\ 1, \mu_{\mathrm{count}})$. -/
abbrev H1 : Type := Lp ℂ 2 (Measure.count : Measure (Fin 1))
/-- Finite-depth feature extractor on $\mathbb{C} = L^2(\mathrm{Fin}\ 1, \mu_{\mathrm{count}})$
with empty forwarding family $\mathcal{L}^{(\ell)} = \emptyset$, $A^{(\ell)} = \mathrm{id}$, and
$\sigma^{(\ell)} \equiv 0$, satisfying Assumption II.1 and all hypotheses of Corollary II.6 while
$\mathcal{R}^{(1)} = \emptyset$. -/
def emptyLayerExtractor :
    FeatureExtractor (fun _ ↦ Fin 1) (fun _ ↦ Measure.count) (fun _ ↦ PEmpty.{1}) where
  L _ i := i.elim
  σ _ _ := 0
  lipschitz_σ _ := LipschitzWith.const 0 |>.weaken zero_le_one
  map_zero_σ _ := rfl
  A _ := ContinuousLinearMap.id ℂ H1
/-- `emptyLayerExtractor` satisfies Assumption II.1 (`IsEnergyConserving`). -/
theorem isEnergyConserving_emptyLayerExtractor : emptyLayerExtractor.IsEnergyConserving :=
  fun _ h ↦ ⟨Summable.of_finite, by simp [emptyLayerExtractor]⟩
/-- All nonlinearities $\sigma^{(\ell)}$ of `emptyLayerExtractor` are a.e. nonnegative real. -/
theorem ae_nonneg_sigma_emptyLayerExtractor (ℓ : ℕ) (h : H1) :
    ∀ᵐ x ∂(Measure.count : Measure (Fin 1)),
      0 ≤ (emptyLayerExtractor.σ ℓ h x).re ∧ (emptyLayerExtractor.σ ℓ h x).im = 0 := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (Measure.count : Measure (Fin 1))] with x _
  change 0 ≤ ((0 : H1) x).re ∧ ((0 : H1) x).im = 0
  simp
/-- The pair $(1, \mathbf{1}_{\mathrm{Fin}\ 1})$ lies in the layer-1 point spectrum $E^{(1)}$ and
satisfies $1^{1/2} \mathrm{Re}(\eta(x)) \ge 1^{1/2}$ a.e. with $C_{A^{(1)}} = 1 > 0$. -/
theorem eigenfunction_emptyLayerExtractor :
    (1, FeatureExtractor.constEigenfunction (Measure.count : Measure (Fin 1))) ∈
        emptyLayerExtractor.pointSpectrum 1 ∧
      ∀ᵐ x ∂(Measure.count : Measure (Fin 1)), (1 : ℝ) ^ (1 / 2 : ℝ) ≤
        (1 : ℝ) ^ (1 / 2 : ℝ) *
          (FeatureExtractor.constEigenfunction (Measure.count : Measure (Fin 1)) x).re := by
  have hpos : 0 < (Measure.count : Measure (Fin 1)) Set.univ := by simp
  refine ⟨⟨zero_le_one, le_rfl, ?_, FeatureExtractor.norm_constEigenfunction _ hpos⟩, ?_⟩
  · change (ContinuousLinearMap.id ℂ H1).adjoint (ContinuousLinearMap.id ℂ H1 _) = _
    rw [ContinuousLinearMap.adjoint_id]; simp
  · have hcoe : (FeatureExtractor.constEigenfunction (Measure.count : Measure (Fin 1)) :
        Fin 1 → ℂ) =ᵐ[Measure.count] Set.indicator Set.univ (fun _ ↦ (1 : ℂ)) := by
      simpa [FeatureExtractor.constEigenfunction] using
        (indicatorConstLp_coeFn (p := 2) (s := (Set.univ : Set (Fin 1)))
          (hs := MeasurableSet.univ) (μ := (Measure.count : Measure (Fin 1)))
          (hμs := measure_ne_top _ _) (c := (1 : ℂ)))
    filter_upwards [hcoe] with x hx
    rw [hx, Set.indicator_univ]; norm_num
/-- **Counterexample to Corollary II.6, part 1 without $\mathcal{R}^{(\ell)} \ne \emptyset$**:
Under the paper's empty-infimum-is-zero convention (Section 2.3), `emptyLayerExtractor` satisfies
Assumption 2.1 and all hypotheses of Corollary 2.6 with $C_{\mathcal{M}^{(1)}} = 1$ and
$C_{A^{(1)}} = 1$, yet
$C^{(1)} = C^{(1)}_{\mathrm{unit}} = 0 < 1 = C_{\mathcal{M}^{(1)}} C_{A^{(1)}}$. -/
theorem decayConstant_lt_minPosMeasure_mul_one :
    emptyLayerExtractor.decayConstant 1 = 0 ∧
      emptyLayerExtractor.unitDecayConstant 1 = 0 ∧
      emptyLayerExtractor.decayConstant 1 <
        minPosMeasure (Measure.count : Measure (Fin 1)) * 1 := by
  have hR : emptyLayerExtractor.layerRange 1 = ∅ := by
    ext g; simp only [FeatureExtractor.mem_layerRange_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨p, _, _⟩; exact IsEmpty.false p
  have hdecay : emptyLayerExtractor.decayConstant 1 = 0 := by
    simp [FeatureExtractor.decayConstant, FeatureExtractor.normalizedLayerRange_def, hR,
      Set.empty_ne_singleton]
  have hunit : emptyLayerExtractor.unitDecayConstant 1 = 0 := by
    simp [FeatureExtractor.unitDecayConstant, FeatureExtractor.unitLayerRange_def, hR,
      Set.empty_ne_singleton]
  refine ⟨hdecay, hunit, ?_⟩
  rw [hdecay, minPosMeasure_count]; norm_num

private example :
    let F : FeatureExtractor (fun _ ↦ Fin 1) (fun _ ↦ Measure.count) (fun _ ↦ PUnit.{1}) :=
      FeatureExtractor.feedforward (W := fun _ ↦ ContinuousLinearMap.id ℂ H1)
        (σ := fun _ _ ↦ 0) (lipschitz_σ := fun _ ↦ LipschitzWith.const 0 |>.weaken zero_le_one)
        (map_zero_σ := fun _ ↦ rfl) (A := fun _ ↦ ContinuousLinearMap.id ℂ H1)
    F.layerRange 1 = {0} ∧ F.decayConstant 1 = 1 := by
  intro F
  have hR : F.layerRange 1 = {0} := by
    ext g; simp only [FeatureExtractor.mem_layerRange_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_ | ⟨q, i⟩, f, rfl⟩; rfl
    · rintro rfl; exact ⟨Path.snoc Path.nil PUnit.unit, 0, rfl⟩
  exact ⟨hR, F.decayConstant_eq_one_of_layerRange_eq_singleton_zero 1 hR⟩
end EmptyLayerRangeCounterexample
end
end Papers.arxiv_2502_15004
