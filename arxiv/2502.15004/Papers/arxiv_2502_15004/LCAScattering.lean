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
public import Papers.arxiv_2502_15004.LCAConvolution

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# LCA Group Scattering CNNs, Littlewood–Paley Equivalence, and Compact/Finite Decay Rate

Formalizes Section III.A, Section III.B (Assumption III.1 and Theorem III.2), and Appendix C of
Max Getter, *"Digital implementations of deep feature extractors are intrinsically informative"*
(`arXiv:2502.15004v3`): filter banks `LCAFilterBank`, equivalence of the semi-discrete Parseval
frame condition (Eq. (7)) and the Littlewood–Paley condition (Eq. (8)), the induced LCA scattering
CNN `LCAFilterBank.toFeatureExtractor` with exact energy conservation and nonexpansiveness, the
frequency gap $\Gamma_\Psi$ and Assumption III.1, Appendix C (Eqs. (14)–(15)), and Theorem III.2
for compact and finite LCA groups.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise InnerProductSpace BigOperators

namespace Papers.arxiv_2502_15004

universe u v

/-! ### Section III.A: Filter Banks, Semi-Discrete Parseval Frames, and Littlewood–Paley -/

/-- A countable filter bank $\Psi \cup \{\chi\} \subseteq L^1(G) \cap L^2(G)$ on a locally compact
abelian group $G$ equipped with Haar measure $\mu_G$ (Section III.A, line 310). -/
structure LCAFilterBank {G : Type u} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    (μG : Measure G) (ι : Type v) [Countable ι] where
  /-- The output-generating (low-pass) filter $\chi \in L^1(G) \cap L^2(G)$. -/
  χ : G → ℂ
  /-- Integrability of $\chi \in L^1(G, \mu_G)$. -/
  hχ₁ : Integrable χ μG
  /-- Square-integrability of $\chi \in L^2(G, \mu_G)$. -/
  hχ₂ : MemLp χ 2 μG
  /-- The family of forwarding (high-pass) filters $\Psi = \{\psi_i\}_{i \in \iota}$. -/
  ψ : ι → G → ℂ
  /-- Integrability of each $\psi_i \in L^1(G, \mu_G)$. -/
  hψ₁ : ∀ i : ι, Integrable (ψ i) μG
  /-- Square-integrability of each $\psi_i \in L^2(G, \mu_G)$. -/
  hψ₂ : ∀ i : ι, MemLp (ψ i) 2 μG

namespace LCAFilterBank

section BasicDefs
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  {μG : Measure G} {ι : Type v} [Countable ι]

/-- The $L^1$ Fourier transform $\widehat{\chi} : \widehat{G} \to \mathbb{C}$ of $\chi$. -/
@[expose] def χHat (B : LCAFilterBank μG ι) : PontryaginDual G → ℂ :=
  PontryaginDual.l1FourierTransform μG B.χ

/-- The $L^1$ Fourier transform $\widehat{\psi}_i : \widehat{G} \to \mathbb{C}$ of $\psi_i$. -/
@[expose] def ψHat (B : LCAFilterBank μG ι) (i : ι) : PontryaginDual G → ℂ :=
  PontryaginDual.l1FourierTransform μG (B.ψ i)

/-- Continuity of $\widehat{\chi}$ on $\widehat{G}$. -/
theorem continuous_χHat [T2Space G] [BorelSpace G] [μG.Regular] (B : LCAFilterBank μG ι) :
    Continuous B.χHat := PontryaginDual.continuous_l1FourierTransform B.hχ₁

/-- Continuity of $\widehat{\psi}_i$ on $\widehat{G}$. -/
theorem continuous_ψHat [T2Space G] [BorelSpace G] [μG.Regular] (B : LCAFilterBank μG ι) (i : ι) :
    Continuous (B.ψHat i) := PontryaginDual.continuous_l1FourierTransform (B.hψ₁ i)

/-- The **frequency gap** $\Gamma_\Psi := \widehat{G} \setminus \bigcup_{\psi \in \Psi}
\{\xi \in \widehat{G} \mid \widehat{\psi}(\xi) \ne 0\}$ (Assumption III.1, line 333). -/
@[expose] def frequencyGap (B : LCAFilterBank μG ι) : Set (PontryaginDual G) :=
  (⋃ i : ι, Function.support (B.ψHat i))ᶜ

/-- A character $\xi \in \widehat{G}$ lies in $\Gamma_\Psi$ iff $\widehat{\psi}_i(\xi) = 0$ for all
$i \in \iota$. -/
@[simp] theorem mem_frequencyGap_iff (B : LCAFilterBank μG ι) (ξ : PontryaginDual G) :
    ξ ∈ B.frequencyGap ↔ ∀ i : ι, B.ψHat i ξ = 0 := by simp [frequencyGap]

/-- Since each $\widehat{\psi}_i$ is continuous, $\Gamma_\Psi$ is closed in $\widehat{G}$. -/
theorem isClosed_frequencyGap [T2Space G] [BorelSpace G] [μG.Regular] (B : LCAFilterBank μG ι) :
    IsClosed B.frequencyGap := by
  rw [frequencyGap, isClosed_compl_iff]
  exact isOpen_iUnion fun i ↦ (B.continuous_ψHat i).isOpen_support

/-- **Assumption III.1** (Section III.B, lines 331–334): $\Gamma_\Psi \in \mathcal{N}(1)$. -/
@[expose] def HasFrequencyGapNeighborhood (B : LCAFilterBank μG ι) : Prop :=
  B.frequencyGap ∈ 𝓝 (1 : PontryaginDual G)

/-- Under Assumption III.1, the trivial character $1 \in \widehat{G}$ belongs to $\Gamma_\Psi$. -/
theorem one_mem_frequencyGap {B : LCAFilterBank μG ι} (hGap : B.HasFrequencyGapNeighborhood) :
    (1 : PontryaginDual G) ∈ B.frequencyGap := mem_of_mem_nhds hGap

/-- Under Assumption III.1, $\widehat{\psi}_i(1) = 0$ for every high-pass filter $\psi_i$. -/
theorem ψHat_one_eq_zero {B : LCAFilterBank μG ι} (hGap : B.HasFrequencyGapNeighborhood) (i : ι) :
    B.ψHat i 1 = 0 := (B.mem_frequencyGap_iff 1).mp (B.one_mem_frequencyGap hGap) i
end BasicDefs

section ConvolutionAndScattering
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular] {ι : Type v} [Countable ι]

/-- **Equation (7)**: $\Psi \cup \{\chi\}$ forms a
semi-discrete Parseval frame on $L^2(G)$ if $\|h * \chi\|^2 + \sum_i \|h * \psi_i\|^2 = \|h\|^2$. -/
@[expose] def IsSemiDiscreteParsevalFrame (B : LCAFilterBank μG ι) : Prop :=
  ∀ h : Lp ℂ 2 μG, Summable (fun i : ι ↦ ‖convOp μG (B.hψ₁ i) h‖ ^ 2) ∧
    ‖convOp μG B.hχ₁ h‖ ^ 2 + ∑' i : ι, ‖convOp μG (B.hψ₁ i) h‖ ^ 2 = ‖h‖ ^ 2

/-- The LCA group scattering CNN induced by a filter bank $\Psi \cup \{\chi\} \subseteq
L^1(G) \cap L^2(G)$ (Section III.A, lines 319–323). -/
@[expose] def toFeatureExtractor (B : LCAFilterBank μG ι) :
    FeatureExtractor (fun _ ↦ G) (fun _ ↦ μG) (fun _ ↦ ι) where
  L _ i := convOp μG (B.hψ₁ i)
  σ _ := modulusLp μG
  lipschitz_σ _ := lipschitzWith_one_modulusLp μG
  map_zero_σ _ := modulusLp_zero μG
  A _ := convOp μG B.hχ₁

@[simp] theorem toFeatureExtractor_L (B : LCAFilterBank μG ι) (ℓ : ℕ) (i : ι) :
    B.toFeatureExtractor.L ℓ i = convOp μG (B.hψ₁ i) := rfl

@[simp] theorem toFeatureExtractor_σ (B : LCAFilterBank μG ι) (ℓ : ℕ) :
    B.toFeatureExtractor.σ ℓ = modulusLp μG := rfl

@[simp] theorem toFeatureExtractor_A (B : LCAFilterBank μG ι) (ℓ : ℕ) :
    B.toFeatureExtractor.A ℓ = convOp μG B.hχ₁ := rfl

/-- Every semi-discrete Parseval frame induces an energy-conserving feature extractor
(Assumption II.1 holds with equality; Section III.A, line 323). -/
theorem IsSemiDiscreteParsevalFrame.isEnergyConserving {B : LCAFilterBank μG ι}
    (hPF : B.IsSemiDiscreteParsevalFrame) : B.toFeatureExtractor.IsEnergyConserving :=
  fun _ h ↦ ⟨(hPF h).1, (hPF h).2.le⟩

/-- Because $\|\sigma(u)\| = \||u|\|_2 = \|u\|_2$, the layerwise energy inequality (Proposition
II.2, Eq. (1)) holds with **equality** for an LCA scattering CNN (Section III.A, line 323). -/
theorem IsSemiDiscreteParsevalFrame.outputLayerEnergy_add_layerEnergy_succ_eq
    {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame) (N : ℕ) (f : Lp ℂ 2 μG) :
    B.toFeatureExtractor.outputLayerEnergy N f +
      B.toFeatureExtractor.layerEnergy (N + 1) f = B.toFeatureExtractor.layerEnergy N f := by
  have hF := hPF.isEnergyConserving
  have hc : B.toFeatureExtractor.HasLowerFrameBound (fun _ ↦ 1) := fun _ h ↦ ⟨zero_le_one, le_rfl,
    by rw [one_mul]; have h1 := (hPF h).2; simp only [toFeatureExtractor, norm_modulusLp]; linarith⟩
  linarith [B.toFeatureExtractor.outputLayerEnergy_add_layerEnergy_succ_le hF N f,
    hc.mul_layerEnergy_le_outputLayerEnergy_add_layerEnergy_succ hF N f]

/-- **Exact cumulative energy conservation** for an LCA scattering CNN (Section III.A, line 323):
$\sum_{n=0}^{N-1} \sum_{p \in \mathcal{P}^{(n)}} \|S[p]f\|^2 + W_N(f) = \|f\|^2$. -/
theorem IsSemiDiscreteParsevalFrame.sum_outputLayerEnergy_add_layerEnergy_eq
    {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame) (N : ℕ) (f : Lp ℂ 2 μG) :
    (∑ n ∈ Finset.range N, B.toFeatureExtractor.outputLayerEnergy n f) +
      B.toFeatureExtractor.layerEnergy N f = ‖f‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, hPF.outputLayerEnergy_add_layerEnergy_succ_eq N f, ih]

/-- At depth $1$, $W_1(f) = \|f\|^2 - \|f * \chi\|^2$ for an LCA scattering CNN. -/
theorem IsSemiDiscreteParsevalFrame.layerEnergy_one_eq
    {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame) (f : Lp ℂ 2 μG) :
    B.toFeatureExtractor.layerEnergy 1 f = ‖f‖ ^ 2 - ‖convOp μG B.hχ₁ f‖ ^ 2 := by
  have h := hPF.outputLayerEnergy_add_layerEnergy_succ_eq 0 f
  rw [FeatureExtractor.outputLayerEnergy_zero_left, FeatureExtractor.layerEnergy_zero_left] at h
  change ‖convOp μG B.hχ₁ f‖ ^ 2 + B.toFeatureExtractor.layerEnergy 1 f = ‖f‖ ^ 2 at h; linarith

/-- The LCA scattering transform $S : L^2(G) \to \ell^2(\mathcal{P}, L^2(G))$ (Section III.A). -/
def scatteringMap {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame)
    (f : Lp ℂ 2 μG) : lp (fun _ : Σ ℓ : ℕ, Path (fun _ ↦ ι) ℓ ↦ Lp ℂ 2 μG) 2 :=
  B.toFeatureExtractor.featureMap hPF.isEnergyConserving f

/-- The LCA scattering transform $S$ is nonexpansive ($1$-Lipschitz; Section III.A, line 324). -/
theorem lipschitzWith_one_scatteringMap {B : LCAFilterBank μG ι}
    (hPF : B.IsSemiDiscreteParsevalFrame) : LipschitzWith 1 (B.scatteringMap hPF) :=
  B.toFeatureExtractor.lipschitzWith_one_featureMap hPF.isEnergyConserving

/-- The LCA scattering transform $S$ is norm-decreasing: $\|Sf\| \le \|f\|$ (Section III.A). -/
theorem norm_scatteringMap_le {B : LCAFilterBank μG ι}
    (hPF : B.IsSemiDiscreteParsevalFrame) (f : Lp ℂ 2 μG) : ‖B.scatteringMap hPF f‖ ≤ ‖f‖ :=
  B.toFeatureExtractor.norm_featureMap_le hPF.isEnergyConserving f

/-- At any layer depth $N + 1 \ge 1$, every signal $g \in \mathcal{R}^{(N+1)}$ has the form
$g = |u * \psi_i|$ for some $i \in \iota$ and $u \in \mathcal{R}^{(N)}$ (Appendix C, line 443). -/
theorem exists_eq_modulusLp_convOp_of_mem_layerRange_succ (B : LCAFilterBank μG ι) (N : ℕ)
    {g : Lp ℂ 2 μG} (hg : g ∈ B.toFeatureExtractor.layerRange (N + 1)) :
    ∃ (i : ι) (u : Lp ℂ 2 μG),
      u ∈ B.toFeatureExtractor.layerRange N ∧ g = modulusLp μG (convOp μG (B.hψ₁ i) u) := by
  rcases (FeatureExtractor.mem_layerRange_iff _ _ _).mp hg with ⟨p, f, rfl⟩
  cases p with
  | snoc q i => exact ⟨i, _, B.toFeatureExtractor.propagate_mem_layerRange q f, rfl⟩
end ConvolutionAndScattering

/-! ### Littlewood–Paley Condition and Equivalence with Semi-Discrete Parseval Frame -/

section LittlewoodPaley
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular] {ι : Type v} [Countable ι]

/-- Square-integrability of $\widehat{\chi}$ with respect to $\mu_{\widehat{G}}$. -/
theorem memLp_two_χHat (B : LCAFilterBank μG ι) :
    MemLp B.χHat 2 (PontryaginDual.plancherelMeasure μG) :=
  memLp_two_l1FourierTransform μG B.hχ₁ B.hχ₂

/-- Square-integrability of $\widehat{\psi}_i$ with respect to $\mu_{\widehat{G}}$. -/
theorem memLp_two_ψHat (B : LCAFilterBank μG ι) (i : ι) :
    MemLp (B.ψHat i) 2 (PontryaginDual.plancherelMeasure μG) :=
  memLp_two_l1FourierTransform μG (B.hψ₁ i) (B.hψ₂ i)

/-- **Equation (8)**: $|\widehat{\chi}(\xi)|^2 +
\sum_{\psi \in \Psi} |\widehat{\psi}(\xi)|^2 = 1$ for $\mu_{\widehat{G}}$-a.e. $\xi$. -/
@[expose] def IsLittlewoodPaley (B : LCAFilterBank μG ι) : Prop :=
  (∀ᵐ ξ ∂(PontryaginDual.plancherelMeasure μG), Summable (fun i : ι ↦ ‖B.ψHat i ξ‖ ^ 2)) ∧
  (∀ᵐ ξ ∂(PontryaginDual.plancherelMeasure μG), ‖B.χHat ξ‖ ^ 2 + (∑' i : ι, ‖B.ψHat i ξ‖ ^ 2) = 1)

private lemma norm_sq_lp_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hu : (Lp.memLp u).toLp u = u := Lp.ext (Lp.memLp u).coeFn_toLp
  simpa [hu] using norm_sq_toLp_eq_integral (Lp.memLp u)

/-- **Littlewood–Paley implies Semi-Discrete Parseval Frame** (`Eq. (8) → Eq. (7)`). -/
theorem IsLittlewoodPaley.isSemiDiscreteParsevalFrame {B : LCAFilterBank μG ι}
    (hLP : B.IsLittlewoodPaley) : B.IsSemiDiscreteParsevalFrame := by
  let μDual := PontryaginDual.plancherelMeasure μG
  intro h
  let H : Lp ℂ 2 μDual := lcaFourierEquiv μG h
  let F : ι → PontryaginDual G → ℝ := fun i ξ ↦ ‖H ξ‖ ^ 2 * ‖B.ψHat i ξ‖ ^ 2
  have hH_int : Integrable (fun ξ ↦ ‖H ξ‖ ^ 2) μDual :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).mp (Lp.memLp H)
  have hχ_int : Integrable (fun ξ ↦ ‖H ξ‖ ^ 2 * ‖B.χHat ξ‖ ^ 2) μDual :=
    integrable_norm_sq_lcaFourierEquiv_mul μG B.hχ₁ h
  have hF_int (i : ι) : Integrable (F i) μDual :=
    integrable_norm_sq_lcaFourierEquiv_mul μG (B.hψ₁ i) h
  have hF_nn (i : ι) (ξ : PontryaginDual G) : 0 ≤ F i ξ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hae_hasSum : ∀ᵐ ξ ∂μDual,
      HasSum (fun i : ι ↦ F i ξ) (‖H ξ‖ ^ 2 - ‖H ξ‖ ^ 2 * ‖B.χHat ξ‖ ^ 2) := by
    filter_upwards [hLP.1, hLP.2] with ξ hsum h1
    have htsum : (∑' i : ι, ‖B.ψHat i ξ‖ ^ 2) = 1 - ‖B.χHat ξ‖ ^ 2 := by linarith
    have hmul := hsum.hasSum.mul_left (‖H ξ‖ ^ 2); rwa [htsum, mul_sub, mul_one] at hmul
  have hhasSum_int : HasSum (fun i : ι ↦ ∫ ξ, F i ξ ∂μDual)
      (∫ ξ, (‖H ξ‖ ^ 2 - ‖H ξ‖ ^ 2 * ‖B.χHat ξ‖ ^ 2) ∂μDual) :=
    hasSum_integral_of_dominated_convergence F (fun i ↦ (hF_int i).aestronglyMeasurable)
      (fun i ↦ .of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (hF_nn i ξ)])
      (hLP.1.mono fun ξ hξ ↦ hξ.mul_left (‖H ξ‖ ^ 2))
      ((hH_int.sub hχ_int).congr (hae_hasSum.mono fun _ hξ ↦ hξ.tsum_eq.symm)) hae_hasSum
  have hconv_ψ (i : ι) : ‖convOp μG (B.hψ₁ i) h‖ ^ 2 = ∫ ξ, F i ξ ∂μDual :=
    norm_convOp_sq_eq_integral μG (B.hψ₁ i) h
  have hconv_χ : ‖convOp μG B.hχ₁ h‖ ^ 2 = ∫ ξ, ‖H ξ‖ ^ 2 * ‖B.χHat ξ‖ ^ 2 ∂μDual :=
    norm_convOp_sq_eq_integral μG B.hχ₁ h
  have hnorm_h : ‖h‖ ^ 2 = ∫ ξ, ‖H ξ‖ ^ 2 ∂μDual := by
    rw [← (lcaFourierEquiv μG).norm_map h, norm_sq_lp_eq_integral H]
  simp_rw [hconv_ψ]; refine ⟨hhasSum_int.summable, ?_⟩
  rw [hhasSum_int.tsum_eq, integral_sub hH_int hχ_int, hconv_χ, hnorm_h]; ring

private lemma ae_restrict_littlewoodPaley_of_measure_ne_top {B : LCAFilterBank μG ι}
    (hPF : B.IsSemiDiscreteParsevalFrame) {s : Set (PontryaginDual G)}
    (hs : MeasurableSet s) (hs_fin : (PontryaginDual.plancherelMeasure μG) s ≠ ∞) :
    (∀ᵐ ξ ∂((PontryaginDual.plancherelMeasure μG).restrict s),
      Summable (fun i : ι ↦ ‖B.ψHat i ξ‖ ^ 2)) ∧
    (∀ᵐ ξ ∂((PontryaginDual.plancherelMeasure μG).restrict s),
      ‖B.χHat ξ‖ ^ 2 + (∑' i : ι, ‖B.ψHat i ξ‖ ^ 2) = 1) := by
  let μDual := PontryaginDual.plancherelMeasure μG
  have hstep : ∀ {t : Set (PontryaginDual G)} (ht : MeasurableSet t) (ht_fin : μDual t ≠ ∞),
      (∀ᵐ ξ ∂(μDual.restrict t), Summable (fun i : ι ↦ ‖B.ψHat i ξ‖ ^ 2)) ∧
      Integrable (fun ξ ↦ ∑' i : ι, ‖B.ψHat i ξ‖ ^ 2) (μDual.restrict t) ∧
      ∫ ξ in t, (‖B.χHat ξ‖ ^ 2 + ∑' i : ι, ‖B.ψHat i ξ‖ ^ 2) ∂μDual =
        ∫ ξ in t, (1 : ℝ) ∂μDual := by
    intro t ht ht_fin
    let ν := μDual.restrict t
    have hmem : MemLp (t.indicator (1 : PontryaginDual G → ℂ)) 2 μDual :=
      memLp_indicator_const 2 ht.nullMeasurableSet (1 : ℂ) (.inr ht_fin)
    let h : Lp ℂ 2 μG := (lcaFourierEquiv μG).symm (hmem.toLp (t.indicator 1))
    have hH_ae : (lcaFourierEquiv μG h : PontryaginDual G → ℂ) =ᵐ[μDual] t.indicator 1 := by
      rw [LinearIsometryEquiv.apply_symm_apply]; exact hmem.coeFn_toLp
    have hint_t (g : PontryaginDual G → ℝ) :
        ∫ ξ, ‖(lcaFourierEquiv μG h : PontryaginDual G → ℂ) ξ‖ ^ 2 * g ξ ∂μDual =
          ∫ ξ in t, g ξ ∂μDual := by
      rw [← integral_indicator ht]; refine integral_congr_ae ?_
      filter_upwards [hH_ae] with ξ hξ; rw [hξ]; by_cases hξt : ξ ∈ t <;> simp [hξt]
    let F : ι → PontryaginDual G → ℝ := fun i ξ ↦ ‖B.ψHat i ξ‖ ^ 2
    have hF_nonneg (i : ι) (ξ : PontryaginDual G) : 0 ≤ F i ξ := sq_nonneg _
    have hF_int (i : ι) : Integrable (F i) ν :=
      ((memLp_two_iff_integrable_sq_norm (B.continuous_ψHat i).aestronglyMeasurable).mp
        (B.memLp_two_ψHat i)).integrableOn
    have hχ_int : Integrable (fun ξ ↦ ‖B.χHat ξ‖ ^ 2) ν :=
      ((memLp_two_iff_integrable_sq_norm B.continuous_χHat.aestronglyMeasurable).mp
        B.memLp_two_χHat).integrableOn
    have hconv_ψ (i : ι) : ‖convOp μG (B.hψ₁ i) h‖ ^ 2 = ∫ ξ, F i ξ ∂ν :=
      (norm_convOp_sq_eq_integral μG (B.hψ₁ i) h).trans (hint_t (F i))
    have hconv_χ : ‖convOp μG B.hχ₁ h‖ ^ 2 = ∫ ξ, ‖B.χHat ξ‖ ^ 2 ∂ν :=
      (norm_convOp_sq_eq_integral μG B.hχ₁ h).trans (hint_t _)
    have hnorm_h : ‖h‖ ^ 2 = ∫ ξ, (1 : ℝ) ∂ν := by
      rw [← (lcaFourierEquiv μG).norm_map h, norm_sq_lp_eq_integral, ← hint_t (fun _ ↦ 1)]
      exact integral_congr_ae (.of_forall fun ξ ↦ (mul_one _).symm)
    have hsum_F : Summable (fun i : ι ↦ ∫ ξ, F i ξ ∂ν) := (hPF h).1.congr hconv_ψ
    have hsum_norm : Summable (fun i : ι ↦ ∫ ξ, ‖F i ξ‖ ∂ν) := hsum_F.congr fun i ↦
      integral_congr_ae (.of_forall fun ξ ↦ (Real.norm_of_nonneg (hF_nonneg i ξ)).symm)
    have hF_ofReal_meas (i : ι) : AEMeasurable (fun ξ ↦ ENNReal.ofReal (F i ξ)) ν :=
      (hF_int i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hlin_ne_top : (∫⁻ ξ, (∑' i : ι, ENNReal.ofReal (F i ξ)) ∂ν) ≠ ∞ := by
      rw [lintegral_tsum hF_ofReal_meas]
      have h_eq (i : ι) : ∫⁻ ξ, ENNReal.ofReal (F i ξ) ∂ν = ENNReal.ofReal (∫ ξ, F i ξ ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal (hF_int i) (.of_forall (hF_nonneg i))).symm
      simp_rw [h_eq]; exact hsum_F.tsum_ofReal_ne_top
    have hae_sum_t : ∀ᵐ ξ ∂ν, Summable (fun i : ι ↦ F i ξ) := by
      refine (ae_lt_top' (AEMeasurable.tsum hF_ofReal_meas) hlin_ne_top).mono fun ξ hξ ↦ ?_
      exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hξ.ne).congr
        fun i ↦ Real.coe_toNNReal (F i ξ) (hF_nonneg i ξ)
    have htsum_int : Integrable (fun ξ ↦ ∑' i : ι, F i ξ) ν :=
      ⟨aestronglyMeasurable_iff_aemeasurable.mpr
        (AEMeasurable.tsum fun i ↦ (hF_int i).aestronglyMeasurable.aemeasurable),
       (hasFiniteIntegral_iff_ofReal (.of_forall fun ξ ↦ tsum_nonneg (hF_nonneg · ξ))).mpr <|
        (lintegral_mono_ae (hae_sum_t.mono fun ξ hξ ↦
          le_of_eq (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hF_nonneg i ξ) hξ))).trans_lt
          hlin_ne_top.lt_top⟩
    have hPF_eq := (hPF h).2; simp_rw [hconv_ψ] at hPF_eq
    rw [integral_tsum_of_summable_integral_norm hF_int hsum_norm, hconv_χ, hnorm_h,
      ← integral_add hχ_int htsum_int] at hPF_eq
    exact ⟨hae_sum_t, htsum_int, hPF_eq⟩
  obtain ⟨hsum_s, htsum_int_s, _⟩ := hstep hs hs_fin; refine ⟨hsum_s, ?_⟩
  let ν := μDual.restrict s
  have _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  have hg₁_int : Integrable (fun ξ ↦ ‖B.χHat ξ‖ ^ 2 + ∑' i : ι, ‖B.ψHat i ξ‖ ^ 2) ν :=
    (((memLp_two_iff_integrable_sq_norm B.continuous_χHat.aestronglyMeasurable).mp
      B.memLp_two_χHat).integrableOn).add htsum_int_s
  refine hg₁_int.ae_eq_of_forall_setIntegral_eq _ _ (integrable_const 1) fun u hu _ ↦ ?_
  rw [Measure.restrict_restrict hu]
  exact (hstep (hu.inter hs) (((measure_mono inter_subset_right).trans_lt hs_fin.lt_top).ne)).2.2

/-- **Semi-Discrete Parseval Frame implies Littlewood–Paley** (`Eq. (7) → Eq. (8)`). -/
theorem IsSemiDiscreteParsevalFrame.isLittlewoodPaley {B : LCAFilterBank μG ι}
    (hPF : B.IsSemiDiscreteParsevalFrame) : B.IsLittlewoodPaley := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let Upos : Set (PontryaginDual G) := {ξ | B.χHat ξ ≠ 0} ∪ ⋃ i : ι, {ξ | B.ψHat i ξ ≠ 0}
  let α := ℕ ⊕ (ι × ℕ)
  let E : α → Set (PontryaginDual G)
    | .inl n => {ξ | 1 / ((n : ℝ) + 1) ≤ ‖B.χHat ξ‖ ^ 2}
    | .inr (i, n) => {ξ | 1 / ((n : ℝ) + 1) ≤ ‖B.ψHat i ξ‖ ^ 2}
  have hE_meas (a : α) : MeasurableSet (E a) := by
    rcases a with n | ⟨i, n⟩
    · exact measurableSet_le measurable_const (B.continuous_χHat.norm.pow 2).measurable
    · exact measurableSet_le measurable_const ((B.continuous_ψHat i).norm.pow 2).measurable
  have hE_fin (a : α) : μDual (E a) ≠ ∞ := by
    rcases a with n | ⟨i, n⟩
    · exact (((memLp_two_iff_integrable_sq_norm B.continuous_χHat.aestronglyMeasurable).mp
        B.memLp_two_χHat).measure_ge_lt_top (by positivity)).ne
    · exact (((memLp_two_iff_integrable_sq_norm (B.continuous_ψHat i).aestronglyMeasurable).mp
        (B.memLp_two_ψHat i)).measure_ge_lt_top (by positivity)).ne
  have hUpos_eq : Upos = ⋃ a : α, E a := by
    have hpos_iff (z : ℂ) : z ≠ 0 ↔ ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ ‖z‖ ^ 2 :=
      ⟨fun hz ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sq_pos_of_pos (norm_pos_iff.mpr hz))
        ⟨n, hn.le⟩,
       fun ⟨n, hn⟩ hz ↦ by
        rw [hz, norm_zero, sq, mul_zero] at hn
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    ext ξ; simp only [Upos, E, α, mem_union, mem_iUnion, Sum.exists, Prod.exists, mem_ofPred_eq]
    rw [hpos_iff (B.χHat ξ)]
    exact or_congr_right ⟨fun ⟨i, h⟩ ↦ ⟨i, (hpos_iff (B.ψHat i ξ)).mp h⟩,
      fun ⟨i, h⟩ ↦ ⟨i, (hpos_iff (B.ψHat i ξ)).mpr h⟩⟩
  choose C hCE hC_comp hC_lt using fun p : α × ℕ ↦
    (hE_meas p.1).exists_isCompact_sdiff_lt (hE_fin p.1)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (p.2 + 1)))
  have hUpos_diff_null : μDual (Upos \ ⋃ p : α × ℕ, C p) = 0 := by
    rw [hUpos_eq]
    refine measure_mono_null (t := ⋃ a : α, (E a \ ⋃ p : α × ℕ, C p))
      (fun ξ ⟨h1, h2⟩ ↦ let ⟨a, ha⟩ := mem_iUnion.mp h1; mem_iUnion.mpr ⟨a, ha, h2⟩)
      (measure_iUnion_null fun a ↦ le_antisymm
        (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le)
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε by exact_mod_cast hε)
    have hle := (measure_mono (sdiff_subset_sdiff_right (subset_iUnion C (a, N)))).trans
      (hC_lt (a, N)).le
    have hinv : (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; norm_cast
    exact hle.trans (hinv ▸ (ENNReal.ofReal_le_ofReal hN.le).trans (by simp))
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : PontryaginDual G)
  obtain ⟨U₀, hU₀_sub, hU₀_open, h1U₀⟩ := mem_nhds_iff.mp hK₀_nhds
  have hK₀_pos : 0 < μDual K₀ :=
    (hU₀_open.measure_pos μDual ⟨1, h1U₀⟩).trans_le (measure_mono hU₀_sub)
  let K : α × ℕ → Set (PontryaginDual G) := fun p ↦
    (fun q : PontryaginDual G × PontryaginDual G ↦ q.1 * q.2⁻¹) '' (C p ×ˢ K₀)
  have hK_comp (p : α × ℕ) : IsCompact (K p) :=
    ((hC_comp p).prod hK₀_comp).image (continuous_fst.mul continuous_snd.inv)
  have hK_cover : (⋃ p : α × ℕ, K p) = Set.univ := by
    refine Set.eq_univ_of_forall fun ξ₀ ↦ ?_
    let S : Set (PontryaginDual G) := (fun ξ ↦ ξ₀ * ξ) '' K₀
    have hS_comp : IsCompact S := hK₀_comp.image (continuous_const_mul ξ₀)
    have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
    have hS_pos : 0 < μDual S := by
      have hpre : S = (fun ξ ↦ ξ₀⁻¹ * ξ) ⁻¹' K₀ := by
        ext ξ; simp only [S, mem_image, mem_preimage]
        exact ⟨fun ⟨k, hk, heq⟩ ↦ by rw [← heq, inv_mul_cancel_left]; exact hk,
          fun hk ↦ ⟨ξ₀⁻¹ * ξ, hk, mul_inv_cancel_left _ _⟩⟩
      rw [hpre, measure_preimage_mul]; exact hK₀_pos
    have hS_ae := (ae_restrict_littlewoodPaley_of_measure_ne_top hPF hS_meas
      hS_comp.measure_lt_top.ne).2
    rw [ae_restrict_iff' hS_meas] at hS_ae
    have hS_sdiff_Upos : μDual (S \ Upos) = 0 := by
      refine measure_mono_null
        (t := {ξ | ¬(ξ ∈ S → ‖B.χHat ξ‖ ^ 2 + (∑' i : ι, ‖B.ψHat i ξ‖ ^ 2) = 1)})
        (fun ξ ⟨hξS, hξU⟩ himp ↦ ?_) (ae_iff.mp hS_ae)
      simp only [Upos, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists,
        Classical.not_not] at hξU
      have h1 := himp hξS; simp [hξU.1, hξU.2] at h1
    have hS_sdiff_C : μDual (S \ ⋃ p : α × ℕ, C p) = 0 :=
      measure_mono_null (fun ξ ⟨h1, h2⟩ ↦ by
        by_cases hU : ξ ∈ Upos <;> [exact Or.inr ⟨hU, h2⟩; exact Or.inl ⟨h1, hU⟩])
        (measure_union_null hS_sdiff_Upos hUpos_diff_null)
    have hne : (S ∩ ⋃ p : α × ℕ, C p).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : S ⊆ S \ ⋃ p : α × ℕ, C p := fun ξ hξ ↦
        ⟨hξ, fun hC ↦ Set.notMem_empty ξ (hempty ▸ ⟨hξ, hC⟩)⟩
      exact hS_pos.ne' (measure_mono_null hsub hS_sdiff_C)
    rcases hne with ⟨ξ, ⟨k, hkK₀, rfl⟩, hξC⟩
    rcases mem_iUnion.mp hξC with ⟨p, hp⟩
    exact mem_iUnion.mpr ⟨p, (ξ₀ * k, k), ⟨hp, hkK₀⟩, by simp⟩
  have hae_of_cover {P : PontryaginDual G → Prop}
      (hP : ∀ p : α × ℕ, ∀ᵐ ξ ∂(μDual.restrict (K p)), P ξ) : ∀ᵐ ξ ∂μDual, P ξ := by
    filter_upwards [ae_all_iff.mpr fun p ↦
      (ae_restrict_iff' (hK_comp p).isClosed.measurableSet).mp (hP p)] with ξ hξ
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hK_cover.symm ▸ mem_univ ξ); exact hξ p hp
  refine ⟨hae_of_cover fun p ↦ (ae_restrict_littlewoodPaley_of_measure_ne_top hPF
      (hK_comp p).isClosed.measurableSet (hK_comp p).measure_lt_top.ne).1,
    hae_of_cover fun p ↦ (ae_restrict_littlewoodPaley_of_measure_ne_top hPF
      (hK_comp p).isClosed.measurableSet (hK_comp p).measure_lt_top.ne).2⟩

/-- **Equivalence of Semi-Discrete Parseval Frame (Eq. (7)) and Littlewood–Paley (Eq. (8))**
(Section III.A, lines 311–317). -/
theorem isSemiDiscreteParsevalFrame_iff_isLittlewoodPaley (B : LCAFilterBank μG ι) :
    B.IsSemiDiscreteParsevalFrame ↔ B.IsLittlewoodPaley :=
  ⟨IsSemiDiscreteParsevalFrame.isLittlewoodPaley, IsLittlewoodPaley.isSemiDiscreteParsevalFrame⟩

/-- Under Eq. (8), the induced LCA scattering CNN satisfies Assumption II.1. -/
theorem IsLittlewoodPaley.isEnergyConserving {B : LCAFilterBank μG ι}
    (hLP : B.IsLittlewoodPaley) : B.toFeatureExtractor.IsEnergyConserving :=
  hLP.isSemiDiscreteParsevalFrame.isEnergyConserving

/-- Under Eq. (8), $|\widehat{\chi}(\xi)|^2 = 1$ for $\mu_{\widehat{G}}$-a.e. $\xi \in \Gamma_\Psi$
(Appendix C, line 451). -/
theorem ae_norm_χHat_sq_eq_one_on_frequencyGap {B : LCAFilterBank μG ι}
    (hLP : B.IsLittlewoodPaley) :
    ∀ᵐ ξ ∂(PontryaginDual.plancherelMeasure μG), ξ ∈ B.frequencyGap → ‖B.χHat ξ‖ ^ 2 = 1 := by
  filter_upwards [hLP.2] with ξ hξ hξ_gap
  have hzero : (∑' i : ι, ‖B.ψHat i ξ‖ ^ 2) = 0 := by simp [(B.mem_frequencyGap_iff ξ).mp hξ_gap]
  linarith

/-- Under Eq. (8), $|\widehat{\chi}(\xi)| = 1$ a.e. on $\Gamma_\Psi$. -/
theorem ae_norm_χHat_eq_one_on_frequencyGap {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley) :
    ∀ᵐ ξ ∂(PontryaginDual.plancherelMeasure μG), ξ ∈ B.frequencyGap → ‖B.χHat ξ‖ = 1 := by
  filter_upwards [B.ae_norm_χHat_sq_eq_one_on_frequencyGap hLP] with ξ hξ hξ_gap
  nlinarith [hξ hξ_gap, norm_nonneg (B.χHat ξ)]

/-- Under Eq. (8), since $|\widehat{\chi}(\xi)|^2 = 1$ a.e. on $\Gamma_\Psi$ and
$\widehat{\chi} \in L^2(\widehat{G}, \mu_{\widehat{G}})$, the frequency gap $\Gamma_\Psi$
automatically has finite Plancherel Haar measure:
$\mu_{\widehat{G}}(\Gamma_\Psi) \le \|\chi\|_{L^2(G)}^2 < \infty$. -/
theorem IsLittlewoodPaley.measure_frequencyGap_lt_top {B : LCAFilterBank μG ι}
    (hLP : B.IsLittlewoodPaley) :
    (PontryaginDual.plancherelMeasure μG) B.frequencyGap < ∞ := by
  let μDual := PontryaginDual.plancherelMeasure μG
  have hχ_int : Integrable (fun ξ ↦ ‖B.χHat ξ‖ ^ 2) μDual :=
    (memLp_two_iff_integrable_sq_norm B.continuous_χHat.aestronglyMeasurable).mp B.memLp_two_χHat
  have hle : ∫⁻ ξ in B.frequencyGap, (1 : ℝ≥0∞) ∂μDual ≤
      ∫⁻ ξ, ENNReal.ofReal (‖B.χHat ξ‖ ^ 2) ∂μDual := by
    calc ∫⁻ ξ in B.frequencyGap, (1 : ℝ≥0∞) ∂μDual
        = ∫⁻ ξ in B.frequencyGap, ENNReal.ofReal (‖B.χHat ξ‖ ^ 2) ∂μDual := by
          refine setLIntegral_congr_fun_ae B.isClosed_frequencyGap.measurableSet ?_
          filter_upwards [B.ae_norm_χHat_sq_eq_one_on_frequencyGap hLP] with ξ hξ hξ_gap
          rw [hξ hξ_gap, ENNReal.ofReal_one]
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (‖B.χHat ξ‖ ^ 2) ∂μDual :=
          setLIntegral_le_lintegral B.frequencyGap _
  have hfin : ∫⁻ ξ, ENNReal.ofReal (‖B.χHat ξ‖ ^ 2) ∂μDual < ∞ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mp hχ_int.hasFiniteIntegral
  simpa [setLIntegral_one] using hle.trans_lt hfin

/-- Every singleton $\{\xi\} \subseteq \widehat{G}$ has finite Plancherel measure. -/
theorem plancherelMeasure_singleton_lt_top (ξ : PontryaginDual G) :
    (PontryaginDual.plancherelMeasure μG) {ξ} < ∞ := isCompact_singleton.measure_lt_top

/-- By Haar translation invariance, $\mu_{\widehat{G}}(\{\xi\}) = \mu_{\widehat{G}}(\{1\})$. -/
theorem plancherelMeasure_singleton_eq_one (ξ : PontryaginDual G) :
    (PontryaginDual.plancherelMeasure μG) {ξ} = (PontryaginDual.plancherelMeasure μG) {1} := by
  have hpre : ({1} : Set (PontryaginDual G)) = (fun χ ↦ ξ * χ) ⁻¹' {ξ} := by ext χ; simp
  rw [hpre, measure_preimage_mul]
end LittlewoodPaley

/-! ### Appendix C and Theorem III.2: Compact and Finite LCA Group Scattering -/

section CompactLCAGroup
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  {μG : Measure G} [μG.IsHaarMeasure] {ι : Type v} [Countable ι]

/-- When $G$ is compact, $\widehat{G}$ is discrete and $\mu_{\widehat{G}}(\{\xi\}) \ne 0$. -/
theorem plancherelMeasure_singleton_ne_zero (ξ : PontryaginDual G) :
    (PontryaginDual.plancherelMeasure μG) {ξ} ≠ 0 :=
  (isOpen_discrete {ξ}).measure_ne_zero _ (Set.singleton_nonempty ξ)

/-- When $G$ is compact, $0 < \mu_{\widehat{G}}(\{\xi\})$ for every $\xi \in \widehat{G}$. -/
theorem plancherelMeasure_singleton_pos (ξ : PontryaginDual G) :
    0 < (PontryaginDual.plancherelMeasure μG) {ξ} :=
  pos_iff_ne_zero.mpr (plancherelMeasure_singleton_ne_zero (μG := μG) ξ)

/-- On discrete $\widehat{G}$ of compact $G$, $\mu_{\widehat{G}}$-a.e. holds iff $\forall$ holds. -/
theorem ae_plancherelMeasure_iff_forall {P : PontryaginDual G → Prop} :
    (∀ᵐ ξ ∂(PontryaginDual.plancherelMeasure μG), P ξ) ↔ ∀ ξ : PontryaginDual G, P ξ := by
  refine ⟨fun h ξ ↦ ?_, Eventually.of_forall⟩
  by_contra hnot
  exact plancherelMeasure_singleton_ne_zero (μG := μG) ξ
    (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp h))

/-- When $G$ is compact, under Eq. (8) and Assumption III.1, $|\widehat{\chi}(1)|^2 = 1$. -/
theorem norm_χHat_one_sq_eq_one {B : LCAFilterBank μG ι}
    (hLP : B.IsLittlewoodPaley) (hGap : B.HasFrequencyGapNeighborhood) : ‖B.χHat 1‖ ^ 2 = 1 :=
  (ae_plancherelMeasure_iff_forall.mp (B.ae_norm_χHat_sq_eq_one_on_frequencyGap hLP)) 1
    (B.one_mem_frequencyGap hGap)

omit [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- When $G$ is compact, every $u \in L^2(G, \mu_G)$ is integrable ($L^2(G) \subseteq L^1(G)$). -/
theorem integrable_of_lp_of_compactSpace (u : Lp ℂ 2 μG) : Integrable (u : G → ℂ) μG :=
  (Lp.memLp u).integrable one_le_two

/-- When $G$ is compact, `lcaFourierEquiv μG u` agrees everywhere on $\widehat{G}$ with
`PontryaginDual.l1FourierTransform μG u`. -/
theorem lcaFourierEquiv_eq_l1FourierTransform_of_compactSpace
    (u : Lp ℂ 2 μG) (ξ : PontryaginDual G) :
    (lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ =
      PontryaginDual.l1FourierTransform μG u ξ := by
  have hu : (Lp.memLp u).toLp u = u := Lp.ext (Lp.memLp u).coeFn_toLp
  have hae := lcaFourierEquiv_toLp_ae μG (integrable_of_lp_of_compactSpace u) (Lp.memLp u)
  rw [hu] at hae; exact ae_plancherelMeasure_iff_forall.mp hae ξ

/-- When $G$ is compact, the Plancherel Fourier transform of `convOp μG hg u` equals
`(lcaFourierEquiv μG u) ξ * l1FourierTransform μG g ξ` for **every** $\xi \in \widehat{G}$. -/
theorem lcaFourierEquiv_convOp_eq_of_compactSpace {g : G → ℂ} (hg : Integrable g μG)
    (u : Lp ℂ 2 μG) (ξ : PontryaginDual G) :
    (lcaFourierEquiv μG (convOp μG hg u) : PontryaginDual G → ℂ) ξ =
      (lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ *
        PontryaginDual.l1FourierTransform μG g ξ :=
  ae_plancherelMeasure_iff_forall.mp (lcaFourierEquiv_convOp_ae μG hg u) ξ

omit [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- At $1 \in \widehat{G}$, the Fourier transform of $|u|$ equals $\int_G |u|\,\mathrm{d}\mu_G$
(Appendix C, line 458). -/
theorem l1FourierTransform_modulusLp_one (u : Lp ℂ 2 μG) :
    PontryaginDual.l1FourierTransform μG (modulusLp μG u) 1 = ((∫ x, ‖u x‖ ∂μG : ℝ) : ℂ) := by
  rw [PontryaginDual.l1FourierTransform_def]
  have h1 : (∫ x, (modulusLp μG u : G → ℂ) x * star ((1 : PontryaginDual G) x : ℂ) ∂μG) =
      ∫ x, ((‖u x‖ : ℝ) : ℂ) ∂μG :=
    integral_congr_ae ((coeFn_modulusLp μG u).mono fun _ hx ↦ by simp [hx])
  rw [h1]; exact Complex.ofRealCLM.integral_comp_comm (integrable_of_lp_of_compactSpace u).norm

/-- When $G$ is compact, $|\mathcal{F}(|u|)(1)|^2 = \|u\|_1^2$ (Appendix C, line 458). -/
theorem norm_lcaFourierEquiv_modulusLp_one_sq (u : Lp ℂ 2 μG) :
    ‖(lcaFourierEquiv μG (modulusLp μG u) : PontryaginDual G → ℂ) 1‖ ^ 2 =
      (∫ x, ‖u x‖ ∂μG) ^ 2 := by
  rw [lcaFourierEquiv_eq_l1FourierTransform_of_compactSpace (modulusLp μG u) 1,
    l1FourierTransform_modulusLp_one, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- **Appendix C, Eq. (15)**:
When $G$ is compact, $\mu_{\widehat{G}}(\{1\}) \cdot \|u\|_1^2 \le \||u| * \chi\|_2^2$. -/
theorem plancherelMeasure_one_mul_l1Norm_sq_le_norm_convOp_modulusLp_sq
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley)
    (hGap : B.HasFrequencyGapNeighborhood) (u : Lp ℂ 2 μG) :
    ((PontryaginDual.plancherelMeasure μG) {1}).toReal * (∫ x, ‖u x‖ ∂μG) ^ 2 ≤
      ‖convOp μG B.hχ₁ (modulusLp μG u)‖ ^ 2 := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let w := modulusLp μG u
  let φ : PontryaginDual G → ℝ :=
    fun ξ ↦ ‖(lcaFourierEquiv μG w : PontryaginDual G → ℂ) ξ‖ ^ 2 * ‖B.χHat ξ‖ ^ 2
  have hle : ∫ ξ in ({1} : Set (PontryaginDual G)), φ ξ ∂μDual ≤ ∫ ξ, φ ξ ∂μDual :=
    setIntegral_le_integral (integrable_norm_sq_lcaFourierEquiv_mul μG B.hχ₁ w)
      (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hconst : ∫ ξ in ({1} : Set (PontryaginDual G)), φ ξ ∂μDual =
      ∫ _ in ({1} : Set (PontryaginDual G)), φ 1 ∂μDual :=
    setIntegral_congr_fun isClosed_singleton.measurableSet fun ξ hξ ↦ by
      rw [Set.mem_singleton_iff.mp hξ]
  rw [hconst, setIntegral_const, Measure.real, smul_eq_mul] at hle; dsimp [φ, w] at hle
  rw [norm_χHat_one_sq_eq_one hLP hGap, mul_one, norm_lcaFourierEquiv_modulusLp_one_sq] at hle
  exact hle.trans_eq (norm_convOp_sq_eq_integral μG B.hχ₁ w).symm

/-- **Appendix C, Eq. (14)**:
When $G$ is compact, under Eq. (8) and Assumption III.1, if $\mathrm{supp}(\widehat{\psi}_i)
\subseteq K$ with $\#K \le S$, then $S^{-1} \|f * \psi_i\|_2^2 \le \||f * \psi_i| * \chi\|_2^2$. -/
theorem inv_mul_norm_convOp_sq_le_norm_convOp_modulusLp_sq
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley)
    (hGap : B.HasFrequencyGapNeighborhood) (i : ι) {K : Finset (PontryaginDual G)} {S : ℕ}
    (hsupp : Function.support (B.ψHat i) ⊆ (K : Set (PontryaginDual G))) (hcard : K.card ≤ S)
    (f : Lp ℂ 2 μG) :
    (S : ℝ)⁻¹ * ‖convOp μG (B.hψ₁ i) f‖ ^ 2 ≤
      ‖convOp μG B.hχ₁ (modulusLp μG (convOp μG (B.hψ₁ i) f))‖ ^ 2 := by
  by_cases hS0 : S = 0
  · rw [hS0, Nat.cast_zero, inv_zero, zero_mul]; exact sq_nonneg _
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  let μDual := PontryaginDual.plancherelMeasure μG
  let v : Lp ℂ 2 μG := convOp μG (B.hψ₁ i) f
  let V : Lp ℂ 2 μDual := lcaFourierEquiv μG v
  let L1v : ℝ := ∫ x, ‖v x‖ ∂μG
  have hV_le (ξ : PontryaginDual G) : ‖(V : PontryaginDual G → ℂ) ξ‖ ^ 2 ≤
      (K : Set (PontryaginDual G)).indicator (fun _ ↦ L1v ^ 2) ξ := by
    by_cases hξK : ξ ∈ (K : Set (PontryaginDual G))
    · rw [Set.indicator_of_mem hξK, lcaFourierEquiv_eq_l1FourierTransform_of_compactSpace v ξ]
      exact pow_le_pow_left₀ (norm_nonneg _) (PontryaginDual.norm_l1FourierTransform_le μG v ξ) 2
    · rw [Set.indicator_of_notMem hξK]
      have hψ0 : B.ψHat i ξ = 0 := Function.notMem_support.mp fun hm ↦ hξK (hsupp hm)
      have hV0 : (V : PontryaginDual G → ℂ) ξ = 0 := by
        change (lcaFourierEquiv μG (convOp μG (B.hψ₁ i) f) : PontryaginDual G → ℂ) ξ = 0
        rw [lcaFourierEquiv_convOp_eq_of_compactSpace (B.hψ₁ i) f ξ]
        change _ * B.ψHat i ξ = 0; rw [hψ0, mul_zero]
      simp [hV0]
  have hK_meas : MeasurableSet (K : Set (PontryaginDual G)) := K.measurableSet
  have hK_fin : μDual (K : Set (PontryaginDual G)) < ∞ := K.finite_toSet.isCompact.measure_lt_top
  have hnorm_v : ‖v‖ ^ 2 ≤ (μDual (K : Set (PontryaginDual G))).toReal * L1v ^ 2 := by
    calc ‖v‖ ^ 2 = ∫ ξ, ‖(V : PontryaginDual G → ℂ) ξ‖ ^ 2 ∂μDual := by
          rw [← (lcaFourierEquiv μG).norm_map v, norm_sq_lp_eq_integral V]
      _ ≤ ∫ ξ, (K : Set (PontryaginDual G)).indicator (fun _ ↦ L1v ^ 2) ξ ∂μDual :=
          integral_mono ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable V)).mp
            (Lp.memLp V)) ((integrableOn_const hK_fin.ne).integrable_indicator hK_meas) hV_le
      _ = (μDual (K : Set (PontryaginDual G))).toReal * L1v ^ 2 := by
          rw [integral_indicator_const _ hK_meas, Measure.real, smul_eq_mul]
  have hμK_le : μDual (K : Set (PontryaginDual G)) ≤ (S : ℝ≥0∞) * μDual {1} := by
    have hcov : (K : Set (PontryaginDual G)) = ⋃ ξ ∈ K, ({ξ} : Set (PontryaginDual G)) := by
      ext ξ; simp
    calc μDual (K : Set (PontryaginDual G))
        ≤ ∑ ξ ∈ K, μDual {ξ} := by rw [hcov]; exact measure_biUnion_finset_le K fun ξ ↦ {ξ}
      _ = ∑ _ξ ∈ K, μDual {1} :=
          Finset.sum_congr rfl fun ξ _ ↦ plancherelMeasure_singleton_eq_one (μG := μG) ξ
      _ = (K.card : ℝ≥0∞) * μDual {1} := by simp
      _ ≤ (S : ℝ≥0∞) * μDual {1} := by gcongr
  have hμK_toReal_le :
      (μDual (K : Set (PontryaginDual G))).toReal ≤ (S : ℝ) * (μDual {1}).toReal := by
    have htop : (S : ℝ≥0∞) * μDual {1} ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top S)
      (plancherelMeasure_singleton_lt_top (μG := μG) 1).ne
    calc (μDual (K : Set (PontryaginDual G))).toReal ≤ ((S : ℝ≥0∞) * μDual {1}).toReal :=
          (ENNReal.toReal_le_toReal hK_fin.ne htop).mpr hμK_le
      _ = (S : ℝ) * (μDual {1}).toReal := by simp [ENNReal.toReal_mul]
  refine (inv_mul_le_iff₀ hS_pos).mpr (hnorm_v.trans ?_)
  calc (μDual (K : Set (PontryaginDual G))).toReal * L1v ^ 2
      ≤ (S : ℝ) * ((μDual {1}).toReal * L1v ^ 2) := by
        linarith [mul_le_mul_of_nonneg_right hμK_toReal_le (sq_nonneg L1v)]
    _ ≤ (S : ℝ) * ‖convOp μG B.hχ₁ (modulusLp μG v)‖ ^ 2 := mul_le_mul_of_nonneg_left
        (plancherelMeasure_one_mul_l1Norm_sq_le_norm_convOp_modulusLp_sq hLP hGap v) hS_pos.le

/-- When $G$ is compact, under the hypotheses of Theorem III.2, every $g \in \mathcal{R}^{(N)}$
at depth $N \ge 1$ satisfies $S^{-1} \|g\|_2^2 \le \|g * \chi\|_2^2$ (Appendix C, lines 443–450). -/
theorem inv_mul_norm_sq_le_norm_A_sq_of_mem_layerRange
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley)
    (hGap : B.HasFrequencyGapNeighborhood) {S : ℕ}
    (hsupp : ∀ i : ι, ∃ K : Finset (PontryaginDual G),
      Function.support (B.ψHat i) ⊆ (K : Set (PontryaginDual G)) ∧ K.card ≤ S)
    {N : ℕ} (hN : 1 ≤ N) {g : Lp ℂ 2 μG} (hg : g ∈ B.toFeatureExtractor.layerRange N) :
    (S : ℝ)⁻¹ * ‖g‖ ^ 2 ≤ ‖B.toFeatureExtractor.A N g‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨i, u, -, rfl⟩ := B.exists_eq_modulusLp_convOp_of_mem_layerRange_succ m hg
  obtain ⟨K, hKi, hKcard⟩ := hsupp i
  simpa [toFeatureExtractor, norm_modulusLp] using
    inv_mul_norm_convOp_sq_le_norm_convOp_modulusLp_sq hLP hGap i hKi hKcard u

/-- When $G$ is compact and $\mathcal{R}^{(N)} \setminus \{0\}$ is nonempty ($N \ge 1$), the
layer-$N$ extraction ratio $\iota_N$ satisfies $\iota_N \ge S^{-1}$ (Appendix C, line 445). -/
theorem inv_le_iotaRatio_of_compactSpace
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley)
    (hGap : B.HasFrequencyGapNeighborhood) {S : ℕ}
    (hsupp : ∀ i : ι, ∃ K : Finset (PontryaginDual G),
      Function.support (B.ψHat i) ⊆ (K : Set (PontryaginDual G)) ∧ K.card ≤ S)
    {N : ℕ} (hN : 1 ≤ N) (hne : (B.toFeatureExtractor.layerRange N \ {0}).Nonempty) :
    (S : ℝ)⁻¹ ≤ B.toFeatureExtractor.iotaRatio N := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨g, ⟨hgR, hg0⟩, rfl⟩
  rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (Set.mem_singleton_iff.not.mp hg0)))]
  exact inv_mul_norm_sq_le_norm_A_sq_of_mem_layerRange hLP hGap hsupp hN hgR

/-- Layerwise energy contraction step for Theorem III.2: for every $N \ge 1$ and $f \in L^2(G)$,
$W_{N+1}(f) \le (1 - S^{-1}) W_N(f)$. -/
theorem layerEnergy_succ_le_one_sub_inv_mul_of_compactSpace
    {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame)
    (hGap : B.HasFrequencyGapNeighborhood) {S : ℕ}
    (hsupp : ∀ i : ι, ∃ K : Finset (PontryaginDual G),
      Function.support (B.ψHat i) ⊆ (K : Set (PontryaginDual G)) ∧ K.card ≤ S)
    {N : ℕ} (hN : 1 ≤ N) (f : Lp ℂ 2 μG) :
    B.toFeatureExtractor.layerEnergy (N + 1) f ≤
      (1 - (S : ℝ)⁻¹) * B.toFeatureExtractor.layerEnergy N f := by
  have hF := hPF.isEnergyConserving
  have h1 := B.toFeatureExtractor.layerEnergy_succ_le_tsum_sub hF N f
  have h2 : (∑' p : Path (fun _ ↦ ι) N,
        (‖B.toFeatureExtractor.propagate p f‖ ^ 2 -
          ‖B.toFeatureExtractor.A N (B.toFeatureExtractor.propagate p f)‖ ^ 2)) ≤
      ∑' p : Path (fun _ ↦ ι) N, (1 - (S : ℝ)⁻¹) * ‖B.toFeatureExtractor.propagate p f‖ ^ 2 := by
    refine Summable.tsum_le_tsum (fun p ↦ ?_)
      ((hF.summable_norm_propagate_sq N f).sub (hF.summable_norm_layerOutput_sq N f))
      ((hF.summable_norm_propagate_sq N f).mul_left (1 - (S : ℝ)⁻¹))
    linarith [inv_mul_norm_sq_le_norm_A_sq_of_mem_layerRange hPF.isLittlewoodPaley hGap hsupp hN
      (B.toFeatureExtractor.propagate_mem_layerRange p f)]
  rw [tsum_mul_left] at h2; exact le_trans h1 h2

/-- **Theorem III.2** (Section III.B, compact LCA group case):
Let $G$ be a compact LCA group, and let $\Psi \cup \{\chi\} \subseteq L^1(G) \cap L^2(G)$ be a
semi-discrete Parseval frame satisfying Assumption III.1. If $\#\mathrm{supp}(\widehat{\psi}_i)
\le S$ for all $i \in \iota$, then $W_N(f) \le (1 - S^{-1})^{N-1} (\|f\|^2 - \|f * \chi\|^2)$. -/
theorem layerEnergy_le_one_sub_inv_pow_of_compactSpace
    {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame)
    (hGap : B.HasFrequencyGapNeighborhood) {S : ℕ}
    (hsupp : ∀ i : ι, ∃ K : Finset (PontryaginDual G),
      Function.support (B.ψHat i) ⊆ (K : Set (PontryaginDual G)) ∧ K.card ≤ S)
    {N : ℕ} (hN : 1 ≤ N) (f : Lp ℂ 2 μG) :
    B.toFeatureExtractor.layerEnergy N f ≤
      (1 - (S : ℝ)⁻¹) ^ (N - 1) * (‖f‖ ^ 2 - ‖convOp μG B.hχ₁ f‖ ^ 2) := by
  have h1_sub_nonneg : 0 ≤ 1 - (S : ℝ)⁻¹ := by
    rcases eq_or_ne S 0 with rfl | hS
    · simp
    · linarith [inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hS) : (1 : ℝ) ≤ S)]
  rw [← hPF.layerEnergy_one_eq f]
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep := layerEnergy_succ_le_one_sub_inv_mul_of_compactSpace hPF hGap hsupp hk f
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ', mul_assoc]
    exact le_trans hstep (mul_le_mul_of_nonneg_left ih h1_sub_nonneg)
end CompactLCAGroup

/-! ### Finite LCA Group Specialization of Theorem III.2 (Section III.B, line 343) -/

section FiniteLCAGroup
private lemma ae_iff_forall_of_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {P : X → Prop} : (∀ᵐ x ∂μ, P x) ↔ ∀ x : X, P x := by
  refine ⟨fun h x ↦ ?_, Eventually.of_forall⟩
  by_contra hnot
  exact (isOpen_discrete {x}).measure_ne_zero μ (Set.singleton_nonempty x)
    (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp h))

private def lpLinearEquivPi {X : Type*} [Fintype X] [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] : Lp ℂ 2 μ ≃ₗ[ℂ] (X → ℂ) where
  toFun u := (u : X → ℂ)
  map_add' u v := funext (ae_iff_forall_of_discrete.mp (Lp.coeFn_add u v))
  map_smul' c u := funext (ae_iff_forall_of_discrete.mp (Lp.coeFn_smul c u))
  invFun f := ((continuous_of_discreteTopology (f := f)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)).toLp f
  left_inv u :=
    Lp.ext ((continuous_of_discreteTopology (f := (u : X → ℂ))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (u : X → ℂ))).coeFn_toLp
  right_inv f := funext (ae_iff_forall_of_discrete.mp
    ((continuous_of_discreteTopology).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)).coeFn_toLp)

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  {ι : Type v} [Countable ι]

/-- For any finite discrete abelian group $G$, $\#\widehat{G} = \#G$. -/
theorem card_pontryaginDual_eq_card (μG : Measure G) [μG.IsHaarMeasure] :
    Fintype.card (PontryaginDual G) = Fintype.card G := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let e : (G → ℂ) ≃ₗ[ℂ] (PontryaginDual G → ℂ) :=
    (lpLinearEquivPi μG).symm.trans
      ((lcaFourierEquiv μG).toLinearEquiv.trans (lpLinearEquivPi μDual))
  have hrank := e.finrank_eq
  rw [Module.finrank_pi (R := ℂ), Module.finrank_pi (R := ℂ)] at hrank; exact hrank.symm

/-- **Theorem III.2, finite LCA group specialization** (Section III.B, line 343):
When $G$ is a finite discrete abelian group, $\#\widehat{G} = \#G$,
$\#\mathrm{supp}(\widehat{\psi}_i) \le \#G - \#\Gamma_\Psi$, and for every
$S \ge \#G - \#\Gamma_\Psi$, $f \in L^2(G)$, and $N \ge 1$,
$W_N(f) \le (1 - S^{-1})^{N-1} \cdot (\|f\|^2 - \|f * \chi\|^2)$. -/
theorem layerEnergy_le_of_finite_lca
    {μG : Measure G} [μG.IsHaarMeasure] {B : LCAFilterBank μG ι}
    (hPF : B.IsSemiDiscreteParsevalFrame) (hGap : B.HasFrequencyGapNeighborhood)
    {S : ℕ} (hS : Fintype.card G - B.frequencyGap.ncard ≤ S)
    {N : ℕ} (hN : 1 ≤ N) (f : Lp ℂ 2 μG) :
    B.toFeatureExtractor.layerEnergy N f ≤
      (1 - (S : ℝ)⁻¹) ^ (N - 1) * (‖f‖ ^ 2 - ‖convOp μG B.hχ₁ f‖ ^ 2) := by
  classical
  refine layerEnergy_le_one_sub_inv_pow_of_compactSpace hPF hGap (fun i ↦ ?_) hN f
  refine ⟨(Function.support (B.ψHat i)).toFinset, fun ξ hξ ↦ Set.mem_toFinset.mpr hξ, ?_⟩
  have hsub : (Function.support (B.ψHat i)).toFinset ⊆ B.frequencyGap.toFinsetᶜ := fun ξ hξ ↦ by
    rw [Finset.mem_compl, Set.mem_toFinset, B.mem_frequencyGap_iff]
    exact fun h0 ↦ (Set.mem_toFinset.mp hξ) (h0 i)
  have hncard : B.frequencyGap.ncard = B.frequencyGap.toFinset.card :=
    Set.ncard_eq_toFinset_card' B.frequencyGap
  calc (Function.support (B.ψHat i)).toFinset.card
      ≤ (B.frequencyGap.toFinsetᶜ).card := Finset.card_le_card hsub
    _ = Fintype.card (PontryaginDual G) - B.frequencyGap.toFinset.card :=
        Finset.card_compl B.frequencyGap.toFinset
    _ = Fintype.card G - B.frequencyGap.ncard := by
        rw [card_pontryaginDual_eq_card μG, hncard]
    _ ≤ S := hS

/-- **Theorem III.2, finite LCA group choice of $S \le \#G - \#\Gamma_\Psi$** (Section III.B,
line 343): When $G$ is a finite discrete abelian group, one can choose
$S \le \#G - \#\Gamma_\Psi$ such that $\#\mathrm{supp}(\widehat{\psi}_i) \le S$ for all
$i \in \iota$ and $W_N(f) \le (1 - S^{-1})^{N-1} (\|f\|^2 - \|f * \chi\|^2)$. -/
theorem exists_support_bound_le_card_sub_frequencyGap
    {μG : Measure G} [μG.IsHaarMeasure] {B : LCAFilterBank μG ι}
    (hPF : B.IsSemiDiscreteParsevalFrame) (hGap : B.HasFrequencyGapNeighborhood) :
    ∃ S : ℕ, S ≤ Fintype.card G - B.frequencyGap.ncard ∧
      (∀ i : ι, ∃ K : Finset (PontryaginDual G),
        Function.support (B.ψHat i) ⊆ (K : Set (PontryaginDual G)) ∧ K.card ≤ S) ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ f : Lp ℂ 2 μG,
        B.toFeatureExtractor.layerEnergy N f ≤
          (1 - (S : ℝ)⁻¹) ^ (N - 1) * (‖f‖ ^ 2 - ‖convOp μG B.hχ₁ f‖ ^ 2) := by
  classical
  refine ⟨Fintype.card G - B.frequencyGap.ncard, le_rfl, fun i ↦ ?_, fun N hN f ↦
    layerEnergy_le_of_finite_lca hPF hGap le_rfl hN f⟩
  refine ⟨(Function.support (B.ψHat i)).toFinset, fun ξ hξ ↦ Set.mem_toFinset.mpr hξ, ?_⟩
  have hsub : (Function.support (B.ψHat i)).toFinset ⊆ B.frequencyGap.toFinsetᶜ := fun ξ hξ ↦ by
    rw [Finset.mem_compl, Set.mem_toFinset, B.mem_frequencyGap_iff]
    exact fun h0 ↦ (Set.mem_toFinset.mp hξ) (h0 i)
  have hncard : B.frequencyGap.ncard = B.frequencyGap.toFinset.card :=
    Set.ncard_eq_toFinset_card' B.frequencyGap
  calc (Function.support (B.ψHat i)).toFinset.card
      ≤ (B.frequencyGap.toFinsetᶜ).card := Finset.card_le_card hsub
    _ = Fintype.card (PontryaginDual G) - B.frequencyGap.toFinset.card :=
        Finset.card_compl B.frequencyGap.toFinset
    _ = Fintype.card G - B.frequencyGap.ncard := by
        rw [card_pontryaginDual_eq_card μG, hncard]
end FiniteLCAGroup

end LCAFilterBank

end Papers.arxiv_2502_15004
