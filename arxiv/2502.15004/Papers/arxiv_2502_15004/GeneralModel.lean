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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# General Feature Extraction Model and Energy Conservation

This module formalizes Sections II.A and II.B of Max Getter,
*"Digital implementations of deep feature extractors are intrinsically informative"*
(`arXiv:2502.15004v3`):

* `Path`: the layer-$\ell$ path space $\mathcal{P}^{(\ell)} = \mathcal{L}^{(1)} \times \cdots \times
  \mathcal{L}^{(\ell)}$ with empty path $\mathcal{P}^{(0)} = \{p_e\}$.
* `FeatureExtractor`: the general deep feature extractor model over Hilbert spaces
  $\mathcal{H}^{(\ell)} = L^2(\mathcal{M}^{(\ell)})$, with forwarding operators
  $L \in \mathcal{L}^{(\ell)}$, nonexpansive zero-preserving nonlinearities $\sigma^{(\ell)}$,
  and output operators $A^{(\ell)}$.
* `FeatureExtractor.propagate` ($U[p]$), `FeatureExtractor.layerOutput` ($S[p] = A^{(\ell)} U[p]$),
  `FeatureExtractor.layerEnergy` ($W_N(f)$), and `FeatureExtractor.outputLayerEnergy`.
* `FeatureExtractor.IsEnergyConserving`: Assumption II.1.
* Proposition II.2: layerwise energy inequality (Eq. (1)),
  cumulative energy conservation (Eq. (2)), and nonexpansiveness of the total feature map
  $S : \mathcal{H} \to \ell^2(\mathcal{P}, \mathcal{H}^{(\ell)})$.
* Remark II.3: lower frame bounds and two-sided energy conservation.
* Telescoping tail bound and the layerwise extraction ratio $\iota_N$ (Eqs. (3)–(5)).
-/

public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace Papers.arxiv_2502_15004

noncomputable section

universe u v

/-! ### Path Spaces $\mathcal{P}^{(\ell)}$ -/

/-- A path of length `ℓ` through a layered family of operator index sets `ι : ℕ → Type v`.
In Section II.A, `Path ι 0` represents $\mathcal{P}^{(0)} = \{p_e\}$ and `Path ι ℓ` represents
$\mathcal{P}^{(\ell)} = \mathcal{L}^{(1)} \times \cdots \times \mathcal{L}^{(\ell)}$. -/
inductive Path (ι : ℕ → Type v) : ℕ → Type v
  | nil : Path ι 0
  | snoc {ℓ : ℕ} (p : Path ι ℓ) (i : ι ℓ) : Path ι (ℓ + 1)

/-- The depth-zero path space $\mathcal{P}^{(0)} = \{p_e\}$ has a unique element `Path.nil`. -/
instance instUniquePathZero (ι : ℕ → Type v) : Unique (Path ι 0) where
  default := .nil
  uniq p := by cases p; rfl

@[simp] theorem Path.default_zero (ι : ℕ → Type v) : (default : Path ι 0) = Path.nil := rfl

/-- Equivalence between `Path ι 0` and `PUnit`. -/
@[expose] def pathZeroEquiv (ι : ℕ → Type v) : Path ι 0 ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := .nil
  left_inv p := by cases p; rfl
  right_inv _ := rfl

/-- Canonical equivalence $\mathcal{P}^{(\ell+1)} \simeq \mathcal{P}^{(\ell)} \times
\mathcal{L}^{(\ell+1)}$. -/
@[expose] def pathSuccEquiv (ι : ℕ → Type v) (ℓ : ℕ) : Path ι (ℓ + 1) ≃ Path ι ℓ × ι ℓ where
  toFun | .snoc q i => (q, i)
  invFun qi := .snoc qi.1 qi.2
  left_inv p := by cases p; rfl
  right_inv := fun ⟨_, _⟩ => rfl

@[simp] theorem pathSuccEquiv_apply {ι : ℕ → Type v} {ℓ : ℕ} (p : Path ι ℓ) (i : ι ℓ) :
    pathSuccEquiv ι ℓ (.snoc p i) = (p, i) := rfl

@[simp] theorem pathSuccEquiv_symm_apply {ι : ℕ → Type v} {ℓ : ℕ} (qi : Path ι ℓ × ι ℓ) :
    (pathSuccEquiv ι ℓ).symm qi = .snoc qi.1 qi.2 := rfl

/-- If each layer index set `ι ℓ` is countable, then `Path ι ℓ` is countable for every `ℓ`. -/
instance instCountablePath (ι : ℕ → Type v) [∀ ℓ, Countable (ι ℓ)] :
    ∀ ℓ : ℕ, Countable (Path ι ℓ)
  | 0 => inferInstance
  | ℓ + 1 =>
    have : Countable (Path ι ℓ) := instCountablePath ι ℓ
    Countable.of_equiv (Path ι ℓ × ι ℓ) (pathSuccEquiv ι ℓ).symm

/-- If each layer index set `ι ℓ` is finite, then `Path ι ℓ` is finite for every `ℓ`. -/
instance instFintypePath (ι : ℕ → Type v) [∀ ℓ, Fintype (ι ℓ)] :
    ∀ ℓ : ℕ, Fintype (Path ι ℓ)
  | 0 => Fintype.ofEquiv PUnit.{1} (pathZeroEquiv ι).symm
  | ℓ + 1 =>
    have : Fintype (Path ι ℓ) := instFintypePath ι ℓ
    Fintype.ofEquiv (Path ι ℓ × ι ℓ) (pathSuccEquiv ι ℓ).symm

/-- If the operator index set at layer `ℓ` is empty, then there are no paths of length `ℓ + 1`. -/
instance instIsEmptyPathSucc (ι : ℕ → Type v) (ℓ : ℕ) [IsEmpty (ι ℓ)] :
    IsEmpty (Path ι (ℓ + 1)) :=
  Function.isEmpty (fun p : Path ι (ℓ + 1) ↦ (pathSuccEquiv ι ℓ p).2)

/-! ### Section II.A: General Model for Feature Extraction -/

/-- A general deep feature extractor over a sequence of measure spaces
$\mathcal{M}^{(\ell)} = (M^{(\ell)}, \mathfrak{M}^{(\ell)}, \mu^{(\ell)})$ and Hilbert spaces
$\mathcal{H}^{(\ell)} := L^2(\mathcal{M}^{(\ell)})$ (Section II.A). -/
structure FeatureExtractor (M : ℕ → Type u) [∀ ℓ, MeasurableSpace (M ℓ)]
    (μ : ∀ ℓ, Measure (M ℓ)) (ι : ℕ → Type v) [∀ ℓ, Countable (ι ℓ)] where
  /-- The family of bounded linear operators forwarding signals from layer `ℓ` to `ℓ + 1`. -/
  L : ∀ ℓ : ℕ, ι ℓ → (Lp ℂ 2 (μ ℓ) →L[ℂ] Lp ℂ 2 (μ (ℓ + 1)))
  /-- The nonexpansive nonlinearity at layer `ℓ + 1`. -/
  σ : ∀ ℓ : ℕ, Lp ℂ 2 (μ (ℓ + 1)) → Lp ℂ 2 (μ (ℓ + 1))
  /-- Each `σ ℓ` is `1`-Lipschitz (nonexpansive). -/
  lipschitz_σ : ∀ ℓ : ℕ, LipschitzWith 1 (σ ℓ)
  /-- Each `σ ℓ` fixes `0`: `σ ℓ 0 = 0`. -/
  map_zero_σ : ∀ ℓ : ℕ, σ ℓ 0 = 0
  /-- The output-generating bounded linear operator at layer depth `ℓ ≥ 0`. -/
  A : ∀ ℓ : ℕ, Lp ℂ 2 (μ ℓ) →L[ℂ] Lp ℂ 2 (μ ℓ)

namespace FeatureExtractor

variable {M : ℕ → Type u} [∀ ℓ, MeasurableSpace (M ℓ)] {μ : ∀ ℓ, Measure (M ℓ)}
variable {ι : ℕ → Type v} [∀ ℓ, Countable (ι ℓ)]

/-- Nonexpansiveness of $\sigma^{(\ell+1)}$:
$\|\sigma^{(\ell+1)} f - \sigma^{(\ell+1)} g\| \le \|f - g\|$. -/
theorem norm_σ_sub_le (F : FeatureExtractor M μ ι) (ℓ : ℕ) (f g : Lp ℂ 2 (μ (ℓ + 1))) :
    ‖F.σ ℓ f - F.σ ℓ g‖ ≤ ‖f - g‖ := by
  simpa [dist_eq_norm] using (F.lipschitz_σ ℓ).dist_le_mul f g

/-- Since $\sigma^{(\ell+1)}$ is nonexpansive and $\sigma^{(\ell+1)}(0) = 0$, it is
norm-decreasing: $\|\sigma^{(\ell+1)} f\| \le \|f\|$. -/
theorem norm_σ_le (F : FeatureExtractor M μ ι) (ℓ : ℕ) (f : Lp ℂ 2 (μ (ℓ + 1))) :
    ‖F.σ ℓ f‖ ≤ ‖f‖ := by simpa [F.map_zero_σ ℓ] using F.norm_σ_sub_le ℓ f 0

/-- Path propagation operator $U[p] : \mathcal{H}^{(0)} \to \mathcal{H}^{(\ell)}$ along a path
$p \in \mathcal{P}^{(\ell)}$. -/
@[expose] def propagate (F : FeatureExtractor M μ ι) :
    ∀ {ℓ : ℕ}, Path ι ℓ → Lp ℂ 2 (μ 0) → Lp ℂ 2 (μ ℓ)
  | 0, .nil, f => f
  | _ + 1, .snoc p i, f => F.σ _ (F.L _ i (F.propagate p f))

@[simp] theorem propagate_nil (F : FeatureExtractor M μ ι) (f : Lp ℂ 2 (μ 0)) :
    F.propagate Path.nil f = f := rfl

@[simp] theorem propagate_snoc (F : FeatureExtractor M μ ι) {ℓ : ℕ} (p : Path ι ℓ) (i : ι ℓ)
    (f : Lp ℂ 2 (μ 0)) :
    F.propagate (Path.snoc p i) f = F.σ ℓ (F.L ℓ i (F.propagate p f)) := rfl

@[simp] theorem propagate_zero (F : FeatureExtractor M μ ι) :
    ∀ {ℓ : ℕ} (p : Path ι ℓ), F.propagate p 0 = 0 := by
  intro ℓ p
  induction p with
  | nil => rfl
  | snoc p i ih => simp [F.propagate_snoc, ih, F.map_zero_σ]

/-- Path output operator $S[p] f := A^{(\ell)} U[p] f$ for $p \in \mathcal{P}^{(\ell)}$. -/
@[expose] def layerOutput (F : FeatureExtractor M μ ι) {ℓ : ℕ} (p : Path ι ℓ)
    (f : Lp ℂ 2 (μ 0)) : Lp ℂ 2 (μ ℓ) := F.A ℓ (F.propagate p f)

theorem layerOutput_def (F : FeatureExtractor M μ ι) {ℓ : ℕ} (p : Path ι ℓ)
    (f : Lp ℂ 2 (μ 0)) : F.layerOutput p f = F.A ℓ (F.propagate p f) := rfl

@[simp] theorem layerOutput_nil (F : FeatureExtractor M μ ι) (f : Lp ℂ 2 (μ 0)) :
    F.layerOutput Path.nil f = F.A 0 f := rfl

@[simp] theorem layerOutput_zero (F : FeatureExtractor M μ ι) {ℓ : ℕ} (p : Path ι ℓ) :
    F.layerOutput p 0 = 0 := by simp [F.layerOutput_def]

/-- The set of all feature outputs $Sf := \{S[p]f : \ell \ge 0, p \in \mathcal{P}^{(\ell)}\}$. -/
def featureOutputSet (F : FeatureExtractor M μ ι) (f : Lp ℂ 2 (μ 0)) :
    Set (Σ ℓ : ℕ, Lp ℂ 2 (μ ℓ)) :=
  {x | ∃ (ℓ : ℕ) (p : Path ι ℓ), x = ⟨ℓ, F.layerOutput p f⟩}

/-- The internal energy at layer depth $N$:
$W_N(f) := \sum_{p \in \mathcal{P}^{(N)}} \|U[p]f\|^2$. -/
@[expose] def layerEnergy (F : FeatureExtractor M μ ι) (N : ℕ) (f : Lp ℂ 2 (μ 0)) : ℝ :=
  ∑' p : Path ι N, ‖F.propagate p f‖ ^ 2

theorem layerEnergy_def (F : FeatureExtractor M μ ι) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy N f = ∑' p : Path ι N, ‖F.propagate p f‖ ^ 2 := rfl

@[simp] theorem layerEnergy_zero_left (F : FeatureExtractor M μ ι) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy 0 f = ‖f‖ ^ 2 := by rw [F.layerEnergy_def, tsum_fintype]; simp

@[simp] theorem layerEnergy_zero_right (F : FeatureExtractor M μ ι) (N : ℕ) :
    F.layerEnergy N 0 = 0 := by simp [F.layerEnergy_def]

theorem layerEnergy_nonneg (F : FeatureExtractor M μ ι) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    0 ≤ F.layerEnergy N f := by
  simpa [F.layerEnergy_def] using tsum_nonneg fun _ ↦ sq_nonneg _

/-- The output energy extracted at layer depth $N$: $\sum_{p \in \mathcal{P}^{(N)}} \|S[p]f\|^2$. -/
@[expose] def outputLayerEnergy (F : FeatureExtractor M μ ι) (N : ℕ) (f : Lp ℂ 2 (μ 0)) : ℝ :=
  ∑' p : Path ι N, ‖F.layerOutput p f‖ ^ 2

theorem outputLayerEnergy_def (F : FeatureExtractor M μ ι) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    F.outputLayerEnergy N f = ∑' p : Path ι N, ‖F.layerOutput p f‖ ^ 2 := rfl

@[simp] theorem outputLayerEnergy_zero_left (F : FeatureExtractor M μ ι) (f : Lp ℂ 2 (μ 0)) :
    F.outputLayerEnergy 0 f = ‖F.A 0 f‖ ^ 2 := by rw [outputLayerEnergy, tsum_fintype]; simp

@[simp] theorem outputLayerEnergy_zero_right (F : FeatureExtractor M μ ι) (N : ℕ) :
    F.outputLayerEnergy N 0 = 0 := by simp [outputLayerEnergy]

theorem outputLayerEnergy_nonneg (F : FeatureExtractor M μ ι) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    0 ≤ F.outputLayerEnergy N f := by
  simpa [F.outputLayerEnergy_def] using tsum_nonneg fun _ ↦ sq_nonneg _

/-! ### Section II.B: Assumption II.1 (Frame-Analog Energy Conservation Condition) -/

/-- **Assumption II.1**:
For every $\ell \in \mathbb{N}_0$ and $h \in \mathcal{H}^{(\ell)}$, the family
$\{\|L h\|^2\}_{L \in \mathcal{L}^{(\ell+1)}}$ is summable and
$\|A^{(\ell)} h\|^2 + \sum_{L \in \mathcal{L}^{(\ell+1)}} \|L h\|^2 \le \|h\|^2$. -/
@[expose] def IsEnergyConserving (F : FeatureExtractor M μ ι) : Prop :=
  ∀ (ℓ : ℕ) (h : Lp ℂ 2 (μ ℓ)),
    Summable (fun i : ι ℓ ↦ ‖F.L ℓ i h‖ ^ 2) ∧
    ‖F.A ℓ h‖ ^ 2 + ∑' i : ι ℓ, ‖F.L ℓ i h‖ ^ 2 ≤ ‖h‖ ^ 2

theorem isEnergyConserving_def (F : FeatureExtractor M μ ι) :
    F.IsEnergyConserving ↔
      ∀ (ℓ : ℕ) (h : Lp ℂ 2 (μ ℓ)),
        Summable (fun i : ι ℓ ↦ ‖F.L ℓ i h‖ ^ 2) ∧
        ‖F.A ℓ h‖ ^ 2 + ∑' i : ι ℓ, ‖F.L ℓ i h‖ ^ 2 ≤ ‖h‖ ^ 2 := by rfl

@[simp] theorem isEnergyConserving_iff (F : FeatureExtractor M μ ι) :
    F.IsEnergyConserving ↔
      ∀ (ℓ : ℕ) (h : Lp ℂ 2 (μ ℓ)),
        Summable (fun i : ι ℓ ↦ ‖F.L ℓ i h‖ ^ 2) ∧
        ‖F.A ℓ h‖ ^ 2 + ∑' i : ι ℓ, ‖F.L ℓ i h‖ ^ 2 ≤ ‖h‖ ^ 2 := by rfl

/-- Under Assumption II.1, $\|A^{(\ell)} h\|^2 \le \|h\|^2$ for all $h \in \mathcal{H}^{(\ell)}$. -/
theorem IsEnergyConserving.norm_A_sq_le {F : FeatureExtractor M μ ι}
    (hF : F.IsEnergyConserving) (ℓ : ℕ) (h : Lp ℂ 2 (μ ℓ)) : ‖F.A ℓ h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  have hsum : 0 ≤ ∑' i : ι ℓ, ‖F.L ℓ i h‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  linarith [(hF ℓ h).2]

/-- Under Assumption II.1, $\|A^{(\ell)} h\| \le \|h\|$ for all $h \in \mathcal{H}^{(\ell)}$. -/
theorem IsEnergyConserving.norm_A_le {F : FeatureExtractor M μ ι}
    (hF : F.IsEnergyConserving) (ℓ : ℕ) (h : Lp ℂ 2 (μ ℓ)) : ‖F.A ℓ h‖ ≤ ‖h‖ := by
  nlinarith [hF.norm_A_sq_le ℓ h, norm_nonneg (F.A ℓ h), norm_nonneg h]

/-- Under Assumption II.1, $\|A^{(\ell)}\| \le 1$. -/
theorem IsEnergyConserving.opNorm_A_le_one {F : FeatureExtractor M μ ι}
    (hF : F.IsEnergyConserving) (ℓ : ℕ) : ‖F.A ℓ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by simpa using hF.norm_A_le ℓ h

/-- Under Assumption II.1, $i \mapsto \|\sigma^{(\ell+1)}(L_i u) - \sigma^{(\ell+1)}(L_i v)\|^2$
is summable. -/
theorem IsEnergyConserving.summable_norm_σ_L_sub_sq {F : FeatureExtractor M μ ι}
    (hF : F.IsEnergyConserving) (ℓ : ℕ) (u v : Lp ℂ 2 (μ ℓ)) :
    Summable (fun i : ι ℓ ↦ ‖F.σ ℓ (F.L ℓ i u) - F.σ ℓ (F.L ℓ i v)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (hF ℓ (u - v)).1
  have hlip := F.norm_σ_sub_le ℓ (F.L ℓ i u) (F.L ℓ i v)
  rw [← map_sub] at hlip
  exact pow_le_pow_left₀ (norm_nonneg _) hlip 2

/-- Under Assumption II.1, for any $u, v \in \mathcal{H}^{(\ell)}$,
$\|A^{(\ell)} u - A^{(\ell)} v\|^2 + \sum_i \|\sigma^{(\ell+1)}(L_i u) -
\sigma^{(\ell+1)}(L_i v)\|^2 \le \|u - v\|^2$. -/
theorem IsEnergyConserving.norm_A_sub_sq_add_tsum_norm_σ_L_sub_sq_le
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (ℓ : ℕ) (u v : Lp ℂ 2 (μ ℓ)) :
    ‖F.A ℓ u - F.A ℓ v‖ ^ 2 +
      (∑' i : ι ℓ, ‖F.σ ℓ (F.L ℓ i u) - F.σ ℓ (F.L ℓ i v)‖ ^ 2) ≤ ‖u - v‖ ^ 2 := by
  have h1 :
      ∑' i : ι ℓ, ‖F.σ ℓ (F.L ℓ i u) - F.σ ℓ (F.L ℓ i v)‖ ^ 2 ≤
        ∑' i : ι ℓ, ‖F.L ℓ i (u - v)‖ ^ 2 := by
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (hF.summable_norm_σ_L_sub_sq ℓ u v)
      (hF ℓ (u - v)).1
    have hlip := F.norm_σ_sub_le ℓ (F.L ℓ i u) (F.L ℓ i v)
    rw [← map_sub] at hlip
    exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have h2 := (hF ℓ (u - v)).2
  rw [map_sub] at h2
  linarith

/-- Under Assumption II.1, $p \mapsto \|U[p]f - U[p]g\|^2$ is summable over
$p \in \mathcal{P}^{(N)}$ for every $N \in \mathbb{N}$. -/
theorem IsEnergyConserving.summable_norm_propagate_sub_sq
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) :
    ∀ (N : ℕ) (f g : Lp ℂ 2 (μ 0)),
      Summable (fun p : Path ι N ↦ ‖F.propagate p f - F.propagate p g‖ ^ 2)
  | 0, f, g => Summable.of_finite
  | N + 1, f, g => by
    rw [← (pathSuccEquiv ι N).symm.summable_iff, Function.comp_def,
      summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun p ↦ ?_, ?_⟩
    · simpa using hF.summable_norm_σ_L_sub_sq N (F.propagate p f) (F.propagate p g)
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (fun p ↦ ?_)
        (hF.summable_norm_propagate_sub_sq N f g)
      have hle := hF.norm_A_sub_sq_add_tsum_norm_σ_L_sub_sq_le N
        (F.propagate p f) (F.propagate p g)
      simpa using le_trans (le_add_of_nonneg_left (sq_nonneg _)) hle

/-- Under Assumption II.1, $p \mapsto \|U[p]f\|^2$ is summable over $p \in \mathcal{P}^{(N)}$. -/
theorem IsEnergyConserving.summable_norm_propagate_sq
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    Summable (fun p : Path ι N ↦ ‖F.propagate p f‖ ^ 2) := by
  simpa using hF.summable_norm_propagate_sub_sq N f 0

/-- Under Assumption II.1, $p \mapsto \|S[p]f - S[p]g\|^2$ is summable over
$p \in \mathcal{P}^{(N)}$. -/
theorem IsEnergyConserving.summable_norm_layerOutput_sub_sq
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f g : Lp ℂ 2 (μ 0)) :
    Summable (fun p : Path ι N ↦ ‖F.layerOutput p f - F.layerOutput p g‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ ?_)
    (hF.summable_norm_propagate_sub_sq N f g)
  simpa [layerOutput, map_sub] using hF.norm_A_sq_le N (F.propagate p f - F.propagate p g)

/-- Under Assumption II.1, $p \mapsto \|S[p]f\|^2$ is summable over $p \in \mathcal{P}^{(N)}$. -/
theorem IsEnergyConserving.summable_norm_layerOutput_sq
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    Summable (fun p : Path ι N ↦ ‖F.layerOutput p f‖ ^ 2) := by
  simpa using hF.summable_norm_layerOutput_sub_sq N f 0

/-! ### Specializations: Finite-Depth Networks and Feedforward Networks (Section II.B) -/

/-- In a finite-depth network where $\mathcal{P}^{(N)} = \emptyset$, $W_N(f) = 0$. -/
theorem layerEnergy_eq_zero_of_isEmpty (F : FeatureExtractor M μ ι) (N : ℕ)
    [IsEmpty (Path ι N)] (f : Lp ℂ 2 (μ 0)) : F.layerEnergy N f = 0 := by
  simp [F.layerEnergy_def]

/-- In a finite-depth network where $\mathcal{P}^{(N)} = \emptyset$, the layer-$N$ output energy
vanishes. -/
theorem outputLayerEnergy_eq_zero_of_isEmpty (F : FeatureExtractor M μ ι) (N : ℕ)
    [IsEmpty (Path ι N)] (f : Lp ℂ 2 (μ 0)) : F.outputLayerEnergy N f = 0 := by
  simp [outputLayerEnergy]

/-- A standard feedforward neural network $f^{(\ell)} = \sigma^{(\ell)}(W^{(\ell)} f^{(\ell-1)})$
with single operator family $\mathcal{L}^{(\ell)} = \{W^{(\ell)}\}$ (indexed by `PUnit`) and
output operators $A^{(\ell)}$ (Section II.B, line 170). -/
@[expose] def feedforward (W : ∀ ℓ : ℕ, Lp ℂ 2 (μ ℓ) →L[ℂ] Lp ℂ 2 (μ (ℓ + 1)))
    (σ : ∀ ℓ : ℕ, Lp ℂ 2 (μ (ℓ + 1)) → Lp ℂ 2 (μ (ℓ + 1)))
    (lipschitz_σ : ∀ ℓ : ℕ, LipschitzWith 1 (σ ℓ)) (map_zero_σ : ∀ ℓ : ℕ, σ ℓ 0 = 0)
    (A : ∀ ℓ : ℕ, Lp ℂ 2 (μ ℓ) →L[ℂ] Lp ℂ 2 (μ ℓ)) :
    FeatureExtractor M μ (fun _ ↦ PUnit) where
  L ℓ _ := W ℓ
  σ := σ
  lipschitz_σ := lipschitz_σ
  map_zero_σ := map_zero_σ
  A := A

/-- A feedforward network satisfies Assumption II.1 whenever
$\|A^{(\ell)} h\|^2 + \|W^{(\ell)} h\|^2 \le \|h\|^2$ for all $\ell$ and $h$. -/
theorem isEnergyConserving_feedforward
    (W : ∀ ℓ : ℕ, Lp ℂ 2 (μ ℓ) →L[ℂ] Lp ℂ 2 (μ (ℓ + 1)))
    (σ : ∀ ℓ : ℕ, Lp ℂ 2 (μ (ℓ + 1)) → Lp ℂ 2 (μ (ℓ + 1)))
    (lipschitz_σ : ∀ ℓ : ℕ, LipschitzWith 1 (σ ℓ)) (map_zero_σ : ∀ ℓ : ℕ, σ ℓ 0 = 0)
    (A : ∀ ℓ : ℕ, Lp ℂ 2 (μ ℓ) →L[ℂ] Lp ℂ 2 (μ ℓ))
    (hWA : ∀ ℓ (h : Lp ℂ 2 (μ ℓ)), ‖A ℓ h‖ ^ 2 + ‖W ℓ h‖ ^ 2 ≤ ‖h‖ ^ 2) :
    (feedforward W σ lipschitz_σ map_zero_σ A).IsEnergyConserving := fun ℓ h ↦
  ⟨Summable.of_finite, by simpa [feedforward, tsum_fintype] using hWA ℓ h⟩

/-! ### Proposition II.2: Layerwise Energy Inequality, Energy Conservation, and Nonexpansiveness -/

/-- Difference-form of **Proposition II.2, Eq. (1)** for $f, g \in \mathcal{H}$. -/
theorem tsum_norm_layerOutput_sub_sq_add_tsum_norm_propagate_sub_sq_succ_le
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f g : Lp ℂ 2 (μ 0)) :
    (∑' p : Path ι N, ‖F.layerOutput p f - F.layerOutput p g‖ ^ 2) +
      (∑' p : Path ι (N + 1), ‖F.propagate p f - F.propagate p g‖ ^ 2) ≤
      ∑' p : Path ι N, ‖F.propagate p f - F.propagate p g‖ ^ 2 := by
  have hEquiv :
      (∑' p : Path ι (N + 1), ‖F.propagate p f - F.propagate p g‖ ^ 2) =
        ∑' p : Path ι N, ∑' i : ι N,
          ‖F.σ N (F.L N i (F.propagate p f)) - F.σ N (F.L N i (F.propagate p g))‖ ^ 2 := by
    rw [← (pathSuccEquiv ι N).symm.tsum_eq]
    have hprod :
        Summable (fun qi : Path ι N × ι N ↦
          ‖F.propagate ((pathSuccEquiv ι N).symm qi) f -
            F.propagate ((pathSuccEquiv ι N).symm qi) g‖ ^ 2) :=
      (pathSuccEquiv ι N).symm.summable_iff.mpr
        (hF.summable_norm_propagate_sub_sq (N + 1) f g)
    simpa [Function.comp_def] using hprod.tsum_prod
  rw [hEquiv]
  have hsum_inner :
      Summable (fun p : Path ι N ↦
        ∑' i : ι N,
          ‖F.σ N (F.L N i (F.propagate p f)) - F.σ N (F.L N i (F.propagate p g))‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (fun p ↦ ?_)
      (hF.summable_norm_propagate_sub_sq N f g)
    have hle := hF.norm_A_sub_sq_add_tsum_norm_σ_L_sub_sq_le N
      (F.propagate p f) (F.propagate p g)
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) hle
  rw [← (hF.summable_norm_layerOutput_sub_sq N f g).tsum_add hsum_inner]
  refine Summable.tsum_le_tsum (fun p ↦ ?_)
    ((hF.summable_norm_layerOutput_sub_sq N f g).add hsum_inner)
    (hF.summable_norm_propagate_sub_sq N f g)
  simpa [layerOutput] using
    hF.norm_A_sub_sq_add_tsum_norm_σ_L_sub_sq_le N (F.propagate p f) (F.propagate p g)

/-- **Proposition II.2, Eq. (1)**:
$\sum_{p \in \mathcal{P}^{(N)}} \|S[p]f\|^2 + W_{N+1}(f) \le W_N(f)$. -/
theorem outputLayerEnergy_add_layerEnergy_succ_le
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    F.outputLayerEnergy N f + F.layerEnergy (N + 1) f ≤ F.layerEnergy N f := by
  simpa [outputLayerEnergy, layerEnergy] using
    tsum_norm_layerOutput_sub_sq_add_tsum_norm_propagate_sub_sq_succ_le hF N f 0

/-- Under Assumption II.1, $W_{N+1}(f) \le W_N(f)$. -/
theorem layerEnergy_succ_le
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy (N + 1) f ≤ F.layerEnergy N f := by
  linarith [outputLayerEnergy_add_layerEnergy_succ_le hF N f, F.outputLayerEnergy_nonneg N f]

/-- Difference-form of **Proposition II.2, Eq. (2)** for $f, g \in \mathcal{H}$. -/
theorem sum_tsum_norm_layerOutput_sub_sq_add_tsum_norm_propagate_sub_sq_le
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f g : Lp ℂ 2 (μ 0)) :
    (∑ n ∈ Finset.range N, ∑' p : Path ι n, ‖F.layerOutput p f - F.layerOutput p g‖ ^ 2) +
      (∑' p : Path ι N, ‖F.propagate p f - F.propagate p g‖ ^ 2) ≤ ‖f - g‖ ^ 2 := by
  induction N with
  | zero => rw [Finset.range_zero, Finset.sum_empty, zero_add, tsum_fintype]; simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    linarith [tsum_norm_layerOutput_sub_sq_add_tsum_norm_propagate_sub_sq_succ_le hF N f g]

/-- **Proposition II.2, Eq. (2)**:
$\sum_{n=0}^{N-1} \sum_{p \in \mathcal{P}^{(n)}} \|S[p]f\|^2 + W_N(f) \le \|f\|^2$. -/
theorem sum_outputLayerEnergy_add_layerEnergy_le
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    (∑ n ∈ Finset.range N, F.outputLayerEnergy n f) + F.layerEnergy N f ≤ ‖f‖ ^ 2 := by
  simpa [outputLayerEnergy, layerEnergy] using
    sum_tsum_norm_layerOutput_sub_sq_add_tsum_norm_propagate_sub_sq_le hF N f 0

/-- Under Assumption II.1, $W_N(f) \le \|f\|^2$ for every $N \in \mathbb{N}_0$. -/
theorem layerEnergy_le_norm_sq
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy N f ≤ ‖f‖ ^ 2 := by
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, F.outputLayerEnergy n f :=
    Finset.sum_nonneg fun n _ ↦ F.outputLayerEnergy_nonneg n f
  linarith [sum_outputLayerEnergy_add_layerEnergy_le hF N f]

/-- For any $f, g \in \mathcal{H}$, the sequence
$n \mapsto \sum_{p \in \mathcal{P}^{(n)}} \|S[p]f - S[p]g\|^2$ is summable over $\mathbb{N}$. -/
theorem summable_tsum_norm_layerOutput_sub_sq
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (f g : Lp ℂ 2 (μ 0)) :
    Summable (fun n : ℕ ↦ ∑' p : Path ι n, ‖F.layerOutput p f - F.layerOutput p g‖ ^ 2) := by
  refine summable_of_sum_range_le (c := ‖f - g‖ ^ 2)
    (fun n ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hW : 0 ≤ ∑' p : Path ι N, ‖F.propagate p f - F.propagate p g‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  linarith [sum_tsum_norm_layerOutput_sub_sq_add_tsum_norm_propagate_sub_sq_le hF N f g]

/-- For any $f, g \in \mathcal{H}$, the total squared-norm difference over all paths
$q \in \Sigma \ell : \mathbb{N}, \mathcal{P}^{(\ell)}$ is summable. -/
theorem summable_sigma_norm_layerOutput_sub_sq
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (f g : Lp ℂ 2 (μ 0)) :
    Summable (fun q : Σ ℓ : ℕ, Path ι ℓ ↦ ‖F.layerOutput q.2 f - F.layerOutput q.2 g‖ ^ 2) := by
  rw [summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)]
  exact ⟨fun n ↦ hF.summable_norm_layerOutput_sub_sq n f g,
    summable_tsum_norm_layerOutput_sub_sq hF f g⟩

/-- For any $f, g \in \mathcal{H}$,
$\sum_{q \in \Sigma \ell, \mathcal{P}^{(\ell)}} \|S[q]f - S[q]g\|^2 \le \|f - g\|^2$. -/
theorem tsum_sigma_norm_layerOutput_sub_sq_le
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (f g : Lp ℂ 2 (μ 0)) :
    (∑' q : Σ ℓ : ℕ, Path ι ℓ, ‖F.layerOutput q.2 f - F.layerOutput q.2 g‖ ^ 2) ≤
      ‖f - g‖ ^ 2 := by
  rw [(summable_sigma_norm_layerOutput_sub_sq hF f g).tsum_sigma]
  refine (summable_tsum_norm_layerOutput_sub_sq hF f g).tsum_le_of_sum_range_le fun N ↦ ?_
  have hW : 0 ≤ ∑' p : Path ι N, ‖F.propagate p f - F.propagate p g‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  linarith [sum_tsum_norm_layerOutput_sub_sq_add_tsum_norm_propagate_sub_sq_le hF N f g]

/-- Under Assumption II.1, the family of path outputs $(S[p]f)_{(\ell, p)}$ belongs to the
$\ell^2$-direct sum $\ell^2(\Sigma \ell, \mathcal{P}^{(\ell)}; \mathcal{H}^{(\ell)})$. -/
theorem memℓp_featureMap {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving)
    (f : Lp ℂ 2 (μ 0)) :
    Memℓp (fun q : Σ ℓ : ℕ, Path ι ℓ ↦ F.layerOutput q.2 f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using summable_sigma_norm_layerOutput_sub_sq hF f 0

/-- The total feature extraction map
$S : \mathcal{H} \to \bigoplus_{\ell=0}^\infty \bigoplus_{p \in \mathcal{P}^{(\ell)}}
\mathcal{H}^{(\ell)}$ valued in `lp (fun q ↦ Lp ℂ 2 (μ q.1)) 2` (Proposition II.2). -/
@[expose] def featureMap {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving)
    (f : Lp ℂ 2 (μ 0)) :
    lp (fun q : Σ ℓ : ℕ, Path ι ℓ ↦ Lp ℂ 2 (μ q.1)) 2 :=
  ⟨fun q ↦ F.layerOutput q.2 f, F.memℓp_featureMap hF f⟩

@[simp] theorem featureMap_apply {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving)
    (f : Lp ℂ 2 (μ 0)) (q : Σ ℓ : ℕ, Path ι ℓ) :
    F.featureMap hF f q = F.layerOutput q.2 f := rfl

/-- **Proposition II.2**: $S(0) = 0$. -/
@[simp] theorem featureMap_zero {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) :
    F.featureMap hF 0 = 0 := by ext ⟨ℓ, p⟩; simp [featureMap]

/-- **Proposition II.2**: $\|Sf - Sg\| \le \|f - g\|$ for all $f, g \in \mathcal{H}$. -/
theorem norm_featureMap_sub_le {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving)
    (f g : Lp ℂ 2 (μ 0)) :
    ‖F.featureMap hF f - F.featureMap hF g‖ ≤ ‖f - g‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum h2 (F.featureMap hF f - F.featureMap hF g)
  have hsq : ‖F.featureMap hF f - F.featureMap hF g‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
    have hnorm' :
        ‖F.featureMap hF f - F.featureMap hF g‖ ^ 2 =
          ∑' q : Σ ℓ : ℕ, Path ι ℓ, ‖F.layerOutput q.2 f - F.layerOutput q.2 g‖ ^ 2 := by
      simpa using hnorm
    rw [hnorm']
    exact tsum_sigma_norm_layerOutput_sub_sq_le hF f g
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- **Proposition II.2**: $S$ is nonexpansive ($1$-Lipschitz). -/
theorem lipschitzWith_one_featureMap {F : FeatureExtractor M μ ι}
    (hF : F.IsEnergyConserving) : LipschitzWith 1 (F.featureMap hF) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa [dist_eq_norm] using F.norm_featureMap_sub_le hF f g

/-- **Proposition II.2**: $S$ is norm-decreasing, $\|Sf\| \le \|f\|$. -/
theorem norm_featureMap_le {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving)
    (f : Lp ℂ 2 (μ 0)) : ‖F.featureMap hF f‖ ≤ ‖f‖ := by
  simpa using F.norm_featureMap_sub_le hF f 0

/-! ### Remark II.3: Lower Frame Condition and Two-Sided Energy Bounds -/

/-- **Remark II.3** (lines 198–203): Lower frame condition at each layer $\ell \in \mathbb{N}_0$:
$c^{(\ell+1)} \|h\|^2 \le \|A^{(\ell)} h\|^2 +
\sum_{L \in \mathcal{L}^{(\ell+1)}} \|\sigma^{(\ell+1)} L h\|^2$. -/
@[expose] def HasLowerFrameBound (F : FeatureExtractor M μ ι) (c : ℕ → ℝ) : Prop :=
  ∀ (ℓ : ℕ) (h : Lp ℂ 2 (μ ℓ)),
    0 ≤ c ℓ ∧ c ℓ ≤ 1 ∧
    c ℓ * ‖h‖ ^ 2 ≤ ‖F.A ℓ h‖ ^ 2 + ∑' i : ι ℓ, ‖F.σ ℓ (F.L ℓ i h)‖ ^ 2

/-- Under the lower frame bound of Remark II.3 and Assumption II.1,
$c^{(N+1)} W_N(f) \le \sum_{p \in \mathcal{P}^{(N)}} \|S[p]f\|^2 + W_{N+1}(f)$. -/
theorem HasLowerFrameBound.mul_layerEnergy_le_outputLayerEnergy_add_layerEnergy_succ
    {F : FeatureExtractor M μ ι} {c : ℕ → ℝ}
    (hF : F.IsEnergyConserving) (hc : F.HasLowerFrameBound c) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    c N * F.layerEnergy N f ≤ F.outputLayerEnergy N f + F.layerEnergy (N + 1) f := by
  have hEquiv :
      F.layerEnergy (N + 1) f =
        ∑' p : Path ι N, ∑' i : ι N, ‖F.σ N (F.L N i (F.propagate p f))‖ ^ 2 := by
    rw [layerEnergy, ← (pathSuccEquiv ι N).symm.tsum_eq]
    have hprod :
        Summable (fun qi : Path ι N × ι N ↦
          ‖F.propagate ((pathSuccEquiv ι N).symm qi) f‖ ^ 2) :=
      (pathSuccEquiv ι N).symm.summable_iff.mpr (hF.summable_norm_propagate_sq (N + 1) f)
    simpa [Function.comp_def] using hprod.tsum_prod
  rw [hEquiv, outputLayerEnergy, layerEnergy, ← tsum_mul_left]
  have hsum_inner :
      Summable (fun p : Path ι N ↦
        ∑' i : ι N, ‖F.σ N (F.L N i (F.propagate p f))‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (fun p ↦ ?_)
      (hF.summable_norm_propagate_sq N f)
    have hle := hF.norm_A_sub_sq_add_tsum_norm_σ_L_sub_sq_le N (F.propagate p f) 0
    have hle' :
        ‖F.A N (F.propagate p f)‖ ^ 2 +
          (∑' i : ι N, ‖F.σ N (F.L N i (F.propagate p f))‖ ^ 2) ≤
          ‖F.propagate p f‖ ^ 2 := by simpa [F.map_zero_σ N] using hle
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) hle'
  rw [← (hF.summable_norm_layerOutput_sq N f).tsum_add hsum_inner]
  refine Summable.tsum_le_tsum (fun p ↦ (hc N (F.propagate p f)).2.2)
    ((hF.summable_norm_propagate_sq N f).mul_left (c N))
    ((hF.summable_norm_layerOutput_sq N f).add hsum_inner)

/-- **Remark II.3**: Under the lower frame bound with $c_\ell \in [0, 1]$,
$(\prod_{\ell=0}^{N-1} c_\ell) \|f\|^2 \le
\sum_{n=0}^{N-1} \sum_{p \in \mathcal{P}^{(n)}} \|S[p]f\|^2 + W_N(f)$. -/
theorem HasLowerFrameBound.prod_mul_norm_sq_le_sum_outputLayerEnergy_add_layerEnergy
    {F : FeatureExtractor M μ ι} {c : ℕ → ℝ}
    (hF : F.IsEnergyConserving) (hc : F.HasLowerFrameBound c) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    (∏ ℓ ∈ Finset.range N, c ℓ) * ‖f‖ ^ 2 ≤
      (∑ n ∈ Finset.range N, F.outputLayerEnergy n f) + F.layerEnergy N f := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, add_assoc]
    have hstep := hc.mul_layerEnergy_le_outputLayerEnergy_add_layerEnergy_succ hF N f
    have hmul :
        c N * ((∑ n ∈ Finset.range N, F.outputLayerEnergy n f) + F.layerEnergy N f) ≤
          (∑ n ∈ Finset.range N, F.outputLayerEnergy n f) +
            (F.outputLayerEnergy N f + F.layerEnergy (N + 1) f) := by
      have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N, F.outputLayerEnergy n f :=
        Finset.sum_nonneg fun n _ ↦ F.outputLayerEnergy_nonneg n f
      linarith [mul_le_mul_of_nonneg_right (hc N 0).2.1 hsum_nonneg]
    have h2 :
        (∏ ℓ ∈ Finset.range N, c ℓ) * c N * ‖f‖ ^ 2 =
          c N * ((∏ ℓ ∈ Finset.range N, c ℓ) * ‖f‖ ^ 2) := by ring
    rw [h2]
    exact le_trans (mul_le_mul_of_nonneg_left ih (hc N 0).1) hmul

/-- **Remark II.3** (line 202): Under Assumption II.1 and the lower frame bound with
$\prod_{\ell=0}^{N-1} c_\ell \to c_\infty$, whenever $W_N(f) \to 0$ as $N \to \infty$,
two-sided energy conservation holds: $c_\infty \|f\|^2 \le \|Sf\|^2 \le \|f\|^2$. -/
theorem HasLowerFrameBound.mul_norm_sq_le_norm_featureMap_sq_and_le
    {F : FeatureExtractor M μ ι} {c : ℕ → ℝ} {c_inf : ℝ}
    (hF : F.IsEnergyConserving) (hc : F.HasLowerFrameBound c) (f : Lp ℂ 2 (μ 0))
    (hc_lim : Filter.Tendsto (fun N ↦ ∏ ℓ ∈ Finset.range N, c ℓ) Filter.atTop (nhds c_inf))
    (hW0 : Filter.Tendsto (fun N ↦ F.layerEnergy N f) Filter.atTop (nhds 0)) :
    c_inf * ‖f‖ ^ 2 ≤ ‖F.featureMap hF f‖ ^ 2 ∧ ‖F.featureMap hF f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hnorm_sq : ‖F.featureMap hF f‖ ^ 2 = ∑' n : ℕ, F.outputLayerEnergy n f := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hlp := lp.norm_rpow_eq_tsum h2 (F.featureMap hF f)
    have hsq : ‖F.featureMap hF f‖ ^ 2 =
        ∑' q : Σ ℓ : ℕ, Path ι ℓ, ‖F.layerOutput q.2 f‖ ^ 2 := by
      simpa using hlp
    rw [hsq]
    have hsum : Summable (fun q : Σ ℓ : ℕ, Path ι ℓ ↦ ‖F.layerOutput q.2 f‖ ^ 2) := by
      simpa using summable_sigma_norm_layerOutput_sub_sq hF f 0
    simpa [outputLayerEnergy_def] using hsum.tsum_sigma
  have hsum_nat : Summable (fun n : ℕ ↦ F.outputLayerEnergy n f) := by
    simpa [outputLayerEnergy_def] using summable_tsum_norm_layerOutput_sub_sq hF f 0
  have hLHS : Filter.Tendsto (fun N ↦ (∏ ℓ ∈ Finset.range N, c ℓ) * ‖f‖ ^ 2)
      Filter.atTop (nhds (c_inf * ‖f‖ ^ 2)) := hc_lim.mul_const (‖f‖ ^ 2)
  have hRHS : Filter.Tendsto
      (fun N ↦ (∑ n ∈ Finset.range N, F.outputLayerEnergy n f) + F.layerEnergy N f)
      Filter.atTop (nhds (‖F.featureMap hF f‖ ^ 2)) := by
    simpa [hnorm_sq] using hsum_nat.hasSum.tendsto_sum_nat.add hW0
  refine ⟨le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun N ↦
      hc.prod_mul_norm_sq_le_sum_outputLayerEnergy_add_layerEnergy hF N f),
    pow_le_pow_left₀ (norm_nonneg _) (F.norm_featureMap_le hF f) 2⟩

/-! ### Telescoping Tail Bound and Layerwise Extraction Ratio $\iota_N$ (Equations (3)–(5)) -/

/-- Under Assumption II.1, the sequence of layer output energies is summable over $\mathbb{N}$. -/
theorem summable_outputLayerEnergy
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (f : Lp ℂ 2 (μ 0)) :
    Summable (fun ℓ : ℕ ↦ F.outputLayerEnergy ℓ f) := by
  simpa [outputLayerEnergy] using summable_tsum_norm_layerOutput_sub_sq hF f 0

/-- **Telescoping tail bound** (Section II.B, lines 208–212):
$\sum_{k=0}^\infty \sum_{p \in \mathcal{P}^{(N+k)}} \|S[p]f\|^2 \le W_N(f)$. -/
theorem tsum_outputLayerEnergy_from_le_layerEnergy
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    (∑' k : ℕ, F.outputLayerEnergy (N + k) f) ≤ F.layerEnergy N f := by
  have hsum : Summable (fun k : ℕ ↦ F.outputLayerEnergy (N + k) f) :=
    (F.summable_outputLayerEnergy hF f).comp_injective (add_right_injective N)
  refine hsum.tsum_le_of_sum_range_le fun K ↦ ?_
  have htel :
      (∑ k ∈ Finset.range K, F.outputLayerEnergy (N + k) f) + F.layerEnergy (N + K) f ≤
        F.layerEnergy N f := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Nat.add_succ]
      linarith [outputLayerEnergy_add_layerEnergy_succ_le hF (N + K) f]
  linarith [F.layerEnergy_nonneg (N + K) f]

/-- **Equation (3), part 1** (Section II.B):
$W_{N+1}(f) = \sum_{p \in \mathcal{P}^{(N)}} \sum_{L \in \mathcal{L}^{(N+1)}}
\|\sigma^{(N+1)} L U[p]f\|^2$. -/
theorem layerEnergy_succ_eq_tsum
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy (N + 1) f =
      ∑' p : Path ι N, ∑' i : ι N, ‖F.σ N (F.L N i (F.propagate p f))‖ ^ 2 := by
  rw [layerEnergy, ← (pathSuccEquiv ι N).symm.tsum_eq]
  have hprod :
      Summable (fun qi : Path ι N × ι N ↦
        ‖F.propagate ((pathSuccEquiv ι N).symm qi) f‖ ^ 2) :=
    (pathSuccEquiv ι N).symm.summable_iff.mpr (hF.summable_norm_propagate_sq (N + 1) f)
  simpa [Function.comp_def] using hprod.tsum_prod

/-- **Equation (3), part 2** (Section II.B):
$W_{N+1}(f) \le \sum_{p \in \mathcal{P}^{(N)}}
(\|U[p]f\|^2 - \|A^{(N)} U[p]f\|^2)$. -/
theorem layerEnergy_succ_le_tsum_sub
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy (N + 1) f ≤
      ∑' p : Path ι N, (‖F.propagate p f‖ ^ 2 - ‖F.A N (F.propagate p f)‖ ^ 2) := by
  have hsub := (hF.summable_norm_propagate_sq N f).tsum_sub (hF.summable_norm_layerOutput_sq N f)
  rw [← layerEnergy_def, ← outputLayerEnergy_def] at hsub
  simp only [layerOutput_def] at hsub
  linarith [outputLayerEnergy_add_layerEnergy_succ_le hF N f]

/-- The combined range $\mathcal{R}^{(N)} := \bigcup_{p \in \mathcal{P}^{(N)}} \mathcal{R}(U[p])
\subseteq \mathcal{H}^{(N)}$ of all depth-$N$ path propagation operators (Section II.B). -/
@[expose] def layerRange (F : FeatureExtractor M μ ι) (N : ℕ) : Set (Lp ℂ 2 (μ N)) :=
  ⋃ p : Path ι N, Set.range (F.propagate p)

theorem mem_layerRange_iff (F : FeatureExtractor M μ ι) (N : ℕ) (g : Lp ℂ 2 (μ N)) :
    g ∈ F.layerRange N ↔ ∃ (p : Path ι N) (h : Lp ℂ 2 (μ 0)), F.propagate p h = g := by
  rw [show F.layerRange N = ⋃ p : Path ι N, Set.range (F.propagate p) from rfl]
  simp [Set.mem_iUnion, Set.mem_range]

theorem propagate_mem_layerRange (F : FeatureExtractor M μ ι) {N : ℕ} (p : Path ι N)
    (h : Lp ℂ 2 (μ 0)) : F.propagate p h ∈ F.layerRange N :=
  Set.mem_iUnion.mpr ⟨p, h, rfl⟩

/-- The ray-normalized range $\{g / \|g\| : g \in \mathcal{R}^{(N)} \setminus \{0\}\}
\subseteq \mathcal{H}^{(N)}$. -/
@[expose] def normalizedLayerRange (F : FeatureExtractor M μ ι) (N : ℕ) : Set (Lp ℂ 2 (μ N)) :=
  (fun g : Lp ℂ 2 (μ N) ↦ (‖g‖⁻¹ : ℂ) • g) '' (F.layerRange N \ {0})

theorem normalizedLayerRange_def (F : FeatureExtractor M μ ι) (N : ℕ) :
    F.normalizedLayerRange N =
      (fun g : Lp ℂ 2 (μ N) ↦ (‖g‖⁻¹ : ℂ) • g) '' (F.layerRange N \ {0}) := rfl

/-- The unit-sphere intersection $\{g \in \mathcal{R}^{(N)} : \|g\| = 1\}$. -/
@[expose] def unitLayerRange (F : FeatureExtractor M μ ι) (N : ℕ) : Set (Lp ℂ 2 (μ N)) :=
  {g ∈ F.layerRange N | ‖g‖ = 1}

theorem unitLayerRange_def (F : FeatureExtractor M μ ι) (N : ℕ) :
    F.unitLayerRange N = {g ∈ F.layerRange N | ‖g‖ = 1} := rfl

/-- Every element of `normalizedLayerRange` has unit norm. -/
theorem norm_eq_one_of_mem_normalizedLayerRange (F : FeatureExtractor M μ ι) (N : ℕ)
    {u : Lp ℂ 2 (μ N)} (hu : u ∈ F.normalizedLayerRange N) : ‖u‖ = 1 := by
  rcases hu with ⟨g, ⟨_, hg0⟩, rfl⟩
  have hgnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr (Set.mem_singleton_iff.not.mp hg0)
  simp [norm_smul, inv_mul_cancel₀ hgnorm]

/-- The unit-sphere intersection `unitLayerRange` is always contained in `normalizedLayerRange`. -/
theorem unitLayerRange_subset_normalizedLayerRange (F : FeatureExtractor M μ ι) (N : ℕ) :
    F.unitLayerRange N ⊆ F.normalizedLayerRange N := by
  intro g ⟨hg, hnorm⟩
  refine ⟨g, ⟨hg, ?_⟩, by simp [hnorm]⟩
  intro hg0
  rw [Set.mem_singleton_iff.mp hg0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- If $\mathcal{R}^{(N)}$ is invariant under positive real rescaling, then
`normalizedLayerRange` coincides with `unitLayerRange`. -/
theorem normalizedLayerRange_eq_unitLayerRange_of_coneInvariant
    (F : FeatureExtractor M μ ι) (N : ℕ)
    (hcone : ∀ g ∈ F.layerRange N, ∀ c : ℝ, 0 < c → (c : ℂ) • g ∈ F.layerRange N) :
    F.normalizedLayerRange N = F.unitLayerRange N := by
  refine Set.Subset.antisymm ?_ (F.unitLayerRange_subset_normalizedLayerRange N)
  intro u hu
  have hunorm := F.norm_eq_one_of_mem_normalizedLayerRange N hu
  rcases hu with ⟨g, ⟨hg, hg0⟩, rfl⟩
  have hgpos : 0 < ‖g‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (Set.mem_singleton_iff.not.mp hg0))
  have hmem := hcone g hg ‖g‖⁻¹ hgpos
  rw [Complex.ofReal_inv] at hmem
  exact ⟨hmem, hunorm⟩

/-- **Equation (4)**: The layer-$N$ output energy extraction ratio
$\iota_N := \inf_{h \in \mathcal{H},\, p \in \mathcal{P}^{(N)} : U[p]h \ne 0}
\|A^{(N)} U[p]h\|^2 / \|U[p]h\|^2$. -/
@[expose] def iotaRatio (F : FeatureExtractor M μ ι) (N : ℕ) : ℝ :=
  sInf ((fun g : Lp ℂ 2 (μ N) ↦ ‖F.A N g‖ ^ 2 / ‖g‖ ^ 2) '' (F.layerRange N \ {0}))

/-- By homogeneity of $g \mapsto \|A^{(N)} g\|^2$, $\iota_N$ equals the infimum of
$\|A^{(N)} u\|^2$ over $u \in \mathrm{normalizedLayerRange}(N)$. -/
theorem iotaRatio_eq_sInf_normalizedLayerRange (F : FeatureExtractor M μ ι) (N : ℕ) :
    F.iotaRatio N =
      sInf ((fun u : Lp ℂ 2 (μ N) ↦ ‖F.A N u‖ ^ 2) '' F.normalizedLayerRange N) := by
  rw [iotaRatio, normalizedLayerRange, ← Set.image_comp]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Function.comp_apply]
  constructor <;> rintro ⟨h, ⟨hhR, hh0⟩, rfl⟩ <;>
    exact ⟨h, ⟨hhR, hh0⟩, by simp [map_smul, norm_smul, div_eq_inv_mul, mul_pow]⟩

/-- When $\mathcal{R}^{(N)}$ is cone-invariant,
$\iota_N = \inf_{g \in \mathcal{R}^{(N)} : \|g\| = 1} \|A^{(N)} g\|^2$. -/
theorem iotaRatio_eq_sInf_unitLayerRange_of_coneInvariant
    (F : FeatureExtractor M μ ι) (N : ℕ)
    (hcone : ∀ g ∈ F.layerRange N, ∀ c : ℝ, 0 < c → (c : ℂ) • g ∈ F.layerRange N) :
    F.iotaRatio N =
      sInf ((fun u : Lp ℂ 2 (μ N) ↦ ‖F.A N u‖ ^ 2) '' F.unitLayerRange N) := by
  rw [F.iotaRatio_eq_sInf_normalizedLayerRange N,
    F.normalizedLayerRange_eq_unitLayerRange_of_coneInvariant N hcone]

/-- For every $N$, $\iota_N \ge 0$. -/
theorem iotaRatio_nonneg (F : FeatureExtractor M μ ι) (N : ℕ) : 0 ≤ F.iotaRatio N := by
  rw [iotaRatio]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨g, _, rfl⟩
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Under Assumption II.1, $\iota_N \le 1$. -/
theorem iotaRatio_le_one {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) :
    F.iotaRatio N ≤ 1 := by
  rw [iotaRatio]
  by_cases hne : (F.layerRange N \ {0}).Nonempty
  · rcases hne with ⟨g, hg, hg0⟩
    have hgnorm : 0 < ‖g‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Set.mem_singleton_iff.not.mp hg0))
    have hbdd :
        BddBelow ((fun g : Lp ℂ 2 (μ N) ↦ ‖F.A N g‖ ^ 2 / ‖g‖ ^ 2) ''
          (F.layerRange N \ {0})) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨h, _, rfl⟩
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    refine le_trans (csInf_le hbdd ⟨g, ⟨hg, hg0⟩, rfl⟩) ?_
    rw [div_le_one hgnorm]
    exact hF.norm_A_sq_le N g
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]
    exact zero_le_one

/-- Under Assumption II.1, $\iota_N \in [0, 1]$. -/
theorem iotaRatio_mem_Icc {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) :
    F.iotaRatio N ∈ Set.Icc 0 1 :=
  ⟨F.iotaRatio_nonneg N, F.iotaRatio_le_one hF N⟩

/-- For every $g \in \mathcal{R}^{(N)}$, $\|A^{(N)} g\|^2 \ge \iota_N \|g\|^2$. -/
theorem norm_A_sq_ge_iotaRatio_mul_norm_sq (F : FeatureExtractor M μ ι) (N : ℕ)
    {g : Lp ℂ 2 (μ N)} (hg : g ∈ F.layerRange N) :
    F.iotaRatio N * ‖g‖ ^ 2 ≤ ‖F.A N g‖ ^ 2 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hgnorm : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
    rw [← le_div_iff₀ hgnorm, iotaRatio]
    refine csInf_le ⟨0, ?_⟩ ⟨g, ⟨hg, hg0⟩, rfl⟩
    rintro _ ⟨h, _, rfl⟩
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Equation (5), step 1**:
$W_{N+1}(f) \le W_N(f) \cdot (1 - \iota_N)$. -/
theorem layerEnergy_succ_le_one_sub_iotaRatio_mul
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (N : ℕ) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy (N + 1) f ≤ F.layerEnergy N f * (1 - F.iotaRatio N) := by
  have h1 := layerEnergy_succ_le_tsum_sub hF N f
  have hsum_sub :
      Summable (fun p : Path ι N ↦ ‖F.propagate p f‖ ^ 2 - ‖F.A N (F.propagate p f)‖ ^ 2) :=
    (hF.summable_norm_propagate_sq N f).sub (hF.summable_norm_layerOutput_sq N f)
  have h2 :
      (∑' p : Path ι N, (‖F.propagate p f‖ ^ 2 - ‖F.A N (F.propagate p f)‖ ^ 2)) ≤
        ∑' p : Path ι N, ‖F.propagate p f‖ ^ 2 * (1 - F.iotaRatio N) := by
    refine Summable.tsum_le_tsum (fun p ↦ ?_) hsum_sub
      ((hF.summable_norm_propagate_sq N f).mul_right (1 - F.iotaRatio N))
    linarith [F.norm_A_sq_ge_iotaRatio_mul_norm_sq N (F.propagate_mem_layerRange p f)]
  rw [tsum_mul_right, ← layerEnergy] at h2
  exact le_trans h1 h2

/-- At depth $1$, $W_1(f) \le \|f\|^2 - \|A^{(0)} f\|^2$. -/
theorem layerEnergy_one_le
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy 1 f ≤ ‖f‖ ^ 2 - ‖F.A 0 f‖ ^ 2 := by
  have h := outputLayerEnergy_add_layerEnergy_succ_le hF 0 f
  rw [outputLayerEnergy_zero_left, layerEnergy_zero_left] at h
  linarith

/-- **Equation (5), step 2**:
For every $N \ge 1$, $W_N(f) \le W_1(f) \cdot \prod_{\ell=1}^{N-1} (1 - \iota_\ell)$. -/
theorem layerEnergy_le_layerEnergy_one_mul_prod_one_sub_iotaRatio
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) {N : ℕ} (hN : 1 ≤ N)
    (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy N f ≤
      F.layerEnergy 1 f * ∏ ℓ ∈ Finset.Ico 1 N, (1 - F.iotaRatio ℓ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, ← mul_assoc]
    have hstep := F.layerEnergy_succ_le_one_sub_iotaRatio_mul hF k f
    have hpos : 0 ≤ 1 - F.iotaRatio k := sub_nonneg.mpr (F.iotaRatio_le_one hF k)
    exact le_trans hstep (mul_le_mul_of_nonneg_right ih hpos)

/-- **Equation (5), step 3**:
For every $N \ge 1$,
$W_N(f) \le (\|f\|^2 - \|A^{(0)} f\|^2) \cdot \prod_{\ell=1}^{N-1} (1 - \iota_\ell)$. -/
theorem layerEnergy_le_sub_norm_A_zero_mul_prod_one_sub_iotaRatio
    {F : FeatureExtractor M μ ι} (hF : F.IsEnergyConserving) {N : ℕ} (hN : 1 ≤ N)
    (f : Lp ℂ 2 (μ 0)) :
    F.layerEnergy N f ≤
      (‖f‖ ^ 2 - ‖F.A 0 f‖ ^ 2) * ∏ ℓ ∈ Finset.Ico 1 N, (1 - F.iotaRatio ℓ) := by
  refine le_trans (F.layerEnergy_le_layerEnergy_one_mul_prod_one_sub_iotaRatio hF hN f) ?_
  refine mul_le_mul_of_nonneg_right (F.layerEnergy_one_le hF f) ?_
  refine Finset.prod_nonneg fun ℓ _ ↦ sub_nonneg.mpr (F.iotaRatio_le_one hF ℓ)

end FeatureExtractor

end

end Papers.arxiv_2502_15004
