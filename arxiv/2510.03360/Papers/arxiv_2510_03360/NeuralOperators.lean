module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
public import Papers.arxiv_2510_03360.ChannelFlow

/-!
# Fourier Neural Operators, Multiplicative Filter Conditioning, Policy, and Observer Operators

This module formalizes the infinite-dimensional neural-operator architectures of PINO-PC from
Z. Zhao et al., *Physics-informed Neural-operator Predictive Control for Drag Reduction in
Turbulent Flows*, `arXiv:2510.03360v1`, under standard Lean axioms:

1. Continuous-domain Fourier Neural Operator (FNO) spectral-convolution layers on Banach spaces
   `C(D, Fin d → ℝ)` with full `Fin M → Fin M` mode-coupling spectral weights (including the
   complex-mode pair embedding `complexPairSpectralWeight`), operator-level continuity, and 2D real
   Fourier modes on `WallTorus Lx Lz`.
2. Multiplicative Filter Networks (MFNs) with sinusoidal Reynolds-number filters normalized by
   $\mathrm{Re}_m = 100{,}000$ and multi-layer Hadamard recursions.
3. The zero-net-mass-flux policy operator $M_p$, $L^2(\mu_\Gamma)$ orthogonality, operator-norm
   bound, the full parameterized policy family `paramSinPolicyOperator` (and its fixed-encoder
   slice `paramSinPolicyFixedEncOperator`), and the policy loss $L_{\mathrm{policy}}$.
4. Dyadic wall-normal positional embeddings, 2D-to-3D feature inflation, and the 3D FNO observer
   operator $M_O$.

## Source correspondence

- Specification file: `texts/3_method.tex` (`arXiv:2510.03360v1`).
- Policy FNO encoder/decoder:
  `FourierLayer`, `fnoModalCoeff`, `fnoPreActivation`, `fnoLayer`, `wallFourierCos`,
  `wallFourierSin`, `wallMean`, `zeroMeanSub`, `zeroMeanSubCLM`, `policyOperator`,
  `paramSinPolicyOperator`.
- Reynolds-number MFN conditioning (`texts/3_method.tex` lines 133–152): `reynoldsScale`,
  `sinusoidalReynoldsFilter`, `MfnStep`, `mfnStepEval`, `mfnHiddenRecursion`, `mfnEval`.
- Policy loss: `defaultPolicyRegWeight`, `episodeStepPolicyLoss`,
  `policyLoss`.
- Observer operator: `posEmbCoord`, `posEmb`, `inflateFeature`, `observerOperator`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03360

open MeasureTheory Set
open scoped Topology Matrix

/-! ### 1. Continuous-domain Fourier Neural Operator layers and wall-torus Fourier modes -/

private theorem continuous_finset_sum' {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_continuous_of_compact {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] (μD : Measure D) [IsFiniteMeasure μD]
    (f : C(D, ℝ)) : Integrable f μD :=
  (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ f.norm_coe_le_norm s)

/-- Embedding of a scalar continuous field `u : C(D, ℝ)` into `C(D, Fin 1 → ℝ)`. -/
def liftScalarChannel {D : Type*} [TopologicalSpace D] (u : C(D, ℝ)) : C(D, Fin 1 → ℝ) :=
  ⟨fun s _ ↦ u s, continuous_pi fun _ ↦ u.continuous⟩

theorem liftScalarChannel_def {D : Type*} [TopologicalSpace D] :
    liftScalarChannel (D := D) = fun u ↦ ⟨fun s _ ↦ u s, continuous_pi fun _ ↦ u.continuous⟩ := by
  rfl

@[simp, grind =]
theorem liftScalarChannel_apply {D : Type*} [TopologicalSpace D] (u : C(D, ℝ)) (s : D)
    (i : Fin 1) : liftScalarChannel u s i = u s := by rfl

/-- Extraction of channel `0` from `v : C(D, Fin 1 → ℝ)`. -/
def projScalarChannel {D : Type*} [TopologicalSpace D] (v : C(D, Fin 1 → ℝ)) : C(D, ℝ) :=
  ⟨fun s ↦ v s 0, (continuous_apply 0).comp v.continuous⟩

theorem projScalarChannel_def {D : Type*} [TopologicalSpace D] :
    projScalarChannel (D := D) =
      fun v ↦ ⟨fun s ↦ v s 0, (continuous_apply 0).comp v.continuous⟩ := by rfl

@[simp, grind =]
theorem projScalarChannel_apply {D : Type*} [TopologicalSpace D] (v : C(D, Fin 1 → ℝ)) (s : D) :
    projScalarChannel v s = v s 0 := by rfl

/-- Weights of a continuous-domain Fourier Neural Operator layer. -/
@[ext]
structure FourierLayer (M d_in d_out : ℕ) where
  /-- Pointwise channel-mixing matrix
  $W \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$. -/
  localWeight : Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Full mode-to-mode spectral kernel
  $R_{m,n} \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$ (capturing both diagonal
  and $\cos/\sin$ cross-coupled complex FNO spectral weights). -/
  spectralWeight : Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Output channel bias $b \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
  bias : Fin d_out → ℝ

instance (M d_in d_out : ℕ) : Zero (FourierLayer M d_in d_out) where
  zero := ⟨0, 0, 0⟩

/-- Embedding of mode-wise diagonal spectral weights `D : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ`
into full `Fin M → Fin M` spectral weights. -/
def diagSpectralWeight {M d_in d_out : ℕ}
    (D : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ) :
    Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ :=
  fun m n ↦ if m = n then D m else 0

theorem diagSpectralWeight_def {M d_in d_out : ℕ} :
    diagSpectralWeight (M := M) (d_in := d_in) (d_out := d_out) =
      fun D m n ↦ if m = n then D m else 0 := by rfl

@[simp, grind =]
theorem diagSpectralWeight_apply {M d_in d_out : ℕ}
    (D : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ) (m n : Fin M) :
    diagSpectralWeight D m n = if m = n then D m else 0 := by rfl

/-- Complex mode-pair spectral weights `A + i B` represented as `2 × 2` real block matrices on
paired `(cos, sin)` modes `(2k, 2k + 1)`. -/
def complexPairSpectralWeight {K d_in d_out : ℕ}
    (A B : Fin K → Matrix (Fin d_out) (Fin d_in) ℝ) :
    Fin (2 * K) → Fin (2 * K) → Matrix (Fin d_out) (Fin d_in) ℝ :=
  fun m n ↦
    if m.1 / 2 = n.1 / 2 then
      let k : Fin K := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.isLt⟩
      match m.1 % 2, n.1 % 2 with
      | 0, 0 => A k
      | 0, 1 => B k
      | 1, 0 => -B k
      | 1, 1 => A k
      | _, _ => 0
    else 0

theorem complexPairSpectralWeight_def {K d_in d_out : ℕ} :
    complexPairSpectralWeight (K := K) (d_in := d_in) (d_out := d_out) = fun A B m n ↦
      if m.1 / 2 = n.1 / 2 then
        let k : Fin K := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.isLt⟩
        match m.1 % 2, n.1 % 2 with
        | 0, 0 => A k
        | 0, 1 => B k
        | 1, 0 => -B k
        | 1, 1 => A k
        | _, _ => 0
      else 0 := by rfl

@[simp, grind =]
theorem complexPairSpectralWeight_apply {K d_in d_out : ℕ}
    (A B : Fin K → Matrix (Fin d_out) (Fin d_in) ℝ) (m n : Fin (2 * K)) :
    complexPairSpectralWeight A B m n =
      if m.1 / 2 = n.1 / 2 then
        let k : Fin K := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.isLt⟩
        match m.1 % 2, n.1 % 2 with
        | 0, 0 => A k
        | 0, 1 => B k
        | 1, 0 => -B k
        | 1, 1 => A k
        | _, _ => 0
      else 0 := by rfl

/-- Modal projection $\hat{v}_{m, j} = \int_D \psi_m(s) v_j(s) \, \mathrm{d}\mu_D(s)$. -/
def fnoModalCoeff {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (v : C(D, Fin d_in → ℝ)) (m : Fin M)
    (j : Fin d_in) : ℝ :=
  ∫ s, modes m s * v s j ∂μD

theorem fnoModalCoeff_def {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in : ℕ} :
    fnoModalCoeff (D := D) (M := M) (d_in := d_in) =
      fun μD modes v m j ↦ ∫ s, modes m s * v s j ∂μD := by rfl

@[simp, grind =]
theorem fnoModalCoeff_apply {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (v : C(D, Fin d_in → ℝ)) (m : Fin M)
    (j : Fin d_in) : fnoModalCoeff μD modes v m j = ∫ s, modes m s * v s j ∂μD := by rfl

private def fnoModalCoeffCLM {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (m : Fin M) (j : Fin d_in) :
    C(D, Fin d_in → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ fnoModalCoeff μD modes v m j
      map_add' := fun v₁ v₂ ↦ by
        simp only [fnoModalCoeff_apply, ContinuousMap.add_apply, Pi.add_apply, mul_add]
        exact integral_add
          (integrable_continuous_of_compact μD (modes m * ⟨fun s ↦ v₁ s j,
            (continuous_apply j).comp v₁.continuous⟩))
          (integrable_continuous_of_compact μD (modes m * ⟨fun s ↦ v₂ s j,
            (continuous_apply j).comp v₂.continuous⟩))
      map_smul' := fun c v ↦ by
        simp only [fnoModalCoeff_apply, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have h_eq : (fun s ↦ modes m s * (c * v s j)) = fun s ↦ c * (modes m s * v s j) := by
          ext s; ring
        rw [h_eq, integral_const_mul] }
    (‖modes m‖ * μD.real Set.univ)
    (fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, fnoModalCoeff_apply]
      have hle : ‖∫ s, modes m s * v s j ∂μD‖ ≤ (‖modes m‖ * ‖v‖) * μD.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun s ↦ by
          rw [norm_mul]
          exact mul_le_mul ((modes m).norm_coe_le_norm s)
            ((norm_le_pi_norm (v s) j).trans (v.norm_coe_le_norm s)) (norm_nonneg _)
            (norm_nonneg _))
      linarith)

/-- Continuity of `v ↦ fnoModalCoeff μD modes v m j` on `C(D, Fin d_in → ℝ)`. -/
theorem continuous_fnoModalCoeff {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (m : Fin M) (j : Fin d_in) :
    Continuous (fun v : C(D, Fin d_in → ℝ) ↦ fnoModalCoeff μD modes v m j) :=
  (fnoModalCoeffCLM μD modes m j).continuous

/-- Spectral-plus-pointwise pre-activation
$W v(s) + \sum_{m, n} \psi_m(s) R_{m, n} \hat{v}_n + b$. -/
def fnoPreActivation {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in d_out : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (R : Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ)
    (v : C(D, Fin d_in → ℝ)) : C(D, Fin d_out → ℝ) :=
  ContinuousMap.pi fun i ↦
    (∑ j : Fin d_in, W i j • ⟨fun s ↦ v s j, (continuous_apply j).comp v.continuous⟩) +
      (∑ m : Fin M, modes m *
        ContinuousMap.const D (∑ n : Fin M, ((R m n).mulVec (fnoModalCoeff μD modes v n)) i)) +
      ContinuousMap.const D (b i)

theorem fnoPreActivation_def {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {M d_in d_out : ℕ} :
    fnoPreActivation (D := D) (M := M) (d_in := d_in) (d_out := d_out) =
      fun μD modes W R b v ↦ ContinuousMap.pi fun i ↦
        (∑ j : Fin d_in, W i j • ⟨fun s ↦ v s j, (continuous_apply j).comp v.continuous⟩) +
          (∑ m : Fin M, modes m *
            ContinuousMap.const D (∑ n : Fin M,
              ((R m n).mulVec (fnoModalCoeff μD modes v n)) i)) +
          ContinuousMap.const D (b i) := by rfl

@[simp, grind =]
theorem fnoPreActivation_apply {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {M d_in d_out : ℕ} (μD : Measure D) (modes : Fin M → C(D, ℝ))
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (R : Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) (v : C(D, Fin d_in → ℝ)) (s : D) (i : Fin d_out) :
    fnoPreActivation μD modes W R b v s i =
      (W.mulVec (v s)) i +
        (∑ m : Fin M, modes m s *
          ∑ n : Fin M, ((R m n).mulVec (fnoModalCoeff μD modes v n)) i) + b i := by
  simp [fnoPreActivation, Matrix.mulVec, dotProduct]

/-- Mode-diagonal spectral weights recover the uncoupled sum
$\sum_m \psi_m(s) D_m \hat{v}_m$. -/
theorem fnoPreActivation_diagSpectralWeight {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {M d_in d_out : ℕ} (μD : Measure D) (modes : Fin M → C(D, ℝ))
    (W : Matrix (Fin d_out) (Fin d_in) ℝ) (Dmat : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) (v : C(D, Fin d_in → ℝ)) (s : D) (i : Fin d_out) :
    fnoPreActivation μD modes W (diagSpectralWeight Dmat) b v s i =
      (W.mulVec (v s)) i +
        (∑ m : Fin M, modes m s * ((Dmat m).mulVec (fnoModalCoeff μD modes v m)) i) +
        b i := by
  rw [fnoPreActivation_apply]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single m (fun n _ hne ↦ by simp [diagSpectralWeight_apply, hne.symm])
    (fun h ↦ absurd (Finset.mem_univ m) h)]
  simp [diagSpectralWeight_apply]

/-- Complex mode-pair spectral weights `(A_k + i B_k)` on paired `(cos, sin)` modes yield exact
cosine/sine cross-coupled FNO spectral convolution. -/
theorem fnoPreActivation_complexPairSpectralWeight {D : Type*} [TopologicalSpace D]
    [MeasurableSpace D] {K d_in d_out : ℕ} (μD : Measure D)
    (cosM sinM : Fin K → C(D, ℝ)) (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A B : Fin K → Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ)
    (v : C(D, Fin d_in → ℝ)) (s : D) (i : Fin d_out) :
    let modes : Fin (2 * K) → C(D, ℝ) := fun m ↦
      if m.1 % 2 = 0 then cosM ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.isLt⟩
      else sinM ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.isLt⟩
    fnoPreActivation μD modes W (complexPairSpectralWeight A B) b v s i =
      (W.mulVec (v s)) i +
        (∑ k : Fin K,
          (cosM k s * ((A k).mulVec (fnoModalCoeff μD modes v ⟨2 * k.1, by omega⟩) i +
              (B k).mulVec (fnoModalCoeff μD modes v ⟨2 * k.1 + 1, by omega⟩) i) +
            sinM k s * (-(B k).mulVec (fnoModalCoeff μD modes v ⟨2 * k.1, by omega⟩) i +
              (A k).mulVec (fnoModalCoeff μD modes v ⟨2 * k.1 + 1, by omega⟩) i))) +
        b i := by
  intro modes
  rw [fnoPreActivation_apply]
  congr 1; congr 1
  let term : Fin (2 * K) → ℝ := fun m ↦
    modes m s * ∑ n : Fin (2 * K),
      ((complexPairSpectralWeight A B m n).mulVec (fnoModalCoeff μD modes v n)) i
  change ∑ m : Fin (2 * K), term m = _
  have h_sum_m : ∑ m : Fin (2 * K), term m =
      ∑ k : Fin K, (term ⟨2 * k.1, by omega⟩ + term ⟨2 * k.1 + 1, by omega⟩) := by
    let e : Fin K × Fin 2 ≃ Fin (2 * K) :=
      { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun m ↦
          (⟨m.1 / 2, Nat.div_lt_of_lt_mul m.isLt⟩, ⟨m.1 % 2, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨k, r⟩ ↦ by
          have hr : r.1 < 2 := r.isLt
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨m, hm⟩ ↦ Fin.ext (by dsimp; omega) }
    rw [← Fintype.sum_equiv e (fun p ↦ term (e p)) term (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fin.sum_univ_two, e]
  rw [h_sum_m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h_pair_sum : ∀ m : Fin (2 * K),
      (∑ n : Fin (2 * K),
        ((complexPairSpectralWeight A B m n).mulVec (fnoModalCoeff μD modes v n)) i) =
      let k₀ : Fin K := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.isLt⟩
      ((complexPairSpectralWeight A B m ⟨2 * k₀.1, by omega⟩).mulVec
          (fnoModalCoeff μD modes v ⟨2 * k₀.1, by omega⟩)) i +
        ((complexPairSpectralWeight A B m ⟨2 * k₀.1 + 1, by omega⟩).mulVec
          (fnoModalCoeff μD modes v ⟨2 * k₀.1 + 1, by omega⟩)) i := by
    intro m
    let k₀ : Fin K := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.isLt⟩
    let n0 : Fin (2 * K) := ⟨2 * k₀.1, by omega⟩
    let n1 : Fin (2 * K) := ⟨2 * k₀.1 + 1, by omega⟩
    have h_zero : ∀ n ∈ (Finset.univ : Finset (Fin (2 * K))), n ∉ ({n0, n1} : Finset _) →
        ((complexPairSpectralWeight A B m n).mulVec (fnoModalCoeff μD modes v n)) i = 0 := by
      intro n _ hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hdiv : m.1 / 2 ≠ n.1 / 2 := by
        intro h
        change k₀.1 = n.1 / 2 at h
        have h1 : n.1 = 2 * k₀.1 ∨ n.1 = 2 * k₀.1 + 1 := by omega
        rcases h1 with h1 | h1
        · exact hn.1 (Fin.ext h1)
        · exact hn.2 (Fin.ext h1)
      simp [complexPairSpectralWeight, hdiv, Matrix.zero_mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ ({n0, n1} : Finset _)) h_zero]
    have hne : n0 ≠ n1 := by simp [n0, n1, Fin.ext_iff]
    rw [Finset.sum_pair hne]
  have hm0 : modes ⟨2 * k.1, by omega⟩ s = cosM k s := by
    have hmod : (2 * k.1) % 2 = 0 := by omega
    have hdiv : (2 * k.1) / 2 = k.1 := by omega
    simp [modes, hmod, hdiv]
  have hm1 : modes ⟨2 * k.1 + 1, by omega⟩ s = sinM k s := by
    have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
    simp [modes, hdiv]
  have hw00 : complexPairSpectralWeight A B ⟨2 * k.1, by omega⟩ ⟨2 * k.1, by omega⟩ = A k := by
    simp [complexPairSpectralWeight, show (2 * k.1) / 2 = k.1 by omega,
      show (2 * k.1) % 2 = 0 by omega]
  have hw01 : complexPairSpectralWeight A B ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ = B k := by
    simp [complexPairSpectralWeight, show (2 * k.1) / 2 = k.1 by omega,
      show (2 * k.1 + 1) / 2 = k.1 by omega, show (2 * k.1) % 2 = 0 by omega,
      show (2 * k.1 + 1) % 2 = 1 by omega]
  have hw10 : complexPairSpectralWeight A B ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩ = -B k := by
    simp [complexPairSpectralWeight, show (2 * k.1) / 2 = k.1 by omega,
      show (2 * k.1 + 1) / 2 = k.1 by omega, show (2 * k.1) % 2 = 0 by omega,
      show (2 * k.1 + 1) % 2 = 1 by omega]
  have hw11 :
      complexPairSpectralWeight A B ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ = A k := by
    simp [complexPairSpectralWeight, show (2 * k.1 + 1) / 2 = k.1 by omega,
      show (2 * k.1 + 1) % 2 = 1 by omega]
  dsimp only [term]
  rw [h_pair_sum ⟨2 * k.1, by omega⟩, h_pair_sum ⟨2 * k.1 + 1, by omega⟩, hm0, hm1]
  simp only [show (2 * k.1) / 2 = k.1 by omega, show (2 * k.1 + 1) / 2 = k.1 by omega]
  rw [hw00, hw01, hw10, hw11, Matrix.neg_mulVec, Pi.neg_apply]

/-- Continuous-domain FNO layer applying continuous activation `σ` coordinatewise. -/
def fnoLayer {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in d_out : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (R : Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) (v : C(D, Fin d_in → ℝ)) : C(D, Fin d_out → ℝ) :=
  (ContinuousMap.mk (fun x ↦ σ ∘ x) (Pi.continuous_postcomp hσ)).comp
    (fnoPreActivation μD modes W R b v)

theorem fnoLayer_def {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in d_out : ℕ} :
    fnoLayer (D := D) (M := M) (d_in := d_in) (d_out := d_out) = fun μD modes σ hσ W R b v ↦
      (ContinuousMap.mk (fun x ↦ σ ∘ x) (Pi.continuous_postcomp hσ)).comp
        (fnoPreActivation μD modes W R b v) := by rfl

@[simp, grind =]
theorem fnoLayer_apply {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in d_out : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (R : Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) (v : C(D, Fin d_in → ℝ)) (s : D) (i : Fin d_out) :
    fnoLayer μD modes σ hσ W R b v s i = σ (fnoPreActivation μD modes W R b v s i) := by rfl

/-- Continuity of `fnoPreActivation` between Banach spaces of continuous fields. -/
theorem continuous_fnoPreActivation {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in d_out : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (R : Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ) :
    Continuous (fnoPreActivation μD modes W R b) := by
  let wMap : C(Fin d_in → ℝ, Fin d_out → ℝ) :=
    ⟨fun x i ↦ (W.mulVec x) i, continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finset_sum' _ (f := fun j (x : Fin d_in → ℝ) ↦ W i j * x j) fun j _ ↦
        continuous_const.mul (continuous_apply j)⟩
  let modeLift (m : Fin M) (i : Fin d_out) : C(D, Fin d_out → ℝ) :=
    ⟨fun s k ↦ if k = i then modes m s else 0, continuous_pi fun k ↦ by
      by_cases hk : k = i <;> simp [hk, (modes m).continuous, continuous_const]⟩
  have h_eq : fnoPreActivation μD modes W R b = fun v ↦ wMap.comp v +
      (∑ m : Fin M, ∑ n : Fin M, ∑ i : Fin d_out, ∑ j : Fin d_in,
        (R m n i j * fnoModalCoeff μD modes v n j) • modeLift m i) +
      ContinuousMap.const D b := by
    ext v s i
    simp only [fnoPreActivation_apply, ContinuousMap.add_apply, ContinuousMap.comp_apply,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wMap, modeLift, ContinuousMap.coe_mk,
      Matrix.mulVec, dotProduct]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun m _ ↦ ?_)) rfl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [h_eq]
  refine ((ContinuousMap.continuous_postcomp wMap).add ?_).add continuous_const
  exact continuous_finset_sum' _ fun m _ ↦ continuous_finset_sum' _ fun n _ ↦
    continuous_finset_sum' _ fun i _ ↦ continuous_finset_sum' _ fun j _ ↦
      (continuous_const.mul (continuous_fnoModalCoeff μD modes n j)).smul continuous_const

/-- Continuity of `v ↦ fnoLayer μD modes σ hσ W R b v` on
`C(D, Fin d_in → ℝ) → C(D, Fin d_out → ℝ)`. -/
theorem continuous_fnoLayer {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in d_out : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (R : Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) :
    Continuous (fnoLayer μD modes σ hσ W R b) := by
  let post : C(Fin d_out → ℝ, Fin d_out → ℝ) := ⟨fun x ↦ σ ∘ x, Pi.continuous_postcomp hσ⟩
  exact (ContinuousMap.continuous_postcomp post).comp (continuous_fnoPreActivation μD modes W R b)

/-- Real cosine 2D Fourier mode $\mathrm{Re}(e^{2\pi i k_x x / L_x} e^{2\pi i k_z z / L_z})$ on
`WallTorus Lx Lz`. -/
def wallFourierCos (Lx Lz : ℝ) (kx kz : ℤ) : C(WallTorus Lx Lz, ℝ) :=
  ⟨fun s ↦ (fourier kx s.1 * fourier kz s.2).re, Complex.continuous_re.comp
    (((fourier kx).continuous.comp continuous_fst).mul ((fourier kz).continuous.comp
      continuous_snd))⟩

theorem wallFourierCos_def : wallFourierCos = fun (Lx Lz : ℝ) (kx kz : ℤ) ↦
    ⟨fun (s : WallTorus Lx Lz) ↦ (fourier kx s.1 * fourier kz s.2).re, Complex.continuous_re.comp
      (((fourier kx).continuous.comp continuous_fst).mul ((fourier kz).continuous.comp
        continuous_snd))⟩ := by rfl

@[simp, grind =]
theorem wallFourierCos_apply (Lx Lz : ℝ) (kx kz : ℤ) (s : WallTorus Lx Lz) :
    wallFourierCos Lx Lz kx kz s = (fourier kx s.1 * fourier kz s.2).re := by rfl

/-- Real sine 2D Fourier mode $\mathrm{Im}(e^{2\pi i k_x x / L_x} e^{2\pi i k_z z / L_z})$ on
`WallTorus Lx Lz`. -/
def wallFourierSin (Lx Lz : ℝ) (kx kz : ℤ) : C(WallTorus Lx Lz, ℝ) :=
  ⟨fun s ↦ (fourier kx s.1 * fourier kz s.2).im, Complex.continuous_im.comp
    (((fourier kx).continuous.comp continuous_fst).mul ((fourier kz).continuous.comp
      continuous_snd))⟩

theorem wallFourierSin_def : wallFourierSin = fun (Lx Lz : ℝ) (kx kz : ℤ) ↦
    ⟨fun (s : WallTorus Lx Lz) ↦ (fourier kx s.1 * fourier kz s.2).im, Complex.continuous_im.comp
      (((fourier kx).continuous.comp continuous_fst).mul ((fourier kz).continuous.comp
        continuous_snd))⟩ := by rfl

@[simp, grind =]
theorem wallFourierSin_apply (Lx Lz : ℝ) (kx kz : ℤ) (s : WallTorus Lx Lz) :
    wallFourierSin Lx Lz kx kz s = (fourier kx s.1 * fourier kz s.2).im := by rfl

/-- The $(0, 0)$ cosine Fourier mode on `WallTorus Lx Lz` equals `1`. -/
@[simp]
theorem wallFourierCos_zero_zero (Lx Lz : ℝ) : wallFourierCos Lx Lz 0 0 = 1 := by ext s; simp

/-- The $(0, 0)$ sine Fourier mode on `WallTorus Lx Lz` equals `0`. -/
@[simp]
theorem wallFourierSin_zero_zero (Lx Lz : ℝ) : wallFourierSin Lx Lz 0 0 = 0 := by ext s; simp

/-! ### 2. Multiplicative Filter Network conditioning on the Reynolds number -/

/-- Reference Reynolds-number normalization constant $\mathrm{Re}_m = 100{,}000$. -/
def reynoldsScale : ℝ := 100000

theorem reynoldsScale_def : reynoldsScale = 100000 := by rfl

@[simp, grind =]
theorem reynoldsScale_val : reynoldsScale = 100000 := by rfl

/-- Sinusoidal Reynolds-number filter
$g(\mathrm{Re}; \omega, \tau)_j = \sin(\omega_j \frac{\mathrm{Re}}{\mathrm{Re}_m} + \tau_j)$. -/
def sinusoidalReynoldsFilter {d : ℕ} (ω τ : Fin d → ℝ) (Re : ℝ) : Fin d → ℝ :=
  fun j ↦ Real.sin (ω j * (Re / reynoldsScale) + τ j)

theorem sinusoidalReynoldsFilter_def {d : ℕ} :
    sinusoidalReynoldsFilter (d := d) =
      fun ω τ Re j ↦ Real.sin (ω j * (Re / reynoldsScale) + τ j) := by rfl

@[simp, grind =]
theorem sinusoidalReynoldsFilter_apply {d : ℕ} (ω τ : Fin d → ℝ) (Re : ℝ) (j : Fin d) :
    sinusoidalReynoldsFilter ω τ Re j = Real.sin (ω j * (Re / reynoldsScale) + τ j) := by rfl

/-- Uniform amplitude bound `|sinusoidalReynoldsFilter ω τ Re j| ≤ 1`. -/
theorem abs_sinusoidalReynoldsFilter_le {d : ℕ} (ω τ : Fin d → ℝ) (Re : ℝ) (j : Fin d) :
    |sinusoidalReynoldsFilter ω τ Re j| ≤ 1 :=
  Real.abs_sin_le_one _

/-- Single multiplicative-filter hidden layer
$(W^{(i)}, b^{(i)}, \omega^{(i+1)}, \tau^{(i+1)})$. -/
@[ext]
structure MfnStep (d : ℕ) where
  /-- Affine weight matrix $W^{(i)} \in \mathbb{R}^{d \times d}$. -/
  weight : Matrix (Fin d) (Fin d) ℝ
  /-- Affine bias vector $b^{(i)} \in \mathbb{R}^d$. -/
  bias : Fin d → ℝ
  /-- Sinusoidal Reynolds-filter frequency $\omega^{(i+1)} \in \mathbb{R}^d$. -/
  freq : Fin d → ℝ
  /-- Sinusoidal Reynolds-filter phase $\tau^{(i+1)} \in \mathbb{R}^d$. -/
  phase : Fin d → ℝ

/-- Evaluation of one multiplicative-filter layer
$z \mapsto (W z + b) \circ g(\mathrm{Re}; \omega, \tau)$. -/
def mfnStepEval {d : ℕ} (step : MfnStep d) (Re : ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (step.weight.mulVec z j + step.bias j) *
    sinusoidalReynoldsFilter step.freq step.phase Re j

theorem mfnStepEval_def {d : ℕ} : mfnStepEval (d := d) = fun step Re z j ↦
    (step.weight.mulVec z j + step.bias j) *
      sinusoidalReynoldsFilter step.freq step.phase Re j := by rfl

@[simp, grind =]
theorem mfnStepEval_apply {d : ℕ} (step : MfnStep d) (Re : ℝ) (z : Fin d → ℝ) (j : Fin d) :
    mfnStepEval step Re z j = (step.weight.mulVec z j + step.bias j) *
      sinusoidalReynoldsFilter step.freq step.phase Re j := by rfl

/-- Multi-layer MFN hidden-feature recursion $z^{(1)} \mapsto z^{(L)}$ across `steps`. -/
def mfnHiddenRecursion {d : ℕ} (steps : List (MfnStep d)) (Re : ℝ) (z1 : Fin d → ℝ) :
    Fin d → ℝ :=
  steps.foldl (fun z step ↦ mfnStepEval step Re z) z1

theorem mfnHiddenRecursion_def {d : ℕ} : mfnHiddenRecursion (d := d) =
    fun steps Re z1 ↦ steps.foldl (fun z step ↦ mfnStepEval step Re z) z1 := by rfl

@[simp, grind =]
theorem mfnHiddenRecursion_nil {d : ℕ} (Re : ℝ) (z1 : Fin d → ℝ) :
    mfnHiddenRecursion [] Re z1 = z1 := by rfl

@[simp, grind =]
theorem mfnHiddenRecursion_cons {d : ℕ} (step : MfnStep d) (steps : List (MfnStep d)) (Re : ℝ)
    (z1 : Fin d → ℝ) : mfnHiddenRecursion (step :: steps) Re z1 =
      mfnHiddenRecursion steps Re (mfnStepEval step Re z1) := by rfl

@[simp, grind =]
theorem mfnHiddenRecursion_append_singleton {d : ℕ} (steps : List (MfnStep d)) (step : MfnStep d)
    (Re : ℝ) (z1 : Fin d → ℝ) : mfnHiddenRecursion (steps ++ [step]) Re z1 =
      mfnStepEval step Re (mfnHiddenRecursion steps Re z1) := by
  calc mfnHiddenRecursion (steps ++ [step]) Re z1
      = (steps ++ [step]).foldl (fun z s ↦ mfnStepEval s Re z) z1 := rfl
    _ = mfnStepEval step Re (steps.foldl (fun z s ↦ mfnStepEval s Re z) z1) := by
        simp [List.foldl_append]
    _ = mfnStepEval step Re (mfnHiddenRecursion steps Re z1) := rfl

/-- Continuity of the multi-layer MFN hidden recursion `z ↦ mfnHiddenRecursion steps Re z`. -/
theorem continuous_mfnHiddenRecursion {d : ℕ} (steps : List (MfnStep d)) (Re : ℝ) :
    Continuous (mfnHiddenRecursion steps Re) := by
  induction steps with
  | nil => exact continuous_id
  | cons step rest ih =>
    have hs : Continuous (mfnStepEval step Re) := continuous_pi fun j ↦ by
      simp only [mfnStepEval_apply, Matrix.mulVec, dotProduct]
      exact ((continuous_finset_sum' _ fun k _ ↦
        (continuous_const : Continuous fun _ ↦ step.weight j k).mul (continuous_apply k)).add
        continuous_const).mul continuous_const
    exact ih.comp hs

/-- Continuity of the MFN readout `z ↦ W_last.mulVec (mfnHiddenRecursion steps Re z) + b_last`. -/
theorem continuous_mfnReadout {d d_out : ℕ} (steps : List (MfnStep d))
    (W_last : Matrix (Fin d_out) (Fin d) ℝ) (b_last : Fin d_out → ℝ) (Re : ℝ) :
    Continuous (fun z ↦ W_last.mulVec (mfnHiddenRecursion steps Re z) + b_last) :=
  continuous_pi fun i ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (continuous_finset_sum' _ fun j _ ↦
      (continuous_const : Continuous fun _ ↦ W_last i j).mul
        ((continuous_apply j).comp (continuous_mfnHiddenRecursion steps Re))).add continuous_const

/-- Full Multiplicative Filter Network evaluation $h_{pm}(s) = W^{(L)} z^{(L)}(s) + b^{(L)}$. -/
def mfnEval {D : Type*} [TopologicalSpace D] {d d_out : ℕ} (steps : List (MfnStep d))
    (W_last : Matrix (Fin d_out) (Fin d) ℝ) (b_last : Fin d_out → ℝ) (Re : ℝ)
    (hp : C(D, Fin d → ℝ)) : C(D, Fin d_out → ℝ) :=
  (ContinuousMap.mk _ (continuous_mfnReadout steps W_last b_last Re)).comp hp

theorem mfnEval_def {D : Type*} [TopologicalSpace D] {d d_out : ℕ} :
    mfnEval (D := D) (d := d) (d_out := d_out) = fun steps W_last b_last Re hp ↦
      (ContinuousMap.mk _ (continuous_mfnReadout steps W_last b_last Re)).comp hp := by rfl

@[simp, grind =]
theorem mfnEval_apply {D : Type*} [TopologicalSpace D] {d d_out : ℕ} (steps : List (MfnStep d))
    (W_last : Matrix (Fin d_out) (Fin d) ℝ) (b_last : Fin d_out → ℝ) (Re : ℝ)
    (hp : C(D, Fin d → ℝ)) (s : D) :
    mfnEval steps W_last b_last Re hp s =
      W_last.mulVec (mfnHiddenRecursion steps Re (hp s)) + b_last := by rfl

/-- Operator-level continuity of `mfnEval`. -/
theorem continuous_mfnEval {D : Type*} [TopologicalSpace D] {d d_out : ℕ}
    (steps : List (MfnStep d)) (W_last : Matrix (Fin d_out) (Fin d) ℝ) (b_last : Fin d_out → ℝ)
    (Re : ℝ) : Continuous (mfnEval (D := D) steps W_last b_last Re) :=
  ContinuousMap.continuous_postcomp _

/-! ### 3. Zero-net-mass-flux policy operator $M_p$, smooth readout family, and policy loss -/

/-- Spatial mean $\frac{1}{\mu_\Gamma(\Gamma)} \int_\Gamma \psi(s) \, \mathrm{d}\mu_\Gamma(s)$. -/
def wallMean {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (ψ : C(Γ, ℝ)) : ℝ :=
  (μΓ.real Set.univ)⁻¹ * ∫ s, ψ s ∂μΓ

theorem wallMean_def {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] :
    wallMean (Γ := Γ) = fun μΓ ψ ↦ (μΓ.real Set.univ)⁻¹ * ∫ s, ψ s ∂μΓ := by rfl

@[simp, grind =]
theorem wallMean_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (ψ : C(Γ, ℝ)) : wallMean μΓ ψ = (μΓ.real Set.univ)⁻¹ * ∫ s, ψ s ∂μΓ := by rfl

/-- Zero-mean normalization $\psi - \mathrm{mean}(\psi)$ enforcing zero net mass flux. -/
def zeroMeanSub {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (ψ : C(Γ, ℝ)) : C(Γ, ℝ) :=
  ψ - ContinuousMap.const Γ (wallMean μΓ ψ)

theorem zeroMeanSub_def {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] :
    zeroMeanSub (Γ := Γ) = fun μΓ ψ ↦ ψ - ContinuousMap.const Γ (wallMean μΓ ψ) := by rfl

@[simp, grind =]
theorem zeroMeanSub_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (ψ : C(Γ, ℝ)) (s : Γ) : zeroMeanSub μΓ ψ s = ψ s - wallMean μΓ ψ := by rfl

/-- Uniform bound `|wallMean μΓ ψ| ≤ ‖ψ‖` on compact walls. -/
theorem abs_wallMean_le_norm {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (ψ : C(Γ, ℝ)) :
    |wallMean μΓ ψ| ≤ ‖ψ‖ := by
  rw [wallMean_apply, abs_mul, abs_inv, abs_of_nonneg measureReal_nonneg]
  by_cases h0 : μΓ.real Set.univ = 0
  · simp [h0]
  · have hpos : 0 < μΓ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hint : |∫ s, ψ s ∂μΓ| ≤ ‖ψ‖ * μΓ.real Set.univ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun s ↦ ψ.norm_coe_le_norm s)
    calc (μΓ.real Set.univ)⁻¹ * |∫ s, ψ s ∂μΓ|
        ≤ (μΓ.real Set.univ)⁻¹ * (‖ψ‖ * μΓ.real Set.univ) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)
      _ = ‖ψ‖ := by field_simp [h0]

/-- Zero net mass flux: `∫ s, zeroMeanSub μΓ ψ s ∂μΓ = 0` when `μΓ Set.univ ≠ 0`. -/
theorem integral_zeroMeanSub_eq_zero {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {μΓ : Measure Γ} [IsFiniteMeasure μΓ]
    (hμ : μΓ Set.univ ≠ 0) (ψ : C(Γ, ℝ)) : ∫ s, zeroMeanSub μΓ ψ s ∂μΓ = 0 := by
  have hreal : μΓ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μΓ Set.univ⟩
  simp only [zeroMeanSub_apply]
  rw [integral_sub (integrable_continuous_of_compact μΓ ψ) (integrable_const _), integral_const,
    smul_eq_mul, wallMean_apply]
  field_simp [hreal]; ring

/-- Idempotence of zero-mean projection. -/
theorem zeroMeanSub_idem {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] {μΓ : Measure Γ} [IsFiniteMeasure μΓ] (hμ : μΓ Set.univ ≠ 0)
    (ψ : C(Γ, ℝ)) : zeroMeanSub μΓ (zeroMeanSub μΓ ψ) = zeroMeanSub μΓ ψ := by
  ext s
  rw [zeroMeanSub_apply, wallMean_apply, integral_zeroMeanSub_eq_zero hμ ψ, mul_zero, sub_zero]

/-- Constant-shift invariance of `zeroMeanSub`. -/
theorem zeroMeanSub_add_const {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {μΓ : Measure Γ} [IsFiniteMeasure μΓ]
    (hμ : μΓ Set.univ ≠ 0) (ψ : C(Γ, ℝ)) (c : ℝ) :
    zeroMeanSub μΓ (ψ + ContinuousMap.const Γ c) = zeroMeanSub μΓ ψ := by
  have hreal : μΓ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μΓ Set.univ⟩
  ext s
  simp only [zeroMeanSub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
    wallMean_apply]
  rw [integral_add (integrable_continuous_of_compact μΓ ψ) (integrable_const c), integral_const,
    smul_eq_mul]
  field_simp [hreal]; ring

/-- $L^2(\mu_\Gamma)$ Pythagorean orthogonality of `zeroMeanSub` relative to any zero-mean `φ`. -/
theorem integral_sub_sq_zeroMeanSub {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {μΓ : Measure Γ} [IsFiniteMeasure μΓ]
    (hμ : μΓ Set.univ ≠ 0) (ψ φ : C(Γ, ℝ)) (hφ : ∫ s, φ s ∂μΓ = 0) :
    ∫ s, (ψ s - φ s) ^ 2 ∂μΓ =
      ∫ s, (ψ s - zeroMeanSub μΓ ψ s) ^ 2 ∂μΓ + ∫ s, (zeroMeanSub μΓ ψ s - φ s) ^ 2 ∂μΓ := by
  set m := wallMean μΓ ψ
  let d : C(Γ, ℝ) := zeroMeanSub μΓ ψ - φ
  have hd_int : ∫ s, d s ∂μΓ = 0 := by
    change ∫ s, (zeroMeanSub μΓ ψ s - φ s) ∂μΓ = 0
    rw [integral_sub (integrable_continuous_of_compact μΓ (zeroMeanSub μΓ ψ))
      (integrable_continuous_of_compact μΓ φ), integral_zeroMeanSub_eq_zero hμ ψ, hφ, sub_zero]
  let f₁ : C(Γ, ℝ) := ⟨fun s ↦ (ψ s - zeroMeanSub μΓ ψ s) ^ 2,
    ((ψ.continuous.sub (zeroMeanSub μΓ ψ).continuous).pow 2)⟩
  let f₂ : C(Γ, ℝ) := ⟨fun s ↦ (zeroMeanSub μΓ ψ s - φ s) ^ 2,
    (((zeroMeanSub μΓ ψ).continuous.sub φ.continuous).pow 2)⟩
  have hpt : (fun s ↦ (ψ s - φ s) ^ 2) = fun s ↦ (f₁ + f₂) s + 2 * m * d s := by
    ext s; simp only [f₁, f₂, d, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.coe_mk, zeroMeanSub_apply, m]; ring
  rw [hpt, integral_add (integrable_continuous_of_compact μΓ (f₁ + f₂))
      ((integrable_continuous_of_compact μΓ d).const_mul (2 * m)),
    show (fun s ↦ (f₁ + f₂) s) = fun s ↦ f₁ s + f₂ s from rfl,
    integral_add (integrable_continuous_of_compact μΓ f₁)
      (integrable_continuous_of_compact μΓ f₂),
    integral_const_mul, hd_int, mul_zero, add_zero]
  rfl

/-- Continuous linear map `zeroMeanSubCLM μΓ : C(Γ, ℝ) →L[ℝ] C(Γ, ℝ)`. -/
def zeroMeanSubCLM {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ] : C(Γ, ℝ) →L[ℝ] C(Γ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := zeroMeanSub μΓ
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext s; simp only [zeroMeanSub_apply, ContinuousMap.add_apply, wallMean_apply]
        rw [integral_add (integrable_continuous_of_compact μΓ ψ₁)
          (integrable_continuous_of_compact μΓ ψ₂)]; ring
      map_smul' := fun c ψ ↦ by
        ext s; simp only [zeroMeanSub_apply, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, wallMean_apply, integral_const_mul]; ring }
    2 (fun ψ ↦ ((zeroMeanSub μΓ ψ).norm_le (by positivity)).mpr fun s ↦ by
      calc ‖zeroMeanSub μΓ ψ s‖ = ‖ψ s - wallMean μΓ ψ‖ := rfl
        _ ≤ ‖ψ s‖ + ‖wallMean μΓ ψ‖ := norm_sub_le _ _
        _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add (ψ.norm_coe_le_norm s)
            (by simpa [Real.norm_eq_abs] using abs_wallMean_le_norm μΓ ψ)
        _ = 2 * ‖ψ‖ := by ring)

theorem zeroMeanSubCLM_def {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ] :
    (zeroMeanSubCLM μΓ : C(Γ, ℝ) → C(Γ, ℝ)) = zeroMeanSub μΓ := by rfl

@[simp, grind =]
theorem zeroMeanSubCLM_apply {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (ψ : C(Γ, ℝ)) :
    zeroMeanSubCLM μΓ ψ = zeroMeanSub μΓ ψ := by rfl

/-- Operator-norm bound `‖zeroMeanSubCLM μΓ‖ ≤ 2`. -/
theorem norm_zeroMeanSubCLM_le {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ] :
    ‖zeroMeanSubCLM μΓ‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Policy operator $M_p(p_w)$ composing an FNO encoder, Reynolds-conditioned MFN, FNO decoder,
and zero-mean normalization. -/
def policyOperator {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] {M d d_m : ℕ}
    (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc)
    (enc : FourierLayer M 1 d) (steps : List (MfnStep d)) (W_mfn : Matrix (Fin d_m) (Fin d) ℝ)
    (b_mfn : Fin d_m → ℝ) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (dec : FourierLayer M d_m 1)
    (Re : ℝ) (pw : C(Γ, ℝ)) : C(Γ, ℝ) :=
  zeroMeanSub μΓ (projScalarChannel
    (fnoLayer μΓ modes σ_dec hσ_dec dec.localWeight dec.spectralWeight dec.bias
      (mfnEval steps W_mfn b_mfn Re
        (fnoLayer μΓ modes σ_enc hσ_enc enc.localWeight enc.spectralWeight enc.bias
          (liftScalarChannel pw)))))

theorem policyOperator_def {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] {M d d_m : ℕ} :
    policyOperator (Γ := Γ) (M := M) (d := d) (d_m := d_m) =
      fun μΓ modes σ_enc hσ_enc enc steps W_mfn b_mfn σ_dec hσ_dec dec Re pw ↦
        zeroMeanSub μΓ (projScalarChannel
          (fnoLayer μΓ modes σ_dec hσ_dec dec.localWeight dec.spectralWeight dec.bias
            (mfnEval steps W_mfn b_mfn Re
              (fnoLayer μΓ modes σ_enc hσ_enc enc.localWeight enc.spectralWeight enc.bias
                (liftScalarChannel pw))))) := by rfl

@[simp, grind =]
theorem policyOperator_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] {M d d_m : ℕ}
    (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc)
    (enc : FourierLayer M 1 d) (steps : List (MfnStep d)) (W_mfn : Matrix (Fin d_m) (Fin d) ℝ)
    (b_mfn : Fin d_m → ℝ) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (dec : FourierLayer M d_m 1)
    (Re : ℝ) (pw : C(Γ, ℝ)) :
    policyOperator μΓ modes σ_enc hσ_enc enc steps W_mfn b_mfn σ_dec hσ_dec dec Re pw =
      zeroMeanSub μΓ (projScalarChannel
        (fnoLayer μΓ modes σ_dec hσ_dec dec.localWeight dec.spectralWeight dec.bias
          (mfnEval steps W_mfn b_mfn Re
            (fnoLayer μΓ modes σ_enc hσ_enc enc.localWeight enc.spectralWeight enc.bias
              (liftScalarChannel pw))))) := by rfl

/-- Zero-net-mass-flux guarantee for `policyOperator`. -/
theorem integral_policyOperator_eq_zero {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d d_m : ℕ} {μΓ : Measure Γ}
    [IsFiniteMeasure μΓ] (hμ : μΓ Set.univ ≠ 0) (modes : Fin M → C(Γ, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (enc : FourierLayer M 1 d)
    (steps : List (MfnStep d)) (W_mfn : Matrix (Fin d_m) (Fin d) ℝ) (b_mfn : Fin d_m → ℝ)
    (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (dec : FourierLayer M d_m 1) (Re : ℝ)
    (pw : C(Γ, ℝ)) :
    ∫ s, policyOperator μΓ modes σ_enc hσ_enc enc steps W_mfn b_mfn σ_dec hσ_dec dec Re pw s
      ∂μΓ = 0 :=
  integral_zeroMeanSub_eq_zero hμ (projScalarChannel
    (fnoLayer μΓ modes σ_dec hσ_dec dec.localWeight dec.spectralWeight dec.bias
      (mfnEval steps W_mfn b_mfn Re
        (fnoLayer μΓ modes σ_enc hσ_enc enc.localWeight enc.spectralWeight enc.bias
          (liftScalarChannel pw)))))

/-- Continuity of `pw ↦ policyOperator ... pw` on `C(Γ, ℝ) → C(Γ, ℝ)`. -/
theorem continuous_policyOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d d_m : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc)
    (enc : FourierLayer M 1 d) (steps : List (MfnStep d)) (W_mfn : Matrix (Fin d_m) (Fin d) ℝ)
    (b_mfn : Fin d_m → ℝ) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (dec : FourierLayer M d_m 1)
    (Re : ℝ) :
    Continuous
      (policyOperator μΓ modes σ_enc hσ_enc enc steps W_mfn b_mfn σ_dec hσ_dec dec Re) := by
  let pProj : C(Fin 1 → ℝ, ℝ) := ⟨fun x ↦ x 0, continuous_apply 0⟩
  let pLift : C(ℝ, Fin 1 → ℝ) := ⟨fun x ↦ fun _ ↦ x, continuous_pi fun _ ↦ continuous_id⟩
  exact (zeroMeanSubCLM μΓ).continuous.comp ((ContinuousMap.continuous_postcomp pProj).comp
    ((continuous_fnoLayer μΓ modes σ_dec hσ_dec _ _ _).comp
      ((continuous_mfnEval steps W_mfn b_mfn Re).comp
        ((continuous_fnoLayer μΓ modes σ_enc hσ_enc _ _ _).comp
          (ContinuousMap.continuous_postcomp pLift)))))

/-- Finite index type for trainable MFN and FNO decoder weights (`L` hidden MFN steps, width `d`
to `d_m`, and `M × M` spectral kernel matrices). -/
abbrev PolicyMfnDecIndex (M L d d_m : ℕ) : Type :=
  (Fin L × ((Fin d × Fin d) ⊕ Fin d ⊕ Fin d ⊕ Fin d)) ⊕
  ((Fin d_m × Fin d) ⊕ Fin d_m) ⊕
  (Fin d_m ⊕ (Fin M × Fin M × Fin d_m) ⊕ Unit)

/-- Finite index type for all trainable weights of the policy operator $M_p$:
FNO encoder (`1 → d`), `L`-step Reynolds-conditioned MFN (`d → d_m`), and FNO decoder (`d_m → 1`),
each with full `M × M` mode-coupling spectral kernels. -/
abbrev PolicyWeightIndex (M L d d_m : ℕ) : Type :=
  ((Fin d × Fin 1) ⊕ (Fin M × Fin M × Fin d × Fin 1) ⊕ Fin d) ⊕
  PolicyMfnDecIndex M L d d_m

/-- FNO encoder layer extracted from `θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)`. -/
def policyEncoderLayer {M L d d_m : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) :
    FourierLayer M 1 d where
  localWeight i j := θ (Sum.inl (Sum.inl (i, j)))
  spectralWeight m n i j := θ (Sum.inl (Sum.inr (Sum.inl (m, n, i, j))))
  bias i := θ (Sum.inl (Sum.inr (Sum.inr i)))

theorem policyEncoderLayer_def {M L d d_m : ℕ} :
    policyEncoderLayer (M := M) (L := L) (d := d) (d_m := d_m) = fun θ ↦
      ⟨fun i j ↦ θ (Sum.inl (Sum.inl (i, j))),
        fun m n i j ↦ θ (Sum.inl (Sum.inr (Sum.inl (m, n, i, j)))),
        fun i ↦ θ (Sum.inl (Sum.inr (Sum.inr i)))⟩ := by rfl

@[simp, grind =]
theorem policyEncoderLayer_apply {M L d d_m : ℕ}
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) :
    policyEncoderLayer θ =
      ⟨fun i j ↦ θ (Sum.inl (Sum.inl (i, j))),
        fun m n i j ↦ θ (Sum.inl (Sum.inr (Sum.inl (m, n, i, j)))),
        fun i ↦ θ (Sum.inl (Sum.inr (Sum.inr i)))⟩ := by rfl

/-- `l`-th MFN hidden step extracted from tail weight vector `η`. -/
def policyMfnStepOfTail {M L d d_m : ℕ} (η : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m))
    (l : Fin L) : MfnStep d where
  weight i j := η (Sum.inl (l, Sum.inl (i, j)))
  bias i := η (Sum.inl (l, Sum.inr (Sum.inl i)))
  freq i := η (Sum.inl (l, Sum.inr (Sum.inr (Sum.inl i))))
  phase i := η (Sum.inl (l, Sum.inr (Sum.inr (Sum.inr i))))

@[simp, grind =]
theorem policyMfnStepOfTail_apply {M L d d_m : ℕ}
    (η : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m)) (l : Fin L) :
    policyMfnStepOfTail η l =
      ⟨fun i j ↦ η (Sum.inl (l, Sum.inl (i, j))),
        fun i ↦ η (Sum.inl (l, Sum.inr (Sum.inl i))),
        fun i ↦ η (Sum.inl (l, Sum.inr (Sum.inr (Sum.inl i)))),
        fun i ↦ η (Sum.inl (l, Sum.inr (Sum.inr (Sum.inr i))))⟩ := by rfl

/-- `l`-th MFN hidden step extracted from full policy weight vector `θ`. -/
def policyMfnStep {M L d d_m : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m))
    (l : Fin L) : MfnStep d where
  weight i j := θ (Sum.inr (Sum.inl (l, Sum.inl (i, j))))
  bias i := θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inl i))))
  freq i := θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inr (Sum.inl i)))))
  phase i := θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inr (Sum.inr i)))))

theorem policyMfnStep_def {M L d d_m : ℕ} :
    policyMfnStep (M := M) (L := L) (d := d) (d_m := d_m) = fun θ l ↦
      ⟨fun i j ↦ θ (Sum.inr (Sum.inl (l, Sum.inl (i, j)))),
        fun i ↦ θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inl i)))),
        fun i ↦ θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inr (Sum.inl i))))),
        fun i ↦ θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inr (Sum.inr i)))))⟩ := by rfl

@[simp, grind =]
theorem policyMfnStep_apply {M L d d_m : ℕ}
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) (l : Fin L) :
    policyMfnStep θ l =
      ⟨fun i j ↦ θ (Sum.inr (Sum.inl (l, Sum.inl (i, j)))),
        fun i ↦ θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inl i)))),
        fun i ↦ θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inr (Sum.inl i))))),
        fun i ↦ θ (Sum.inr (Sum.inl (l, Sum.inr (Sum.inr (Sum.inr i)))))⟩ := by rfl

/-- List of `L` MFN hidden steps extracted from `θ`. -/
def policyMfnSteps {M L d d_m : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) :
    List (MfnStep d) :=
  List.ofFn (policyMfnStep θ)

@[simp, grind =]
theorem policyMfnSteps_apply {M L d d_m : ℕ}
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) :
    policyMfnSteps θ = List.ofFn (policyMfnStep θ) := by rfl

/-- Output MFN linear transform $W^{(L+1)} \in \mathbb{R}^{d_m \times d}$ from `θ`. -/
def policyMfnWeight {M L d d_m : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) :
    Matrix (Fin d_m) (Fin d) ℝ :=
  fun i j ↦ θ (Sum.inr (Sum.inr (Sum.inl (Sum.inl (i, j)))))

theorem policyMfnWeight_def {M L d d_m : ℕ} :
    policyMfnWeight (M := M) (L := L) (d := d) (d_m := d_m) =
      fun θ i j ↦ θ (Sum.inr (Sum.inr (Sum.inl (Sum.inl (i, j))))) := by rfl

@[simp, grind =]
theorem policyMfnWeight_apply {M L d d_m : ℕ}
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) (i : Fin d_m) (j : Fin d) :
    policyMfnWeight θ i j = θ (Sum.inr (Sum.inr (Sum.inl (Sum.inl (i, j))))) := by rfl

/-- Output MFN bias $b^{(L+1)} \in \mathbb{R}^{d_m}$ extracted from `θ`. -/
def policyMfnBias {M L d d_m : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) :
    Fin d_m → ℝ :=
  fun i ↦ θ (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))

theorem policyMfnBias_def {M L d d_m : ℕ} :
    policyMfnBias (M := M) (L := L) (d := d) (d_m := d_m) =
      fun θ i ↦ θ (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))) := by rfl

@[simp, grind =]
theorem policyMfnBias_apply {M L d d_m : ℕ}
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) (i : Fin d_m) :
    policyMfnBias θ i = θ (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))) := by rfl

/-- Spectral FNO readout decoder layer extracted from `θ`. -/
def policyDecoderLayer {M L d d_m : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) :
    FourierLayer M d_m 1 where
  localWeight _ j := θ (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
  spectralWeight m n _ j := θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))))
  bias _ := θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))

theorem policyDecoderLayer_def {M L d d_m : ℕ} :
    policyDecoderLayer (M := M) (L := L) (d := d) (d_m := d_m) = fun θ ↦
      ⟨fun _ j ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))),
        fun m n _ j ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j)))))),
        fun _ ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))⟩ := by rfl

@[simp, grind =]
theorem policyDecoderLayer_apply {M L d d_m : ℕ}
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) :
    policyDecoderLayer θ =
      ⟨fun _ j ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))),
        fun m n _ j ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j)))))),
        fun _ ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))⟩ := by rfl

/-- Tail-only MFN+decoder parameter evaluation on a fixed FNO encoder `enc`. -/
def paramSinPolicyFixedEncOperator {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M L d d_m : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (η : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m))
    (pw : C(Γ, ℝ)) : C(Γ, ℝ) :=
  policyOperator μΓ modes Real.sin Real.continuous_sin enc
    (List.ofFn (policyMfnStepOfTail η))
    (fun i j ↦ η (Sum.inr (Sum.inl (Sum.inl (i, j)))))
    (fun i ↦ η (Sum.inr (Sum.inl (Sum.inr i))))
    id continuous_id
    ⟨fun _ j ↦ η (Sum.inr (Sum.inr (Sum.inl j))),
      fun m n _ j ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))),
      fun _ ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))⟩ Re pw

@[simp, grind =]
theorem paramSinPolicyFixedEncOperator_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M L d d_m : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (η : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m))
    (pw : C(Γ, ℝ)) :
    paramSinPolicyFixedEncOperator μΓ modes enc Re η pw =
      policyOperator μΓ modes Real.sin Real.continuous_sin enc
        (List.ofFn (policyMfnStepOfTail η))
        (fun i j ↦ η (Sum.inr (Sum.inl (Sum.inl (i, j)))))
        (fun i ↦ η (Sum.inr (Sum.inl (Sum.inr i))))
        id continuous_id
        ⟨fun _ j ↦ η (Sum.inr (Sum.inr (Sum.inl j))),
          fun m n _ j ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))),
          fun _ ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))⟩ Re pw := by rfl

/-- Fully parameterized policy operator family on `EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)`
with trainable `Real.sin` FNO encoder, `L`-step Reynolds-conditioned MFN, linear/spectral FNO
decoder, and zero-mean projection. -/
def paramSinPolicyOperator {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] {M L d d_m : ℕ}
    (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (Re : ℝ)
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) (pw : C(Γ, ℝ)) : C(Γ, ℝ) :=
  policyOperator μΓ modes Real.sin Real.continuous_sin (policyEncoderLayer θ)
    (policyMfnSteps θ) (policyMfnWeight θ) (policyMfnBias θ) id continuous_id
    (policyDecoderLayer θ) Re pw

theorem paramSinPolicyOperator_def {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M L d d_m : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (Re : ℝ) :
    paramSinPolicyOperator (L := L) (d := d) (d_m := d_m) μΓ modes Re = fun θ pw ↦
      policyOperator μΓ modes Real.sin Real.continuous_sin (policyEncoderLayer θ)
        (policyMfnSteps θ) (policyMfnWeight θ) (policyMfnBias θ) id continuous_id
        (policyDecoderLayer θ) Re pw := by rfl

@[simp, grind =]
theorem paramSinPolicyOperator_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M L d d_m : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (Re : ℝ)
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) (pw : C(Γ, ℝ)) :
    paramSinPolicyOperator μΓ modes Re θ pw =
      policyOperator μΓ modes Real.sin Real.continuous_sin (policyEncoderLayer θ)
        (policyMfnSteps θ) (policyMfnWeight θ) (policyMfnBias θ) id continuous_id
        (policyDecoderLayer θ) Re pw := by rfl

/-- Zero-net-mass-flux property of `paramSinPolicyOperator`. -/
theorem integral_paramSinPolicyOperator_eq_zero {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ} {μΓ : Measure Γ}
    [IsFiniteMeasure μΓ] (hμ : μΓ Set.univ ≠ 0) (modes : Fin M → C(Γ, ℝ)) (Re : ℝ)
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) (pw : C(Γ, ℝ)) :
    ∫ s, paramSinPolicyOperator μΓ modes Re θ pw s ∂μΓ = 0 :=
  integral_policyOperator_eq_zero hμ _ _ _ _ _ _ _ _ _ _ _ _

/-- Zero-net-mass-flux property of `paramSinPolicyFixedEncOperator`. -/
theorem integral_paramSinPolicyFixedEncOperator_eq_zero {Γ : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ}
    {μΓ : Measure Γ} [IsFiniteMeasure μΓ] (hμ : μΓ Set.univ ≠ 0) (modes : Fin M → C(Γ, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ)
    (η : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m)) (pw : C(Γ, ℝ)) :
    ∫ s, paramSinPolicyFixedEncOperator μΓ modes enc Re η pw s ∂μΓ = 0 :=
  integral_policyOperator_eq_zero hμ modes Real.sin Real.continuous_sin enc
    (List.ofFn (policyMfnStepOfTail η)) _ _ id continuous_id _ Re pw



/-- Default control-effort regularization weight $\lambda_n = 1/2$ in the policy loss. -/
def defaultPolicyRegWeight : ℝ := 1 / 2

theorem defaultPolicyRegWeight_def : defaultPolicyRegWeight = 1 / 2 := by rfl

@[simp, grind =]
theorem defaultPolicyRegWeight_val : defaultPolicyRegWeight = 1 / 2 := by rfl

/-- Single-window policy objective combining terminal turbulent kinetic energy and wall control
effort. -/
def episodeStepPolicyLoss {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam Δt t : ℝ) (u_pred : ℝ → Ω → Vec3)
    (φ : ℝ → Γ → ℝ) : ℝ :=
  (∫ x, ‖u_pred (t + Δt) x‖ ^ 2 ∂μΩ) +
    (lam / Δt) * ∫ s, (∫ τ in t..(t + Δt), (φ τ s) ^ 2) ∂μΓ

theorem episodeStepPolicyLoss_def {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] :
    episodeStepPolicyLoss (Ω := Ω) (Γ := Γ) = fun μΩ μΓ lam Δt t u_pred φ ↦
      (∫ x, ‖u_pred (t + Δt) x‖ ^ 2 ∂μΩ) +
        (lam / Δt) * ∫ s, (∫ τ in t..(t + Δt), (φ τ s) ^ 2) ∂μΓ := by rfl

@[simp, grind =]
theorem episodeStepPolicyLoss_apply {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam Δt t : ℝ) (u_pred : ℝ → Ω → Vec3)
    (φ : ℝ → Γ → ℝ) :
    episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ =
      (∫ x, ‖u_pred (t + Δt) x‖ ^ 2 ∂μΩ) +
        (lam / Δt) * ∫ s, (∫ τ in t..(t + Δt), (φ τ s) ^ 2) ∂μΓ := by rfl

/-- Nonnegativity of `episodeStepPolicyLoss` for $\lambda_n \ge 0$ and $\Delta t > 0$. -/
theorem episodeStepPolicyLoss_nonneg {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μΩ : Measure Ω) (μΓ : Measure Γ) {lam Δt : ℝ} (hlam : 0 ≤ lam) (hΔt : 0 < Δt) (t : ℝ)
    (u_pred : ℝ → Ω → Vec3) (φ : ℝ → Γ → ℝ) :
    0 ≤ episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ := by
  rw [episodeStepPolicyLoss_apply]
  refine add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (div_nonneg hlam hΔt.le) (integral_nonneg fun _ ↦ ?_))
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

/-- Episode-averaged policy loss $L_{\mathrm{policy}}(\varphi)$ under `μT : Measure ℝ`. -/
def policyLoss {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] (μT : Measure ℝ)
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam Δt : ℝ) (u_pred : ℝ → Ω → Vec3)
    (φ : ℝ → Γ → ℝ) : ℝ :=
  ∫ t, episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ ∂μT

theorem policyLoss_def {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] :
    policyLoss (Ω := Ω) (Γ := Γ) =
      fun μT μΩ μΓ lam Δt u_pred φ ↦ ∫ t, episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ ∂μT := by
  rfl

@[simp, grind =]
theorem policyLoss_apply {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] (μT : Measure ℝ)
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam Δt : ℝ) (u_pred : ℝ → Ω → Vec3)
    (φ : ℝ → Γ → ℝ) : policyLoss μT μΩ μΓ lam Δt u_pred φ =
      ∫ t, episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ ∂μT := by rfl

/-- Nonnegativity of `policyLoss` for $\lambda_n \ge 0$ and $\Delta t > 0$. -/
theorem policyLoss_nonneg {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] (μT : Measure ℝ)
    (μΩ : Measure Ω) (μΓ : Measure Γ) {lam Δt : ℝ} (hlam : 0 ≤ lam) (hΔt : 0 < Δt)
    (u_pred : ℝ → Ω → Vec3) (φ : ℝ → Γ → ℝ) :
    0 ≤ policyLoss μT μΩ μΓ lam Δt u_pred φ :=
  integral_nonneg fun t ↦ episodeStepPolicyLoss_nonneg μΩ μΓ hlam hΔt t u_pred φ

/-! ### 4. Dyadic positional embeddings, feature inflation, and 3D FNO observer $M_O$ -/

/-- Dyadic wall-normal Fourier positional embedding coordinate $\gamma(y, j)$. -/
def posEmbCoord (y : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then Real.sin ((2 : ℝ) ^ (j / 2) * Real.pi * y)
  else Real.cos ((2 : ℝ) ^ (j / 2) * Real.pi * y)

theorem posEmbCoord_def : posEmbCoord = fun y j ↦
    if j % 2 = 0 then Real.sin ((2 : ℝ) ^ (j / 2) * Real.pi * y)
    else Real.cos ((2 : ℝ) ^ (j / 2) * Real.pi * y) := by rfl

@[simp, grind =]
theorem posEmbCoord_apply (y : ℝ) (j : ℕ) : posEmbCoord y j =
    if j % 2 = 0 then Real.sin ((2 : ℝ) ^ (j / 2) * Real.pi * y)
    else Real.cos ((2 : ℝ) ^ (j / 2) * Real.pi * y) := by rfl

/-- 1-indexed dyadic positional embedding vector
$\mathrm{PosEmb}(y) = (\gamma(y, 1), \dots, \gamma(y, n_p)) \in \mathbb{R}^{n_p}$. -/
def posEmb (np : ℕ) (y : ℝ) : Fin np → ℝ := fun k ↦ posEmbCoord y (k.1 + 1)

theorem posEmb_def : posEmb = fun (np : ℕ) (y : ℝ) (k : Fin np) ↦ posEmbCoord y (k.1 + 1) := by
  rfl

@[simp, grind =]
theorem posEmb_apply (np : ℕ) (y : ℝ) (k : Fin np) :
    posEmb np y k = posEmbCoord y (k.1 + 1) := by rfl

/-- Continuity of `y ↦ posEmbCoord y j`. -/
theorem continuous_posEmbCoord (j : ℕ) : Continuous (fun y ↦ posEmbCoord y j) := by
  by_cases hj : j % 2 = 0 <;> simp only [posEmbCoord_apply, hj, ↓reduceIte]
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

/-- Continuity of `posEmb np`. -/
theorem continuous_posEmb (np : ℕ) : Continuous (posEmb np) :=
  continuous_pi fun k ↦ continuous_posEmbCoord (k.1 + 1)

/-- Uniform amplitude bound `|posEmbCoord y j| ≤ 1`. -/
theorem abs_posEmbCoord_le (y : ℝ) (j : ℕ) : |posEmbCoord y j| ≤ 1 := by
  rw [posEmbCoord_apply]; split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- Pythagorean identity $\gamma(y, 2m)^2 + \gamma(y, 2m + 1)^2 = 1$ for paired dyadic modes. -/
theorem posEmbCoord_even_sq_add_odd_sq (y : ℝ) (m : ℕ) :
    posEmbCoord y (2 * m) ^ 2 + posEmbCoord y (2 * m + 1) ^ 2 = 1 := by
  have heven : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
  simp only [posEmbCoord_apply, heven, hodd, ↓reduceIte, show (2 * m) / 2 = m by omega,
    show (2 * m + 1) / 2 = m by omega]
  exact Real.sin_sq_add_cos_sq _

/-- Dyadic spatial periodicity $\gamma(y + 2 / 2^{\lfloor j/2 \rfloor}, j) = \gamma(y, j)$. -/
theorem posEmbCoord_periodic (y : ℝ) (j : ℕ) :
    posEmbCoord (y + 2 / (2 : ℝ) ^ (j / 2)) j = posEmbCoord y j := by
  have hpow : (2 : ℝ) ^ (j / 2) ≠ 0 := pow_ne_zero (j / 2) two_ne_zero
  have harg : (2 : ℝ) ^ (j / 2) * Real.pi * (y + 2 / (2 : ℝ) ^ (j / 2)) =
      (2 : ℝ) ^ (j / 2) * Real.pi * y + 2 * Real.pi := by field_simp [hpow]
  simp only [posEmbCoord_apply, harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Feature inflation $h_{\mathrm{in}}(x, y, z) = h_c(x, z) \oplus \mathrm{PosEmb}(y)$ lifting a
2D wall latent field to the 3D channel domain. -/
def inflateFeature {Lx δ Lz : ℝ} {d1 np : ℕ} (hc : C(WallTorus Lx Lz, Fin d1 → ℝ)) :
    C(ChannelDomain Lx δ Lz, Fin (d1 + np) → ℝ) :=
  ⟨fun p ↦ Fin.append (hc (p.1, p.2.2)) (posEmb np (p.2.1 : ℝ)),
    (Fin.appendHomeomorph d1 np).continuous.comp
      ((hc.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
        ((continuous_posEmb np).comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_snd))))⟩

theorem inflateFeature_def {Lx δ Lz : ℝ} {d1 np : ℕ} :
    inflateFeature (Lx := Lx) (δ := δ) (Lz := Lz) (d1 := d1) (np := np) = fun hc ↦
      ⟨fun p ↦ Fin.append (hc (p.1, p.2.2)) (posEmb np (p.2.1 : ℝ)),
        (Fin.appendHomeomorph d1 np).continuous.comp
          ((hc.continuous.comp
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
            ((continuous_posEmb np).comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_snd))))⟩ := by rfl

@[simp, grind =]
theorem inflateFeature_apply {Lx δ Lz : ℝ} {d1 np : ℕ} (hc : C(WallTorus Lx Lz, Fin d1 → ℝ))
    (p : ChannelDomain Lx δ Lz) :
    inflateFeature (np := np) hc p = Fin.append (hc (p.1, p.2.2)) (posEmb np (p.2.1 : ℝ)) := by
  rfl

/-- Reynolds-conditioned 3D FNO observer operator $M_O$ mapping boundary actuation
`φ : C(WallTorus Lx Lz, ℝ)` through a 2D FNO encoder, MFN conditioning on `Re`, feature inflation,
and three 3D FNO velocity heads $(u, v, w)$. -/
def observerOperator {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (enc2D : FourierLayer M2 1 d0)
    (steps : List (MfnStep d0)) (W_mfn : Matrix (Fin d1) (Fin d0) ℝ) (b_mfn : Fin d1 → ℝ)
    (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (heads3D : Fin 3 → FourierLayer M3 (d1 + np) 1)
    (Re : ℝ) (φ : C(WallTorus Lx Lz, ℝ)) : C(ChannelDomain Lx δ Lz, Vec3) :=
  let hin := inflateFeature (np := np) (mfnEval steps W_mfn b_mfn Re
    (fnoLayer μΓ modes2D σ_enc hσ_enc enc2D.localWeight enc2D.spectralWeight enc2D.bias
      (liftScalarChannel φ)))
  let comp (i : Fin 3) := projScalarChannel (fnoLayer μΩ modes3D σ_dec hσ_dec
    (heads3D i).localWeight (heads3D i).spectralWeight (heads3D i).bias hin)
  ⟨fun p ↦ WithLp.toLp 2 fun i ↦ comp i p,
    (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun i ↦ (comp i).continuous)⟩

theorem observerOperator_def {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ} :
    observerOperator (Lx := Lx) (δ := δ) (Lz := Lz) (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1)
      (np := np) =
      fun μΓ modes2D μΩ modes3D σ_enc hσ_enc enc2D steps W_mfn b_mfn σ_dec hσ_dec heads3D Re φ ↦
        let hin := inflateFeature (np := np) (mfnEval steps W_mfn b_mfn Re
          (fnoLayer μΓ modes2D σ_enc hσ_enc enc2D.localWeight enc2D.spectralWeight enc2D.bias
            (liftScalarChannel φ)))
        let comp (i : Fin 3) := projScalarChannel (fnoLayer μΩ modes3D σ_dec hσ_dec
          (heads3D i).localWeight (heads3D i).spectralWeight (heads3D i).bias hin)
        ⟨fun p ↦ WithLp.toLp 2 fun i ↦ comp i p, (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp
          (continuous_pi fun i ↦ (comp i).continuous)⟩ := by rfl

@[simp, grind =]
theorem observerOperator_apply {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (enc2D : FourierLayer M2 1 d0)
    (steps : List (MfnStep d0)) (W_mfn : Matrix (Fin d1) (Fin d0) ℝ) (b_mfn : Fin d1 → ℝ)
    (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (heads3D : Fin 3 → FourierLayer M3 (d1 + np) 1)
    (Re : ℝ) (φ : C(WallTorus Lx Lz, ℝ)) (p : ChannelDomain Lx δ Lz) (i : Fin 3) :
    observerOperator (np := np) μΓ modes2D μΩ modes3D σ_enc hσ_enc enc2D steps W_mfn b_mfn σ_dec
      hσ_dec heads3D Re φ p i =
      fnoLayer μΩ modes3D σ_dec hσ_dec (heads3D i).localWeight (heads3D i).spectralWeight
        (heads3D i).bias (inflateFeature (np := np) (mfnEval steps W_mfn b_mfn Re
          (fnoLayer μΓ modes2D σ_enc hσ_enc enc2D.localWeight enc2D.spectralWeight enc2D.bias
            (liftScalarChannel φ)))) p 0 := by rfl

end Papers.arxiv_2510_03360

end
