module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
"Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with
Dynamic Metasurface Antennas", arXiv:2505.08356 (v2), https://arxiv.org/abs/2505.08356
(DOI: 10.1109/TWC.2026.3651852; IEEE Trans. Wireless Communication., vol. 25,
pp. 10225-10240, 2026). Original paper copyright (c) 2025 Askin Altinoklu, Leila Musavian,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Multi-User Downlink DMA System Model and Lorentzian Beamforming Problem Formulation

This module formalizes the system model, channel model, Lorentzian metamaterial weight geometry,
and downlink transmit power minimization problem for dynamic metasurface antenna (DMA) aided
multi-user MISO systems from Section II and Section VI of Altinoklu and Musavian (2025).

A uniform planar array of $N = N_{\mathrm{r}} N_{\mathrm{c}}$ sub-wavelength metamaterial elements
is arranged across $N_{\mathrm{r}}$ microstrips with $N_{\mathrm{c}}$ elements per microstrip. Each
microstrip is driven by a single RF chain with digital precoding vector
$\mathbf{w}_m \in \mathbb{C}^{N_{\mathrm{r}}}$, propagated along the microstrip via diagonal matrix
$\mathbf{H} \in \mathbb{C}^{N \times N}$, and weighted by block-diagonal matrix
$\mathbf{Q} \in \mathbb{C}^{N \times N_{\mathrm{r}}}$ whose active entries lie on the Lorentzian
resonance circle $\mathbb{Q} = \{(j + e^{j\Phi}) / 2 : \Phi \in [0, 2\pi]\}$.

## Main declarations

* `Papers.arxiv_2505_08356.lorentzianMap`: the Lorentzian phase-to-weight mapping
  $\Phi \mapsto (j + e^{j\Phi}) / 2$.
* `Papers.arxiv_2505_08356.lorentzianCircle` and
  `Papers.arxiv_2505_08356.lorentzianCircle_eq_sphere`: the Lorentzian resonance constraint set
  $\mathbb{Q}$ and its identification with the complex sphere of radius $1/2$ centered at $j/2$.
* `Papers.arxiv_2505_08356.arg_mem_Icc_of_mem_lorentzianCircle` and
  `Papers.arxiv_2505_08356.lorentzianMap_eq_sin_mul_exp`: restriction of Lorentzian element
  phases to $[0, \pi]$ and polar amplitude-phase coupling $f(2\theta - \pi/2) = \sin\theta \cdot
  e^{j\theta}$.
* `Papers.arxiv_2505_08356.microstripEntry`, `Papers.arxiv_2505_08356.microstripMatrix`,
  `Papers.arxiv_2505_08356.dmaWeightMatrix`, and
  `Papers.arxiv_2505_08356.IsLorentzianDmaWeights`: microstrip propagation, block-diagonal DMA
  weight matrix $\mathbf{Q}$, and element-wise Lorentzian constraint $q_{i,l} \in \mathbb{Q}$.
* `Papers.arxiv_2505_08356.dmaStreamCount`, `Papers.arxiv_2505_08356.apertureVec`, and
  `Papers.arxiv_2505_08356.transmittedSignal`: active stream count $M = \min(K, N_{\mathrm{r}})$,
  beamforming aperture distribution $\mathbf{x}_m = \mathbf{H}\mathbf{Q}\mathbf{w}_m$, and total
  transmitted signal $\mathbf{x} = \sum_{m=1}^M s_m \mathbf{H}\mathbf{Q}\mathbf{w}_m$.
* `Papers.arxiv_2505_08356.elementRadiationPattern`,
  `Papers.arxiv_2505_08356.nearFieldChannelEntry`, and
  `Papers.arxiv_2505_08356.nearFieldChannelVec`: element radiation pattern
  $G_{\mathrm{e}}(\psi)$ and spherical-wave near-field LoS channel $\boldsymbol{\gamma}_k$.
* `Papers.arxiv_2505_08356.receivedSignal` and
  `Papers.arxiv_2505_08356.receivedSignalContribVec`: downlink received signal $y_k$ at User $k$
  and element-wise received signal contribution vector $\boldsymbol{\gamma}^H \circ \mathbf{x}$.
* `Papers.arxiv_2505_08356.totalTransmitPower`, `Papers.arxiv_2505_08356.userSinr`,
  `Papers.arxiv_2505_08356.SatisfiesSinrConstraint`,
  `Papers.arxiv_2505_08356.IsFeasibleDmaBeamformer`, and
  `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_dmaStreamCount_of_le`:
  transmit power objective, user SINR, and feasibility predicates for DMA (including
  $M = \min(K, N_{\mathrm{r}}) = K$) and fully digital (FD) downlink beamforming problems.
* `Papers.arxiv_2505_08356.effectiveDmaArraySize`,
  `Papers.arxiv_2505_08356.fraunhoferDistance`, and
  `Papers.arxiv_2505_08356.exists_feasible_dma_system_fin_two`: effective planar array aperture
  length $L_{\mathrm{DMA}}$, Fraunhofer distance $d_{\mathrm{F}} = 2 L^2 / \lambda$, and a concrete
  non-degenerate $2 \times 2$, $2$-user feasible near-field system witness.

## Source correspondence

* Section II-A, Equation (1): `Papers.arxiv_2505_08356.dmaStreamCount`,
  `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_dmaStreamCount_of_le`,
  `Papers.arxiv_2505_08356.transmittedSignal`, and `Papers.arxiv_2505_08356.microstripMatrix`.
* Section II-A, Equation (2) and Section IV-A, Equation (21):
  `Papers.arxiv_2505_08356.lorentzianMap`, `Papers.arxiv_2505_08356.lorentzianCircle`,
  `Papers.arxiv_2505_08356.lorentzianCircle_eq_sphere`, and
  `Papers.arxiv_2505_08356.arg_mem_Icc_of_mem_lorentzianCircle`.
* Section II-A, Equation (3): `Papers.arxiv_2505_08356.dmaWeightMatrix` and
  `Papers.arxiv_2505_08356.IsLorentzianDmaWeights`.
* Section II-A, Equation (4): `Papers.arxiv_2505_08356.elementRadiationPattern`.
* Section II-A, Equation (5): `Papers.arxiv_2505_08356.nearFieldChannelEntry` and
  `Papers.arxiv_2505_08356.nearFieldChannelVec`.
* Section II-A, Equation (6): `Papers.arxiv_2505_08356.receivedSignal`.
* Section II-B, Equations (7a)–(7c): `Papers.arxiv_2505_08356.totalTransmitPower`,
  `Papers.arxiv_2505_08356.userSinr`, `Papers.arxiv_2505_08356.SatisfiesSinrConstraint`,
  `Papers.arxiv_2505_08356.IsFeasibleDmaBeamformer`, and
  `Papers.arxiv_2505_08356.isFeasibleDmaBeamformer_dmaStreamCount_of_le`.
* Section VI, paragraph 2: `Papers.arxiv_2505_08356.effectiveDmaArraySize` and
  `Papers.arxiv_2505_08356.fraunhoferDistance`.
* Section VI-A: `Papers.arxiv_2505_08356.receivedSignalContribVec`,
  `Papers.arxiv_2505_08356.sum_receivedSignalContribVec_fd`, and
  `Papers.arxiv_2505_08356.microstripMatrix_zero_atten_prop`.

## Formalization Notes

No mathematical errata were found in the system model or problem formulation of Section II.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_08356

/-! ### Lorentzian Resonance Circle -/

/-- The Lorentzian resonance phase mapping sending an oscillator phase $\Phi \in \mathbb{R}$ to the
complex metamaterial weight $(j + e^{j\Phi}) / 2$. -/
noncomputable def lorentzianMap (Φ : ℝ) : ℂ :=
  (Complex.I + Complex.exp (Complex.I * Φ)) / 2

/-- Unfolding lemma for `lorentzianMap`. -/
theorem lorentzianMap_def (Φ : ℝ) :
    lorentzianMap Φ = (Complex.I + Complex.exp (Complex.I * Φ)) / 2 := by
  rfl

/-- The Lorentzian resonance constraint set
$\mathbb{Q} = \{(j + e^{j\Phi}) / 2 : \Phi \in [0, 2\pi]\}$, which forms a circle of radius $1/2$
centered at $j/2$ in the complex plane. -/
def lorentzianCircle : Set ℂ :=
  {q : ℂ | ∃ Φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), q = lorentzianMap Φ}

/-- Membership characterization for `lorentzianCircle`. -/
@[simp]
theorem mem_lorentzianCircle_iff {q : ℂ} :
    q ∈ lorentzianCircle ↔ ∃ Φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), q = lorentzianMap Φ := by
  rfl

/-- The real part of a Lorentzian weight `lorentzianMap Φ` is $\cos(\Phi) / 2$. -/
@[simp]
theorem lorentzianMap_re (Φ : ℝ) : (lorentzianMap Φ).re = Real.cos Φ / 2 := by
  have h : Complex.I * (Φ : ℂ) = (Φ : ℂ) * Complex.I := mul_comm _ _
  simp [lorentzianMap, h, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of a Lorentzian weight `lorentzianMap Φ` is $(1 + \sin(\Phi)) / 2$. -/
@[simp]
theorem lorentzianMap_im (Φ : ℝ) : (lorentzianMap Φ).im = (1 + Real.sin Φ) / 2 := by
  have h : Complex.I * (Φ : ℂ) = (Φ : ℂ) * Complex.I := mul_comm _ _
  simp [lorentzianMap, h, Complex.exp_ofReal_mul_I_im]

/-- Subtracting the circle center $j/2$ from `lorentzianMap Φ` yields $e^{j\Phi} / 2$. -/
theorem lorentzianMap_sub_center (Φ : ℝ) :
    lorentzianMap Φ - Complex.I / 2 = Complex.exp (Complex.I * Φ) / 2 := by
  unfold lorentzianMap
  ring

/-- Every point on the Lorentzian trajectory lies at distance $1/2$ from the center $j/2$. -/
@[simp]
theorem norm_lorentzianMap_sub_center (Φ : ℝ) :
    ‖lorentzianMap Φ - Complex.I / 2‖ = 1 / 2 := by
  rw [lorentzianMap_sub_center, norm_div, Complex.norm_exp_I_mul_ofReal, Complex.norm_two]

/-- The Cartesian circle equation $\mathrm{Re}(q)^2 + (\mathrm{Im}(q) - 1/2)^2 = 1/4$ holds for
every Lorentzian weight $q = f(\Phi)$. -/
theorem re_sq_add_im_sub_half_sq_lorentzianMap (Φ : ℝ) :
    (lorentzianMap Φ).re ^ 2 + ((lorentzianMap Φ).im - 1 / 2) ^ 2 = 1 / 4 := by
  rw [lorentzianMap_re, lorentzianMap_im]
  calc
    (Real.cos Φ / 2) ^ 2 + ((1 + Real.sin Φ) / 2 - 1 / 2) ^ 2
        = (Real.cos Φ ^ 2 + Real.sin Φ ^ 2) / 4 := by ring
    _ = 1 / 4 := by rw [Real.cos_sq_add_sin_sq]

/-- The Lorentzian mapping is $2\pi$-periodic. -/
theorem lorentzianMap_add_two_pi (Φ : ℝ) :
    lorentzianMap (Φ + 2 * Real.pi) = lorentzianMap Φ := by
  apply Complex.ext
  · simp [Real.cos_add_two_pi]
  · simp [Real.sin_add_two_pi]

/-- Shifting the phase by an integer multiple of $2\pi$ leaves `lorentzianMap` invariant. -/
theorem lorentzianMap_add_int_mul_two_pi (Φ : ℝ) (k : ℤ) :
    lorentzianMap (Φ + k * (2 * Real.pi)) = lorentzianMap Φ := by
  apply Complex.ext
  · simp [Real.cos_add_int_mul_two_pi]
  · simp [Real.sin_add_int_mul_two_pi]

/-- Every phase $\Phi \in \mathbb{R}$ maps into `lorentzianCircle` by $2\pi$-periodicity. -/
theorem lorentzianMap_mem_lorentzianCircle (Φ : ℝ) :
    lorentzianMap Φ ∈ lorentzianCircle := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨Int.fract (Φ / (2 * Real.pi)) * (2 * Real.pi), ?_, ?_⟩
  · constructor
    · exact mul_nonneg (Int.fract_nonneg _) hpi.le
    · calc
        Int.fract (Φ / (2 * Real.pi)) * (2 * Real.pi)
            ≤ 1 * (2 * Real.pi) := by
              gcongr
              exact (Int.fract_lt_one _).le
        _ = 2 * Real.pi := one_mul _
  · have hdecomp :
        Int.fract (Φ / (2 * Real.pi)) * (2 * Real.pi) +
          (⌊Φ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = Φ := by
      rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hpi.ne']
    rw [← lorentzianMap_add_int_mul_two_pi
      (Int.fract (Φ / (2 * Real.pi)) * (2 * Real.pi)) ⌊Φ / (2 * Real.pi)⌋, hdecomp]

/-- The Lorentzian circle coincides with the full range of `lorentzianMap`. -/
theorem lorentzianCircle_eq_range :
    lorentzianCircle = Set.range lorentzianMap := by
  ext q
  constructor
  · rintro ⟨Φ, -, rfl⟩
    exact ⟨Φ, rfl⟩
  · rintro ⟨Φ, rfl⟩
    exact lorentzianMap_mem_lorentzianCircle Φ

/-- The Lorentzian circle $\mathbb{Q}$ equals the Euclidean sphere of radius $1/2$ centered at
$j/2$ in $\mathbb{C}$. -/
theorem lorentzianCircle_eq_sphere :
    lorentzianCircle = Metric.sphere (Complex.I / 2) (1 / 2) := by
  ext q
  rw [lorentzianCircle_eq_range, Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨Φ, rfl⟩
    exact norm_lorentzianMap_sub_center Φ
  · intro hnorm
    have hnorm2 : ‖2 * (q - Complex.I / 2)‖ = 1 := by
      rw [norm_mul, Complex.norm_two, hnorm]
      norm_num
    refine ⟨Complex.arg (2 * (q - Complex.I / 2)), ?_⟩
    have hpolar := Complex.norm_mul_exp_arg_mul_I (2 * (q - Complex.I / 2))
    rw [hnorm2, Complex.ofReal_one, one_mul] at hpolar
    rw [lorentzianMap_def, mul_comm Complex.I, hpolar]
    ring

/-- Every element of `lorentzianCircle` lies at Euclidean distance $1/2$ from $j/2$. -/
theorem norm_sub_center_of_mem_lorentzianCircle {q : ℂ} (hq : q ∈ lorentzianCircle) :
    ‖q - Complex.I / 2‖ = 1 / 2 := by
  rcases hq with ⟨Φ, -, rfl⟩
  exact norm_lorentzianMap_sub_center Φ

/-- Membership in `lorentzianCircle` is characterized by lying at distance $1/2$ from $j/2$. -/
theorem mem_lorentzianCircle_iff_norm_sub_center {q : ℂ} :
    q ∈ lorentzianCircle ↔ ‖q - Complex.I / 2‖ = 1 / 2 := by
  rw [lorentzianCircle_eq_sphere, Metric.mem_sphere, dist_eq_norm]

/-- The squared magnitude of a Lorentzian weight `lorentzianMap Φ` is $(1 + \sin(\Phi)) / 2$. -/
theorem normSq_lorentzianMap (Φ : ℝ) :
    Complex.normSq (lorentzianMap Φ) = (1 + Real.sin Φ) / 2 := by
  rw [Complex.normSq_apply, lorentzianMap_re, lorentzianMap_im]
  have h := Real.cos_sq_add_sin_sq Φ
  linear_combination h / 4

/-- On the Lorentzian resonance circle, the squared magnitude equals the imaginary part:
$|q|^2 = \mathrm{Im}(q) = (1 + \sin\Phi) / 2$. -/
theorem normSq_lorentzianMap_eq_im (Φ : ℝ) :
    Complex.normSq (lorentzianMap Φ) = (lorentzianMap Φ).im := by
  rw [normSq_lorentzianMap, lorentzianMap_im]

/-- Every Lorentzian weight lies in the closed upper half-plane ($\mathrm{Im}(q) \ge 0$). -/
theorem im_nonneg_of_mem_lorentzianCircle {q : ℂ} (hq : q ∈ lorentzianCircle) :
    0 ≤ q.im := by
  rcases hq with ⟨Φ, -, rfl⟩
  rw [lorentzianMap_im]
  linarith [Real.neg_one_le_sin Φ]

/-- Every Lorentzian weight has principal complex phase restricted to $[0, \pi]$. -/
theorem arg_mem_Icc_of_mem_lorentzianCircle {q : ℂ} (hq : q ∈ lorentzianCircle) :
    Complex.arg q ∈ Set.Icc 0 Real.pi :=
  ⟨Complex.arg_nonneg_iff.mpr (im_nonneg_of_mem_lorentzianCircle hq), Complex.arg_le_pi q⟩

/-- Every Lorentzian weight has imaginary part at most $1$. -/
theorem im_le_one_of_mem_lorentzianCircle {q : ℂ} (hq : q ∈ lorentzianCircle) :
    q.im ≤ 1 := by
  rcases hq with ⟨Φ, -, rfl⟩
  rw [lorentzianMap_im]
  linarith [Real.sin_le_one Φ]

/-- Every Lorentzian weight has squared magnitude at most $1$. -/
theorem normSq_le_one_of_mem_lorentzianCircle {q : ℂ} (hq : q ∈ lorentzianCircle) :
    Complex.normSq q ≤ 1 := by
  rcases hq with ⟨Φ, -, rfl⟩
  rw [normSq_lorentzianMap_eq_im]
  exact im_le_one_of_mem_lorentzianCircle (lorentzianMap_mem_lorentzianCircle Φ)

/-- Every Lorentzian weight has Euclidean norm at most $1$. -/
theorem norm_le_one_of_mem_lorentzianCircle {q : ℂ} (hq : q ∈ lorentzianCircle) :
    ‖q‖ ≤ 1 := by
  rw [Complex.norm_def]
  exact Real.sqrt_le_one.mpr (normSq_le_one_of_mem_lorentzianCircle hq)

/-- Polar amplitude-phase coupling on the Lorentzian circle: reparameterizing by the polar angle
$\theta$ via $\Phi = 2\theta - \pi/2$ expresses the Lorentzian weight as $\sin(\theta) e^{j\theta}$,
demonstrating the sinusoidal amplitude profile coupled to the phase $\theta$. -/
theorem lorentzianMap_eq_sin_mul_exp (θ : ℝ) :
    lorentzianMap (2 * θ - Real.pi / 2) =
      (Real.sin θ : ℂ) * Complex.exp (Complex.I * θ) := by
  have h : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  apply Complex.ext
  · rw [lorentzianMap_re, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [mul_zero, mul_one, zero_add, h, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Real.sin_two_mul]
    ring
  · rw [lorentzianMap_im, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [mul_zero, mul_one, zero_sub, h, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.cos_two_mul']
    have hsc := Real.cos_sq_add_sin_sq θ
    linear_combination -hsc / 2

/-- For every interior phase $\theta \in (0, \pi)$, the weight `lorentzianMap (2 * θ - π / 2)`
realizes principal phase $\arg(q) = \theta$. -/
theorem arg_lorentzianMap_eq_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.arg (lorentzianMap (2 * θ - Real.pi / 2)) = θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [lorentzianMap_eq_sin_mul_exp, Complex.arg_real_mul _ hsin, mul_comm Complex.I (θ : ℂ),
    Complex.arg_exp_mul_I]
  exact toIocMod_eq_self Real.two_pi_pos |>.mpr
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

/-- At phase $\Phi = 0$, the Lorentzian weight is $(1 + j) / 2$. -/
theorem lorentzianMap_zero : lorentzianMap 0 = (1 + Complex.I) / 2 := by
  apply Complex.ext <;> simp

/-- At phase $\Phi = \pi / 2$, the Lorentzian weight achieves its maximum amplitude at $j$. -/
theorem lorentzianMap_pi_div_two : lorentzianMap (Real.pi / 2) = Complex.I := by
  apply Complex.ext <;> simp

/-- At phase $\Phi = \pi$, the Lorentzian weight is $(-1 + j) / 2$. -/
theorem lorentzianMap_pi : lorentzianMap Real.pi = (-1 + Complex.I) / 2 := by
  apply Complex.ext <;> simp

/-- At phase $\Phi = 3\pi / 2$, the Lorentzian weight vanishes at the origin $0$. -/
theorem lorentzianMap_three_pi_div_two : lorentzianMap (3 * Real.pi / 2) = 0 := by
  have h3 : (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 := by ring
  apply Complex.ext <;> simp [h3, Real.cos_add, Real.sin_add]

/-- The origin $0 \in \mathbb{C}$ belongs to `lorentzianCircle` (at $\Phi = 3\pi / 2$). -/
theorem zero_mem_lorentzianCircle : (0 : ℂ) ∈ lorentzianCircle := by
  rw [← lorentzianMap_three_pi_div_two]
  exact lorentzianMap_mem_lorentzianCircle (3 * Real.pi / 2)

/-- The unit imaginary point $j \in \mathbb{C}$ belongs to `lorentzianCircle`
(at $\Phi = \pi / 2$). -/
theorem I_mem_lorentzianCircle : Complex.I ∈ lorentzianCircle := by
  rw [← lorentzianMap_pi_div_two]
  exact lorentzianMap_mem_lorentzianCircle (Real.pi / 2)

/-! ### Microstrip Propagation Matrix and Block-Diagonal DMA Weight Matrix -/

/-- Row-major indexing equivalence between the 2D array coordinates
`(i, l) : Fin Nr × Fin Nc` (microstrip index $i$ and element index $l$) and the flattened
1D index `n : Fin (Nr * Nc)` corresponding to $n = (i - 1) N_{\mathrm{c}} + l$ in 1-based
notation. -/
def dmaIndexEquiv (Nr Nc : ℕ) : Fin Nr × Fin Nc ≃ Fin (Nr * Nc) :=
  finProdFinEquiv

/-- Unfolding lemma for `dmaIndexEquiv`. -/
theorem dmaIndexEquiv_def (Nr Nc : ℕ) :
    dmaIndexEquiv Nr Nc = finProdFinEquiv := by
  rfl

/-- Explicit 0-based index arithmetic for `dmaIndexEquiv`:
`(dmaIndexEquiv Nr Nc (i, l)).val = i.val * Nc + l.val`. -/
@[simp]
theorem dmaIndexEquiv_val {Nr Nc : ℕ} (i : Fin Nr) (l : Fin Nc) :
    (dmaIndexEquiv Nr Nc (i, l) : ℕ) = (i : ℕ) * Nc + (l : ℕ) := by
  simp [dmaIndexEquiv, finProdFinEquiv]
  ring

/-- Number of active data streams $M = \min(K, N_{\mathrm{r}})$ supported by $K$ single-antenna
users and $N_{\mathrm{r}}$ RF chains/microstrips. -/
def dmaStreamCount (K Nr : ℕ) : ℕ :=
  min K Nr

/-- Unfolding lemma for `dmaStreamCount`. -/
theorem dmaStreamCount_def (K Nr : ℕ) :
    dmaStreamCount K Nr = min K Nr := by
  rfl

/-- When $K \le N_{\mathrm{r}}$, the stream count $M = \min(K, N_{\mathrm{r}})$ equals $K$. -/
theorem dmaStreamCount_of_le {K Nr : ℕ} (hK : K ≤ Nr) :
    dmaStreamCount K Nr = K :=
  min_eq_left hK

/-- Complex propagation factor $e^{-d(\alpha + j\beta)}$ of a metamaterial element at position $d$
along a microstrip with attenuation constant $\alpha$ and wavenumber $\beta$. -/
noncomputable def microstripEntry (d α β : ℝ) : ℂ :=
  Complex.exp (-((d : ℂ) * ((α : ℂ) + Complex.I * (β : ℂ))))

/-- Unfolding lemma for `microstripEntry`. -/
theorem microstripEntry_def (d α β : ℝ) :
    microstripEntry d α β = Complex.exp (-((d : ℂ) * ((α : ℂ) + Complex.I * (β : ℂ)))) := by
  rfl

/-- At position $d = 0$, the microstrip propagation factor is $1$. -/
@[simp]
theorem microstripEntry_zero_left (α β : ℝ) : microstripEntry 0 α β = 1 := by
  simp [microstripEntry]

/-- With zero attenuation and zero phase constant ($\alpha = \beta = 0$), the microstrip
propagation factor is $1$. -/
@[simp]
theorem microstripEntry_zero_atten_prop (d : ℝ) : microstripEntry d 0 0 = 1 := by
  simp [microstripEntry]

/-- The magnitude of `microstripEntry d α β` is determined purely by the attenuation constant:
$|e^{-d(\alpha + j\beta)}| = e^{-d\alpha}$. -/
theorem norm_microstripEntry (d α β : ℝ) :
    ‖microstripEntry d α β‖ = Real.exp (-d * α) := by
  rw [microstripEntry, Complex.norm_exp]
  congr 1
  simp [neg_mul]

/-- Every microstrip propagation entry is nonzero. -/
theorem microstripEntry_ne_zero (d α β : ℝ) : microstripEntry d α β ≠ 0 :=
  Complex.exp_ne_zero _

/-- Diagonal microstrip propagation matrix $\mathbf{H} \in \mathbb{C}^{N \times N}$ indexed by
`(i, l) : Fin Nr × Fin Nc`, with diagonal entries $e^{-d_{i,l}(\alpha_i + j\beta_i)}$. -/
noncomputable def microstripMatrix {Nr Nc : ℕ} (d : Fin Nr → Fin Nc → ℝ) (α β : Fin Nr → ℝ) :
    Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ :=
  Matrix.diagonal (fun p ↦ microstripEntry (d p.1 p.2) (α p.1) (β p.1))

/-- Unfolding lemma for `microstripMatrix`. -/
theorem microstripMatrix_def {Nr Nc : ℕ} (d : Fin Nr → Fin Nc → ℝ) (α β : Fin Nr → ℝ) :
    microstripMatrix d α β =
      Matrix.diagonal (fun p ↦ microstripEntry (d p.1 p.2) (α p.1) (β p.1)) := by
  rfl

/-- Entrywise evaluation of `microstripMatrix`. -/
@[simp]
theorem microstripMatrix_apply {Nr Nc : ℕ} (d : Fin Nr → Fin Nc → ℝ) (α β : Fin Nr → ℝ)
    (p q : Fin Nr × Fin Nc) :
    microstripMatrix d α β p q =
      if p = q then microstripEntry (d p.1 p.2) (α p.1) (β p.1) else 0 := by
  classical
  simp [microstripMatrix_def, Matrix.diagonal_apply]

/-- Reindexing `microstripMatrix` via `dmaIndexEquiv` recovers the 1D diagonal matrix indexed by
$n = i N_{\mathrm{c}} + l \in \mathrm{Fin}\,(N_{\mathrm{r}} N_{\mathrm{c}})$. -/
theorem microstripMatrix_reindex {Nr Nc : ℕ} (d : Fin Nr → Fin Nc → ℝ) (α β : Fin Nr → ℝ)
    (i : Fin Nr) (l : Fin Nc) :
    Matrix.reindex (dmaIndexEquiv Nr Nc) (dmaIndexEquiv Nr Nc) (microstripMatrix d α β)
        (dmaIndexEquiv Nr Nc (i, l)) (dmaIndexEquiv Nr Nc (i, l)) =
      microstripEntry (d i l) (α i) (β i) := by
  simp [Matrix.reindex_apply]

/-- Under the idealized lossless and phase-matched microstrip assumption ($\alpha_i = \beta_i = 0$),
the microstrip propagation matrix reduces to the identity matrix $\mathbf{H} = \mathbf{I}_N$. -/
theorem microstripMatrix_zero_atten_prop {Nr Nc : ℕ} (d : Fin Nr → Fin Nc → ℝ) :
    microstripMatrix d (fun _ ↦ 0) (fun _ ↦ 0) = 1 := by
  simp [microstripMatrix]

/-- Block-diagonal configurable DMA weight matrix
$\mathbf{Q} \in \mathbb{C}^{(N_{\mathrm{r}} N_{\mathrm{c}}) \times N_{\mathrm{r}}}$, whose entry at
row `(i, l)` and microstrip column `n` is $q_{i,l}$ if $i = n$ and $0$ otherwise. -/
def dmaWeightMatrix {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ) :
    Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ :=
  Matrix.of (fun p n ↦ if p.1 = n then q p.1 p.2 else 0)

/-- Unfolding lemma for `dmaWeightMatrix`. -/
theorem dmaWeightMatrix_def {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ) :
    dmaWeightMatrix q = Matrix.of (fun p n ↦ if p.1 = n then q p.1 p.2 else 0) := by
  rfl

/-- Entrywise evaluation of `dmaWeightMatrix`. -/
@[simp]
theorem dmaWeightMatrix_apply {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ)
    (p : Fin Nr × Fin Nc) (n : Fin Nr) :
    dmaWeightMatrix q p n = if p.1 = n then q p.1 p.2 else 0 := by
  rfl

/-- Element-wise Lorentzian feasibility condition on the DMA weights: $q_{i,l} \in \mathbb{Q}$ for
every microstrip $i$ and metamaterial element $l$. -/
def IsLorentzianDmaWeights {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ) : Prop :=
  ∀ i l, q i l ∈ lorentzianCircle

/-- Unfolding equivalence for `IsLorentzianDmaWeights`. -/
@[simp]
theorem isLorentzianDmaWeights_iff {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ) :
    IsLorentzianDmaWeights q ↔ ∀ i l, q i l ∈ lorentzianCircle := by
  rfl

/-- Multiplying the block-diagonal DMA weight matrix $\mathbf{Q}$ by a digital precoding vector
$\mathbf{w} \in \mathbb{C}^{N_{\mathrm{r}}}$ weights the $i$-th RF chain signal $w_i$ by $q_{i,l}$
at element $(i, l)$. -/
@[simp]
theorem mulVec_dmaWeightMatrix {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin Nr → ℂ) (p : Fin Nr × Fin Nc) :
    (dmaWeightMatrix q).mulVec w p = q p.1 p.2 * w p.1 := by
  simp [Matrix.mulVec, dotProduct, dmaWeightMatrix]

/-- The antenna aperture distribution vector $\mathbf{H}\mathbf{Q}\mathbf{w}$ generated across all
$N = N_{\mathrm{r}} N_{\mathrm{c}}$ DMA elements by a single digital precoding vector
$\mathbf{w} \in \mathbb{C}^{N_{\mathrm{r}}}$. -/
def apertureVec {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin Nr → ℂ) : Fin Nr × Fin Nc → ℂ :=
  (H * Q).mulVec w

/-- Unfolding lemma for `apertureVec`. -/
theorem apertureVec_def {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin Nr → ℂ) :
    apertureVec H Q w = (H * Q).mulVec w := by
  rfl

/-- For the diagonal microstrip matrix $\mathbf{H}$ and block-diagonal DMA weight matrix
$\mathbf{Q}$, the aperture signal at element $(i, l)$ is $h_{i,l} q_{i,l} w_i$. -/
@[simp]
theorem apertureVec_microstrip_dmaWeight {Nr Nc : ℕ}
    (d : Fin Nr → Fin Nc → ℝ) (α β : Fin Nr → ℝ)
    (q : Fin Nr → Fin Nc → ℂ) (w : Fin Nr → ℂ) (p : Fin Nr × Fin Nc) :
    apertureVec (microstripMatrix d α β) (dmaWeightMatrix q) w p =
      microstripEntry (d p.1 p.2) (α p.1) (β p.1) * (q p.1 p.2 * w p.1) := by
  rw [apertureVec, ← Matrix.mulVec_mulVec, microstripMatrix, Matrix.mulVec_diagonal,
    mulVec_dmaWeightMatrix]

/-- Total transmitted DMA signal vector
$\mathbf{x} = \sum_{m=1}^M \mathbf{H}\mathbf{Q}\mathbf{w}_m s_m$ across all $M$ data streams. -/
def transmittedSignal {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (s : Fin M → ℂ) : Fin Nr × Fin Nc → ℂ :=
  ∑ m : Fin M, s m • apertureVec H Q (w m)

/-- Unfolding lemma for `transmittedSignal`. -/
theorem transmittedSignal_def {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (s : Fin M → ℂ) :
    transmittedSignal H Q w s = ∑ m : Fin M, s m • apertureVec H Q (w m) := by
  rfl

/-- Entrywise evaluation of `transmittedSignal`. -/
@[simp]
theorem transmittedSignal_apply {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (s : Fin M → ℂ) (p : Fin Nr × Fin Nc) :
    transmittedSignal H Q w s p = ∑ m : Fin M, s m * apertureVec H Q (w m) p := by
  simp [transmittedSignal]

/-! ### Radiation Pattern, Spherical-Wave Near-Field Channel, and Received Signal -/

/-- Element radiation pattern $G_{\mathrm{e}}(\psi)$ at boresight angle $\psi$ with antenna gain
parameter $g$: equals $2(g + 1)\cos^g(\psi)$ for $\psi \in [0, \pi/2]$ and $0$ outside the forward
hemisphere. -/
noncomputable def elementRadiationPattern (g ψ : ℝ) : ℝ :=
  if 0 ≤ ψ ∧ ψ ≤ Real.pi / 2 then 2 * (g + 1) * Real.cos ψ ^ g else 0

/-- Unfolding lemma for `elementRadiationPattern`. -/
theorem elementRadiationPattern_def (g ψ : ℝ) :
    elementRadiationPattern g ψ =
      if 0 ≤ ψ ∧ ψ ≤ Real.pi / 2 then 2 * (g + 1) * Real.cos ψ ^ g else 0 := by
  rfl

/-- On the forward hemisphere $\psi \in [0, \pi/2]$, `elementRadiationPattern g ψ` evaluates to
$2(g + 1)\cos^g(\psi)$. -/
theorem elementRadiationPattern_of_mem_Icc {g ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2)) :
    elementRadiationPattern g ψ = 2 * (g + 1) * Real.cos ψ ^ g := by
  unfold elementRadiationPattern
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hψ.1, hψ.2⟩)

/-- On the backward hemisphere $\psi \in (\pi/2, \pi]$, `elementRadiationPattern g ψ` vanishes. -/
theorem elementRadiationPattern_of_mem_Ioc {g ψ : ℝ} (hψ : ψ ∈ Set.Ioc (Real.pi / 2) Real.pi) :
    elementRadiationPattern g ψ = 0 := by
  unfold elementRadiationPattern
  split_ifs with h
  · exact False.elim (not_le.mpr hψ.1 h.2)
  · rfl

/-- At boresight ($\psi = 0$), the element radiation pattern equals $2(g + 1)$. -/
theorem elementRadiationPattern_zero (g : ℝ) :
    elementRadiationPattern g 0 = 2 * (g + 1) := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  simp [elementRadiationPattern, hpi]

/-- Behind the array plane ($\psi > \pi/2$), the element radiation pattern vanishes. -/
theorem elementRadiationPattern_of_gt {g ψ : ℝ} (hψ : Real.pi / 2 < ψ) :
    elementRadiationPattern g ψ = 0 := by
  unfold elementRadiationPattern
  split_ifs with h
  · exact False.elim (not_lt_of_ge h.2 hψ)
  · rfl

/-- For antenna gain parameter $g \ge -1$, the element radiation pattern $G_{\mathrm{e}}(\psi)$ is
everywhere nonnegative. -/
theorem elementRadiationPattern_nonneg {g ψ : ℝ} (hg : -1 ≤ g) :
    0 ≤ elementRadiationPattern g ψ := by
  unfold elementRadiationPattern
  split_ifs with h
  · have hcos : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], h.2⟩
    have hg1 : 0 ≤ 2 * (g + 1) := by linarith
    exact mul_nonneg hg1 (Real.rpow_nonneg hcos g)
  · exact le_rfl

/-- For antenna gain $g > -1$ and strictly forward angle $0 \le \psi < \pi/2$, the element
radiation pattern is strictly positive. -/
theorem elementRadiationPattern_pos {g ψ : ℝ} (hg : -1 < g) (hψ0 : 0 ≤ ψ)
    (hψ1 : ψ < Real.pi / 2) :
    0 < elementRadiationPattern g ψ := by
  rw [elementRadiationPattern_of_mem_Icc ⟨hψ0, hψ1.le⟩]
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ1⟩
  have hg1 : 0 < 2 * (g + 1) := by linarith
  exact mul_pos hg1 (Real.rpow_pos_of_pos hcos g)

/-- Spherical-wave near-field Line-of-Sight (LoS) channel coefficient
$\gamma_k(i, l) = \sqrt{G_{\mathrm{e}}(\psi)}
\frac{\lambda}{4\pi \|\mathbf{r}_k - \mathbf{r}_{i,l}\|}
e^{-j\beta_0 \|\mathbf{r}_k - \mathbf{r}_{i,l}\|}$ between array element position $\mathbf{r}_{i,l}$
and User $k$ position $\mathbf{r}_k$. -/
noncomputable def nearFieldChannelEntry
    (g ψ lam beta0 : ℝ) (rk ril : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((Real.sqrt (elementRadiationPattern g ψ) * (lam / (4 * Real.pi * ‖rk - ril‖)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (beta0 : ℂ) * (‖rk - ril‖ : ℂ))

/-- Unfolding lemma for `nearFieldChannelEntry`. -/
theorem nearFieldChannelEntry_def
    (g ψ lam beta0 : ℝ) (rk ril : EuclideanSpace ℝ (Fin 3)) :
    nearFieldChannelEntry g ψ lam beta0 rk ril =
      ((Real.sqrt (elementRadiationPattern g ψ) *
        (lam / (4 * Real.pi * ‖rk - ril‖)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (beta0 : ℂ) * (‖rk - ril‖ : ℂ)) := by
  rfl

/-- The magnitude of the near-field channel entry is the free-space path-loss amplitude weighted
by $\sqrt{G_{\mathrm{e}}(\psi)}$. -/
theorem norm_nearFieldChannelEntry {g ψ lam beta0 : ℝ}
    (rk ril : EuclideanSpace ℝ (Fin 3)) (hlam : 0 ≤ lam) :
    ‖nearFieldChannelEntry g ψ lam beta0 rk ril‖ =
      Real.sqrt (elementRadiationPattern g ψ) * (lam / (4 * Real.pi * ‖rk - ril‖)) := by
  have hamp : 0 ≤ Real.sqrt (elementRadiationPattern g ψ) * (lam / (4 * Real.pi * ‖rk - ril‖)) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hlam (by positivity))
  have hexp :
      -Complex.I * (beta0 : ℂ) * (‖rk - ril‖ : ℂ) =
        ((-beta0 * ‖rk - ril‖ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [nearFieldChannelEntry, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hamp]

/-- Domain-guarded positivity of the spherical-wave near-field LoS channel gain when the user and
element locations are distinct ($\mathbf{r}_k \neq \mathbf{r}_{i,l}$), $\lambda > 0$, $g > -1$,
and $0 \le \psi < \pi/2$. -/
theorem nearFieldChannelEntry_norm_pos {g ψ lam beta0 : ℝ}
    {rk ril : EuclideanSpace ℝ (Fin 3)} (hneq : rk ≠ ril) (hlam : 0 < lam)
    (hg : -1 < g) (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    0 < ‖nearFieldChannelEntry g ψ lam beta0 rk ril‖ := by
  rw [norm_nearFieldChannelEntry rk ril hlam.le]
  have hdist : 0 < ‖rk - ril‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
  have hge : 0 < Real.sqrt (elementRadiationPattern g ψ) :=
    Real.sqrt_pos.mpr (elementRadiationPattern_pos hg hψ0 hψ1)
  have hpl : 0 < lam / (4 * Real.pi * ‖rk - ril‖) :=
    div_pos hlam (mul_pos (mul_pos (by norm_num) Real.pi_pos) hdist)
  exact mul_pos hge hpl

/-- Spherical-wave near-field LoS channel column vector
$\boldsymbol{\gamma}_k \triangleq [\gamma_k(1,1), \ldots,
\gamma_k(N_{\mathrm{r}}, N_{\mathrm{c}})]^H$
whose conjugate-transpose inner product $\boldsymbol{\gamma}_k^H \mathbf{x}$ yields the physical
superposition $\sum_{i,l} \gamma_k(i, l) x_{i,l}$. -/
noncomputable def nearFieldChannelVec {Nr Nc : ℕ}
    (g ψ lam beta0 : ℝ) (rk : EuclideanSpace ℝ (Fin 3))
    (r : Fin Nr × Fin Nc → EuclideanSpace ℝ (Fin 3)) : Fin Nr × Fin Nc → ℂ :=
  fun p ↦ star (nearFieldChannelEntry g ψ lam beta0 rk (r p))

/-- Unfolding lemma for `nearFieldChannelVec`. -/
theorem nearFieldChannelVec_def {Nr Nc : ℕ}
    (g ψ lam beta0 : ℝ) (rk : EuclideanSpace ℝ (Fin 3))
    (r : Fin Nr × Fin Nc → EuclideanSpace ℝ (Fin 3)) :
    nearFieldChannelVec g ψ lam beta0 rk r =
      fun p ↦ star (nearFieldChannelEntry g ψ lam beta0 rk (r p)) := by
  rfl

/-- Entrywise evaluation of `nearFieldChannelVec`. -/
@[simp]
theorem nearFieldChannelVec_apply {Nr Nc : ℕ}
    (g ψ lam beta0 : ℝ) (rk : EuclideanSpace ℝ (Fin 3))
    (r : Fin Nr × Fin Nc → EuclideanSpace ℝ (Fin 3)) (p : Fin Nr × Fin Nc) :
    nearFieldChannelVec g ψ lam beta0 rk r p =
      star (nearFieldChannelEntry g ψ lam beta0 rk (r p)) := by
  rfl

/-- Hermitian inner product $\boldsymbol{\gamma}^H \mathbf{x} = \sum_p \overline{\gamma_p} x_p$
between a channel vector $\boldsymbol{\gamma}$ and an aperture signal vector $\mathbf{x}$. -/
def channelInner {ι : Type*} [Fintype ι] (γ x : ι → ℂ) : ℂ :=
  ∑ p : ι, star (γ p) * x p

/-- Unfolding lemma for `channelInner`. -/
theorem channelInner_def {ι : Type*} [Fintype ι] (γ x : ι → ℂ) :
    channelInner γ x = ∑ p : ι, star (γ p) * x p := by
  rfl

/-- Bridge from `channelInner` to Mathlib's matrix `dotProduct` (`star γ ⬝ᵥ x`). -/
theorem channelInner_eq_dotProduct {ι : Type*} [Fintype ι] (γ x : ι → ℂ) :
    channelInner γ x = star γ ⬝ᵥ x := by
  rfl

/-- Bridge from `channelInner` to the standard `EuclideanSpace ℂ ι` inner product. -/
theorem channelInner_eq_euclidean_inner {ι : Type*} [Fintype ι] (γ x : ι → ℂ) :
    channelInner γ x = inner ℂ (WithLp.toLp 2 γ) (WithLp.toLp 2 x) := by
  rw [channelInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply]
  simp [mul_comm]

/-- Evaluating `channelInner` against `nearFieldChannelVec` recovers the direct sum of physical
spherical-wave channel gains weighted by the transmitted signal vector. -/
theorem channelInner_nearFieldChannelVec {Nr Nc : ℕ}
    (g ψ lam beta0 : ℝ) (rk : EuclideanSpace ℝ (Fin 3))
    (r : Fin Nr × Fin Nc → EuclideanSpace ℝ (Fin 3)) (x : Fin Nr × Fin Nc → ℂ) :
    channelInner (nearFieldChannelVec g ψ lam beta0 rk r) x =
      ∑ p : Fin Nr × Fin Nc, nearFieldChannelEntry g ψ lam beta0 rk (r p) * x p := by
  simp [channelInner_def, nearFieldChannelVec_apply]

/-- Downlink received signal $y_k = \boldsymbol{\gamma}_k^H \sum_{m=1}^M \mathbf{H}\mathbf{Q}
\mathbf{w}_m s_m + n_k$ at User $k$ with additive noise $n_k$. -/
def receivedSignal {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (s : Fin M → ℂ) (nk : ℂ) : ℂ :=
  channelInner γk (transmittedSignal H Q w s) + nk

/-- Unfolding lemma for `receivedSignal`. -/
theorem receivedSignal_def {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (s : Fin M → ℂ) (nk : ℂ) :
    receivedSignal γk H Q w s nk = channelInner γk (transmittedSignal H Q w s) + nk := by
  rfl

/-- Decomposition of the downlink received signal $y_k$ into per-stream inner products
$\sum_{m=1}^M (\boldsymbol{\gamma}_k^H \mathbf{H}\mathbf{Q}\mathbf{w}_m) s_m + n_k$. -/
theorem receivedSignal_eq_sum {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (s : Fin M → ℂ) (nk : ℂ) :
    receivedSignal γk H Q w s nk =
      (∑ m : Fin M, channelInner γk (apertureVec H Q (w m)) * s m) + nk := by
  unfold receivedSignal channelInner
  congr 1
  simp_rw [transmittedSignal_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Element-wise received signal contribution vector $\mathbf{y} = \boldsymbol{\gamma}^H \circ
\mathbf{x}$, whose $p$-th entry is $\overline{\gamma_p} x_p$ (with
$\mathbf{x} = \mathbf{H}\mathbf{Q}\mathbf{w}$ for DMA and $\mathbf{x} = \mathbf{w}$ for FD). -/
def receivedSignalContribVec {ι : Type*} (γ x : ι → ℂ) : ι → ℂ :=
  fun p ↦ star (γ p) * x p

/-- Entrywise evaluation of `receivedSignalContribVec`. -/
@[simp]
theorem receivedSignalContribVec_apply {ι : Type*} (γ x : ι → ℂ) (p : ι) :
    receivedSignalContribVec γ x p = star (γ p) * x p := by
  rfl

/-- Summing the element-wise received signal contributions $\mathbf{y} = \boldsymbol{\gamma}^H
\circ (\mathbf{H}\mathbf{Q}\mathbf{w})$ across the DMA array recovers the noiseless received
signal $\boldsymbol{\gamma}^H \mathbf{H}\mathbf{Q}\mathbf{w}$. -/
theorem sum_receivedSignalContribVec {ι : Type*} [Fintype ι] (γ x : ι → ℂ) :
    (∑ p : ι, receivedSignalContribVec γ x p) = channelInner γ x := by
  rfl

/-- For the Fully Digital (FD) benchmark ($\mathbf{y} = \boldsymbol{\gamma}^H \circ \mathbf{w}$),
summing the element-wise contributions recovers the noiseless received signal
$\boldsymbol{\gamma}^H \mathbf{w}$. -/
theorem sum_receivedSignalContribVec_fd {Nr Nc : ℕ}
    (γ wFD : Fin Nr × Fin Nc → ℂ) :
    (∑ p : Fin Nr × Fin Nc, receivedSignalContribVec γ wFD p) = channelInner γ wFD := by
  rfl

/-! ### Downlink Transmit Power Minimization Problem under SINR and Lorentzian Constraints -/

/-- Squared Euclidean norm $\|\mathbf{x}\|^2 = \sum_p |x_p|^2$ of a complex vector. -/
def vecNormSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ p : ι, Complex.normSq (x p)

/-- Unfolding lemma for `vecNormSq`. -/
theorem vecNormSq_def {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    vecNormSq x = ∑ p : ι, Complex.normSq (x p) := by
  rfl

/-- The squared Euclidean norm `vecNormSq x` is nonnegative. -/
theorem vecNormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun p _ ↦ Complex.normSq_nonneg (x p)

/-- Bridge from `vecNormSq` to the squared norm on Mathlib's `EuclideanSpace ℂ ι`. -/
theorem vecNormSq_eq_euclidean_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    vecNormSq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [vecNormSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [WithLp.ofLp_toLp, Complex.normSq_eq_norm_sq]

/-- Bridge expressing `vecNormSq x` as `(channelInner x x).re`. -/
theorem vecNormSq_eq_channelInner_self {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    vecNormSq x = (channelInner x x).re := by
  rw [vecNormSq_def, channelInner_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Complex.normSq_apply, Complex.mul_re]

/-- Total downlink transmit power $P_{\mathrm{Tx}} = \sum_{m=1}^M \|\mathbf{H}\mathbf{Q}
\mathbf{w}_m\|^2$ under unit-power symbols $\mathbb{E}[|s_m|^2] = 1$. -/
def totalTransmitPower {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) : ℝ :=
  ∑ m : Fin M, vecNormSq (apertureVec H Q (w m))

/-- Unfolding lemma for `totalTransmitPower`. -/
theorem totalTransmitPower_def {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) :
    totalTransmitPower H Q w = ∑ m : Fin M, vecNormSq (apertureVec H Q (w m)) := by
  rfl

/-- The total transmit power is always nonnegative. -/
theorem totalTransmitPower_nonneg {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) :
    0 ≤ totalTransmitPower H Q w :=
  Finset.sum_nonneg fun m _ ↦ vecNormSq_nonneg (apertureVec H Q (w m))

/-- Received signal power $|\boldsymbol{\gamma}_k^H \mathbf{H}\mathbf{Q}\mathbf{w}_m|^2$ at User $k$
due to beamforming vector $\mathbf{w}_m$. -/
def receivedBeamPower {Nr Nc : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) : ℝ :=
  Complex.normSq (channelInner γk (apertureVec H Q wm))

/-- Unfolding lemma for `receivedBeamPower`. -/
theorem receivedBeamPower_def {Nr Nc : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) :
    receivedBeamPower γk H Q wm = Complex.normSq (channelInner γk (apertureVec H Q wm)) := by
  rfl

/-- The received beam power is nonnegative. -/
theorem receivedBeamPower_nonneg {Nr Nc : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) :
    0 ≤ receivedBeamPower γk H Q wm :=
  Complex.normSq_nonneg _

/-- Multi-user interference power
$\sum_{m \ne k} |\boldsymbol{\gamma}_k^H \mathbf{H}\mathbf{Q}\mathbf{w}_m|^2$ experienced by
User $k$. -/
def interferencePower {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (k : Fin M) : ℝ :=
  ∑ m ∈ Finset.univ.erase k, receivedBeamPower γk H Q (w m)

/-- Unfolding lemma for `interferencePower`. -/
theorem interferencePower_def {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (k : Fin M) :
    interferencePower γk H Q w k =
      ∑ m ∈ Finset.univ.erase k, receivedBeamPower γk H Q (w m) := by
  rfl

/-- The multi-user interference power at User $k$ is nonnegative. -/
theorem interferencePower_nonneg {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (k : Fin M) :
    0 ≤ interferencePower γk H Q w k :=
  Finset.sum_nonneg fun m _ ↦ receivedBeamPower_nonneg γk H Q (w m)

/-- Downlink Signal-to-Interference-plus-Noise Ratio (SINR) at User $k$:
$$\mathrm{SINR}_k = \frac{|\boldsymbol{\gamma}_k^H \mathbf{H}\mathbf{Q}\mathbf{w}_k|^2}
{\sum_{m \ne k} |\boldsymbol{\gamma}_k^H \mathbf{H}\mathbf{Q}\mathbf{w}_m|^2 + \sigma_k^2}.$$ -/
noncomputable def userSinr {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σk : ℝ) (k : Fin M) : ℝ :=
  receivedBeamPower γk H Q (w k) / (interferencePower γk H Q w k + σk ^ 2)

/-- Unfolding lemma for `userSinr`. -/
theorem userSinr_def {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σk : ℝ) (k : Fin M) :
    userSinr γk H Q w σk k =
      receivedBeamPower γk H Q (w k) / (interferencePower γk H Q w k + σk ^ 2) := by
  rfl

/-- The user SINR is nonnegative for every user. -/
theorem userSinr_nonneg {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σk : ℝ) (k : Fin M) :
    0 ≤ userSinr γk H Q w σk k :=
  div_nonneg (receivedBeamPower_nonneg γk H Q (w k))
    (add_nonneg (interferencePower_nonneg γk H Q w k) (sq_nonneg σk))

/-- Per-user SINR constraint predicate: $\mathrm{SINR}_k \ge \delta_k$ for all users $k$. -/
def SatisfiesSinrConstraint {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ) : Prop :=
  ∀ k : Fin M, δ k ≤ userSinr (γ k) H Q w (σ k) k

/-- Unfolding equivalence for `SatisfiesSinrConstraint`. -/
@[simp]
theorem satisfiesSinrConstraint_iff {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ) :
    SatisfiesSinrConstraint γ H Q w σ δ ↔
      ∀ k : Fin M, δ k ≤ userSinr (γ k) H Q w (σ k) k := by
  rfl

/-- Joint feasibility predicate for the Lorentzian-constrained DMA downlink beamforming optimization
problem: the SINR thresholds $\delta_k$ are met for all users under the block-diagonal weight matrix
$\mathbf{Q}(q)$ and every DMA weight satisfies $q_{i,l} \in \mathbb{Q}$. -/
def IsFeasibleDmaBeamformer {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ) : Prop :=
  SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ ∧ IsLorentzianDmaWeights q

/-- Unfolding equivalence for `IsFeasibleDmaBeamformer`. -/
@[simp]
theorem isFeasibleDmaBeamformer_iff {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ) :
    IsFeasibleDmaBeamformer γ H q w σ δ ↔
      SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ ∧ IsLorentzianDmaWeights q := by
  rfl

private lemma isFeasibleDmaBeamformer_cast {K M Nr Nc : ℕ} (hM : M = K)
    (γ : Fin K → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (q : Fin Nr → Fin Nc → ℂ) (w : Fin K → Fin Nr → ℂ) (σ δ : Fin K → ℝ) :
    IsFeasibleDmaBeamformer (M := M) (fun k ↦ γ (Fin.cast hM k)) H q
        (fun m ↦ w (Fin.cast hM m)) (fun k ↦ σ (Fin.cast hM k))
        (fun k ↦ δ (Fin.cast hM k)) ↔
      IsFeasibleDmaBeamformer γ H q w σ δ := by
  subst hM
  rfl

/-- When $K \le N_{\mathrm{r}}$ so that $M = \min(K, N_{\mathrm{r}}) = K$, `IsFeasibleDmaBeamformer`
at stream count `dmaStreamCount K Nr` reduces via `Fin.cast` to the $K$-user problem. -/
theorem isFeasibleDmaBeamformer_dmaStreamCount_of_le {K Nr Nc : ℕ} (hK : K ≤ Nr)
    (γ : Fin K → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (q : Fin Nr → Fin Nc → ℂ) (w : Fin K → Fin Nr → ℂ) (σ δ : Fin K → ℝ) :
    IsFeasibleDmaBeamformer (M := dmaStreamCount K Nr)
        (fun k ↦ γ (Fin.cast (dmaStreamCount_of_le hK) k)) H q
        (fun m ↦ w (Fin.cast (dmaStreamCount_of_le hK) m))
        (fun k ↦ σ (Fin.cast (dmaStreamCount_of_le hK) k))
        (fun k ↦ δ (Fin.cast (dmaStreamCount_of_le hK) k)) ↔
      IsFeasibleDmaBeamformer γ H q w σ δ :=
  isFeasibleDmaBeamformer_cast (dmaStreamCount_of_le hK) γ H q w σ δ

/-- Total downlink transmit power $\sum_{m=1}^M \|\mathbf{w}_m\|^2$ for the benchmark Fully Digital
(FD) architecture where each antenna element has an independent digital precoding weight
($\mathbf{x}_m = \mathbf{w}_m$). -/
def fdTotalTransmitPower {Nr Nc M : ℕ} (wFD : Fin M → Fin Nr × Fin Nc → ℂ) : ℝ :=
  ∑ m : Fin M, vecNormSq (wFD m)

/-- Unfolding lemma for `fdTotalTransmitPower`. -/
theorem fdTotalTransmitPower_def {Nr Nc M : ℕ} (wFD : Fin M → Fin Nr × Fin Nc → ℂ) :
    fdTotalTransmitPower wFD = ∑ m : Fin M, vecNormSq (wFD m) := by
  rfl

/-- User SINR for the benchmark Fully Digital (FD) architecture ($\mathbf{x}_m = \mathbf{w}_m$). -/
noncomputable def fdUserSinr {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ) (wFD : Fin M → Fin Nr × Fin Nc → ℂ)
    (σk : ℝ) (k : Fin M) : ℝ :=
  Complex.normSq (channelInner γk (wFD k)) /
    ((∑ m ∈ Finset.univ.erase k, Complex.normSq (channelInner γk (wFD m))) + σk ^ 2)

/-- Unfolding lemma for `fdUserSinr`. -/
theorem fdUserSinr_def {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ) (wFD : Fin M → Fin Nr × Fin Nc → ℂ)
    (σk : ℝ) (k : Fin M) :
    fdUserSinr γk wFD σk k =
      Complex.normSq (channelInner γk (wFD k)) /
        ((∑ m ∈ Finset.univ.erase k, Complex.normSq (channelInner γk (wFD m))) + σk ^ 2) := by
  rfl

/-- Feasibility predicate for the benchmark Fully Digital (FD) beamforming problem. -/
def IsFeasibleFdBeamformer {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (wFD : Fin M → Fin Nr × Fin Nc → ℂ)
    (σ δ : Fin M → ℝ) : Prop :=
  ∀ k : Fin M, δ k ≤ fdUserSinr (γ k) wFD (σ k) k

/-- Unfolding equivalence for `IsFeasibleFdBeamformer`. -/
@[simp]
theorem isFeasibleFdBeamformer_iff {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (wFD : Fin M → Fin Nr × Fin Nc → ℂ)
    (σ δ : Fin M → ℝ) :
    IsFeasibleFdBeamformer γ wFD σ δ ↔ ∀ k : Fin M, δ k ≤ fdUserSinr (γ k) wFD (σ k) k := by
  rfl

/-- Substituting the DMA aperture distributions $\mathbf{x}_m = \mathbf{H}\mathbf{Q}\mathbf{w}_m$
into the FD transmit power functional recovers `totalTransmitPower H Q w`, matching the paper's
reduction of problem (7) to the FD problem under $\mathbf{x}_m = \mathbf{w}_m$
(or equivalently $\mathbf{H} = \mathbf{I}_N$ and $\mathbf{Q} = \mathbf{I}_N$). -/
theorem fdTotalTransmitPower_eq_totalTransmitPower_one {Nr Nc M : ℕ}
    (wFD : Fin M → Fin Nr × Fin Nc → ℂ) :
    fdTotalTransmitPower wFD =
      ∑ m : Fin M,
        vecNormSq ((1 : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ).mulVec (wFD m)) := by
  simp [fdTotalTransmitPower]

/-- Specializing `fdTotalTransmitPower` to the DMA aperture vectors `apertureVec H Q (w m)` yields
`totalTransmitPower H Q w`. -/
theorem fdTotalTransmitPower_apertureVec {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) :
    fdTotalTransmitPower (fun m ↦ apertureVec H Q (w m)) = totalTransmitPower H Q w := by
  rfl

/-- Specializing `fdUserSinr` to the DMA aperture vectors `apertureVec H Q (w m)` yields
`userSinr γk H Q w σk k`. -/
theorem fdUserSinr_apertureVec {Nr Nc M : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σk : ℝ) (k : Fin M) :
    fdUserSinr γk (fun m ↦ apertureVec H Q (w m)) σk k = userSinr γk H Q w σk k := by
  rfl

/-! ### Effective Array Aperture and Fraunhofer Near-Field Distance -/

/-- Effective diagonal aperture length
$L_{\mathrm{DMA}} = \sqrt{[(N_{\mathrm{e}} - 1) d_x]^2 + [(N_{\mathrm{r}} - 1) d_y]^2}$ of a planar
DMA array with $N_{\mathrm{e}}$ horizontal elements at spacing $d_x$ and $N_{\mathrm{r}}$ vertical
microstrips at spacing $d_y$. -/
noncomputable def effectiveDmaArraySize (Ne Nr : ℕ) (dx dy : ℝ) : ℝ :=
  Real.sqrt (((Ne : ℝ) - 1) ^ 2 * dx ^ 2 + ((Nr : ℝ) - 1) ^ 2 * dy ^ 2)

/-- Unfolding lemma for `effectiveDmaArraySize`. -/
theorem effectiveDmaArraySize_def (Ne Nr : ℕ) (dx dy : ℝ) :
    effectiveDmaArraySize Ne Nr dx dy =
      Real.sqrt (((Ne : ℝ) - 1) ^ 2 * dx ^ 2 + ((Nr : ℝ) - 1) ^ 2 * dy ^ 2) := by
  rfl

/-- The effective DMA array size is nonnegative. -/
theorem effectiveDmaArraySize_nonneg (Ne Nr : ℕ) (dx dy : ℝ) :
    0 ≤ effectiveDmaArraySize Ne Nr dx dy :=
  Real.sqrt_nonneg _

/-- Whenever $N_{\mathrm{e}} \ge 2$ or $N_{\mathrm{r}} \ge 2$ with positive element spacings
$d_x, d_y > 0$, the effective DMA array size $L_{\mathrm{DMA}}$ is strictly positive. -/
theorem effectiveDmaArraySize_pos {Ne Nr : ℕ} {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hsize : 2 ≤ Ne ∨ 2 ≤ Nr) :
    0 < effectiveDmaArraySize Ne Nr dx dy := by
  rw [effectiveDmaArraySize_def, Real.sqrt_pos]
  rcases hsize with hNe | hNe
  · have h1 : (1 : ℝ) ≤ (Ne : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Ne : ℝ) := by exact_mod_cast hNe
      linarith
    have hp : 0 < ((Ne : ℝ) - 1) ^ 2 * dx ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hdx)
    linarith [mul_nonneg (sq_nonneg ((Nr : ℝ) - 1)) (sq_nonneg dy)]
  · have h1 : (1 : ℝ) ≤ (Nr : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Nr : ℝ) := by exact_mod_cast hNe
      linarith
    have hp : 0 < ((Nr : ℝ) - 1) ^ 2 * dy ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hdy)
    linarith [mul_nonneg (sq_nonneg ((Ne : ℝ) - 1)) (sq_nonneg dx)]

/-- Fraunhofer (Rayleigh) near-field boundary distance $d_{\mathrm{F}} = 2 L^2 / \lambda$ for
effective array aperture length $L$ and carrier wavelength $\lambda$. -/
noncomputable def fraunhoferDistance (L lam : ℝ) : ℝ :=
  2 * L ^ 2 / lam

/-- Unfolding lemma for `fraunhoferDistance`. -/
theorem fraunhoferDistance_def (L lam : ℝ) :
    fraunhoferDistance L lam = 2 * L ^ 2 / lam := by
  rfl

/-- For nonnegative wavelength $\lambda \ge 0$, the Fraunhofer distance is nonnegative. -/
theorem fraunhoferDistance_nonneg {L lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ fraunhoferDistance L lam :=
  div_nonneg (by positivity) hlam

/-- For strictly positive aperture length $L > 0$ and wavelength $\lambda > 0$, the Fraunhofer
near-field distance $d_{\mathrm{F}} = 2 L^2 / \lambda$ is strictly positive. -/
theorem fraunhoferDistance_pos {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) :
    0 < fraunhoferDistance L lam :=
  div_pos (by positivity) hlam

/-! ### Non-Degenerate Near-Field System Feasibility Witness -/

/-- Joint intended-domain non-vacuity witness for the Section II DMA system model (`Nr = 2`
microstrips, `Nc = 2` elements per microstrip, `K = M = 2` users): constructs explicit 3D planar
array coordinates, distinct 3D user positions, spherical-wave near-field LoS channels
`nearFieldChannelVec`, strictly positive noise powers and SINR targets $\delta_k = 1$, non-constant
Lorentzian weights $q_{i,l} \in \mathbb{Q}$, and zero-forcing digital precoders $\mathbf{w}_m$
jointly satisfying `IsFeasibleDmaBeamformer` with strictly positive total transmit power. -/
theorem exists_feasible_dma_system_fin_two :
    ∃ (γ : Fin 2 → Fin 2 × Fin 2 → ℂ)
      (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (q : Fin 2 → Fin 2 → ℂ) (w : Fin 2 → Fin 2 → ℂ) (σ δ : Fin 2 → ℝ),
      (∀ k, σ k ≠ 0) ∧ (∀ k, 0 < δ k) ∧ γ 0 ≠ γ 1 ∧
      IsFeasibleDmaBeamformer γ H q w σ δ ∧ 0 < totalTransmitPower H (dmaWeightMatrix q) w := by
  let pt : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun x y z ↦ WithLp.toLp 2 ![x, y, z]
  let elemPos : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 3) := fun p ↦
    match p with
    | (0, 0) => pt (-12) 0 0
    | (0, 1) => pt 12 0 0
    | (1, 0) => pt (-12) 8 0
    | (1, 1) => pt 12 8 0
  let userPos : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun k ↦
    match k with
    | 0 => pt 0 0 9
    | 1 => pt 0 8 9
  let γ : Fin 2 → Fin 2 × Fin 2 → ℂ :=
    fun k ↦ nearFieldChannelVec 2 0 1 (2 * Real.pi) (userPos k) elemPos
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    microstripMatrix (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  let q : Fin 2 → Fin 2 → ℂ := fun i l ↦
    match i, l with
    | 0, 0 => lorentzianMap (Real.pi / 2)
    | 0, 1 => lorentzianMap 0
    | 1, 0 => lorentzianMap (Real.pi / 2)
    | 1, 1 => lorentzianMap Real.pi
  let s0 : ℂ := q 0 0 + q 0 1
  let s1 : ℂ := q 1 0 + q 1 1
  have hs0 : s0 ≠ 0 := by
    dsimp [s0, q]
    rw [lorentzianMap_pi_div_two, lorentzianMap_zero]
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.div_ofNat_im, Complex.one_im] at him
    norm_num at him
  have hs1 : s1 ≠ 0 := by
    dsimp [s1, q]
    rw [lorentzianMap_pi_div_two, lorentzianMap_pi]
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.div_ofNat_im, Complex.neg_im,
      Complex.one_im] at him
    norm_num at him
  let w : Fin 2 → Fin 2 → ℂ := fun m i ↦
    match m, i with
    | 0, 0 => (1000 : ℂ) * (-17 : ℂ) * s0⁻¹
    | 0, 1 => (1000 : ℂ) * (15 : ℂ) * s1⁻¹
    | 1, 0 => (1000 : ℂ) * (15 : ℂ) * s0⁻¹
    | 1, 1 => (1000 : ℂ) * (-17 : ℂ) * s1⁻¹
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  let δ : Fin 2 → ℝ := fun _ ↦ 1
  have hnorm : ∀ (k : Fin 2) (p : Fin 2 × Fin 2),
      ‖userPos k - elemPos p‖ = if k = p.1 then 15 else 17 := by
    intro k ⟨i, l⟩
    fin_cases k <;> fin_cases i <;> fin_cases l <;>
    · rw [EuclideanSpace.norm_eq]
      simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        userPos, pt, elemPos]
      split_ifs with hc
      all_goals
        first
        | exact False.elim (by revert hc; decide)
        | (norm_num;
            first
            | rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            | rw [show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hGe : Real.sqrt (elementRadiationPattern 2 0) = Real.sqrt 6 := by
    rw [elementRadiationPattern_zero]
    norm_num
  let c : ℝ := Real.sqrt 6 / (4 * Real.pi)
  have hch : ∀ (k : Fin 2) (p : Fin 2 × Fin 2),
      nearFieldChannelEntry 2 0 1 (2 * Real.pi) (userPos k) (elemPos p) =
        ((c / (if k = p.1 then 15 else 17) : ℝ) : ℂ) := by
    intro k p
    rw [nearFieldChannelEntry_def, hGe, hnorm k p]
    have hexp_arg : -Complex.I * ((2 * Real.pi : ℝ) : ℂ) *
        (((if k = p.1 then (15 : ℝ) else 17) : ℝ) : ℂ) =
        -(((if k = p.1 then (15 : ℕ) else 17 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      split_ifs <;> push_cast <;> ring
    have hexp : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ) *
        (((if k = p.1 then (15 : ℝ) else 17) : ℝ) : ℂ)) = 1 := by
      rw [hexp_arg, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
    rw [hexp, mul_one]
    dsimp [c]
    push_cast
    ring
  have hH : H = 1 := microstripMatrix_zero_atten_prop _
  have hinner : ∀ k m : Fin 2,
      channelInner (γ k) (apertureVec H (dmaWeightMatrix q) (w m)) =
        if k = m then -(((1000 : ℝ) * c * (64 / 255) : ℝ) : ℂ) else 0 := by
    intro k m
    rw [hH, apertureVec_def, Matrix.one_mul, channelInner_def]
    simp only [γ, nearFieldChannelVec_apply, star_star, mulVec_dmaWeightMatrix,
      Fintype.sum_prod_type, Fin.sum_univ_two, hch]
    fin_cases k <;> fin_cases m
    · simp only [Fin.isValue, ↓reduceIte]
      have hs0' : q 0 0 + q 0 1 = s0 := rfl
      have hs1' : q 1 0 + q 1 1 = s1 := rfl
      calc
        ((c / 15 : ℝ) : ℂ) * (q 0 0 * w 0 0) + ((c / 15 : ℝ) : ℂ) * (q 0 1 * w 0 0) +
            (((c / 17 : ℝ) : ℂ) * (q 1 0 * w 0 1) + ((c / 17 : ℝ) : ℂ) * (q 1 1 * w 0 1))
            = ((c / 15 : ℝ) : ℂ) * ((q 0 0 + q 0 1) * w 0 0) +
                ((c / 17 : ℝ) : ℂ) * ((q 1 0 + q 1 1) * w 0 1) := by ring
        _ = ((c / 15 : ℝ) : ℂ) * (s0 * ((1000 : ℂ) * (-17 : ℂ) * s0⁻¹)) +
              ((c / 17 : ℝ) : ℂ) * (s1 * ((1000 : ℂ) * (15 : ℂ) * s1⁻¹)) := by
              simp [w, hs0', hs1']
        _ = ((c / 15 : ℝ) : ℂ) * ((1000 : ℂ) * (-17 : ℂ) * (s0 * s0⁻¹)) +
              ((c / 17 : ℝ) : ℂ) * ((1000 : ℂ) * (15 : ℂ) * (s1 * s1⁻¹)) := by ring
        _ = ((c / 15 : ℝ) : ℂ) * ((1000 : ℂ) * (-17 : ℂ)) +
              ((c / 17 : ℝ) : ℂ) * ((1000 : ℂ) * (15 : ℂ)) := by
              rw [mul_inv_cancel₀ hs0, mul_inv_cancel₀ hs1, mul_one, mul_one]
        _ = -(((1000 : ℝ) * c * (64 / 255) : ℝ) : ℂ) := by push_cast; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte]
      have hs0' : q 0 0 + q 0 1 = s0 := rfl
      have hs1' : q 1 0 + q 1 1 = s1 := rfl
      calc
        ((c / 15 : ℝ) : ℂ) * (q 0 0 * w 1 0) + ((c / 15 : ℝ) : ℂ) * (q 0 1 * w 1 0) +
            (((c / 17 : ℝ) : ℂ) * (q 1 0 * w 1 1) + ((c / 17 : ℝ) : ℂ) * (q 1 1 * w 1 1))
            = ((c / 15 : ℝ) : ℂ) * ((q 0 0 + q 0 1) * w 1 0) +
                ((c / 17 : ℝ) : ℂ) * ((q 1 0 + q 1 1) * w 1 1) := by ring
        _ = ((c / 15 : ℝ) : ℂ) * ((1000 : ℂ) * (15 : ℂ) * (s0 * s0⁻¹)) +
              ((c / 17 : ℝ) : ℂ) * ((1000 : ℂ) * (-17 : ℂ) * (s1 * s1⁻¹)) := by
              simp [w, hs0', hs1']; ring
        _ = 0 := by rw [mul_inv_cancel₀ hs0, mul_inv_cancel₀ hs1]; push_cast; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte]
      have hs0' : q 0 0 + q 0 1 = s0 := rfl
      have hs1' : q 1 0 + q 1 1 = s1 := rfl
      calc
        ((c / 17 : ℝ) : ℂ) * (q 0 0 * w 0 0) + ((c / 17 : ℝ) : ℂ) * (q 0 1 * w 0 0) +
            (((c / 15 : ℝ) : ℂ) * (q 1 0 * w 0 1) + ((c / 15 : ℝ) : ℂ) * (q 1 1 * w 0 1))
            = ((c / 17 : ℝ) : ℂ) * ((q 0 0 + q 0 1) * w 0 0) +
                ((c / 15 : ℝ) : ℂ) * ((q 1 0 + q 1 1) * w 0 1) := by ring
        _ = ((c / 17 : ℝ) : ℂ) * ((1000 : ℂ) * (-17 : ℂ) * (s0 * s0⁻¹)) +
              ((c / 15 : ℝ) : ℂ) * ((1000 : ℂ) * (15 : ℂ) * (s1 * s1⁻¹)) := by
              simp [w, hs0', hs1']; ring
        _ = 0 := by rw [mul_inv_cancel₀ hs0, mul_inv_cancel₀ hs1]; push_cast; ring
    · simp only [Fin.isValue, ↓reduceIte]
      have hs0' : q 0 0 + q 0 1 = s0 := rfl
      have hs1' : q 1 0 + q 1 1 = s1 := rfl
      calc
        ((c / 17 : ℝ) : ℂ) * (q 0 0 * w 1 0) + ((c / 17 : ℝ) : ℂ) * (q 0 1 * w 1 0) +
            (((c / 15 : ℝ) : ℂ) * (q 1 0 * w 1 1) + ((c / 15 : ℝ) : ℂ) * (q 1 1 * w 1 1))
            = ((c / 17 : ℝ) : ℂ) * ((q 0 0 + q 0 1) * w 1 0) +
                ((c / 15 : ℝ) : ℂ) * ((q 1 0 + q 1 1) * w 1 1) := by ring
        _ = ((c / 17 : ℝ) : ℂ) * ((1000 : ℂ) * (15 : ℂ) * (s0 * s0⁻¹)) +
              ((c / 15 : ℝ) : ℂ) * ((1000 : ℂ) * (-17 : ℂ) * (s1 * s1⁻¹)) := by
              simp [w, hs0', hs1']; ring
        _ = ((c / 17 : ℝ) : ℂ) * ((1000 : ℂ) * (15 : ℂ)) +
              ((c / 15 : ℝ) : ℂ) * ((1000 : ℂ) * (-17 : ℂ)) := by
              rw [mul_inv_cancel₀ hs0, mul_inv_cancel₀ hs1, mul_one, mul_one]
        _ = -(((1000 : ℝ) * c * (64 / 255) : ℝ) : ℂ) := by push_cast; ring
  have hc_gt : 1 / 8 < c := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h6 : (2 : ℝ) < Real.sqrt 6 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    dsimp [c]
    have hden : 4 * Real.pi ≤ 16 := by linarith
    have hpos : 0 < 4 * Real.pi := by positivity
    calc
      (1 / 8 : ℝ) = 2 / 16 := by norm_num
      _ < Real.sqrt 6 / 16 := by linarith
      _ ≤ Real.sqrt 6 / (4 * Real.pi) :=
        div_le_div_of_nonneg_left (by positivity) hpos hden
  have hval_gt : (1 : ℝ) ≤ (1000 : ℝ) * c * (64 / 255) := by nlinarith
  have hsinr : SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ := by
    rw [satisfiesSinrConstraint_iff]
    intro k
    rw [userSinr_def, interferencePower_def, receivedBeamPower_def]
    have hinter : (∑ m ∈ Finset.univ.erase k,
        receivedBeamPower (γ k) H (dmaWeightMatrix q) (w m)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : k ≠ m := (Finset.ne_of_mem_erase hm).symm
      simp [receivedBeamPower_def, hinner k m, hne]
    rw [hinter, zero_add, show σ k = 1 from rfl, one_pow, div_one, hinner k k]
    simp only [↓reduceIte, Complex.normSq_neg, Complex.normSq_ofReal]
    dsimp [δ]
    nlinarith
  have hq : IsLorentzianDmaWeights q := by
    rw [isLorentzianDmaWeights_iff]
    intro i l
    fin_cases i <;> fin_cases l <;> exact lorentzianMap_mem_lorentzianCircle _
  have hγ_ne : γ 0 ≠ γ 1 := by
    intro heq
    have h00 := congr_fun heq (0, 0)
    simp only [γ, nearFieldChannelVec_apply, hch] at h00
    have hre := congrArg (fun z : ℂ ↦ (star z).re) h00
    simp only [star_star, Complex.ofReal_re] at hre
    have hre' : c / 15 = c / 17 := by simpa using hre
    have hc_pos : 0 < c := by linarith
    linarith
  have hP_pos : 0 < totalTransmitPower H (dmaWeightMatrix q) w := by
    have h0 : 0 < receivedBeamPower (γ 0) H (dmaWeightMatrix q) (w 0) := by
      rw [receivedBeamPower_def, hinner 0 0]
      simp only [↓reduceIte, Complex.normSq_neg, Complex.normSq_ofReal]
      positivity
    by_contra hle
    push Not at hle
    have hP0 : totalTransmitPower H (dmaWeightMatrix q) w = 0 :=
      le_antisymm hle (totalTransmitPower_nonneg _ _ _)
    have hx0 : vecNormSq (apertureVec H (dmaWeightMatrix q) (w 0)) = 0 := by
      have hm : vecNormSq (apertureVec H (dmaWeightMatrix q) (w 0)) ≤
          totalTransmitPower H (dmaWeightMatrix q) w := by
        rw [totalTransmitPower_def]
        exact Finset.single_le_sum
          (fun (m : Fin 2) _ ↦ vecNormSq_nonneg (apertureVec H (dmaWeightMatrix q) (w m)))
          (Finset.mem_univ (0 : Fin 2))
      linarith [vecNormSq_nonneg (apertureVec H (dmaWeightMatrix q) (w 0))]
    have hzero : apertureVec H (dmaWeightMatrix q) (w 0) = 0 := by
      ext p
      have hp : Complex.normSq (apertureVec H (dmaWeightMatrix q) (w 0) p) = 0 := by
        have hle' : Complex.normSq (apertureVec H (dmaWeightMatrix q) (w 0) p) ≤
            vecNormSq (apertureVec H (dmaWeightMatrix q) (w 0)) := by
          rw [vecNormSq_def]
          exact Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ p)
        linarith [Complex.normSq_nonneg (apertureVec H (dmaWeightMatrix q) (w 0) p)]
      exact Complex.normSq_eq_zero.mp hp
    simp [receivedBeamPower_def, hzero, channelInner_def] at h0
  exact ⟨γ, H, q, w, σ, δ, fun _ ↦ one_ne_zero, fun _ ↦ zero_lt_one, hγ_ne,
    ⟨hsinr, hq⟩, hP_pos⟩

end Papers.arxiv_2505_08356

end
