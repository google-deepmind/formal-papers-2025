module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunpu Tang, Yuanyuan Jia, Qianqian Yang,
   Ruichen Zhang, Jihong Park, and Dusit Niyato, "Enabling Training-Free Semantic Communication
   Systems with Generative Diffusion Models", arXiv:2505.01209 (v3),
   https://arxiv.org/abs/2505.01209v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic

/-!
# SemCom System Model and Diffusion Noise Schedules

This module formalizes Section II-A (System Model of SemCom) and the noise schedule foundations of
Section II-B of Shunpu Tang, Yuanyuan Jia, Qianqian Yang, Ruichen Zhang, Jihong Park, and
Dusit Niyato, *"Enabling Training-Free Semantic Communication Systems with Generative Diffusion
Models"* (`arXiv:2505.01209v3`), covering:

1. **System Model of SemCom (Section II-A)**:
   - RGB source images `RGBImage H W` in $\mathbb{R}^{3 \times H \times W}$, source bandwidth
     `sourceBandwidth H W = 3 * H * W`, and bandwidth compression ratio
     `bandwidthCompressionRatio k H W = k / (3 * H * W)`.
   - Complex channel signals `ChannelSignal k` in $\mathbb{C}^k$, canonical real-to-complex and
     complex-to-real symbol conversions `realToComplexSignal` and `complexToRealSignal` between
     `EuclideanSpace ℝ (Fin (2 * k))` and `Fin k → ℂ`, and exact symbol energy preservation
     `sum_norm_sq_realToComplexSignal`.
   - Semantic encoding Eq. (1) (`semanticEncode`), additive noisy channel transmission Eq. (2)
     (`awgnChannelTransmit`), and semantic decoding Eq. (3) (`semanticDecode`).
2. **Diffusion Noise Schedules (Section II-B)**:
   - Noise schedule predicates `IsNoiseSchedule` ($\alpha_t \in (0, 1)$ for $t \ge 1$) and
     `IsMonotoneNoiseSchedule` ($\alpha_0 > \alpha_1 > \alpha_2 > \cdots$).
   - Cumulative schedule product `alphaBar` ($\bar{\alpha}_T = \prod_{i=1}^T \alpha_i$), partial
     product `alphaProdRange` ($\prod_{i=t_0+1}^{t_0+k} \alpha_i$), strict antitonicity of
     `alphaBar` (`strictAnti_alphaBar`), strict monotonicity of $1 - \bar{\alpha}_T$
     (`strictMono_one_sub_alphaBar`), and ratio product identity
     $\bar{\alpha}_{T_1 + T_2} / \bar{\alpha}_{T_1} = \prod_{i=T_1+1}^{T_1+T_2} \alpha_i$
     (`alphaBar_add_div_alphaBar`).

## Main declarations

- `Papers.arxiv_2505_01209.RGBImage`, `Papers.arxiv_2505_01209.ChannelSignal`,
  `Papers.arxiv_2505_01209.sourceBandwidth`, `Papers.arxiv_2505_01209.bandwidthCompressionRatio`
- `Papers.arxiv_2505_01209.realToComplexSignal`, `Papers.arxiv_2505_01209.complexToRealSignal`,
  `Papers.arxiv_2505_01209.sum_norm_sq_realToComplexSignal`
- `Papers.arxiv_2505_01209.semanticEncode`, `Papers.arxiv_2505_01209.awgnChannelTransmit`,
  `Papers.arxiv_2505_01209.semanticDecode`
- `Papers.arxiv_2505_01209.IsNoiseSchedule`, `Papers.arxiv_2505_01209.IsMonotoneNoiseSchedule`,
  `Papers.arxiv_2505_01209.alphaBar`, `Papers.arxiv_2505_01209.alphaProdRange`,
  `Papers.arxiv_2505_01209.strictAnti_alphaBar`,
  `Papers.arxiv_2505_01209.strictMono_one_sub_alphaBar`,
  `Papers.arxiv_2505_01209.alphaBar_add_div_alphaBar`

## Source correspondence

- Section II-A, Eqs. (1)–(3): `RGBImage`, `ChannelSignal`, `sourceBandwidth`,
  `bandwidthCompressionRatio`, `realToComplexSignal`, `complexToRealSignal`,
  `sum_norm_sq_realToComplexSignal`, `semanticEncode`, `awgnChannelTransmit`, `semanticDecode`.
- Section II-B, noise schedule definitions and monotonicity: `IsNoiseSchedule`,
  `IsMonotoneNoiseSchedule`, `alphaBar`, `alphaProdRange`, `alphaBar_add`,
  `strictAnti_alphaBar`, `strictMono_one_sub_alphaBar`, `alphaBar_add_div_alphaBar`.

## Formalization Notes

None.
-/

@[expose] public section

open WithLp Complex

namespace Papers.arxiv_2505_01209

/-! ### Section II-A: System Model of Semantic Communication -/

section SystemModel

/-- An RGB image of height `H` and width `W`, represented as a tensor in
$\mathbb{R}^{3 \times H \times W}$. -/
abbrev RGBImage (H W : ℕ) : Type :=
  Fin 3 → Fin H → Fin W → ℝ

/-- A `k`-dimensional complex channel signal in $\mathbb{C}^k$. -/
abbrev ChannelSignal (k : ℕ) : Type :=
  Fin k → ℂ

/-- Source bandwidth $N = 3 \times H \times W$ of an RGB image with height `H` and width `W`. -/
def sourceBandwidth (H W : ℕ) : ℕ :=
  3 * H * W

lemma sourceBandwidth_def (H W : ℕ) : sourceBandwidth H W = 3 * H * W := rfl

@[simp]
lemma sourceBandwidth_pos {H W : ℕ} (hH : 0 < H) (hW : 0 < W) :
    0 < sourceBandwidth H W := by
  unfold sourceBandwidth
  positivity

/-- Bandwidth compression ratio $\mathrm{BCR} = k / N$, where $k$ is the number of transmitted
complex channel symbols and $N = 3 \times H \times W$ is the source bandwidth. -/
noncomputable def bandwidthCompressionRatio (k H W : ℕ) : ℝ :=
  (k : ℝ) / (sourceBandwidth H W : ℝ)

lemma bandwidthCompressionRatio_def (k H W : ℕ) :
    bandwidthCompressionRatio k H W = (k : ℝ) / (sourceBandwidth H W : ℝ) := rfl

/-- When the number of channel symbols and image dimensions are positive, the bandwidth
compression ratio is strictly positive. -/
theorem bandwidthCompressionRatio_pos {k H W : ℕ} (hk : 0 < k) (hH : 0 < H) (hW : 0 < W) :
    0 < bandwidthCompressionRatio k H W := by
  rw [bandwidthCompressionRatio_def]
  have hN : 0 < (sourceBandwidth H W : ℝ) := by
    exact_mod_cast sourceBandwidth_pos hH hW
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  exact div_pos hk' hN

/-- In the simulation setting where $N = 3 H W = 96 k$ with $k > 0$, the bandwidth compression
ratio equals $1 / 96$. -/
theorem bandwidthCompressionRatio_eq_one_div_ninety_six {k H W : ℕ} (hk : 0 < k)
    (hN : sourceBandwidth H W = 96 * k) :
    bandwidthCompressionRatio k H W = 1 / 96 := by
  rw [bandwidthCompressionRatio_def, hN]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  field_simp

/-- Canonical conversion from a real latent vector in $\mathbb{R}^{2k}$
(`EuclideanSpace ℝ (Fin (2 * k))`) into $k$ complex channel symbols in $\mathbb{C}^k$ by pairing
the first $k$ real components as real parts and the second $k$ components as imaginary parts. -/
def realToComplexSignal (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k))) : ChannelSignal k :=
  fun i ↦
    ⟨z ⟨i.1, by omega⟩, z ⟨k + i.1, by omega⟩⟩

lemma realToComplexSignal_apply (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k))) (i : Fin k) :
    realToComplexSignal k z i = ⟨z ⟨i.1, by omega⟩, z ⟨k + i.1, by omega⟩⟩ := rfl

/-- Canonical conversion from $k$ complex channel symbols in $\mathbb{C}^k$ back to a real latent
vector in `EuclideanSpace ℝ (Fin (2 * k))`. -/
noncomputable def complexToRealSignal (k : ℕ) (w : ChannelSignal k) :
    EuclideanSpace ℝ (Fin (2 * k)) :=
  toLp 2 fun j : Fin (2 * k) ↦
    if h : j.1 < k then (w ⟨j.1, h⟩).re else (w ⟨j.1 - k, by omega⟩).im

lemma complexToRealSignal_apply (k : ℕ) (w : ChannelSignal k) (j : Fin (2 * k)) :
    complexToRealSignal k w j =
      if h : j.1 < k then (w ⟨j.1, h⟩).re else (w ⟨j.1 - k, by omega⟩).im := rfl

@[simp]
theorem complexToRealSignal_realToComplexSignal (k : ℕ)
    (z : EuclideanSpace ℝ (Fin (2 * k))) :
    complexToRealSignal k (realToComplexSignal k z) = z := by
  apply PiLp.ext
  intro j
  rw [complexToRealSignal_apply]
  split_ifs with h
  · rfl
  · rw [realToComplexSignal_apply]
    apply congrArg z.ofLp
    apply Fin.ext
    dsimp
    omega

@[simp]
theorem realToComplexSignal_complexToRealSignal (k : ℕ) (w : ChannelSignal k) :
    realToComplexSignal k (complexToRealSignal k w) = w := by
  ext i
  have h1 : i.1 < k := i.2
  have h2 : ¬ (k + i.1 < k) := by omega
  have h3 : k + i.1 - k = i.1 := by omega
  apply Complex.ext
  · simp [realToComplexSignal_apply, complexToRealSignal_apply, h1]
  · simp [realToComplexSignal_apply, complexToRealSignal_apply, h2, h3]

/-- The total complex symbol energy $\sum_{i=0}^{k-1} |z_i^{\mathbb{C}}|^2$ equals the Euclidean
squared norm $\|z\|_2^2$ of the underlying $2k$-dimensional real vector, so the average power per
real component is half the average power per complex symbol ($\frac{1}{2k}\|z\|_2^2$). -/
theorem sum_norm_sq_realToComplexSignal (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k))) :
    ∑ i : Fin k, ‖realToComplexSignal k z i‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsplit :
      ∑ j : Fin (2 * k), ‖z j‖ ^ 2 =
        (∑ i : Fin k, z ⟨i.1, by omega⟩ ^ 2) +
          ∑ i : Fin k, z ⟨k + i.1, by omega⟩ ^ 2 := by
    have htwo : 2 * k = k + k := two_mul k
    let e : Fin (k + k) ≃ Fin (2 * k) := finCongr htwo.symm
    rw [← e.sum_comp, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [realToComplexSignal_apply, sq]

/-- Semantic encoding equation (Eq. (1)): $\bm{z} = \mathcal{E}_\theta(\bm{x})$. -/
def semanticEncode {X Z : Type*} (encoder : X → Z) (x : X) : Z :=
  encoder x

@[simp]
lemma semanticEncode_apply {X Z : Type*} (encoder : X → Z) (x : X) :
    semanticEncode encoder x = encoder x := rfl

/-- Additive noisy channel model (Eq. (2)): $\bm{y} = \bm{z} + \bm{n}$. -/
def awgnChannelTransmit {Z : Type*} [Add Z] (z n : Z) : Z :=
  z + n

@[simp]
lemma awgnChannelTransmit_apply {Z : Type*} [Add Z] (z n : Z) :
    awgnChannelTransmit z n = z + n := rfl

/-- Semantic decoding equation (Eq. (3)): $\hat{\bm{x}} = \mathcal{D}_\phi(\bm{y})$. -/
def semanticDecode {Z X : Type*} (decoder : Z → X) (y : Z) : X :=
  decoder y

@[simp]
lemma semanticDecode_apply {Z X : Type*} (decoder : Z → X) (y : Z) :
    semanticDecode decoder y = decoder y := rfl

end SystemModel

/-! ### Section II-B: Diffusion Noise Schedules -/

section NoiseSchedule

/-- A valid diffusion noise schedule satisfies $\alpha_t \in (0, 1)$ for every step $t \ge 1$. -/
def IsNoiseSchedule (α : ℕ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → 0 < α t ∧ α t < 1

@[simp]
lemma isNoiseSchedule_iff (α : ℕ → ℝ) :
    IsNoiseSchedule α ↔ ∀ t, 1 ≤ t → 0 < α t ∧ α t < 1 := Iff.rfl

lemma IsNoiseSchedule.pos {α : ℕ → ℝ} (hα : IsNoiseSchedule α) {t : ℕ} (ht : 1 ≤ t) :
    0 < α t :=
  (hα t ht).1

lemma IsNoiseSchedule.lt_one {α : ℕ → ℝ} (hα : IsNoiseSchedule α) {t : ℕ} (ht : 1 ≤ t) :
    α t < 1 :=
  (hα t ht).2

lemma IsNoiseSchedule.nonneg {α : ℕ → ℝ} (hα : IsNoiseSchedule α) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ α t :=
  (hα.pos ht).le

lemma IsNoiseSchedule.le_one {α : ℕ → ℝ} (hα : IsNoiseSchedule α) {t : ℕ} (ht : 1 ≤ t) :
    α t ≤ 1 :=
  (hα.lt_one ht).le

lemma IsNoiseSchedule.one_sub_pos {α : ℕ → ℝ} (hα : IsNoiseSchedule α) {t : ℕ} (ht : 1 ≤ t) :
    0 < 1 - α t :=
  sub_pos.mpr (hα.lt_one ht)

lemma IsNoiseSchedule.one_sub_nonneg {α : ℕ → ℝ} (hα : IsNoiseSchedule α) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ 1 - α t :=
  (hα.one_sub_pos ht).le

/-- A strictly decreasing diffusion noise schedule satisfying $\alpha_t \in (0, 1)$ for $t \ge 1$
and $\alpha_0 > \alpha_1 > \alpha_2 > \cdots$. -/
def IsMonotoneNoiseSchedule (α : ℕ → ℝ) : Prop :=
  IsNoiseSchedule α ∧ StrictAnti α

@[simp]
lemma isMonotoneNoiseSchedule_iff (α : ℕ → ℝ) :
    IsMonotoneNoiseSchedule α ↔ IsNoiseSchedule α ∧ StrictAnti α := Iff.rfl

/-- Cumulative noise schedule product $\bar{\alpha}_T = \prod_{i=1}^T \alpha_i$. -/
def alphaBar (α : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 T, α i

lemma alphaBar_def (α : ℕ → ℝ) (T : ℕ) :
    alphaBar α T = ∏ i ∈ Finset.Icc 1 T, α i := rfl

@[simp]
lemma alphaBar_zero (α : ℕ → ℝ) : alphaBar α 0 = 1 := by
  simp [alphaBar]

@[simp]
lemma alphaBar_succ (α : ℕ → ℝ) (T : ℕ) :
    alphaBar α (T + 1) = alphaBar α T * α (T + 1) := by
  rw [alphaBar, alphaBar, Finset.prod_Icc_succ_top (by omega)]

lemma alphaBar_one (α : ℕ → ℝ) : alphaBar α 1 = α 1 := by
  rw [alphaBar_succ, alphaBar_zero, one_mul]

/-- Partial noise schedule product $\prod_{i = t_0 + 1}^{t_0 + k} \alpha_i$ over $k$ steps starting
after step $t_0$. -/
def alphaProdRange (α : ℕ → ℝ) (t₀ k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (t₀ + 1) (t₀ + k), α i

lemma alphaProdRange_def (α : ℕ → ℝ) (t₀ k : ℕ) :
    alphaProdRange α t₀ k = ∏ i ∈ Finset.Icc (t₀ + 1) (t₀ + k), α i := rfl

@[simp]
lemma alphaProdRange_zero (α : ℕ → ℝ) (t₀ : ℕ) :
    alphaProdRange α t₀ 0 = 1 := by
  rw [alphaProdRange, Finset.Icc_eq_empty (by omega), Finset.prod_empty]

@[simp]
lemma alphaProdRange_succ (α : ℕ → ℝ) (t₀ k : ℕ) :
    alphaProdRange α t₀ (k + 1) = alphaProdRange α t₀ k * α (t₀ + k + 1) := by
  rw [alphaProdRange, alphaProdRange, ← add_assoc, Finset.prod_Icc_succ_top (by omega)]

@[simp]
lemma alphaProdRange_zero_left (α : ℕ → ℝ) (k : ℕ) :
    alphaProdRange α 0 k = alphaBar α k := by
  simp [alphaProdRange, alphaBar]

/-- Multiplicative decomposition of the cumulative product across a two-stage split
$T_F = T_{F,1} + T_{F,2}$: $\bar{\alpha}_{T_{F,1} + T_{F,2}} = \bar{\alpha}_{T_{F,1}} \cdot
\prod_{i = T_{F,1} + 1}^{T_{F,1} + T_{F,2}} \alpha_i$. -/
theorem alphaBar_add (α : ℕ → ℝ) (T₁ T₂ : ℕ) :
    alphaBar α (T₁ + T₂) = alphaBar α T₁ * alphaProdRange α T₁ T₂ := by
  induction T₂ with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, alphaBar_succ, ih, alphaProdRange_succ, mul_assoc]

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the cumulative product $\bar{\alpha}_T$ is
strictly positive for every $T \in \mathbb{N}$. -/
theorem alphaBar_pos {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T : ℕ) :
    0 < alphaBar α T := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [alphaBar_succ]
    exact mul_pos ih (hα.pos (by omega))

theorem alphaBar_ne_zero {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T : ℕ) :
    alphaBar α T ≠ 0 :=
  (alphaBar_pos hα T).ne'

theorem alphaBar_nonneg {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T : ℕ) :
    0 ≤ alphaBar α T :=
  (alphaBar_pos hα T).le

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the partial product
$\prod_{i = t_0 + 1}^{t_0 + k} \alpha_i$ is strictly positive. -/
theorem alphaProdRange_pos {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (t₀ k : ℕ) :
    0 < alphaProdRange α t₀ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [alphaProdRange_succ]
    exact mul_pos ih (hα.pos (by omega))

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the partial product over $k$ steps
satisfies $\prod_{i = t_0 + 1}^{t_0 + k} \alpha_i \le 1$. -/
theorem alphaProdRange_le_one {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (t₀ k : ℕ) :
    alphaProdRange α t₀ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [alphaProdRange_succ]
    calc
      alphaProdRange α t₀ n * α (t₀ + n + 1) ≤ 1 * 1 :=
        mul_le_mul ih (hα.le_one (by omega)) (hα.nonneg (by omega)) zero_le_one
      _ = 1 := one_mul 1

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the partial product over $k \ge 1$ steps
satisfies $\prod_{i = t_0 + 1}^{t_0 + k} \alpha_i < 1$. -/
theorem alphaProdRange_lt_one {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (t₀ : ℕ) {k : ℕ}
    (hk : 0 < k) :
    alphaProdRange α t₀ k < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [alphaProdRange_succ]
  calc
    alphaProdRange α t₀ m * α (t₀ + m + 1) ≤ 1 * α (t₀ + m + 1) :=
      mul_le_mul_of_nonneg_right (alphaProdRange_le_one hα t₀ m) (hα.nonneg (by omega))
    _ = α (t₀ + m + 1) := one_mul _
    _ < 1 := hα.lt_one (by omega)

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, $\bar{\alpha}_T \le 1$ for all $T$. -/
theorem alphaBar_le_one {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T : ℕ) :
    alphaBar α T ≤ 1 := by
  rw [← alphaProdRange_zero_left]
  exact alphaProdRange_le_one hα 0 T

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, $\bar{\alpha}_T < 1$ for all $T \ge 1$. -/
theorem alphaBar_lt_one {α : ℕ → ℝ} (hα : IsNoiseSchedule α) {T : ℕ} (hT : 1 ≤ T) :
    alphaBar α T < 1 := by
  rw [← alphaProdRange_zero_left]
  exact alphaProdRange_lt_one hα 0 hT

theorem one_sub_alphaBar_nonneg {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T : ℕ) :
    0 ≤ 1 - alphaBar α T :=
  sub_nonneg.mpr (alphaBar_le_one hα T)

theorem one_sub_alphaBar_pos {α : ℕ → ℝ} (hα : IsNoiseSchedule α) {T : ℕ} (hT : 1 ≤ T) :
    0 < 1 - alphaBar α T :=
  sub_pos.mpr (alphaBar_lt_one hα hT)

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the cumulative product $\bar{\alpha}_T$
strictly decreases as $T$ increases (Section II-B, line 152). -/
theorem strictAnti_alphaBar {α : ℕ → ℝ} (hα : IsNoiseSchedule α) :
    StrictAnti (alphaBar α) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [alphaBar_succ]
  exact mul_lt_of_lt_one_right (alphaBar_pos hα n) (hα.lt_one (by omega))

/-- Under a valid noise schedule $\alpha_t \in (0, 1)$, the ideal forward noise variance
$1 - \bar{\alpha}_T$ strictly increases as $T$ increases. -/
theorem strictMono_one_sub_alphaBar {α : ℕ → ℝ} (hα : IsNoiseSchedule α) :
    StrictMono (fun T ↦ 1 - alphaBar α T) :=
  fun _ _ h ↦ sub_lt_sub_left (strictAnti_alphaBar hα h) 1

/-- Ratio identity $\bar{\alpha}_{T_1 + T_2} / \bar{\alpha}_{T_1} =
\prod_{i = T_1 + 1}^{T_1 + T_2} \alpha_i$ used in Proposition 1 (Eq. (12b), line 295). -/
theorem alphaBar_add_div_alphaBar {α : ℕ → ℝ} (hα : IsNoiseSchedule α) (T₁ T₂ : ℕ) :
    alphaBar α (T₁ + T₂) / alphaBar α T₁ = alphaProdRange α T₁ T₂ := by
  rw [alphaBar_add, mul_div_cancel_left₀ _ (alphaBar_ne_zero hα T₁)]

end NoiseSchedule

end Papers.arxiv_2505_01209
