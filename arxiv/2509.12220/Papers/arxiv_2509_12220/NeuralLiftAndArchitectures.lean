module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import Papers.arxiv_2509_12220.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Neural Lift Realization, Spectral Convolution, and Subpixel Shuffling Regularity

Formalizes the feedforward neural lift operator `annLift` and its global $\ell_1$ Lipschitz
bounds (for both ReLU and GELU activations), multi-channel 2D spectral mode-mixing
(`spectralConvLayer`), physical-space 2D DFT spectral convolution blocks (`spectralConvSpatial2D`,
`spectralBlock2D`), EDSR residual scaling (`edsrResidualStep`), and metric isometry of 2D
subpixel shuffling (`pixelShuffle2D`) on `AvgL1Grid` for `arXiv:2509.12220` (`2026-03-13` revision)
under standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section II (`main.tex:340--380`), Section III
  (`main.tex:476--505`), Section VI.A (`main.tex:1293--1300`, `(A2)`), and Appendix B
  (`main.tex:2883--2900`).
-/

public section

namespace Papers.arxiv_2509_12220

open scoped BigOperators Matrix NNReal

/-! ### Neural Lift Realization and Global Lipschitz Regularity on `AvgL1Grid` -/

/-- Realization of a feedforward neural network `Φ : NeuralNetwork.ANN` with scalar activation
`a : ℝ → ℝ` as a coarse-to-fine super-resolution lift `AvgL1Grid N_c → AvgL1Grid N_f`. -/
@[expose] def annLift {N_c N_f : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = N_c)
    (hout : Φ.outDim = N_f) (a : ℝ → ℝ) (w : AvgL1Grid N_c) : AvgL1Grid N_f :=
  AvgL1Grid.ofFn (Φ.realizeAt a hin hout w.toFn)

/-- Unfolded definition of `annLift`. -/
theorem annLift_def {N_c N_f : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = N_c)
    (hout : Φ.outDim = N_f) (a : ℝ → ℝ) (w : AvgL1Grid N_c) :
    annLift Φ hin hout a w = AvgL1Grid.ofFn (Φ.realizeAt a hin hout w.toFn) := rfl

/-- Coordinate evaluation of `annLift` delegates to `NeuralNetwork.ANN.realizeAt`. -/
@[simp] theorem annLift_apply {N_c N_f : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = N_c)
    (hout : Φ.outDim = N_f) (a : ℝ → ℝ) (w : AvgL1Grid N_c) (i : Fin N_f) :
    annLift Φ hin hout a w i = Φ.realizeAt a hin hout w.toFn i := rfl

/-- The rectified linear unit activation $\mathrm{ReLU}(x) = \max(0, x)$ is $1$-Lipschitz on
`ℝ`. -/
theorem lipschitzWith_relu : LipschitzWith 1 (fun x : ℝ ↦ max 0 x) := by
  refine LipschitzWith.of_le_add fun x y ↦ max_le (add_nonneg (le_max_left 0 y) dist_nonneg) ?_
  calc
    x = y + (x - y) := (add_sub_cancel y x).symm
    _ ≤ max 0 y + dist x y :=
      add_le_add (le_max_right 0 y) ((le_abs_self (x - y)).trans_eq (Real.dist_eq x y).symm)

/-- Entrywise absolute weight sum bounding the unnormalized $\ell_1$ Lipschitz constant of an
affine layer `L : NeuralNetwork.AffineLayer m n`. -/
@[expose] noncomputable def affineLayerL1Const {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
  : ℝ≥0 :=
  ⟨∑ i : Fin n, ∑ j : Fin m, |L.weight i j|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩

private theorem sum_abs_affineLayer_eval_sub_le {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x y : Fin m → ℝ) :
    ∑ i : Fin n, |L.eval x i - L.eval y i| ≤
      (affineLayerL1Const L : ℝ) * ∑ j : Fin m, |x j - y j| := by
  have hcoord : ∀ i : Fin n, L.eval x i - L.eval y i =
      ∑ j : Fin m, L.weight i j * (x j - y j) := fun i ↦ by
    simp only [NeuralNetwork.AffineLayer.eval_apply, add_sub_add_right_eq_sub, Matrix.mulVec,
      dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  calc ∑ i : Fin n, |L.eval x i - L.eval y i|
      = ∑ i : Fin n, |∑ j : Fin m, L.weight i j * (x j - y j)| :=
        Finset.sum_congr rfl fun i _ ↦ congrArg abs (hcoord i)
    _ ≤ ∑ i : Fin n, ∑ j : Fin m, |L.weight i j| * |x j - y j| :=
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ abs_mul (L.weight i j) (x j - y j))
    _ = ∑ j : Fin m, (∑ i : Fin n, |L.weight i j|) * |x j - y j| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin m, (affineLayerL1Const L : ℝ) * |x j - y j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (L.weight i k)) (Finset.mem_univ j))
          (abs_nonneg _)
    _ = (affineLayerL1Const L : ℝ) * ∑ j : Fin m, |x j - y j| := (Finset.mul_sum _ _ _).symm

/-- Every `NeuralNetwork.AffineLayer.eval` is globally Lipschitz on `PiLp 1`. -/
theorem lipschitzWith_affineLayer_piLp1 {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    LipschitzWith (affineLayerL1Const L)
      (fun x : PiLp 1 (fun _ : Fin m ↦ ℝ) ↦ WithLp.toLp 1 (L.eval x.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  exact sum_abs_affineLayer_eval_sub_le L x.ofLp y.ofLp

/-- Every `NeuralNetwork.AffineLayer.eval` is globally Lipschitz from `AvgL1Grid m` to
`AvgL1Grid n` when `0 < m` and `0 < n`. -/
theorem lipschitzWith_affineLayer_avgL1 {m n : ℕ} [Fact (0 < m)] [Fact (0 < n)]
    (L : NeuralNetwork.AffineLayer m n) :
    LipschitzWith
      (⟨(m : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)⟩ *
        affineLayerL1Const L)
      (fun w : AvgL1Grid m ↦ AvgL1Grid.ofFn (L.eval w.toFn)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr Fact.out
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Fact.out
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [AvgL1Grid.dist_eq, AvgL1Grid.dist_eq]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, |L.eval u.toFn i - L.eval v.toFn i|
      ≤ (n : ℝ)⁻¹ * ((affineLayerL1Const L : ℝ) * ∑ j : Fin m, |u j - v j|) :=
        mul_le_mul_of_nonneg_left (sum_abs_affineLayer_eval_sub_le L u.toFn v.toFn)
          (inv_nonneg.mpr hn.le)
    _ = ((m : ℝ) / (n : ℝ) * (affineLayerL1Const L : ℝ)) *
          ((m : ℝ)⁻¹ * ∑ j : Fin m, |u j - v j|) := by field_simp

private theorem sum_abs_multidimAct_sub_le {a : ℝ → ℝ} {K_a : ℝ≥0} (ha : LipschitzWith K_a a)
    {d : ℕ} (x y : Fin d → ℝ) :
    ∑ i : Fin d, |NeuralNetwork.multidimAct a x i - NeuralNetwork.multidimAct a y i| ≤
      (K_a : ℝ) * ∑ i : Fin d, |x i - y i| := by
  calc ∑ i : Fin d, |NeuralNetwork.multidimAct a x i - NeuralNetwork.multidimAct a y i|
      = ∑ i : Fin d, dist (a (x i)) (a (y i)) :=
        Finset.sum_congr rfl fun i _ ↦ (Real.dist_eq _ _).symm
    _ ≤ ∑ i : Fin d, (K_a : ℝ) * dist (x i) (y i) :=
        Finset.sum_le_sum fun i _ ↦ ha.dist_le_mul (x i) (y i)
    _ = (K_a : ℝ) * ∑ i : Fin d, |x i - y i| := by rw [← Finset.mul_sum]; rfl

/-- Coordinatewise application `NeuralNetwork.multidimAct a` is `K_a`-Lipschitz on `PiLp 1`. -/
theorem lipschitzWith_multidimAct_piLp1 {a : ℝ → ℝ} {K_a : ℝ≥0} (ha : LipschitzWith K_a a)
    (d : ℕ) :
    LipschitzWith K_a
      (fun x : PiLp 1 (fun _ : Fin d ↦ ℝ) ↦
        WithLp.toLp 1 (NeuralNetwork.multidimAct a x.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  exact sum_abs_multidimAct_sub_le ha x.ofLp y.ofLp

/-- Coordinatewise application `NeuralNetwork.multidimAct a` is `K_a`-Lipschitz on `AvgL1Grid d`. -/
theorem lipschitzWith_multidimAct_avgL1 {a : ℝ → ℝ} {K_a : ℝ≥0} (ha : LipschitzWith K_a a)
    (d : ℕ) [Fact (0 < d)] :
    LipschitzWith K_a
      (fun w : AvgL1Grid d ↦ AvgL1Grid.ofFn (NeuralNetwork.multidimAct a w.toFn)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [AvgL1Grid.dist_eq, AvgL1Grid.dist_eq]
  calc (d : ℝ)⁻¹ * ∑ i : Fin d,
          |NeuralNetwork.multidimAct a u.toFn i - NeuralNetwork.multidimAct a v.toFn i|
      ≤ (d : ℝ)⁻¹ * ((K_a : ℝ) * ∑ i : Fin d, |u i - v i|) :=
        mul_le_mul_of_nonneg_left (sum_abs_multidimAct_sub_le ha u.toFn v.toFn)
          (inv_nonneg.mpr (Nat.cast_nonneg d))
    _ = (K_a : ℝ) * ((d : ℝ)⁻¹ * ∑ i : Fin d, |u i - v i|) := by ring

/-- Recursive unnormalized $\ell_1$ Lipschitz constant of an `ANNChain`. -/
@[expose] noncomputable def annChainL1Const :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → ℝ≥0 → ℝ≥0
  | _, _, .single L, _ => affineLayerL1Const L
  | _, _, .cons head tail, K_a => annChainL1Const tail K_a * K_a * affineLayerL1Const head

/-- Every `NeuralNetwork.ANNChain.realize` is globally Lipschitz on `PiLp 1`. -/
theorem lipschitzWith_annChain_piLp1 {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {a : ℝ → ℝ} {K_a : ℝ≥0} (ha : LipschitzWith K_a a) :
    LipschitzWith (annChainL1Const c K_a)
      (fun x : PiLp 1 (fun _ : Fin m ↦ ℝ) ↦ WithLp.toLp 1 (c.realize a x.ofLp)) := by
  induction c with
  | single L => exact lipschitzWith_affineLayer_piLp1 L
  | cons head tail ih =>
    simpa only [annChainL1Const, mul_assoc, Function.comp_def,
      NeuralNetwork.ANNChain.realize_cons] using
      ih.comp ((lipschitzWith_multidimAct_piLp1 ha _).comp (lipschitzWith_affineLayer_piLp1 head))

/-- Every `NeuralNetwork.ANNChain.realize` is Lipschitz from `AvgL1Grid m` to `AvgL1Grid n`. -/
theorem lipschitzWith_annChain_avgL1 {m n : ℕ} [Fact (0 < m)] [Fact (0 < n)]
    (c : NeuralNetwork.ANNChain m n) {a : ℝ → ℝ} {K_a : ℝ≥0} (ha : LipschitzWith K_a a) :
    LipschitzWith
      (⟨(m : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)⟩ *
        annChainL1Const c K_a)
      (fun w : AvgL1Grid m ↦ AvgL1Grid.ofFn (c.realize a w.toFn)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr Fact.out
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Fact.out
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hpi :=
    (lipschitzWith_annChain_piLp1 c ha).dist_le_mul (WithLp.toLp 1 u.toFn) (WithLp.toLp 1 v.toFn)
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1] at hpi
  rw [AvgL1Grid.dist_eq, AvgL1Grid.dist_eq]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, |c.realize a u.toFn i - c.realize a v.toFn i|
      ≤ (n : ℝ)⁻¹ * ((annChainL1Const c K_a : ℝ) * ∑ j : Fin m, |u j - v j|) :=
        mul_le_mul_of_nonneg_left hpi (inv_nonneg.mpr hn.le)
    _ = ((m : ℝ) / (n : ℝ) * (annChainL1Const c K_a : ℝ)) *
          ((m : ℝ)⁻¹ * ∑ j : Fin m, |u j - v j|) := by field_simp

/-- Global Lipschitz constant of `annLift` from `AvgL1Grid N_c` to `AvgL1Grid N_f`. -/
@[expose] noncomputable def annLiftLipConst (N_c N_f : ℕ) (Φ : NeuralNetwork.ANN) (K_a : ℝ≥0)
  : ℝ≥0 :=
  ⟨(N_c : ℝ) / (N_f : ℝ), div_nonneg (Nat.cast_nonneg N_c) (Nat.cast_nonneg N_f)⟩ *
    annChainL1Const Φ.chain K_a

/-- Global Lipschitz continuity of `annLift Φ hin hout a` on `AvgL1Grid`. -/
theorem lipschitzWith_annLift {N_c N_f : ℕ} [Fact (0 < N_c)] [Fact (0 < N_f)]
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = N_c) (hout : Φ.outDim = N_f)
    {a : ℝ → ℝ} {K_a : ℝ≥0} (ha : LipschitzWith K_a a) :
    LipschitzWith (annLiftLipConst N_c N_f Φ K_a) (annLift Φ hin hout a) := by
  rcases Φ with ⟨m, n, c⟩; subst hin; subst hout
  exact lipschitzWith_annChain_avgL1 c ha

/-- Every ReLU feedforward neural lift `annLift Φ hin hout (max 0 ·)` is globally Lipschitz
from `AvgL1Grid N_c` to `AvgL1Grid N_f`. -/
theorem lipschitzWith_annLift_relu {N_c N_f : ℕ} [Fact (0 < N_c)] [Fact (0 < N_f)]
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = N_c) (hout : Φ.outDim = N_f) :
    LipschitzWith (annLiftLipConst N_c N_f Φ 1)
      (annLift Φ hin hout (fun x : ℝ ↦ max 0 x)) :=
  lipschitzWith_annLift Φ hin hout lipschitzWith_relu

/-! ### Architectural Regularity Building Blocks: Spectral Mixing and PixelShuffle -/

/-- Multi-channel spectral mode-mixing operator retaining modes where `keep k = true`, applying
complex channel weights `W i o k`, and zeroing out unretained modes. -/
@[expose] noncomputable def spectralConvLayer {ι : Type*} {C_in C_out : ℕ}
    (keep : ι → Bool) (W : Fin C_in → Fin C_out → ι → ℂ)
    (x_hat : Fin C_in → ι → ℂ) (o : Fin C_out) (k : ι) : ℂ :=
  if keep k then ∑ i : Fin C_in, x_hat i k * W i o k else 0

/-- Unapplied function-level form of `spectralConvLayer`. -/
theorem spectralConvLayer_def {ι : Type*} {C_in C_out : ℕ}
    (keep : ι → Bool) (W : Fin C_in → Fin C_out → ι → ℂ) :
    spectralConvLayer keep W =
      fun x_hat o k ↦ if keep k then ∑ i : Fin C_in, x_hat i k * W i o k else 0 := by rfl

/-- Modewise evaluation of `spectralConvLayer`. -/
@[simp, grind =]
theorem spectralConvLayer_apply {ι : Type*} {C_in C_out : ℕ}
    (keep : ι → Bool) (W : Fin C_in → Fin C_out → ι → ℂ)
    (x_hat : Fin C_in → ι → ℂ) (o : Fin C_out) (k : ι) :
    spectralConvLayer keep W x_hat o k =
      if keep k then ∑ i : Fin C_in, x_hat i k * W i o k else 0 := by rfl

/-- On retained Fourier modes (`keep k = true`), `spectralConvLayer` applies linear mixing. -/
theorem spectralConvLayer_of_keep {ι : Type*} {C_in C_out : ℕ}
    (keep : ι → Bool) (W : Fin C_in → Fin C_out → ι → ℂ)
    (x_hat : Fin C_in → ι → ℂ) (o : Fin C_out) {k : ι} (hk : keep k = true) :
    spectralConvLayer keep W x_hat o k = ∑ i : Fin C_in, x_hat i k * W i o k := by
  rw [spectralConvLayer_apply, hk]; rfl

/-- Outside retained Fourier modes (`keep k = false`), `spectralConvLayer` zeroes the mode. -/
theorem spectralConvLayer_of_not_keep {ι : Type*} {C_in C_out : ℕ}
    (keep : ι → Bool) (W : Fin C_in → Fin C_out → ι → ℂ)
    (x_hat : Fin C_in → ι → ℂ) (o : Fin C_out) {k : ι} (hk : keep k = false) :
    spectralConvLayer keep W x_hat o k = 0 := by
  rw [spectralConvLayer_apply, hk]; rfl

/-- Complex-linear map packaging `spectralConvLayer keep W`. -/
@[expose] noncomputable def spectralConvLayerLM {ι : Type*} {C_in C_out : ℕ}
    (keep : ι → Bool) (W : Fin C_in → Fin C_out → ι → ℂ) :
    (Fin C_in → ι → ℂ) →ₗ[ℂ] (Fin C_out → ι → ℂ) where
  toFun := spectralConvLayer keep W
  map_add' x y := by
    ext o k; simp only [Pi.add_apply, spectralConvLayer_apply]
    split_ifs <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext o k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, spectralConvLayer_apply]
    split_ifs <;> simp [Finset.mul_sum, mul_assoc]

/-- Explicit Lipschitz constant bound for `spectralConvLayer` on a finite mode set `ι`. -/
@[expose] noncomputable def spectralConvLipConst {ι : Type*} [Fintype ι] {C_in C_out : ℕ}
    (keep : ι → Bool) (W : Fin C_in → Fin C_out → ι → ℂ) : ℝ≥0 :=
  ∑ i : Fin C_in, ∑ o : Fin C_out, ∑ k : ι, if keep k then ‖W i o k‖₊ else 0

/-- Global Lipschitz continuity of `spectralConvLayer keep W` on finite mode grids. -/
theorem lipschitzWith_spectralConvLayer {ι : Type*} [Fintype ι] {C_in C_out : ℕ}
    (keep : ι → Bool) (W : Fin C_in → Fin C_out → ι → ℂ) :
    LipschitzWith (spectralConvLipConst keep W) (spectralConvLayer keep W) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun o ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  simp only [Pi.sub_apply, spectralConvLayer_apply]
  split_ifs with hk
  · have hsum : ∑ i : Fin C_in, x i k * W i o k - ∑ i : Fin C_in, y i k * W i o k =
        ∑ i : Fin C_in, (x i k - y i k) * W i o k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_mul (x i k) (y i k) (W i o k)).symm
    have hWle : ∑ i : Fin C_in, ‖W i o k‖ ≤ (spectralConvLipConst keep W : ℝ) := by
      rw [spectralConvLipConst, NNReal.coe_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ‖W i o k‖ ≤ ((∑ k' : ι, if keep k' then ‖W i o k'‖₊ else 0 : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sum]; simpa [hk] using Finset.single_le_sum
          (f := fun k' : ι ↦ ((if keep k' then ‖W i o k'‖₊ else 0 : ℝ≥0) : ℝ))
          (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ k)
      have h2 := Finset.single_le_sum
        (f := fun o' : Fin C_out ↦ ((∑ k' : ι, if keep k' then ‖W i o' k'‖₊ else 0 : ℝ≥0) : ℝ))
        (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ o)
      rw [NNReal.coe_sum]; exact h1.trans h2
    calc ‖∑ i : Fin C_in, x i k * W i o k - ∑ i : Fin C_in, y i k * W i o k‖
        = ‖∑ i : Fin C_in, (x i k - y i k) * W i o k‖ := congrArg norm hsum
      _ ≤ ∑ i : Fin C_in, ‖x i k - y i k‖ * ‖W i o k‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul _ _)
      _ ≤ ∑ i : Fin C_in, ‖x - y‖ * ‖W i o k‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            ((norm_le_pi_norm ((x - y) i) k).trans (norm_le_pi_norm (x - y) i)) (norm_nonneg _)
      _ = (∑ i : Fin C_in, ‖W i o k‖) * ‖x - y‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ (spectralConvLipConst keep W : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hWle (norm_nonneg _)
  · rw [sub_self, norm_zero]; positivity

/-- Coordinate bijection underlying 2D subpixel periodic shuffling (`PixelShuffle(s)`). -/
@[expose] def pixelShuffleIdxEquiv (s C H_c W_c : ℕ) :
    (Fin C × Fin (s * H_c) × Fin (s * W_c)) ≃ (Fin (s * s * C) × Fin H_c × Fin W_c) :=
  let eH : Fin (s * H_c) ≃ Fin H_c × Fin s :=
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm H_c s))).symm
  let eW : Fin (s * W_c) ≃ Fin W_c × Fin s :=
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm W_c s))).symm
  let shuffleProd :
      (Fin C × (Fin H_c × Fin s) × (Fin W_c × Fin s)) ≃
        (((Fin s × Fin s) × Fin C) × Fin H_c × Fin W_c) :=
    { toFun := fun p ↦ (((p.2.1.2, p.2.2.2), p.1), p.2.1.1, p.2.2.1)
      invFun := fun q ↦ (q.1.2, (q.2.1, q.1.1.1), (q.2.2, q.1.1.2))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  (Equiv.prodCongr (Equiv.refl (Fin C)) (Equiv.prodCongr eH eW)).trans <|
    shuffleProd.trans <| Equiv.prodCongr
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin C))).trans finProdFinEquiv)
      (Equiv.refl (Fin H_c × Fin W_c))

/-- Two-dimensional subpixel periodic shuffling operator reshaping an `(s^2 C)`-channel coarse
$H_c \times W_c$ tensor into a `C`-channel fine $(s H_c) \times (s W_c)$ tensor. -/
@[expose] def pixelShuffle2D {s C H_c W_c : ℕ}
    (X : Fin (s * s * C) → Matrix (Fin H_c) (Fin W_c) ℝ)
    (c : Fin C) : Matrix (Fin (s * H_c)) (Fin (s * W_c)) ℝ :=
  Matrix.of fun r q ↦
    let idx := pixelShuffleIdxEquiv s C H_c W_c (c, r, q)
    X idx.1 idx.2.1 idx.2.2

/-- Unapplied definition of `pixelShuffle2D`. -/
theorem pixelShuffle2D_def {s C H_c W_c : ℕ}
    (X : Fin (s * s * C) → Matrix (Fin H_c) (Fin W_c) ℝ) :
    pixelShuffle2D X = fun c ↦ Matrix.of fun r q ↦
      let idx := pixelShuffleIdxEquiv s C H_c W_c (c, r, q)
      X idx.1 idx.2.1 idx.2.2 := rfl

/-- Entrywise evaluation of `pixelShuffle2D`. -/
@[simp] theorem pixelShuffle2D_apply {s C H_c W_c : ℕ}
    (X : Fin (s * s * C) → Matrix (Fin H_c) (Fin W_c) ℝ)
    (c : Fin C) (r : Fin (s * H_c)) (q : Fin (s * W_c)) :
    pixelShuffle2D X c r q =
      X (pixelShuffleIdxEquiv s C H_c W_c (c, r, q)).1
        (pixelShuffleIdxEquiv s C H_c W_c (c, r, q)).2.1
        (pixelShuffleIdxEquiv s C H_c W_c (c, r, q)).2.2 := rfl

/-- Linear equivalence induced by `pixelShuffle2D`. -/
@[expose] def pixelShuffle2DLEquiv (s C H_c W_c : ℕ) :
    (Fin (s * s * C) → Matrix (Fin H_c) (Fin W_c) ℝ) ≃ₗ[ℝ]
      (Fin C → Matrix (Fin (s * H_c)) (Fin (s * W_c)) ℝ) where
  toFun := pixelShuffle2D
  invFun Y c' := Matrix.of fun i j ↦
    let idx := (pixelShuffleIdxEquiv s C H_c W_c).symm (c', i, j); Y idx.1 idx.2.1 idx.2.2
  map_add' _ _ := by ext c r q; simp [pixelShuffle2D_apply]
  map_smul' _ _ := by ext c r q; simp [pixelShuffle2D_apply]
  left_inv X := by ext c' i j; simp [pixelShuffle2D_apply]
  right_inv Y := by ext c r q; simp [pixelShuffle2D_apply]

/-- Flatten a `C`-channel $H \times W$ spatial field into `AvgL1Grid (C * (H * W))`. -/
@[expose] def ofChannelMatrices {C H W : ℕ} (X : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    AvgL1Grid (C * (H * W)) :=
  AvgL1Grid.ofFn fun k ↦
    AvgL1Grid.ofMatrix (X (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

/-- Unapplied definition of `ofChannelMatrices`. -/
theorem ofChannelMatrices_def {C H W : ℕ} :
    ofChannelMatrices (C := C) (H := H) (W := W) = fun X ↦ AvgL1Grid.ofFn fun k ↦
      AvgL1Grid.ofMatrix (X (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 := rfl

/-- Coordinate evaluation of `ofChannelMatrices`. -/
@[simp, grind =]
theorem ofChannelMatrices_apply {C H W : ℕ} (X : Fin C → Matrix (Fin H) (Fin W) ℝ)
    (k : Fin (C * (H * W))) :
    ofChannelMatrices X k =
      AvgL1Grid.ofMatrix (X (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 := rfl

/-- Averaged $\ell_1$ norm of a flattened `C`-channel $H \times W$ spatial field. -/
theorem norm_ofChannelMatrices {C H W : ℕ} [Fact (0 < C)] [Fact (0 < H)] [Fact (0 < W)]
    (X : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    ‖ofChannelMatrices X‖ =
      ((C : ℝ) * ((H : ℝ) * (W : ℝ)))⁻¹ * ∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, |X c i j| := by
  rw [AvgL1Grid.norm_def, Nat.cast_mul, Nat.cast_mul]; congr 1
  rw [← finProdFinEquiv.sum_comp (fun k ↦ |ofChannelMatrices X k|), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [ofChannelMatrices_apply, Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp (fun m ↦ |AvgL1Grid.ofMatrix (X c) m|), Fintype.sum_prod_type]
  simp only [AvgL1Grid.ofMatrix_finProdFinEquiv]

/-- `pixelShuffle2D` preserves the averaged $\ell_1$ norm across all positive dimensions. -/
theorem norm_ofChannelMatrices_pixelShuffle2D {s C H_c W_c : ℕ}
    [Fact (0 < s)] [Fact (0 < C)] [Fact (0 < H_c)] [Fact (0 < W_c)]
    (X : Fin (s * s * C) → Matrix (Fin H_c) (Fin W_c) ℝ) :
    ‖ofChannelMatrices (pixelShuffle2D X)‖ = ‖ofChannelMatrices X‖ := by
  let _ : Fact (0 < s * s) := ⟨Nat.mul_pos Fact.out Fact.out⟩
  rw [norm_ofChannelMatrices, norm_ofChannelMatrices, show
    ((C : ℝ) * (((s * H_c : ℕ) : ℝ) * ((s * W_c : ℕ) : ℝ)))⁻¹ =
      (((s * s * C : ℕ) : ℝ) * ((H_c : ℝ) * (W_c : ℝ)))⁻¹ by push_cast; ring]; congr 1
  simp only [← Fintype.sum_prod_type']
  simpa only [pixelShuffle2D_apply] using (pixelShuffleIdxEquiv s C H_c W_c).sum_comp
    (fun p : Fin (s * s * C) × Fin H_c × Fin W_c ↦ |X p.1 p.2.1 p.2.2|)

/-- Realized on `AvgL1Grid`, `pixelShuffle2D` is an exact metric isometry. -/
theorem isometry_pixelShuffle2D_avgL1 {s C H_c W_c : ℕ}
    [Fact (0 < s)] [Fact (0 < C)] [Fact (0 < H_c)] [Fact (0 < W_c)] :
    let _ : Fact (0 < s * s) := ⟨Nat.mul_pos Fact.out Fact.out⟩
    Isometry (fun u : AvgL1Grid ((s * s * C) * (H_c * W_c)) ↦
      ofChannelMatrices (pixelShuffle2D (fun c' ↦ Matrix.of fun i j ↦
        u (finProdFinEquiv (c', finProdFinEquiv (i, j)))))) := by
  let _ : Fact (0 < s * s) := ⟨Nat.mul_pos Fact.out Fact.out⟩
  let unpack : AvgL1Grid ((s * s * C) * (H_c * W_c)) →
      (Fin (s * s * C) → Matrix (Fin H_c) (Fin W_c) ℝ) :=
    fun u c' ↦ Matrix.of fun i j ↦ u (finProdFinEquiv (c', finProdFinEquiv (i, j)))
  have hunpack_sub : ∀ u v, ofChannelMatrices (pixelShuffle2D (unpack u)) -
      ofChannelMatrices (pixelShuffle2D (unpack v)) =
        ofChannelMatrices (pixelShuffle2D (unpack (u - v))) := fun u v ↦ by
    ext k; simp [unpack, AvgL1Grid.ofMatrix_apply, pixelShuffle2D_apply]
  have hpack_unpack : ∀ w, ofChannelMatrices (unpack w) = w := fun w ↦ by
    ext k; simp only [ofChannelMatrices_apply, AvgL1Grid.ofMatrix_apply, unpack, Matrix.of_apply,
      Prod.mk.eta, Equiv.apply_symm_apply]
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, hunpack_sub u v, norm_ofChannelMatrices_pixelShuffle2D,
    hpack_unpack (u - v)]

/-- `pixelShuffle2D` is globally $1$-Lipschitz between flattened `AvgL1Grid` spaces. -/
theorem lipschitzWith_pixelShuffle2D_avgL1 {s C H_c W_c : ℕ}
    [Fact (0 < s)] [Fact (0 < C)] [Fact (0 < H_c)] [Fact (0 < W_c)] :
    let _ : Fact (0 < s * s) := ⟨Nat.mul_pos Fact.out Fact.out⟩
    LipschitzWith 1 (fun u : AvgL1Grid ((s * s * C) * (H_c * W_c)) ↦
      ofChannelMatrices (pixelShuffle2D (fun c' ↦ Matrix.of fun i j ↦
        u (finProdFinEquiv (c', finProdFinEquiv (i, j)))))) :=
  (isometry_pixelShuffle2D_avgL1 (s := s) (C := C) (H_c := H_c) (W_c := W_c)).lipschitzWith

/-- Scaled residual block `x ↦ x + res_scale • F x` used in the EDSR architecture. -/
@[expose] def edsrResidualStep {E : Type*} [Add E] [SMul ℝ E]
    (F : E → E) (res_scale : ℝ) (x : E) : E := x + res_scale • F x

/-- Unapplied definition of `edsrResidualStep`. -/
theorem edsrResidualStep_def {E : Type*} [Add E] [SMul ℝ E] (F : E → E) (res_scale : ℝ) :
    edsrResidualStep F res_scale = fun x ↦ x + res_scale • F x := rfl

/-- Pointwise evaluation of `edsrResidualStep`. -/
@[simp] theorem edsrResidualStep_apply {E : Type*} [Add E] [SMul ℝ E]
    (F : E → E) (res_scale : ℝ) (x : E) : edsrResidualStep F res_scale x = x + res_scale • F x :=
      rfl

/-- If `F` is `L_F`-Lipschitz on a normed space `E`, then `edsrResidualStep F res_scale` is
`(1 + ‖res_scale‖₊ * L_F)`-Lipschitz. -/
theorem lipschitzWith_edsrResidualStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L_F : ℝ≥0} (hF : LipschitzWith L_F F) (res_scale : ℝ) :
    LipschitzWith (1 + ‖res_scale‖₊ * L_F) (edsrResidualStep F res_scale) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, edsrResidualStep_apply, edsrResidualStep_apply,
    show (x + res_scale • F x) - (y + res_scale • F y) =
      (x - y) + res_scale • (F x - F y) by rw [smul_sub]; abel]
  have h1 : ‖res_scale • (F x - F y)‖ ≤ ‖res_scale‖ * ((L_F : ℝ) * ‖x - y‖) := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hF.dist_le_mul x y)
      (norm_nonneg _)
  have h2 := norm_add_le (x - y) (res_scale • (F x - F y))
  have hr : ((1 + ‖res_scale‖₊ * L_F : ℝ≥0) : ℝ) * ‖x - y‖ =
      ‖x - y‖ + ‖res_scale‖ * ((L_F : ℝ) * ‖x - y‖) := by push_cast; ring
  linarith

/-- Specialization of `lipschitzWith_edsrResidualStep` to `res_scale = 1 / 10`. -/
theorem lipschitzWith_edsrResidualStep_tenth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L_F : ℝ≥0} (hF : LipschitzWith L_F F) :
    LipschitzWith (1 + (1 / 10 : ℝ≥0) * L_F) (edsrResidualStep F (1 / 10)) := by
  have hnorm : ‖(1 / 10 : ℝ)‖₊ = (1 / 10 : ℝ≥0) := by ext; norm_num
  simpa only [hnorm] using lipschitzWith_edsrResidualStep hF (1 / 10)

/-- Realization of a two-stage composite network `Φ₁.comp Φ₂ h` as `annLift Φ₁ ∘ annLift Φ₂`. -/
theorem annLift_comp {N_c N_b N_f : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim)
    (hin₂ : Φ₂.inDim = N_c) (hout₂ : Φ₂.outDim = N_b) (hin₁ : Φ₁.inDim = N_b)
    (hout₁ : Φ₁.outDim = N_f) (a : ℝ → ℝ) (w : AvgL1Grid N_c) :
    annLift (Φ₁.comp Φ₂ h) (by rw [NeuralNetwork.ANN.inDim_comp]; exact hin₂)
        (by rw [NeuralNetwork.ANN.outDim_comp]; exact hout₁) a w =
      annLift Φ₁ hin₁ hout₁ a (annLift Φ₂ hin₂ hout₂ a w) := by
  ext i; exact congrFun (NeuralNetwork.ANN.realizeAt_comp Φ₁ Φ₂ h a hin₂ hout₂ hin₁ hout₁ w.toFn) i

/-- Global Lipschitz bound for a two-stage bottleneck network composition `Φ₁.comp Φ₂ h`. -/
theorem lipschitzWith_comp {N_c N_b N_f : ℕ} [Fact (0 < N_c)] [Fact (0 < N_b)] [Fact (0 < N_f)]
    (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim)
    (hin₂ : Φ₂.inDim = N_c) (hout₂ : Φ₂.outDim = N_b) (hin₁ : Φ₁.inDim = N_b)
    (hout₁ : Φ₁.outDim = N_f) {a : ℝ → ℝ} {K_a : ℝ≥0} (ha : LipschitzWith K_a a) :
    LipschitzWith (annLiftLipConst N_b N_f Φ₁ K_a * annLiftLipConst N_c N_b Φ₂ K_a)
      (annLift (N_c := N_c) (N_f := N_f) (Φ₁.comp Φ₂ h)
        (by rw [NeuralNetwork.ANN.inDim_comp]; exact hin₂)
        (by rw [NeuralNetwork.ANN.outDim_comp]; exact hout₁) a) := by
  have hcomp :
      annLift (N_c := N_c) (N_f := N_f) (Φ₁.comp Φ₂ h)
          (by rw [NeuralNetwork.ANN.inDim_comp]; exact hin₂)
          (by rw [NeuralNetwork.ANN.outDim_comp]; exact hout₁) a =
        annLift (N_c := N_b) (N_f := N_f) Φ₁ hin₁ hout₁ a ∘
          annLift (N_c := N_c) (N_f := N_b) Φ₂ hin₂ hout₂ a :=
    funext fun w ↦ annLift_comp Φ₁ Φ₂ h hin₂ hout₂ hin₁ hout₁ a w
  rw [hcomp]
  exact (lipschitzWith_annLift Φ₁ hin₁ hout₁ ha).comp (lipschitzWith_annLift Φ₂ hin₂ hout₂ ha)

/-! ### GELU Activation Regularity and Physical-Space 2D Spectral Convolution Blocks -/

/-- Agreement between `annLift` with `fun x : ℝ ↦ max 0 x` and `annLift` with `Real.relu`. -/
theorem annLift_relu_eq {N_c N_f : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = N_c)
    (hout : Φ.outDim = N_f) :
    annLift Φ hin hout (fun x : ℝ ↦ max 0 x) = annLift Φ hin hout Real.relu := by
  rw [show (fun x : ℝ ↦ max 0 x) = Real.relu from funext fun x ↦ (Real.relu_def x).symm]

/-- Global $(3/2)$-Lipschitz continuity of the Gaussian Error Linear Unit `Real.gelu` on `ℝ`. -/
theorem lipschitzWith_gelu : LipschitzWith (3 / 2) Real.gelu := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_gelu x).differentiableAt)
    fun x ↦ ?_
  rw [(Real.hasDerivAt_gelu x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have habs_x_le : |x| ≤ 1 + x ^ 2 / 2 := by
    have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg (|x| - 1)
    rw [sub_sq, one_pow, sq_abs] at hsq; linarith
  have hx_exp : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [show (-x ^ 2 / 2 : ℝ) = -(x ^ 2 / 2) by ring, Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right
      (habs_x_le.trans (by simpa [add_comm] using Real.add_one_le_exp (x ^ 2 / 2)))
      (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq (mul_inv_cancel₀ (Real.exp_ne_zero _))
  have hsqrt_gt : 2 < Real.sqrt (2 * Real.pi) :=
    (Real.sqrt_sq (by norm_num)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith [Real.pi_gt_three]))
  have hinv_sqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact (inv_strictAnti₀ (by norm_num) hsqrt_gt).le
  have hx_gauss : |x * ProbabilityTheory.gaussianPDFReal 0 1 x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
    simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, mul_one, NNReal.coe_one]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hx_exp (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans
      (by simpa using hinv_sqrt)
  have htri := abs_add_le (Real.standardNormalCDF x) (x * ProbabilityTheory.gaussianPDFReal 0 1 x)
  rw [abs_of_nonneg (Real.standardNormalCDF_nonneg x)] at htri
  have hcdf_le : Real.standardNormalCDF x ≤ 1 := Real.standardNormalCDF_le_one x
  norm_num; linarith

/-- Every GELU feedforward neural lift `annLift Φ hin hout Real.gelu` is globally Lipschitz. -/
theorem lipschitzWith_annLift_gelu {N_c N_f : ℕ} [Fact (0 < N_c)] [Fact (0 < N_f)]
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = N_c) (hout : Φ.outDim = N_f) :
    LipschitzWith (annLiftLipConst N_c N_f Φ (3 / 2)) (annLift Φ hin hout Real.gelu) :=
  lipschitzWith_annLift Φ hin hout lipschitzWith_gelu

/-- Real-valued spatial 2D spectral convolution operator via `Matrix.unitaryDFT2D H W`. -/
@[expose] noncomputable def spectralConvSpatial2D {H W C_in C_out : ℕ}
    (keep : Fin H × Fin W → Bool) (W_spec : Fin C_in → Fin C_out → Fin H × Fin W → ℂ)
    (x : Fin C_in → Fin H × Fin W → ℝ) (o : Fin C_out) (p : Fin H × Fin W) : ℝ :=
  Complex.re (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ
    spectralConvLayer keep W_spec
      (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (x i q : ℂ))) o) p)

/-- Unapplied function-level form of `spectralConvSpatial2D`. -/
theorem spectralConvSpatial2D_def {H W C_in C_out : ℕ}
    (keep : Fin H × Fin W → Bool) (W_spec : Fin C_in → Fin C_out → Fin H × Fin W → ℂ) :
    spectralConvSpatial2D keep W_spec = fun x o p ↦ Complex.re (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ
      spectralConvLayer keep W_spec
        (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (x i q : ℂ))) o) p) := rfl

/-- Pointwise evaluation of `spectralConvSpatial2D`. -/
@[simp] theorem spectralConvSpatial2D_apply {H W C_in C_out : ℕ}
    (keep : Fin H × Fin W → Bool) (W_spec : Fin C_in → Fin C_out → Fin H × Fin W → ℂ)
    (x : Fin C_in → Fin H × Fin W → ℝ) (o : Fin C_out) (p : Fin H × Fin W) :
    spectralConvSpatial2D keep W_spec x o p = Complex.re (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ
      spectralConvLayer keep W_spec
        (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (x i q : ℂ))) o) p) := rfl

/-- Real-linear map packaging `spectralConvSpatial2D keep W_spec`. -/
@[expose] noncomputable def spectralConvSpatial2DLM {H W C_in C_out : ℕ}
    (keep : Fin H × Fin W → Bool) (W_spec : Fin C_in → Fin C_out → Fin H × Fin W → ℂ) :
    (Fin C_in → Fin H × Fin W → ℝ) →ₗ[ℝ] (Fin C_out → Fin H × Fin W → ℝ) where
  toFun := spectralConvSpatial2D keep W_spec
  map_add' x y := by
    ext o p
    have hx : (fun i : Fin C_in ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ ((x + y) i q : ℂ))) =
        (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (x i q : ℂ))) +
        (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (y i q : ℂ))) := by
      ext i k; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    have hy : spectralConvLayer keep W_spec
          (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ ((x + y) i q : ℂ))) =
        spectralConvLayer keep W_spec (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (x i q : ℂ))) +
        spectralConvLayer keep W_spec (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (y i q : ℂ))) :=
      hx ▸ (spectralConvLayerLM keep W_spec).map_add _ _
    change Complex.re (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ
        spectralConvLayer keep W_spec
          (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ ((x + y) i q : ℂ))) o) p) = _
    rw [congrFun hy o, Pi.add_apply, Matrix.mulVec_add, Pi.add_apply, Complex.add_re]; rfl
  map_smul' c x := by
    ext o p
    have hx : (fun i : Fin C_in ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ ((c • x) i q : ℂ))) =
        (c : ℂ) • (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (x i q : ℂ))) := by
      ext i k; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    have hy : spectralConvLayer keep W_spec
          (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ ((c • x) i q : ℂ))) =
        (c : ℂ) • spectralConvLayer keep W_spec
          (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ (x i q : ℂ))) :=
      hx ▸ (spectralConvLayerLM keep W_spec).map_smul (c : ℂ) _
    change Complex.re (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ
        spectralConvLayer keep W_spec
          (fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ ((c • x) i q : ℂ))) o) p) = _
    rw [congrFun hy o, Pi.smul_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl

private lemma sum_norm_sq_le_card_mul {H W : ℕ} (v : Fin H × Fin W → ℂ) :
    ∑ p : Fin H × Fin W, ‖v p‖ ^ 2 ≤ ((H * W : ℕ) : ℝ) * ‖v‖ ^ 2 := by
  calc ∑ p : Fin H × Fin W, ‖v p‖ ^ 2
      ≤ ∑ _p : Fin H × Fin W, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v p) 2
    _ = ((H * W : ℕ) : ℝ) * ‖v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]

private lemma norm_unitaryDFT2D_mulVec_le {H W : ℕ} [NeZero H] [NeZero W]
    (v : Fin H × Fin W → ℂ) (k : Fin H × Fin W) :
    ‖(Matrix.unitaryDFT2D H W *ᵥ v) k‖ ≤ Real.sqrt ((H * W : ℕ) : ℝ) * ‖v‖ := by
  have hk_le := Finset.single_le_sum
    (f := fun p : Fin H × Fin W ↦ ‖(Matrix.unitaryDFT2D H W *ᵥ v) p‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith [Matrix.sum_norm_sq_unitaryDFT2D_mulVec H W v, sum_norm_sq_le_card_mul v]

private lemma norm_conjTranspose_unitaryDFT2D_mulVec_le {H W : ℕ} [NeZero H] [NeZero W]
    (w : Fin H × Fin W → ℂ) (p : Fin H × Fin W) :
    ‖((Matrix.unitaryDFT2D H W)ᴴ *ᵥ w) p‖ ≤ Real.sqrt ((H * W : ℕ) : ℝ) * ‖w‖ := by
  let u : Fin H × Fin W → ℂ := (Matrix.unitaryDFT2D H W)ᴴ *ᵥ w
  have hparseval := Matrix.sum_norm_sq_unitaryDFT2D_mulVec H W u
  rw [Matrix.unitaryDFT2D_mulVec_conjTranspose_self H W w] at hparseval
  have hp_le := Finset.single_le_sum (f := fun q : Fin H × Fin W ↦ ‖u q‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith [sum_norm_sq_le_card_mul w]

/-- Global Lipschitz bound for `spectralConvSpatial2D keep W_spec` on a finite $H \times W$ grid. -/
theorem lipschitzWith_spectralConvSpatial2D {H W C_in C_out : ℕ} [NeZero H] [NeZero W]
    (keep : Fin H × Fin W → Bool) (W_spec : Fin C_in → Fin C_out → Fin H × Fin W → ℂ) :
    LipschitzWith (⟨(H * W : ℕ), Nat.cast_nonneg _⟩ * spectralConvLipConst keep W_spec)
      (spectralConvSpatial2D keep W_spec) := by
  let L_spec : ℝ≥0 := ⟨(H * W : ℕ), Nat.cast_nonneg _⟩ * spectralConvLipConst keep W_spec
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm,
    show spectralConvSpatial2D keep W_spec x - spectralConvSpatial2D keep W_spec y =
      spectralConvSpatial2D keep W_spec (x - y) from
      ((spectralConvSpatial2DLM keep W_spec).map_sub x y).symm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg L_spec.coe_nonneg (norm_nonneg _))).mpr fun o ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg L_spec.coe_nonneg (norm_nonneg _))).mpr fun p ↦ ?_
  let z_hat : Fin C_in → Fin H × Fin W → ℂ :=
    fun i ↦ Matrix.unitaryDFT2D H W *ᵥ (fun q ↦ ((x - y) i q : ℂ))
  let w_hat : Fin C_out → Fin H × Fin W → ℂ := spectralConvLayer keep W_spec z_hat
  have hz_bound : ‖z_hat‖ ≤ Real.sqrt ((H * W : ℕ) : ℝ) * ‖x - y‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦
        (norm_unitaryDFT2D_mulVec_le _ k).trans (mul_le_mul_of_nonneg_left
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun q ↦ by
            rw [Complex.norm_real]
            exact (norm_le_pi_norm ((x - y) i) q).trans (norm_le_pi_norm (x - y) i))
          (Real.sqrt_nonneg _))
  have hw_bound : ‖w_hat o‖ ≤
      (spectralConvLipConst keep W_spec : ℝ) * (Real.sqrt ((H * W : ℕ) : ℝ) * ‖x - y‖) := by
    have hlayer := (lipschitzWith_spectralConvLayer keep W_spec).norm_sub_le z_hat 0
    have hzero : spectralConvLayer keep W_spec (0 : Fin C_in → Fin H × Fin W → ℂ) = 0 :=
      (spectralConvLayerLM keep W_spec).map_zero
    rw [hzero, sub_zero, sub_zero] at hlayer
    exact (norm_le_pi_norm w_hat o).trans
      (hlayer.trans (mul_le_mul_of_nonneg_left hz_bound (NNReal.coe_nonneg _)))
  calc ‖spectralConvSpatial2D keep W_spec (x - y) o p‖
      ≤ Real.sqrt ((H * W : ℕ) : ℝ) * ‖w_hat o‖ := by
        rw [spectralConvSpatial2D_apply, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans
          (norm_conjTranspose_unitaryDFT2D_mulVec_le (w_hat o) p)
    _ ≤ Real.sqrt ((H * W : ℕ) : ℝ) *
          ((spectralConvLipConst keep W_spec : ℝ) * (Real.sqrt ((H * W : ℕ) : ℝ) * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hw_bound (Real.sqrt_nonneg _)
    _ = (L_spec : ℝ) * ‖x - y‖ := by
        change Real.sqrt ((H * W : ℕ) : ℝ) *
            ((spectralConvLipConst keep W_spec : ℝ) * (Real.sqrt ((H * W : ℕ) : ℝ) * ‖x - y‖)) =
          ((H * W : ℕ) : ℝ) * (spectralConvLipConst keep W_spec : ℝ) * ‖x - y‖
        rw [mul_left_comm (Real.sqrt ((H * W : ℕ) : ℝ)) (spectralConvLipConst keep W_spec : ℝ),
          ← mul_assoc (Real.sqrt _), Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring

/-- Pointwise $1 \times 1$ channel-mixing linear map on a 2D spatial grid. -/
@[expose] def pointwiseConv1x1 {H W C_in C_out : ℕ} (W_pw : Fin C_in → Fin C_out → ℝ)
    (x : Fin C_in → Fin H × Fin W → ℝ) (o : Fin C_out) (p : Fin H × Fin W) : ℝ :=
  ∑ i : Fin C_in, x i p * W_pw i o

/-- Pointwise evaluation of `pointwiseConv1x1`. -/
@[simp] theorem pointwiseConv1x1_apply {H W C_in C_out : ℕ} (W_pw : Fin C_in → Fin C_out → ℝ)
    (x : Fin C_in → Fin H × Fin W → ℝ) (o : Fin C_out) (p : Fin H × Fin W) :
    pointwiseConv1x1 W_pw x o p = ∑ i : Fin C_in, x i p * W_pw i o := rfl

/-- Global Lipschitz bound for `pointwiseConv1x1 W_pw` on `Fin C_in → Fin H × Fin W → ℝ`. -/
theorem lipschitzWith_pointwiseConv1x1 {H W C_in C_out : ℕ} (W_pw : Fin C_in → Fin C_out → ℝ) :
    LipschitzWith (⟨∑ i : Fin C_in, ∑ o : Fin C_out, |W_pw i o|,
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩ : ℝ≥0)
      (pointwiseConv1x1 (H := H) (W := W) W_pw) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mpr fun o ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mpr fun p ↦ ?_
  simp only [Pi.sub_apply, pointwiseConv1x1]
  have hsum : ∑ i : Fin C_in, x i p * W_pw i o - ∑ i : Fin C_in, y i p * W_pw i o =
      ∑ i : Fin C_in, (x i p - y i p) * W_pw i o := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_mul (x i p) (y i p) (W_pw i o)).symm
  calc ‖∑ i : Fin C_in, x i p * W_pw i o - ∑ i : Fin C_in, y i p * W_pw i o‖
      = |∑ i : Fin C_in, (x i p - y i p) * W_pw i o| := by rw [hsum, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin C_in, |x i p - y i p| * |W_pw i o| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ abs_mul (x i p - y i p) (W_pw i o))
    _ ≤ ∑ i : Fin C_in, ‖x - y‖ * |W_pw i o| :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        ((norm_le_pi_norm ((x - y) i) p).trans (norm_le_pi_norm (x - y) i)) (abs_nonneg _)
    _ = (∑ i : Fin C_in, |W_pw i o|) * ‖x - y‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (∑ i : Fin C_in, ∑ o' : Fin C_out, |W_pw i o'|) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
        (f := fun o' : Fin C_out ↦ |W_pw i o'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ o))
        (norm_nonneg _)

/-- Full 2D FNO / FUnet spectral block combining `spectralConvSpatial2D` in parallel with
`pointwiseConv1x1` and coordinatewise scalar activation `a`. -/
@[expose] noncomputable def spectralBlock2D {H W C_in C_out : ℕ}
    (keep : Fin H × Fin W → Bool) (W_spec : Fin C_in → Fin C_out → Fin H × Fin W → ℂ)
    (W_pw : Fin C_in → Fin C_out → ℝ) (a : ℝ → ℝ)
    (x : Fin C_in → Fin H × Fin W → ℝ) (o : Fin C_out) (p : Fin H × Fin W) : ℝ :=
  a (spectralConvSpatial2D keep W_spec x o p + pointwiseConv1x1 W_pw x o p)

/-- Pointwise evaluation of `spectralBlock2D`. -/
@[simp] theorem spectralBlock2D_apply {H W C_in C_out : ℕ}
    (keep : Fin H × Fin W → Bool) (W_spec : Fin C_in → Fin C_out → Fin H × Fin W → ℂ)
    (W_pw : Fin C_in → Fin C_out → ℝ) (a : ℝ → ℝ)
    (x : Fin C_in → Fin H × Fin W → ℝ) (o : Fin C_out) (p : Fin H × Fin W) :
    spectralBlock2D keep W_spec W_pw a x o p =
      a (spectralConvSpatial2D keep W_spec x o p + pointwiseConv1x1 W_pw x o p) := rfl

/-- Global Lipschitz bound for `spectralBlock2D` for any `K_a`-Lipschitz activation `a`. -/
theorem lipschitzWith_spectralBlock2D {H W C_in C_out : ℕ} [NeZero H] [NeZero W]
    (keep : Fin H × Fin W → Bool) (W_spec : Fin C_in → Fin C_out → Fin H × Fin W → ℂ)
    (W_pw : Fin C_in → Fin C_out → ℝ) {a : ℝ → ℝ} {K_a : ℝ≥0} (ha : LipschitzWith K_a a) :
    LipschitzWith
      (K_a * (⟨(H * W : ℕ), Nat.cast_nonneg _⟩ * spectralConvLipConst keep W_spec +
        ⟨∑ i : Fin C_in, ∑ o : Fin C_out, |W_pw i o|,
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩))
      (spectralBlock2D keep W_spec W_pw a) := by
  let L_lin : ℝ≥0 := ⟨(H * W : ℕ), Nat.cast_nonneg _⟩ * spectralConvLipConst keep W_spec +
    ⟨∑ i : Fin C_in, ∑ o : Fin C_out, |W_pw i o|,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  have hsum := (lipschitzWith_spectralConvSpatial2D keep W_spec).add
    (lipschitzWith_pointwiseConv1x1 (H := H) (W := W) W_pw)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (K_a * L_lin).coe_nonneg (norm_nonneg _))).mpr
    fun o ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg (K_a * L_lin).coe_nonneg (norm_nonneg _))).mpr
      fun p ↦ ?_
  simp only [Pi.sub_apply, spectralBlock2D, Real.norm_eq_abs]
  have hd := hsum.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hd
  have hpt : |(spectralConvSpatial2D keep W_spec x o p + pointwiseConv1x1 W_pw x o p) -
      (spectralConvSpatial2D keep W_spec y o p + pointwiseConv1x1 W_pw y o p)| ≤
      (L_lin : ℝ) * ‖x - y‖ :=
    ((norm_le_pi_norm (((spectralConvSpatial2D keep W_spec x + pointwiseConv1x1 W_pw x) -
      (spectralConvSpatial2D keep W_spec y + pointwiseConv1x1 W_pw y)) o) p).trans
      (norm_le_pi_norm ((spectralConvSpatial2D keep W_spec x + pointwiseConv1x1 W_pw x) -
        (spectralConvSpatial2D keep W_spec y + pointwiseConv1x1 W_pw y)) o)).trans hd
  calc |a (spectralConvSpatial2D keep W_spec x o p + pointwiseConv1x1 W_pw x o p) -
          a (spectralConvSpatial2D keep W_spec y o p + pointwiseConv1x1 W_pw y o p)|
      ≤ (K_a : ℝ) * |(spectralConvSpatial2D keep W_spec x o p + pointwiseConv1x1 W_pw x o p) -
          (spectralConvSpatial2D keep W_spec y o p + pointwiseConv1x1 W_pw y o p)| := by
        simpa [Real.dist_eq] using ha.dist_le_mul _ _
    _ ≤ (K_a : ℝ) * ((L_lin : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hpt K_a.coe_nonneg
    _ = ((K_a * L_lin : ℝ≥0) : ℝ) * ‖x - y‖ := by rw [NNReal.coe_mul, mul_assoc]

end Papers.arxiv_2509_12220
