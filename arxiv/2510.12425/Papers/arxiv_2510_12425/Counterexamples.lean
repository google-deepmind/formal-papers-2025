module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Chen, Deliang Wei, Jiale Yao, Fang Li,
   "Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers",
   arXiv:2510.12425 (v2), https://arxiv.org/abs/2510.12425v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12425.Convergence
public import Papers.arxiv_2510_12425.GTCTV
public import Papers.arxiv_2510_12425.ResolventAndFFT

import Mathlib.Analysis.PSeries
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Counterexamples for Compiled Source Discrepancies

Formalizes genuine-carrier counterexamples demonstrating the necessity of the extra hypotheses
documented in `README.md#formalization-notes` for three compiled claims in
`main.tex` (`arXiv:2510.12425v2`):

1. **Lemma 3 (`main.tex` L347–349)**: without requiring
   $x \mapsto f(x) + \frac{\mu}{2} x^2$ to be non-decreasing on $\mathbb{R}_{\ge 0}$, GTCTV can
   fail to be $4\mu$-weakly convex even when $\mu = 0$ and $f : \mathbb{R}_{\ge 0} \to
   \mathbb{R}_{\ge 0}$ is convex with globally monotone proximal map (`f x = max (1 - x) 0` on
   $\mathbb{R}^{2 \times 1 \times 1}$).
2. **Theorem 7 (`main.tex` L555–561) and Corollary 8 (`main.tex` L565–571)**: without requiring
   solution existence
   $\mathrm{zer}(A + B + C) \neq \emptyset$, both the general DYS iteration (on $\mathbb{R}$ with
   $A = B = 0$, $C \equiv 1$) and the concrete GTCTV-DPC iteration (on $\mathbb{R}^{1 \times 1
   \times 2}$ with $f(x) = |x|$, partial observation mask, and $k$-SPC constant-shift denoiser)
   have empty zero and fixed-point sets and diverge unconditionally.
3. **Theorem 1 (`t-SVD`, `main.tex` L227–229) and Lemma 6 (`main.tex` L494–500)**: without
   conjugate-symmetry of the scaled-unitary transform $\mathfrak{L}$, both
   real-valuedness of the singular-value tensor $\mathcal{S}$ and real-valuedness of the proximal
   minimizer $\mathrm{t\text{-}SVF}_{\eta f}(\mathcal{T})$ fail for a real tensor $\mathcal{T}
   \in \mathbb{R}^{1 \times 1 \times 2}$ under the unitary matrix
   $\mathbf{U}_3 = \frac{1}{\sqrt{5}} \begin{pmatrix} 2 & i \\ i & 2 \end{pmatrix}$.

## Main declarations

* `dims211`, `dims112`, `idx112`: order-3 tensor shapes $(2, 1, 1)$ and $(1, 1, 2)$.
* `idTransform211`, `decreasingHingePenalty`, `decreasingHingeProx`, `unitMode1Tensor`,
  `counterexample_lem_mu0_gtctv`: counterexample to Lemma 3.
* `harmonicStepSize`, `counterexample_the_convergence`: counterexample to Theorem 7.
* `idTransform112`, `firstSliceObsMask`, `unobservedShiftTensor`, `constShiftDenoiser`,
  `counterexample_coro_convergence`: counterexample to Corollary 8.
* `nonConjSymmMat`, `nonConjSymmMat_mul_conjTranspose`, `conjTranspose_mul_nonConjSymmMat`,
  `nonConjSymmTransform`, `not_isConjSymmetric_nonConjSymmTransform`, `unitFirstSliceTensor`,
  `softThresholding`, `nonConjSymmShrinkageTarget`, `counterexample_real_tSVD_without_conjSymm`,
  `counterexample_real_tensor_f_shrinkage_without_conjSymm`: counterexamples to real Theorem 1
  (`t-SVD`) and real Lemma 6.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.12425v2`):
* Theorem 1 (`t-SVD`, L227–229), Definitions 8 (L327–336) and 9 (L339–344), Lemma 3 (L347–349),
  Lemma 6 (L494–500), Theorem 7 (L555–561), and Corollary 8 (L565–571).

## Formalization Notes

Provides the compiling genuine-carrier counterexamples backing all three entries in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_12425

open Filter Topology MonotoneOperator NonsmoothOptimization
open scoped BigOperators Matrix InnerProductSpace

/-! ### Shared order-3 tensor shapes and private helpers -/

/-- Order-3 tensor shape $(2, 1, 1)$ (equal to `![2, 1, 1]`). -/
abbrev dims211 : Fin 3 → ℕ := fun d ↦ if d.1 = 0 then 2 else 1

/-- Order-3 tensor shape $(1, 1, 2)$ (equal to `![1, 1, 2]`). -/
abbrev dims112 : Fin 3 → ℕ := fun d ↦ if d.1 = 2 then 2 else 1

theorem dims211_eq : dims211 = ![2, 1, 1] := by
  funext d; fin_cases d <;> rfl

theorem dims112_eq : dims112 = ![1, 1, 2] := by
  funext d; fin_cases d <;> rfl

/-- Multi-index $(0, 0, b)$ in `TensorIdx dims112` for $b \in \mathrm{Fin}\,2$. -/
def idx112 (b : Fin 2) : TensorIdx dims112 := fun d ↦
  match d with
  | ⟨0, _⟩ => (0 : Fin 1)
  | ⟨1, _⟩ => (0 : Fin 1)
  | ⟨2, _⟩ => b

theorem idx112_def (b : Fin 2) :
    idx112 b = fun d ↦
      match d with
      | ⟨0, _⟩ => (0 : Fin 1)
      | ⟨1, _⟩ => (0 : Fin 1)
      | ⟨2, _⟩ => b := by rfl

@[simp] theorem idx112_two (b : Fin 2) : idx112 b 2 = b := by rfl

private lemma sum_fin_one {m : ℕ} (f : Fin m → ℝ) (hm : m = 1) :
    ∑ j : Fin m, f j = f ⟨0, by omega⟩ := by
  subst hm; simp

private lemma higherMode3_eq (d : HigherMode 3) : d = ⟨⟨2, by omega⟩, le_rfl⟩ := by
  rcases d with ⟨⟨dv, hdv⟩, h2⟩
  have hdv2 : dv = 2 := by dsimp at h2; omega
  subst hdv2; rfl

private lemma higherMode_dim211 (d : HigherMode 3) : dims211 d.1 = 1 := by
  rw [higherMode3_eq d]; rfl

private lemma higherMode_dim112 (d : HigherMode 3) : dims112 d.1 = 2 := by
  rw [higherMode3_eq d]; rfl

private lemma prod_higherMode3 {α : Type*} [CommMonoid α] (f : HigherMode 3 → α) :
    (∏ d : HigherMode 3, f d) = f ⟨⟨2, by omega⟩, le_rfl⟩ := by
  rw [Finset.prod_eq_single ⟨⟨2, by omega⟩, le_rfl⟩
    (fun d _ hd ↦ absurd (higherMode3_eq d) hd) (fun h ↦ absurd (Finset.mem_univ _) h)]

private lemma singularValues_one_by_one (M : Matrix (Fin 1) (Fin 1) ℂ) :
    (Matrix.toEuclideanLin M).singularValues 0 = ‖M 0 0‖ := by
  have hsq := sum_sq_singularValues_eq_sum_norm_sq M
  rw [sum_fin_one _ (by decide)] at hsq
  simp only [Fin.sum_univ_one] at hsq
  exact (sq_eq_sq₀ ((Matrix.toEuclideanLin M).singularValues_nonneg 0) (norm_nonneg _)).mp hsq

private def idx211 (a : Fin 2) : TensorIdx dims211 := fun d ↦
  match d with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => (0 : Fin 1)
  | ⟨2, _⟩ => (0 : Fin 1)

private def face211 : FaceIdx dims211 := fun d ↦ Fin.cast (higherMode_dim211 d).symm (0 : Fin 1)

private lemma face211_eq (k : FaceIdx dims211) : k = face211 := by
  funext d
  apply Fin.ext
  have h1 : (k d).1 < 1 := lt_of_lt_of_eq (k d).2 (higherMode_dim211 d)
  have h2 : (face211 d).1 = 0 := by simp [face211]
  omega

private lemma mkTensorIdx_211 (i : Fin 2) (j : Fin 1) (k : FaceIdx dims211) :
    mkTensorIdx (dims := dims211) (by omega) i j k = idx211 i := by
  funext d
  rcases d with ⟨dv, hdv⟩
  match dv, hdv with
  | 0, _ => simp [mkTensorIdx_def, idx211]
  | 1, _ => apply Fin.ext; simp [idx211]
  | 2, _ => apply Fin.ext; simp [idx211]

private def face112 (b : Fin 2) : FaceIdx dims112 :=
  fun d ↦ Fin.cast (higherMode_dim112 d).symm b

private def face112Equiv : Fin 2 ≃ FaceIdx dims112 where
  toFun := face112
  invFun k := Fin.cast (higherMode_dim112 ⟨⟨2, by omega⟩, le_rfl⟩)
    (k ⟨⟨2, by omega⟩, le_rfl⟩)
  left_inv b := by simp [face112]
  right_inv k := by
    funext d
    rw [higherMode3_eq d]
    simp [face112]

private lemma face112Equiv_apply (b : Fin 2) : face112Equiv b = face112 b := rfl

private lemma mkTensorIdx_112 (i j : Fin 1) (b : Fin 2) :
    mkTensorIdx (dims := dims112) (by omega) i j (face112 b) = idx112 b := by
  funext d
  rcases d with ⟨dv, hdv⟩
  match dv, hdv with
  | 0, _ => apply Fin.ext; simp [idx112]
  | 1, _ => apply Fin.ext; simp [idx112]
  | 2, _ => apply Fin.ext; simp [mkTensorIdx_def, face112, idx112]

private lemma submatrix_finCast_mul_eq_one {m n : ℕ} (h : m = n)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hAB : A * B = 1) :
    A.submatrix (Fin.cast h) (Fin.cast h) * B.submatrix (Fin.cast h) (Fin.cast h) = 1 := by
  subst h; simpa using hAB

private lemma not_exists_weak_limit_of_tendsto_atBot {u : ℕ → ℝ} (hu : Tendsto u atTop atBot) :
    ¬ ∃ w : ℝ, Tendsto (fun t ↦ toWeakSpace ℝ ℝ (u t)) atTop (𝓝 (toWeakSpace ℝ ℝ w)) := by
  rintro ⟨w, hw⟩
  have hlim : Tendsto u atTop (𝓝 w) := by
    simpa only [ContinuousLinearMap.id_apply] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨t, ht1, ht2⟩ :=
    ((hu.eventually (Iio_mem_atBot (w - 1))).and
      (hlim.eventually (Ioi_mem_nhds (show w - 1 < w by linarith)))).exists
  linarith

/-! ### 1. Counterexample to Lemma 3 (`main.tex` L347–349) -/

section Counterexample1

/-- Identity scaled-unitary (conjugate-symmetric) transform on `dims211`. -/
def idTransform211 : ScaledUnitaryTransform dims211 where
  scale _ := 1
  scale_pos _ := zero_lt_one
  unitaryMat _ := 1
  unitary_mul_conjTranspose _ := by simp
  conjTranspose_mul_unitary _ := by simp

private lemma idTransform211_compositeScale : idTransform211.compositeScale = 1 := by
  simp [ScaledUnitaryTransform.compositeScale_def, idTransform211]

private lemma isConjSymmetric_idTransform211 : IsConjSymmetric idTransform211 :=
  (isConjSymmetric_iff idTransform211).mpr
    ⟨⟨fun _ ↦ id, fun _ _ ↦ rfl, fun _ i j ↦ by
      by_cases hij : i = j <;> simp [idTransform211, hij]⟩⟩

private lemma transformR_idTransform211 (A : TensorSpace dims211) :
    transformR idTransform211 A = realToComplexTensor A := by
  ext idx
  rw [transformR_def, transformC_def, WithLp.ofLp_toLp]
  have hmat : higherModeMatrices idTransform211.transformMat = fun _ ↦ 1 := by
    funext d
    by_cases hd : 2 ≤ d.1
    · rw [higherModeMatrices_def]
      simp [hd, ScaledUnitaryTransform.transformMat_def, idTransform211]
    · exact higherModeMatrices_of_lt _ (by omega)
  rw [hmat, Matrix.multilinearContract_one]

/-- Decreasing convex nonnegative penalty $f(x) = \max(1 - x, 0)$ violating monotonicity of
$x \mapsto f(x) + \frac{\mu}{2} x^2$ at $\mu = 0$. -/
def decreasingHingePenalty (x : ℝ) : ℝ := max (1 - x) 0

theorem decreasingHingePenalty_def (x : ℝ) :
    decreasingHingePenalty x = max (1 - x) 0 := by rfl

/-- Unique closed-form proximal operator $\mathrm{Prox}_{\eta f}$ of `decreasingHingePenalty` for
any $\eta > 0$. -/
noncomputable def decreasingHingeProx (η t : ℝ) : ℝ :=
  if t < 1 - η then t + η else if t ≤ 1 then 1 else t

theorem decreasingHingeProx_def (η t : ℝ) :
    decreasingHingeProx η t = if t < 1 - η then t + η else if t ≤ 1 then 1 else t := by rfl

/-- Witness tensor $\mathcal{A} \in \mathbb{R}^{2 \times 1 \times 1}$ with entries $(1, 0)$ along
mode 1. -/
noncomputable def unitMode1Tensor : TensorSpace dims211 :=
  WithLp.toLp 2 fun idx ↦ if idx 0 = 0 then (1 : ℝ) else 0

theorem unitMode1Tensor_def :
    unitMode1Tensor = WithLp.toLp 2 fun idx ↦ if idx 0 = 0 then (1 : ℝ) else 0 := by rfl

@[simp] theorem unitMode1Tensor_apply (idx : TensorIdx dims211) :
    unitMode1Tensor idx = if idx 0 = 0 then (1 : ℝ) else 0 := by rfl

private lemma convexOn_decreasingHingePenalty :
    ConvexOn ℝ Set.univ decreasingHingePenalty := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [decreasingHingePenalty_def, smul_eq_mul]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))
  rw [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by linear_combination -hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

private lemma decreasingHingeProx_quad_bound {η : ℝ} (hη : 0 < η) (t s : ℝ) :
    decreasingHingePenalty (decreasingHingeProx η t) +
        (2 * η)⁻¹ * (decreasingHingeProx η t - t) ^ 2 +
        (2 * η)⁻¹ * (s - decreasingHingeProx η t) ^ 2 ≤
      decreasingHingePenalty s + (2 * η)⁻¹ * (s - t) ^ 2 := by
  have h2η : 0 < 2 * η := by positivity
  have hinv : 0 < (2 * η)⁻¹ := inv_pos.mpr h2η
  rw [decreasingHingeProx_def]
  split_ifs with h1 h2
  · have hfp : decreasingHingePenalty (t + η) = 1 - (t + η) := by
      rw [decreasingHingePenalty_def, max_eq_left (by linarith)]
    have hfs : 1 - s ≤ decreasingHingePenalty s := le_max_left _ _
    rw [hfp]
    have hid :
        (1 - s) + (2 * η)⁻¹ * (s - t) ^ 2 -
          ((1 - (t + η)) + (2 * η)⁻¹ * (t + η - t) ^ 2 + (2 * η)⁻¹ * (s - (t + η)) ^ 2) = 0 := by
      field_simp [h2η.ne']; ring
    linarith
  · have hfp : decreasingHingePenalty 1 = 0 := by rw [decreasingHingePenalty_def]; norm_num
    rw [hfp, zero_add]
    rcases le_or_gt s 1 with hs | hs
    · rw [decreasingHingePenalty_def, max_eq_left (by linarith)]
      have hid :
          (1 - s) + (2 * η)⁻¹ * (s - t) ^ 2 -
            ((2 * η)⁻¹ * (1 - t) ^ 2 + (2 * η)⁻¹ * (s - 1) ^ 2) =
          (2 * η)⁻¹ * (2 * (1 - s) * (t - (1 - η))) := by
        field_simp [h2η.ne']; ring
      have hnn : 0 ≤ (2 * η)⁻¹ * (2 * (1 - s) * (t - (1 - η))) :=
        mul_nonneg hinv.le (by nlinarith)
      linarith
    · rw [decreasingHingePenalty_def, max_eq_right (by linarith), zero_add]
      have hid :
          (2 * η)⁻¹ * (s - t) ^ 2 - ((2 * η)⁻¹ * (1 - t) ^ 2 + (2 * η)⁻¹ * (s - 1) ^ 2) =
          (2 * η)⁻¹ * (2 * (s - 1) * (1 - t)) := by
        field_simp [h2η.ne']; ring
      have hnn : 0 ≤ (2 * η)⁻¹ * (2 * (s - 1) * (1 - t)) := mul_nonneg hinv.le (by nlinarith)
      linarith
  · rw [decreasingHingePenalty_def, max_eq_right (by linarith)]
    have hfs : 0 ≤ decreasingHingePenalty s := le_max_right _ _
    linarith

private lemma gtctv_idTransform211_hinge_eq (A : TensorSpace dims211) :
    gtctv (by omega) idTransform211 decreasingHingePenalty {0} A =
      decreasingHingePenalty
        (Real.sqrt ((A (idx211 1) - A (idx211 0)) ^ 2 + (A (idx211 0) - A (idx211 1)) ^ 2)) := by
  rw [gtctv_def, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
    tensorFPenalty_eq, idTransform211_compositeScale, one_pow, inv_one, one_mul,
    Finset.sum_eq_single face211 (fun k _ hk ↦ absurd (face211_eq k) hk)
      (fun h ↦ absurd (Finset.mem_univ _) h),
    matrixFPenalty_def]
  set M : Matrix (Fin 2) (Fin 1) ℂ :=
    faceSlice (by omega) (WithLp.ofLp (transformR idTransform211 (modeGrad 0 A))) face211
  rw [sum_fin_one _ (by decide)]; congr 1
  have hsq := sum_sq_singularValues_eq_sum_norm_sq M
  rw [sum_fin_one _ (by decide)] at hsq
  simp only [Fin.sum_univ_two, Fin.sum_univ_one] at hsq
  have hM : ∀ i : Fin 2, M i 0 = ((modeGrad 0 A (idx211 i) : ℝ) : ℂ) := fun i ↦ by
    change faceSlice (by omega) (WithLp.ofLp (transformR idTransform211 (modeGrad 0 A)))
      face211 i 0 = _
    rw [transformR_idTransform211, faceSlice_apply, mkTensorIdx_211, realToComplexTensor_apply]
  have hupd0 : Function.update (idx211 0) 0 (idx211 0 0 + 1) = idx211 1 := by
    funext ⟨dv, hdv⟩; match dv, hdv with
    | 0, _ => simp [idx211]
    | 1, _ => apply Fin.ext; simp [idx211]
    | 2, _ => apply Fin.ext; simp [idx211]
  have hupd1 : Function.update (idx211 1) 0 (idx211 1 0 + 1) = idx211 0 := by
    funext ⟨dv, hdv⟩; match dv, hdv with
    | 0, _ => simp [idx211]
    | 1, _ => apply Fin.ext; simp [idx211]
    | 2, _ => apply Fin.ext; simp [idx211]
  have hg0 : modeGrad 0 A (idx211 0) = A (idx211 1) - A (idx211 0) := by
    rw [modeGrad_apply, hupd0]
  have hg1 : modeGrad 0 A (idx211 1) = A (idx211 0) - A (idx211 1) := by
    rw [modeGrad_apply, hupd1]
  rw [hM 0, hM 1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, hg0, hg1] at hsq
  have hsq' : (Matrix.toEuclideanLin M).singularValues 0 ^ 2 =
      Real.sqrt ((A (idx211 1) - A (idx211 0)) ^ 2 + (A (idx211 0) - A (idx211 1)) ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact hsq
  exact (sq_eq_sq₀ ((Matrix.toEuclideanLin M).singularValues_nonneg 0) (Real.sqrt_nonneg _)).mp hsq'

/-- **Counterexample 1 (Lemma 3, `main.tex` L347–349)**:
on $\mathbb{R}^{2 \times 1 \times 1}$ with the conjugate-symmetric identity transform
`idTransform211`, nonempty direction set $\Gamma = \{0\}$, and convex nonnegative penalty
$f(x) = \max(1 - x, 0)$ ($\mu = 0$) whose proximal operator is globally non-decreasing and unique
for every $\eta > 0$, the GTCTV prior fails to be $4\mu$-weakly convex (indeed fails to be
convex). -/
theorem counterexample_lem_mu0_gtctv :
    IsConjSymmetric idTransform211 ∧
    ({0} : Finset (Fin 3)).Nonempty ∧
    (∀ x : ℝ, 0 ≤ decreasingHingePenalty x) ∧
    IsWeaklyConvex 0 decreasingHingePenalty ∧
    ConvexOn ℝ Set.univ decreasingHingePenalty ∧
    ConvexOn ℝ (Set.Ici 0) decreasingHingePenalty ∧
    (∀ {η : ℝ}, 0 < η →
      Monotone (decreasingHingeProx η) ∧
      (∀ t ≥ 0, 0 ≤ decreasingHingeProx η t) ∧
      (∀ t s : ℝ,
        decreasingHingePenalty (decreasingHingeProx η t) +
            (2 * η)⁻¹ * (decreasingHingeProx η t - t) ^ 2 ≤
          decreasingHingePenalty s + (2 * η)⁻¹ * (s - t) ^ 2) ∧
      (∀ t s : ℝ,
        decreasingHingePenalty s + (2 * η)⁻¹ * (s - t) ^ 2 ≤
          decreasingHingePenalty (decreasingHingeProx η t) +
            (2 * η)⁻¹ * (decreasingHingeProx η t - t) ^ 2 →
        s = decreasingHingeProx η t)) ∧
    gtctv (by omega) idTransform211 decreasingHingePenalty {0} unitMode1Tensor = 0 ∧
    gtctv (by omega) idTransform211 decreasingHingePenalty {0} (-unitMode1Tensor) = 0 ∧
    gtctv (by omega) idTransform211 decreasingHingePenalty {0} 0 = 1 ∧
    ¬ IsWeaklyConvex (4 * 0) (gtctv (by omega) idTransform211 decreasingHingePenalty {0}) ∧
    ¬ ConvexOn ℝ Set.univ (gtctv (by omega) idTransform211 decreasingHingePenalty {0}) := by
  have hconv := convexOn_decreasingHingePenalty
  have hwk : IsWeaklyConvex 0 decreasingHingePenalty := by
    rw [isWeaklyConvex_iff]; simpa only [zero_div, zero_mul, add_zero] using hconv
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h0 : unitMode1Tensor (idx211 0) = 1 := by simp [unitMode1Tensor_apply, idx211]
  have h1 : unitMode1Tensor (idx211 1) = 0 := by simp [unitMode1Tensor_apply, idx211]
  have hvalA :
      gtctv (by omega) idTransform211 decreasingHingePenalty {0} unitMode1Tensor = 0 := by
    rw [gtctv_idTransform211_hinge_eq, h0, h1,
      show ((0 : ℝ) - 1) ^ 2 + ((1 : ℝ) - 0) ^ 2 = 2 by norm_num,
      decreasingHingePenalty_def, max_eq_right (by linarith)]
  have hvalNegA :
      gtctv (by omega) idTransform211 decreasingHingePenalty {0} (-unitMode1Tensor) = 0 := by
    rw [gtctv_idTransform211_hinge_eq]
    simp only [PiLp.neg_apply, h0, h1]
    rw [show (-(0 : ℝ) - -1) ^ 2 + (-1 - -(0 : ℝ)) ^ 2 = 2 by norm_num,
      decreasingHingePenalty_def, max_eq_right (by linarith)]
  have hval0 : gtctv (by omega) idTransform211 decreasingHingePenalty {0} 0 = 1 := by
    rw [gtctv_idTransform211_hinge_eq]; simp [decreasingHingePenalty_def]
  have hnot_conv :
      ¬ ConvexOn ℝ Set.univ (gtctv (by omega) idTransform211 decreasingHingePenalty {0}) := by
    intro hc
    have hmid := hc.2 (Set.mem_univ unitMode1Tensor) (Set.mem_univ (-unitMode1Tensor))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • unitMode1Tensor + (1 / 2 : ℝ) • (-unitMode1Tensor) = 0 by
      rw [smul_neg, add_neg_cancel], hval0, hvalA, hvalNegA] at hmid
    simp only [smul_eq_mul, mul_zero, add_zero] at hmid; linarith
  have hnot_wk :
      ¬ IsWeaklyConvex (4 * 0) (gtctv (by omega) idTransform211 decreasingHingePenalty {0}) := by
    intro hw; rw [isWeaklyConvex_iff] at hw
    exact hnot_conv (by simpa only [mul_zero, zero_div, zero_mul, add_zero] using hw)
  refine ⟨isConjSymmetric_idTransform211, Finset.singleton_nonempty 0,
    fun _ ↦ le_max_right _ _, hwk, hconv, hconv.subset (Set.subset_univ _) (convex_Ici 0),
    fun {η} hη ↦ ⟨fun t₁ t₂ hle ↦ by simp only [decreasingHingeProx_def]; split_ifs <;> linarith,
      fun t ht ↦ by rw [decreasingHingeProx_def]; split_ifs <;> linarith,
      fun t s ↦ by
        have hq := decreasingHingeProx_quad_bound hη t s
        have hnn : 0 ≤ (2 * η)⁻¹ * (s - decreasingHingeProx η t) ^ 2 := by positivity
        linarith,
      fun t s hle ↦ by
        have hq := decreasingHingeProx_quad_bound hη t s
        have hsq0 : (s - decreasingHingeProx η t) ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right (by linarith) (inv_pos.mpr (by positivity))
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))⟩,
    hvalA, hvalNegA, hval0, hnot_wk, hnot_conv⟩

end Counterexample1

/-! ### 2. Counterexamples to Theorem 7 and Corollary 8 -/

section Counterexample2

/-- Harmonic relaxation sequence $\lambda_t = \frac{1}{t + 1} \in [0, 1]$ satisfying
$\sum_{t=0}^\infty \lambda_t = \infty$ and $\sum_{t=0}^\infty \lambda_t^2 < \infty$. -/
noncomputable def harmonicStepSize (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1)

theorem harmonicStepSize_def (t : ℕ) : harmonicStepSize t = 1 / ((t : ℝ) + 1) := by rfl

theorem harmonicStepSize_mem_Icc (t : ℕ) : harmonicStepSize t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [harmonicStepSize_def, Set.mem_Icc]
  have h1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  exact ⟨by positivity, div_le_one_of_le₀ h1 (by positivity)⟩

theorem not_summable_harmonicStepSize : ¬ Summable harmonicStepSize := by
  intro hsum
  have hshift : Summable (fun t : ℕ ↦ 1 / ((t + 1 : ℕ) : ℝ)) :=
    hsum.congr fun t ↦ by rw [harmonicStepSize_def]; push_cast; rfl
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hshift)

theorem tendsto_sum_harmonicStepSize_atTop :
    Tendsto (fun n ↦ ∑ t ∈ Finset.range n, harmonicStepSize t) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg fun t ↦ (harmonicStepSize_mem_Icc t).1).mp
    not_summable_harmonicStepSize

theorem summable_sq_harmonicStepSize : Summable (fun t ↦ harmonicStepSize t ^ 2) := by
  have hshift := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow (p := 2).mpr (by norm_num))
  exact hshift.congr fun t ↦ by rw [harmonicStepSize_def, one_div_pow]; push_cast; rfl

/-- **Counterexample 2a (Theorem 7, `main.tex` L555–561)**:
on $\mathbb{R}$ with $A = B = 0$, $C \equiv 1$ ($1$-cocoercive and maximally monotone),
$\tau = 1 \in (0, 4)$, and $\lambda_t = 1/(t + 1)$, all stated hypotheses of Theorem 7
hold except $\mathrm{zer}(A + B + C) \neq \emptyset$, while both
$\mathrm{zer}(A + B + C)$ and $\mathrm{Fix}(\mathrm{T})$ are empty and all three DYS iterate
sequences diverge to $-\infty$ (admitting no weak limit). -/
theorem counterexample_the_convergence :
    let A : ℝ → Set ℝ := ofFun (0 : ℝ → ℝ)
    let B : ℝ → Set ℝ := ofFun (0 : ℝ → ℝ)
    let C : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    IsMaximalMonotone A ∧
    IsMaximalMonotone B ∧
    IsMaximalMonotone (ofFun C) ∧
    (0 : ℝ) < 1 ∧ IsCocoercive (1 : ℝ) C ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 * 1 ∧
    (∀ t, harmonicStepSize t ∈ Set.Icc (0 : ℝ) 1) ∧
    ¬ Summable harmonicStepSize ∧
    Summable (fun t ↦ harmonicStepSize t ^ 2) ∧
    zeroSet (opAdd A (opAdd B (ofFun C))) = ∅ ∧
    Function.fixedPoints (davisYinOp A B C 1) = ∅ ∧
    (∀ n : ℕ, dysZ A B C 1 harmonicStepSize 0 n = - ∑ t ∈ Finset.range n, harmonicStepSize t) ∧
    Tendsto (dysZ A B C 1 harmonicStepSize 0) atTop atBot ∧
    (¬ ∃ zStar : ℝ, Tendsto (fun t ↦ toWeakSpace ℝ ℝ (dysZ A B C 1 harmonicStepSize 0 t))
      atTop (𝓝 (toWeakSpace ℝ ℝ zStar))) ∧
    (¬ ∃ xStar : ℝ, Tendsto (fun t ↦ toWeakSpace ℝ ℝ (dysXB A B C 1 harmonicStepSize 0 t))
      atTop (𝓝 (toWeakSpace ℝ ℝ xStar))) ∧
    (¬ ∃ xStar : ℝ, Tendsto (fun t ↦ toWeakSpace ℝ ℝ (dysXA A B C 1 harmonicStepSize 0 t))
      atTop (𝓝 (toWeakSpace ℝ ℝ xStar))) := by
  intro A B C
  have hC : IsCocoercive (1 : ℝ) C := isCocoercive_iff.mpr fun _ _ ↦ by simp [C]
  have hT : ∀ z : ℝ, davisYinOp A B C 1 z = z - 1 := fun z ↦ by
    rw [davisYinOp_apply]; simp only [A, B, C, resolvent_ofFun_zero, smul_eq_mul, one_mul]; ring
  have hzer : zeroSet (opAdd A (opAdd B (ofFun C))) = ∅ := by
    ext x
    simp only [A, B, C, opAdd_ofFun, zeroSet_ofFun, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    norm_num
  have hfix : Function.fixedPoints (davisYinOp A B C 1) = ∅ := by
    ext z; simp only [Function.mem_fixedPoints_iff, hT, Set.mem_empty_iff_false, iff_false]
    linarith
  have hz_eq : ∀ n : ℕ,
      dysZ A B C 1 harmonicStepSize 0 n = - ∑ t ∈ Finset.range n, harmonicStepSize t := by
    intro n; induction n with
    | zero => simp [dysZ_zero]
    | succ n ih =>
      rw [dysZ_succ_eq_km, hT, ih, Finset.sum_range_succ]; simp only [smul_eq_mul]; ring
  have hz_bot : Tendsto (dysZ A B C 1 harmonicStepSize 0) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_sum_harmonicStepSize_atTop).congr fun n ↦ (hz_eq n).symm
  have hxB_eq : dysXB A B C 1 harmonicStepSize 0 = dysZ A B C 1 harmonicStepSize 0 :=
    funext fun t ↦ by rw [dysXB_apply]; exact resolvent_ofFun_zero 1 _
  have hxA_bot : Tendsto (dysXA A B C 1 harmonicStepSize 0) atTop atBot := by
    have hEq : ∀ t, dysXA A B C 1 harmonicStepSize 0 t =
        dysZ A B C 1 harmonicStepSize 0 t - 1 := fun t ↦ by
      rw [dysXA_apply, dysXB_apply]
      simp only [A, B, C, resolvent_ofFun_zero, smul_eq_mul, one_mul]; ring
    exact (tendsto_atBot_mono (f := dysZ A B C 1 harmonicStepSize 0) (fun _ ↦ by linarith)
      hz_bot).congr fun t ↦ (hEq t).symm
  refine ⟨isMaximalMonotone_zero, isMaximalMonotone_zero,
    isMaximalMonotone_ofFun_of_isCocoercive hC zero_lt_one, zero_lt_one, hC, zero_lt_one,
    by norm_num, harmonicStepSize_mem_Icc, not_summable_harmonicStepSize,
    summable_sq_harmonicStepSize, hzer, hfix, hz_eq, hz_bot,
    not_exists_weak_limit_of_tendsto_atBot hz_bot,
    by rw [hxB_eq]; exact not_exists_weak_limit_of_tendsto_atBot hz_bot,
    not_exists_weak_limit_of_tendsto_atBot hxA_bot⟩

/-- Identity scaled-unitary (conjugate-symmetric) transform on `dims112`. -/
def idTransform112 : ScaledUnitaryTransform dims112 where
  scale _ := 1
  scale_pos _ := zero_lt_one
  unitaryMat _ := 1
  unitary_mul_conjTranspose _ := by simp
  conjTranspose_mul_unitary _ := by simp

private lemma idTransform112_compositeScale : idTransform112.compositeScale = 1 := by
  simp [ScaledUnitaryTransform.compositeScale_def, idTransform112]

private lemma isConjSymmetric_idTransform112 : IsConjSymmetric idTransform112 :=
  (isConjSymmetric_iff idTransform112).mpr
    ⟨⟨fun _ ↦ id, fun _ _ ↦ rfl, fun _ i j ↦ by
      by_cases hij : i = j <;> simp [idTransform112, hij]⟩⟩

private lemma transformR_idTransform112 (A : TensorSpace dims112) :
    transformR idTransform112 A = realToComplexTensor A := by
  ext idx
  rw [transformR_def, transformC_def, WithLp.ofLp_toLp]
  have hmat : higherModeMatrices idTransform112.transformMat = fun _ ↦ 1 := by
    funext d
    by_cases hd : 2 ≤ d.1
    · rw [higherModeMatrices_def]
      simp [hd, ScaledUnitaryTransform.transformMat_def, idTransform112]
    · exact higherModeMatrices_of_lt _ (by omega)
  rw [hmat, Matrix.multilinearContract_one]

/-- Strict partial observation mask observing mode-3 slice 0 and leaving slice 1 unobserved. -/
def firstSliceObsMask : Set (TensorIdx dims112) := {idx | idx 2 = 0}

theorem firstSliceObsMask_def :
    firstSliceObsMask = {idx : TensorIdx dims112 | idx 2 = 0} := by rfl

/-- Constant shift tensor $c \in \mathbb{R}^{1 \times 1 \times 2}$ with $c_{0,0,0} = 0$ and
$c_{0,0,1} = 100$. -/
noncomputable def unobservedShiftTensor : TensorSpace dims112 :=
  WithLp.toLp 2 fun idx ↦ if idx 2 = 0 then (0 : ℝ) else 100

theorem unobservedShiftTensor_def :
    unobservedShiftTensor =
      WithLp.toLp 2 fun idx ↦ if idx 2 = 0 then (0 : ℝ) else 100 := by rfl

@[simp] theorem unobservedShiftTensor_apply (idx : TensorIdx dims112) :
    unobservedShiftTensor idx = if idx 2 = 0 then (0 : ℝ) else 100 := by rfl

/-- Isometric (hence $k$-SPC for every $k \in (0, 1)$) constant-shift denoiser
$\mathrm{D}_\sigma(\mathcal{X}) = \mathcal{X} - c$ on $\mathbb{R}^{1 \times 1 \times 2}$. -/
noncomputable def constShiftDenoiser (X : TensorSpace dims112) : TensorSpace dims112 :=
  X - unobservedShiftTensor

theorem constShiftDenoiser_def (X : TensorSpace dims112) :
    constShiftDenoiser X = X - unobservedShiftTensor := by rfl

private lemma gtctv_idTransform112_abs_eq (X : TensorSpace dims112) :
    gtctv (by omega) idTransform112 abs {2} X = 2 * |X (idx112 1) - X (idx112 0)| := by
  rw [gtctv_def, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
    tensorFPenalty_eq, idTransform112_compositeScale, one_pow, inv_one, one_mul,
    ← Equiv.sum_comp face112Equiv, Fin.sum_univ_two, face112Equiv_apply, face112Equiv_apply]
  have hslice : ∀ b : Fin 2,
      matrixFPenalty abs
        (faceSlice (by omega) (WithLp.ofLp (transformR idTransform112 (modeGrad 2 X)))
          (face112 b)) = |modeGrad 2 X (idx112 b)| := fun b ↦ by
    rw [matrixFPenalty_def, sum_fin_one _ (by decide), Fin.val_mk, singularValues_one_by_one,
      transformR_idTransform112, faceSlice_apply, mkTensorIdx_112, realToComplexTensor_apply,
      Complex.norm_real, Real.norm_eq_abs, abs_abs]
  have hupd0 : Function.update (idx112 0) 2 (idx112 0 2 + 1) = idx112 1 := by
    funext ⟨dv, hdv⟩; match dv, hdv with
    | 0, _ => apply Fin.ext; simp [idx112]
    | 1, _ => apply Fin.ext; simp [idx112]
    | 2, _ => simp [idx112]
  have hupd1 : Function.update (idx112 1) 2 (idx112 1 2 + 1) = idx112 0 := by
    funext ⟨dv, hdv⟩; match dv, hdv with
    | 0, _ => apply Fin.ext; simp [idx112]
    | 1, _ => apply Fin.ext; simp [idx112]
    | 2, _ => simp [idx112]
  rw [hslice 0, hslice 1, modeGrad_apply, modeGrad_apply, hupd0, hupd1,
    abs_sub_comm (X (idx112 0))]
  ring

private lemma subgradient_gtctv112_ge_neg_two {X gB : TensorSpace dims112}
    (hgB : gB ∈ TauCeti.subdifferential (innerₗ (TensorSpace dims112))
      (gtctvShifted (by omega) idTransform112 abs {2} 0) X) :
    (-2 : ℝ) ≤ gB (idx112 1) := by
  have hshift : gtctvShifted (by omega) idTransform112 abs {2} 0 =
      fun W : TensorSpace dims112 ↦ ((gtctv (by omega) idTransform112 abs {2} W : ℝ) : EReal) :=
    funext fun _ ↦ by simp [gtctvShifted_def]
  rw [hshift, TauCeti.mem_subdifferential_coe_iff] at hgB
  let e₁ : TensorSpace dims112 := EuclideanSpace.single (idx112 1) (1 : ℝ)
  have hineq := hgB (X - e₁)
  rw [innerₗ_apply_apply, sub_sub_cancel_left, inner_neg_left,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul] at hineq
  have hX := gtctv_idTransform112_abs_eq X
  have hXe : gtctv (by omega) idTransform112 abs {2} (X - e₁) =
      2 * |(X (idx112 1) - X (idx112 0)) + (-1)| := by
    rw [gtctv_idTransform112_abs_eq]
    have hne : idx112 0 ≠ idx112 1 := fun h ↦ by
      have := congrFun h 2; simp [idx112] at this
    have h0 : (X - e₁) (idx112 0) = X (idx112 0) := by
      simp [e₁, EuclideanSpace.single, hne]
    have h1 : (X - e₁) (idx112 1) = X (idx112 1) - 1 := by
      simp [e₁, EuclideanSpace.single]
    rw [h0, h1]; congr 2; ring
  have habs : |(X (idx112 1) - X (idx112 0)) + (-1)| ≤ |X (idx112 1) - X (idx112 0)| + 1 := by
    simpa using abs_add_le (X (idx112 1) - X (idx112 0)) (-1)
  linarith

private lemma not_exists_weak_limit_tensor112_of_coord_atBot {u : ℕ → TensorSpace dims112}
    (hu : Tendsto (fun t ↦ u t (idx112 1)) atTop atBot) :
    ¬ ∃ w : TensorSpace dims112,
      Tendsto (fun t ↦ toWeakSpace ℝ (TensorSpace dims112) (u t)) atTop
        (𝓝 (toWeakSpace ℝ (TensorSpace dims112) w)) := by
  rintro ⟨w, hw⟩
  let e₁ : TensorSpace dims112 := EuclideanSpace.single (idx112 1) (1 : ℝ)
  have hlim : Tendsto (fun t ↦ u t (idx112 1)) atTop (𝓝 (w (idx112 1))) := by
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ e₁)
    simp only [innerSL_apply_apply, e₁, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_trivial, one_mul] at hev
    exact hev
  obtain ⟨t, ht1, ht2⟩ :=
    ((hu.eventually (Iio_mem_atBot (w (idx112 1) - 1))).and
      (hlim.eventually (Ioi_mem_nhds (show w (idx112 1) - 1 < w (idx112 1) by linarith)))).exists
  linarith

/-- **Counterexample 2b (Corollary 8, `main.tex` L565–571)**:
on $\mathbb{R}^{1 \times 1 \times 2}$ with conjugate-symmetric transform `idTransform112`,
Abs-TCTV ($\Gamma = \{2\}$, $f = |\cdot|$, $\mu = 0$), strict partial observation mask
`firstSliceObsMask`, $\mathcal{Y} = 0$, $\alpha = 1$, $(1/2)$-SPC denoiser `constShiftDenoiser`,
$\tau = 1/2 \in (0, (2 - 2k)/\alpha)$, and $\lambda_t = 1/(t+1)$, all standing and local
hypotheses of Corollary 8 hold, yet Eq. (10) has no
solution, $\mathrm{Fix}(\mathrm{T}) = \emptyset$, and for every initial point $\mathcal{Z}_0$
none of the DYS iterate sequences converges weakly. -/
theorem counterexample_coro_convergence :
    let A_op := TauCeti.subdifferential (innerₗ (TensorSpace dims112))
      (dataIndicator (0 : TensorSpace dims112) firstSliceObsMask)
    let B_op := TauCeti.subdifferential (innerₗ (TensorSpace dims112))
      (gtctvShifted (by omega) idTransform112 abs {2} 0)
    let C_op : TensorSpace dims112 → TensorSpace dims112 :=
      fun X ↦ (1 : ℝ) • (X - constShiftDenoiser X)
    IsConjSymmetric idTransform112 ∧
    ({2} : Finset (Fin 3)).Nonempty ∧
    firstSliceObsMask.Nonempty ∧
    firstSliceObsMaskᶜ.Nonempty ∧
    IsWeaklyConvex (4 * 0) (gtctv (by omega) idTransform112 abs {2}) ∧
    IsMaximalMonotone A_op ∧
    IsMaximalMonotone B_op ∧
    IsStrictlyPseudoContractive (1 / 2 : ℝ) constShiftDenoiser ∧
    IsCocoercive (((1 - (1 / 2 : ℝ)) / 2) / 1) C_op ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < (2 - 2 * (1 / 2 : ℝ)) / 1 ∧
    (∀ t, harmonicStepSize t ∈ Set.Icc (0 : ℝ) 1) ∧
    ¬ Summable harmonicStepSize ∧
    Summable (fun t ↦ harmonicStepSize t ^ 2) ∧
    zeroSet (opAdd A_op (opAdd B_op (ofFun C_op))) = ∅ ∧
    Function.fixedPoints (davisYinOp A_op B_op C_op (1 / 2)) = ∅ ∧
    ∀ z₀ : TensorSpace dims112,
      (¬ ∃ zStar : TensorSpace dims112,
        Tendsto (fun t ↦ toWeakSpace ℝ (TensorSpace dims112)
          (dysZ A_op B_op C_op (1 / 2) harmonicStepSize z₀ t))
          atTop (𝓝 (toWeakSpace ℝ (TensorSpace dims112) zStar))) ∧
      (¬ ∃ xStar : TensorSpace dims112,
        Tendsto (fun t ↦ toWeakSpace ℝ (TensorSpace dims112)
          (dysXB A_op B_op C_op (1 / 2) harmonicStepSize z₀ t))
          atTop (𝓝 (toWeakSpace ℝ (TensorSpace dims112) xStar))) ∧
      (¬ ∃ xStar : TensorSpace dims112,
        Tendsto (fun t ↦ toWeakSpace ℝ (TensorSpace dims112)
          (dysXA A_op B_op C_op (1 / 2) harmonicStepSize z₀ t))
          atTop (𝓝 (toWeakSpace ℝ (TensorSpace dims112) xStar))) := by
  intro A_op B_op C_op
  have hA : IsMaximalMonotone A_op :=
    isMaximalMonotone_subdifferential_dataIndicator 0 firstSliceObsMask
  have hB : IsMaximalMonotone B_op :=
    isMaximalMonotone_subdifferential_gtctvShifted (by omega) idTransform112
      (Finset.singleton_nonempty 2) le_rfl convexOn_abs_add_zero_Ici monotoneOn_abs_add_zero_Ici
  have hD : IsStrictlyPseudoContractive (1 / 2 : ℝ) constShiftDenoiser := by
    rw [isStrictlyPseudoContractive_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun X Y ↦ ?_⟩
    rw [show constShiftDenoiser X - constShiftDenoiser Y = X - Y by
      simp only [constShiftDenoiser_def]; abel]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (sq_nonneg ‖(X - constShiftDenoiser X) - (Y - constShiftDenoiser Y)‖)]
  have hC : IsCocoercive (((1 - (1 / 2 : ℝ)) / 2) / 1) C_op :=
    isCocoercive_smul hD.isCocoercive_id_sub zero_lt_one
  have hC_eq : ∀ X, C_op X = unobservedShiftTensor := fun X ↦ by
    simp only [C_op, constShiftDenoiser_def, one_smul]; abel
  have hnot_mem : idx112 1 ∉ firstSliceObsMask := by
    simp [firstSliceObsMask_def, idx112_two]
  have hzer : zeroSet (opAdd A_op (opAdd B_op (ofFun C_op))) = ∅ := by
    ext X
    simp only [Set.mem_empty_iff_false, iff_false, mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff]
    rintro ⟨gA, hgA, w, ⟨gB, hgB, u, rfl, rfl⟩, hsum⟩
    have hgA1 : gA (idx112 1) = 0 := by
      have h := congrArg (fun T : TensorSpace dims112 ↦ T (idx112 1))
        (mem_subdifferential_dataIndicator_iff_maskProjCompl_eq_zero.mp hgA).2
      rwa [maskProjCompl_apply_of_notMem gA hnot_mem] at h
    have hgB1 := subgradient_gtctv112_ge_neg_two hgB
    have hsum1 := congrArg (fun T : TensorSpace dims112 ↦ T (idx112 1)) hsum
    simp only [PiLp.add_apply, PiLp.zero_apply, hC_eq, unobservedShiftTensor_apply, idx112_two,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at hsum1
    linarith
  have hfix : Function.fixedPoints (davisYinOp A_op B_op C_op (1 / 2)) = ∅ := by
    ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
    have hmem := mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C_op (by norm_num) hz
    rw [hzer] at hmem; exact hmem
  have hdiv : ∀ z₀ : TensorSpace dims112,
      (¬ ∃ zStar : TensorSpace dims112,
        Tendsto (fun t ↦ toWeakSpace ℝ (TensorSpace dims112)
          (dysZ A_op B_op C_op (1 / 2) harmonicStepSize z₀ t))
          atTop (𝓝 (toWeakSpace ℝ (TensorSpace dims112) zStar))) ∧
      (¬ ∃ xStar : TensorSpace dims112,
        Tendsto (fun t ↦ toWeakSpace ℝ (TensorSpace dims112)
          (dysXB A_op B_op C_op (1 / 2) harmonicStepSize z₀ t))
          atTop (𝓝 (toWeakSpace ℝ (TensorSpace dims112) xStar))) ∧
      (¬ ∃ xStar : TensorSpace dims112,
        Tendsto (fun t ↦ toWeakSpace ℝ (TensorSpace dims112)
          (dysXA A_op B_op C_op (1 / 2) harmonicStepSize z₀ t))
          atTop (𝓝 (toWeakSpace ℝ (TensorSpace dims112) xStar))) := fun z₀ ↦ by
    have hxB_bound : ∀ z : TensorSpace dims112,
        resolvent B_op (1 / 2) z (idx112 1) ≤ z (idx112 1) + 1 := fun z ↦ by
      have hge := subgradient_gtctv112_ge_neg_two
        (hB.sub_resolvent_mem (show (0 : ℝ) < 1 / 2 by norm_num) z)
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hge; linarith
    have hstep_bound : ∀ t : ℕ,
        dysXA A_op B_op C_op (1 / 2) harmonicStepSize z₀ t (idx112 1) -
          dysXB A_op B_op C_op (1 / 2) harmonicStepSize z₀ t (idx112 1) ≤ -49 := fun t ↦ by
      set zt := dysZ A_op B_op C_op (1 / 2) harmonicStepSize z₀ t
      rw [dysXA_apply, dysXB_apply,
        resolvent_subdifferential_dataIndicator 0 firstSliceObsMask (by norm_num)]
      have hxA1 :
          (maskProj firstSliceObsMask (0 : TensorSpace dims112) +
            maskProjCompl firstSliceObsMask
              ((2 : ℝ) • resolvent B_op (1 / 2) zt - zt -
                (1 / 2 : ℝ) • C_op (resolvent B_op (1 / 2) zt))) (idx112 1) =
          2 * resolvent B_op (1 / 2) zt (idx112 1) - zt (idx112 1) - 50 := by
        rw [PiLp.add_apply, map_zero, PiLp.zero_apply, zero_add,
          maskProjCompl_apply_of_notMem _ hnot_mem, PiLp.sub_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.smul_apply, hC_eq, unobservedShiftTensor_apply]
        simp only [idx112_two, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, smul_eq_mul]
        ring
      rw [hxA1]; linarith [hxB_bound zt]
    have hz_le : ∀ n : ℕ,
        dysZ A_op B_op C_op (1 / 2) harmonicStepSize z₀ n (idx112 1) ≤
          z₀ (idx112 1) - 49 * ∑ t ∈ Finset.range n, harmonicStepSize t := by
      intro n; induction n with
      | zero => simp [dysZ_zero]
      | succ n ih =>
        rw [dysZ_succ_eq_add_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          Finset.sum_range_succ]
        have hmul := mul_le_mul_of_nonneg_left (hstep_bound n) (harmonicStepSize_mem_Icc n).1
        linarith
    have hlin_bot :
        Tendsto (fun n ↦ z₀ (idx112 1) - 49 * ∑ t ∈ Finset.range n, harmonicStepSize t)
          atTop atBot :=
      ((tendsto_neg_atTop_atBot.comp
          (tendsto_sum_harmonicStepSize_atTop.const_mul_atTop
            (show (0 : ℝ) < 49 by norm_num))).atBot_add
        (tendsto_const_nhds (x := z₀ (idx112 1)))).congr fun _ ↦ by
          dsimp only [Function.comp_apply]; ring
    have hz_bot :
        Tendsto (fun n ↦ dysZ A_op B_op C_op (1 / 2) harmonicStepSize z₀ n (idx112 1))
          atTop atBot := tendsto_atBot_mono hz_le hlin_bot
    have hxB_bot :
        Tendsto (fun n ↦ dysXB A_op B_op C_op (1 / 2) harmonicStepSize z₀ n (idx112 1))
          atTop atBot :=
      tendsto_atBot_mono (fun n ↦ by rw [dysXB_apply]; exact hxB_bound _)
        (hz_bot.atBot_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hxA_bot :
        Tendsto (fun n ↦ dysXA A_op B_op C_op (1 / 2) harmonicStepSize z₀ n (idx112 1))
          atTop atBot :=
      tendsto_atBot_mono (fun n ↦ by linarith [hstep_bound n])
        (hxB_bot.atBot_add (tendsto_const_nhds (x := (-49 : ℝ))))
    exact ⟨not_exists_weak_limit_tensor112_of_coord_atBot hz_bot,
      not_exists_weak_limit_tensor112_of_coord_atBot hxB_bot,
      not_exists_weak_limit_tensor112_of_coord_atBot hxA_bot⟩
  refine ⟨isConjSymmetric_idTransform112, Finset.singleton_nonempty 2,
    ⟨idx112 0, by simp [firstSliceObsMask_def, idx112_two]⟩, ⟨idx112 1, hnot_mem⟩,
    by simpa only [mul_zero] using
      isWeaklyConvex_gtctv_abs (by omega) idTransform112 (Finset.singleton_nonempty 2),
    hA, hB, hD, hC, by norm_num, by norm_num, harmonicStepSize_mem_Icc,
    not_summable_harmonicStepSize, summable_sq_harmonicStepSize, hzer, hfix, hdiv⟩

end Counterexample2

/-! ### 3. Counterexamples to Real Theorem 1 (`t-SVD`) & Real Lemma 6 -/

section Counterexample3

/-- Explicit $2 \times 2$ complex unitary matrix
$\mathbf{U}_3 = \frac{1}{\sqrt{5}} \begin{pmatrix} 2 & i \\ i & 2 \end{pmatrix}$ that is not
conjugate-symmetric. -/
noncomputable def nonConjSymmMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * if i = j then (2 : ℂ) else Complex.I

theorem nonConjSymmMat_def :
    nonConjSymmMat =
      Matrix.of fun i j ↦ (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * if i = j then (2 : ℂ) else Complex.I := by
  rfl

@[simp] theorem nonConjSymmMat_apply (i j : Fin 2) :
    nonConjSymmMat i j =
      (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * if i = j then (2 : ℂ) else Complex.I := by rfl

/-- Right unitarity $\mathbf{U}_3 \mathbf{U}_3^* = \mathbf{I}_2$. -/
theorem nonConjSymmMat_mul_conjTranspose : nonConjSymmMat * nonConjSymmMatᴴ = 1 := by
  have hsq : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, nonConjSymmMat_apply,
      Matrix.one_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  · rw [Complex.ofReal_inv]; field_simp [hne]; rw [Complex.I_sq]; linear_combination -hsq
  · rw [Complex.ofReal_inv]; field_simp [hne]; ring
  · rw [Complex.ofReal_inv]; field_simp [hne]; ring
  · rw [Complex.ofReal_inv]; field_simp [hne]; rw [Complex.I_sq]; linear_combination -hsq

/-- Left unitarity $\mathbf{U}_3^* \mathbf{U}_3 = \mathbf{I}_2$. -/
theorem conjTranspose_mul_nonConjSymmMat : nonConjSymmMatᴴ * nonConjSymmMat = 1 := by
  have hsymm : nonConjSymmMatᵀ = nonConjSymmMat := by
    ext i j; simp only [Matrix.transpose_apply, nonConjSymmMat_apply, eq_comm]
  have htr := congrArg Matrix.transpose nonConjSymmMat_mul_conjTranspose
  rw [Matrix.transpose_mul, Matrix.transpose_one, hsymm] at htr
  have hconj : nonConjSymmMatᴴᵀ = nonConjSymmMatᴴ := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, nonConjSymmMat_apply,
      eq_comm]
  rwa [hconj] at htr

/-- Valid scaled-unitary transform on `dims112` with mode-3 unitary matrix `nonConjSymmMat` and
composite scale $l = 1$. -/
noncomputable def nonConjSymmTransform : ScaledUnitaryTransform dims112 where
  scale _ := 1
  scale_pos _ := zero_lt_one
  unitaryMat d := nonConjSymmMat.submatrix
    (Fin.cast (higherMode_dim112 d)) (Fin.cast (higherMode_dim112 d))
  unitary_mul_conjTranspose d :=
    submatrix_finCast_mul_eq_one (higherMode_dim112 d) _ _ nonConjSymmMat_mul_conjTranspose
  conjTranspose_mul_unitary d :=
    submatrix_finCast_mul_eq_one (higherMode_dim112 d) _ _ conjTranspose_mul_nonConjSymmMat

/-- `nonConjSymmTransform` is not conjugate-symmetric. -/
theorem not_isConjSymmetric_nonConjSymmTransform : ¬ IsConjSymmetric nonConjSymmTransform := by
  rw [isConjSymmetric_iff]
  rintro ⟨σ⟩
  let d : HigherMode 3 := ⟨⟨2, by omega⟩, le_rfl⟩
  have h := congrArg Complex.im (σ.star_unitaryMat d 0 1)
  have hpos : (0 : ℝ) < Real.sqrt 5 / 5 := by positivity
  have hlhs : (star (nonConjSymmTransform.unitaryMat d 0 1)).im = -(Real.sqrt 5 / 5) := by
    change (star (nonConjSymmMat 0 1)).im = -(Real.sqrt 5 / 5)
    simp [nonConjSymmMat_apply]
  rw [hlhs] at h
  generalize hr : σ.inv d 0 = r at h
  fin_cases r
  · change -(Real.sqrt 5 / 5) = (nonConjSymmMat 0 1).im at h
    simp [nonConjSymmMat_apply] at h; linarith
  · change -(Real.sqrt 5 / 5) = (nonConjSymmMat 1 1).im at h
    simp [nonConjSymmMat_apply] at h

/-- Real witness tensor $\mathcal{T} \in \mathbb{R}^{1 \times 1 \times 2}$ with
$\mathcal{T}_{0,0,0} = 1$ and $\mathcal{T}_{0,0,1} = 0$. -/
noncomputable def unitFirstSliceTensor : TensorSpace dims112 :=
  WithLp.toLp 2 fun idx ↦ if idx 2 = 0 then (1 : ℝ) else 0

theorem unitFirstSliceTensor_def :
    unitFirstSliceTensor = WithLp.toLp 2 fun idx ↦ if idx 2 = 0 then (1 : ℝ) else 0 := by rfl

@[simp] theorem unitFirstSliceTensor_apply (idx : TensorIdx dims112) :
    unitFirstSliceTensor idx = if idx 2 = 0 then (1 : ℝ) else 0 := by rfl

private lemma nonConjSymmTransform_compositeScale : nonConjSymmTransform.compositeScale = 1 := by
  simp [ScaledUnitaryTransform.compositeScale_def, nonConjSymmTransform]

private lemma faceSlice_transformC_nonConjSymm (A : ComplexTensorSpace dims112) (b : Fin 2) :
    faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform A)) (face112 b) 0 0 =
      nonConjSymmMat b 0 * A (idx112 0) + nonConjSymmMat b 1 * A (idx112 1) := by
  rw [faceSlice_transformC_apply, ← Equiv.sum_comp face112Equiv, Fin.sum_univ_two,
    face112Equiv_apply, face112Equiv_apply]
  simp only [prod_higherMode3, ScaledUnitaryTransform.transformMat_def, nonConjSymmTransform,
    Complex.ofReal_one, one_smul, Matrix.submatrix_apply, face112, Fin.cast_cast, Fin.cast_refl,
    id_eq, faceSlice_apply, mkTensorIdx_112]

private lemma faceSlice_invTransformC_nonConjSymm (B : ComplexTensorSpace dims112) (b : Fin 2) :
    faceSlice (by omega) (WithLp.ofLp (invTransformC nonConjSymmTransform B)) (face112 b) 0 0 =
      nonConjSymmMatᴴ b 0 * B (idx112 0) + nonConjSymmMatᴴ b 1 * B (idx112 1) := by
  rw [faceSlice_invTransformC_apply, ← Equiv.sum_comp face112Equiv, Fin.sum_univ_two,
    face112Equiv_apply, face112Equiv_apply]
  simp only [prod_higherMode3, ScaledUnitaryTransform.invTransformMat_def, nonConjSymmTransform,
    inv_one, Complex.ofReal_one, one_smul, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    face112, Fin.cast_cast, Fin.cast_refl, id_eq, faceSlice_apply, mkTensorIdx_112]

private lemma transformR_unitFirstSliceTensor_slice0 :
    faceSlice (by omega) (WithLp.ofLp (transformR nonConjSymmTransform unitFirstSliceTensor))
      (face112 0) 0 0 = ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
  rw [transformR_def, faceSlice_transformC_nonConjSymm]
  simp [realToComplexTensor_apply, unitFirstSliceTensor_apply, idx112_two, nonConjSymmMat_apply,
    div_eq_mul_inv, mul_comm]

private lemma transformR_unitFirstSliceTensor_slice1 :
    faceSlice (by omega) (WithLp.ofLp (transformR nonConjSymmTransform unitFirstSliceTensor))
      (face112 1) 0 0 = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * Complex.I := by
  rw [transformR_def, faceSlice_transformC_nonConjSymm]
  simp [realToComplexTensor_apply, unitFirstSliceTensor_apply, idx112_two, nonConjSymmMat_apply]

private lemma singularValue_unitFirstSliceTensor_slice0 :
    (Matrix.toEuclideanLin
      (faceSlice (by omega) (WithLp.ofLp (transformR nonConjSymmTransform unitFirstSliceTensor))
        (face112 0))).singularValues 0 = 2 / Real.sqrt 5 := by
  rw [singularValues_one_by_one, transformR_unitFirstSliceTensor_slice0, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma singularValue_unitFirstSliceTensor_slice1 :
    (Matrix.toEuclideanLin
      (faceSlice (by omega) (WithLp.ofLp (transformR nonConjSymmTransform unitFirstSliceTensor))
        (face112 1))).singularValues 0 = (Real.sqrt 5)⁻¹ := by
  rw [singularValues_one_by_one, transformR_unitFirstSliceTensor_slice1, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Counterexample 3a (Real t-SVD, `main.tex` L227–229)**:
for the valid scaled-unitary (non-conjugate-symmetric) transform `nonConjSymmTransform` on
$\mathbb{R}^{1 \times 1 \times 2}$ and real tensor `unitFirstSliceTensor`, there exists no real
tensor $\mathcal{S} \in \mathbb{R}^{1 \times 1 \times 2}$ whose transform-domain face-slice
diagonals equal the singular values $(2 / \sqrt{5}, 1 / \sqrt{5})$ of
$\mathfrak{L}(\mathcal{T})$. -/
theorem counterexample_real_tSVD_without_conjSymm :
    nonConjSymmTransform.compositeScale = 1 ∧
    ¬ IsConjSymmetric nonConjSymmTransform ∧
    ¬ ∃ S : TensorSpace dims112,
      ∀ (k : FaceIdx dims112) (i : Fin (min 1 1)),
        faceSlice (by omega) (WithLp.ofLp (transformR nonConjSymmTransform S)) k
            (Fin.castLE (min_le_left 1 1) i) (Fin.castLE (min_le_right 1 1) i) =
          ((Matrix.toEuclideanLin
              (faceSlice (by omega)
                (WithLp.ofLp (transformR nonConjSymmTransform unitFirstSliceTensor))
                k)).singularValues i : ℂ) := by
  refine ⟨nonConjSymmTransform_compositeScale, not_isConjSymmetric_nonConjSymmTransform, ?_⟩
  rintro ⟨S, hS⟩
  have hS0 : transformR nonConjSymmTransform S (idx112 0) = ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
    have h := hS (face112 0) ⟨0, by omega⟩
    simpa only [faceSlice_apply, mkTensorIdx_112, singularValue_unitFirstSliceTensor_slice0] using h
  have hS1 : transformR nonConjSymmTransform S (idx112 1) = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) := by
    have h := hS (face112 1) ⟨0, by omega⟩
    simpa only [faceSlice_apply, mkTensorIdx_112, singularValue_unitFirstSliceTensor_slice1] using h
  have hinv : realToComplexTensor S =
      invTransformC nonConjSymmTransform (transformR nonConjSymmTransform S) := by
    rw [transformR_def, invTransformC_transformC]
  have hval := congrArg (fun X : ComplexTensorSpace dims112 ↦
    (faceSlice (by omega) (WithLp.ofLp X) (face112 0) 0 0).im) hinv
  rw [faceSlice_invTransformC_nonConjSymm, hS0, hS1, faceSlice_apply, mkTensorIdx_112,
    realToComplexTensor_apply, Complex.ofReal_im] at hval
  have him : (nonConjSymmMatᴴ 0 0 * ((2 / Real.sqrt 5 : ℝ) : ℂ) +
      nonConjSymmMatᴴ 0 1 * (((Real.sqrt 5)⁻¹ : ℝ) : ℂ)).im = -(1 / 5 : ℝ) := by
    simp only [Matrix.conjTranspose_apply, nonConjSymmMat_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]; rw [hsq]; ring
  rw [him] at hval; norm_num at hval

/-- Soft-thresholding proximal operator $\mathrm{Prox}_{\eta |\cdot|}(t) = \max(t - \eta, 0)$ for
$t \ge 0$ and $\eta > 0$. -/
def softThresholding (η t : ℝ) : ℝ := max (t - η) 0

theorem softThresholding_def (η t : ℝ) : softThresholding η t = max (t - η) 0 := by rfl

/-- Complex $\mathrm{t\text{-}SVF}_{\eta |\cdot|}(\mathcal{T})$ tensor for `nonConjSymmTransform`,
`unitFirstSliceTensor`, and $\eta = (2 \sqrt{5})^{-1}$, given in the transform domain by
$(3 / (2 \sqrt{5}), i / (2 \sqrt{5}))$. -/
noncomputable def nonConjSymmShrinkageTarget : ComplexTensorSpace dims112 :=
  invTransformC nonConjSymmTransform <|
    WithLp.toLp 2 fun idx ↦
      if idx 2 = 0 then ((3 / (2 * Real.sqrt 5) : ℝ) : ℂ)
      else (((2 * Real.sqrt 5)⁻¹ : ℝ) : ℂ) * Complex.I

theorem nonConjSymmShrinkageTarget_def :
    nonConjSymmShrinkageTarget =
      invTransformC nonConjSymmTransform
        (WithLp.toLp 2 fun idx ↦
          if idx 2 = 0 then ((3 / (2 * Real.sqrt 5) : ℝ) : ℂ)
          else (((2 * Real.sqrt 5)⁻¹ : ℝ) : ℂ) * Complex.I) := by rfl

private lemma softThresholding_prox_min {η : ℝ} (hη : 0 < η) {t s : ℝ} (ht : 0 ≤ t) :
    |softThresholding η t| + (2 * η)⁻¹ * (softThresholding η t - t) ^ 2 ≤
      |s| + (2 * η)⁻¹ * (s - t) ^ 2 := by
  have h2η : 0 < 2 * η := by positivity
  rw [softThresholding_def]
  rcases le_or_gt η t with hle | hlt
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    have hs : s ≤ |s| := le_abs_self s
    have hid :
        (s + (2 * η)⁻¹ * (s - t) ^ 2) - ((t - η) + (2 * η)⁻¹ * (t - η - t) ^ 2) =
          (2 * η)⁻¹ * (s - (t - η)) ^ 2 := by field_simp [h2η.ne']; ring
    have hnn : 0 ≤ (2 * η)⁻¹ * (s - (t - η)) ^ 2 := by positivity
    linarith
  · rw [max_eq_right (by linarith), abs_zero, zero_add, zero_sub, neg_sq]
    have hdiff :
        (|s| + (2 * η)⁻¹ * (s - t) ^ 2) - (2 * η)⁻¹ * t ^ 2 =
          (2 * η)⁻¹ * s ^ 2 + (|s| - (t / η) * s) := by field_simp [h2η.ne']; ring
    have h1 : t / η ≤ 1 := (div_le_one hη).mpr hlt.le
    have h2 : (t / η) * s ≤ |s| :=
      (mul_le_mul_of_nonneg_left (le_abs_self s) (div_nonneg ht hη.le)).trans
        (by nlinarith [abs_nonneg s])
    have hnn : 0 ≤ (2 * η)⁻¹ * s ^ 2 := by positivity
    linarith

private lemma complex_soft_quad_real {z : ℂ} {η r : ℝ} (hη : 0 < η) :
    (r - η) + (2 * η)⁻¹ * ‖((r - η : ℝ) : ℂ) - (r : ℂ)‖ ^ 2 +
        (2 * η)⁻¹ * ‖z - ((r - η : ℝ) : ℂ)‖ ^ 2 ≤
      ‖z‖ + (2 * η)⁻¹ * ‖z - (r : ℂ)‖ ^ 2 := by
  have h2η : 0 < 2 * η := by positivity
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hnorm1 : ‖((r - η : ℝ) : ℂ) - (r : ℂ)‖ ^ 2 = η ^ 2 := by
    rw [show ((r - η : ℝ) : ℂ) - (r : ℂ) = ((-η : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos hη]
  have hnorm2 : ‖z - (r : ℂ)‖ ^ 2 - ‖z - ((r - η : ℝ) : ℂ)‖ ^ 2 =
      η ^ 2 - 2 * η * (z.re - (r - η)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [hnorm1]
  have hsub : (2 * η)⁻¹ * ‖z - (r : ℂ)‖ ^ 2 - (2 * η)⁻¹ * ‖z - ((r - η : ℝ) : ℂ)‖ ^ 2 =
      (2 * η)⁻¹ * η ^ 2 - (z.re - (r - η)) := by
    rw [← mul_sub, hnorm2]; field_simp [h2η.ne']
  linarith

private lemma complex_soft_quad_imag {z : ℂ} {η r : ℝ} (hη : 0 < η) :
    (r - η) + (2 * η)⁻¹ * ‖((r - η : ℝ) : ℂ) * Complex.I - (r : ℂ) * Complex.I‖ ^ 2 +
        (2 * η)⁻¹ * ‖z - ((r - η : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤
      ‖z‖ + (2 * η)⁻¹ * ‖z - (r : ℂ) * Complex.I‖ ^ 2 := by
  have h2η : 0 < 2 * η := by positivity
  have him : z.im ≤ ‖z‖ := Complex.im_le_norm z
  have hnorm1 : ‖((r - η : ℝ) : ℂ) * Complex.I - (r : ℂ) * Complex.I‖ ^ 2 = η ^ 2 := by
    rw [show ((r - η : ℝ) : ℂ) * Complex.I - (r : ℂ) * Complex.I =
        ((-η : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hη]
  have hnorm2 :
      ‖z - (r : ℂ) * Complex.I‖ ^ 2 - ‖z - ((r - η : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        η ^ 2 - 2 * η * (z.im - (r - η)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hnorm1]
  have hsub :
      (2 * η)⁻¹ * ‖z - (r : ℂ) * Complex.I‖ ^ 2 -
          (2 * η)⁻¹ * ‖z - ((r - η : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        (2 * η)⁻¹ * η ^ 2 - (z.im - (r - η)) := by
    rw [← mul_sub, hnorm2]; field_simp [h2η.ne']
  linarith

private lemma nonConjSymmShrinkageTarget_obj_quad (G : ComplexTensorSpace dims112) :
    let η : ℝ := (2 * Real.sqrt 5)⁻¹
    tensorFPenaltyC (by omega) nonConjSymmTransform abs nonConjSymmShrinkageTarget +
        (2 * η)⁻¹ * ‖nonConjSymmShrinkageTarget - realToComplexTensor unitFirstSliceTensor‖ ^ 2 +
        (2 * η)⁻¹ * ‖G - nonConjSymmShrinkageTarget‖ ^ 2 ≤
      tensorFPenaltyC (by omega) nonConjSymmTransform abs G +
        (2 * η)⁻¹ * ‖G - realToComplexTensor unitFirstSliceTensor‖ ^ 2 := by
  intro η
  have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have hGhat :
      transformC nonConjSymmTransform nonConjSymmShrinkageTarget =
        WithLp.toLp 2 fun idx ↦
          if idx 2 = 0 then ((3 / (2 * Real.sqrt 5) : ℝ) : ℂ)
          else (((2 * Real.sqrt 5)⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [nonConjSymmShrinkageTarget_def, transformC_invTransformC]
  have hGhat0 :
      faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform
        nonConjSymmShrinkageTarget)) (face112 0) 0 0 = ((3 / (2 * Real.sqrt 5) : ℝ) : ℂ) := by
    rw [hGhat, faceSlice_apply, mkTensorIdx_112]; simp [idx112_two]
  have hGhat1 :
      faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform
        nonConjSymmShrinkageTarget)) (face112 1) 0 0 =
        (((2 * Real.sqrt 5)⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [hGhat, faceSlice_apply, mkTensorIdx_112]; simp [idx112_two]
  have hnorm_sub : ∀ (X Y : ComplexTensorSpace dims112),
      ‖X - Y‖ ^ 2 =
        ‖faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform X)) (face112 0) 0 0 -
          faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform Y)) (face112 0) 0 0‖ ^
            2 +
        ‖faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform X)) (face112 1) 0 0 -
          faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform Y)) (face112 1) 0 0‖ ^
            2 := fun X Y ↦ by
    have h := norm_sq_transformC_eq_sum_faceSlice (by omega) nonConjSymmTransform (X - Y)
    rw [nonConjSymmTransform_compositeScale, one_pow, one_mul,
      ← Equiv.sum_comp face112Equiv, Fin.sum_univ_two, face112Equiv_apply, face112Equiv_apply] at h
    rw [h, sum_fin_one _ (by decide), sum_fin_one _ (by decide),
      sum_fin_one _ (by decide), sum_fin_one _ (by decide)]
    simp only [transformC_sub, faceSlice_apply, PiLp.sub_apply]
    rfl
  have hpen : ∀ (X : ComplexTensorSpace dims112),
      tensorFPenaltyC (by omega) nonConjSymmTransform abs X =
        ‖faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform X)) (face112 0) 0 0‖ +
        ‖faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform X)) (face112 1) 0 0‖ :=
    fun X ↦ by
      rw [tensorFPenaltyC_def, nonConjSymmTransform_compositeScale, one_pow, inv_one, one_mul,
        ← Equiv.sum_comp face112Equiv, Fin.sum_univ_two, face112Equiv_apply, face112Equiv_apply,
        matrixFPenalty_def, matrixFPenalty_def,
        sum_fin_one _ (by decide), sum_fin_one _ (by decide)]
      dsimp only
      rw [singularValues_one_by_one, singularValues_one_by_one,
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  rw [hpen G, hpen nonConjSymmShrinkageTarget,
    hnorm_sub nonConjSymmShrinkageTarget (realToComplexTensor unitFirstSliceTensor),
    hnorm_sub G nonConjSymmShrinkageTarget,
    hnorm_sub G (realToComplexTensor unitFirstSliceTensor),
    ← transformR_def,
    transformR_unitFirstSliceTensor_slice0, transformR_unitFirstSliceTensor_slice1, hGhat0, hGhat1]
  have hq0 := complex_soft_quad_real
    (z := faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform G)) (face112 0) 0 0)
    (r := 2 / Real.sqrt 5) hη
  have hq1 := complex_soft_quad_imag
    (z := faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform G)) (face112 1) 0 0)
    (r := (Real.sqrt 5)⁻¹) hη
  rw [show 2 / Real.sqrt 5 - η = 3 / (2 * Real.sqrt 5) by
    dsimp only [η]; field_simp [hsqrt5.ne']; ring] at hq0
  rw [show (Real.sqrt 5)⁻¹ - η = (2 * Real.sqrt 5)⁻¹ by
    dsimp only [η]; field_simp [hsqrt5.ne']; ring] at hq1
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

/-- **Counterexample 3b (Real Lemma 6, `main.tex` L494–500)**:
for `nonConjSymmTransform`, `unitFirstSliceTensor`, penalty $f(x) = |x|$ ($\mu = 0$), and
$\eta = (2 \sqrt{5})^{-1}$, `nonConjSymmShrinkageTarget` is the complex
$\mathrm{t\text{-}SVF}_{\eta f}(\mathcal{T})$ tensor (realized by slicewise SVD shrinkage
$\mathfrak{L}(\mathcal{G}_*)^{(k)} = \widehat{\mathcal{U}}^{(k)}
\widehat{\mathcal{S}}_{\eta f}^{(k)} (\widehat{\mathcal{V}}^{(k)})^*$) and is the unique global
minimizer of $\mathcal{G} \mapsto \|\mathcal{G}\|_{f, \mathfrak{L}} + (2\eta)^{-1} \|\mathcal{G} -
\mathcal{T}\|_F^2$ over $\mathbb{C}^{1 \times 1 \times 2}$, yet its $(0, 0, 1)$-entry has
imaginary part $-1/10 \neq 0$, so no real tensor realizes $\mathrm{t\text{-}SVF}_{\eta f}
(\mathcal{T})$. -/
theorem counterexample_real_tensor_f_shrinkage_without_conjSymm :
    let η : ℝ := (2 * Real.sqrt 5)⁻¹
    0 < η ∧
    (∀ x : ℝ, 0 ≤ |x|) ∧
    IsWeaklyConvex 0 (abs : ℝ → ℝ) ∧
    (∀ t ≥ 0, 0 ≤ softThresholding η t) ∧
    MonotoneOn (softThresholding η) (Set.Ici 0) ∧
    (∀ t ≥ 0, ∀ s ≥ 0,
      |softThresholding η t| + (2 * η)⁻¹ * (softThresholding η t - t) ^ 2 ≤
        |s| + (2 * η)⁻¹ * (s - t) ^ 2) ∧
    (∃ (U S S_prox V : ComplexTensorSpace dims112),
      ∀ k : FaceIdx dims112,
        let Uk : Matrix (Fin 1) (Fin 1) ℂ :=
          faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform U)) k
        let Sk : Matrix (Fin 1) (Fin 1) ℂ :=
          faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform S)) k
        let Spk : Matrix (Fin 1) (Fin 1) ℂ :=
          faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform S_prox)) k
        let Vk : Matrix (Fin 1) (Fin 1) ℂ :=
          faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform V)) k
        let Tk : Matrix (Fin 1) (Fin 1) ℂ :=
          faceSlice (by omega)
            (WithLp.ofLp (transformR nonConjSymmTransform unitFirstSliceTensor)) k
        let Gk : Matrix (Fin 1) (Fin 1) ℂ :=
          faceSlice (by omega)
            (WithLp.ofLp (transformC nonConjSymmTransform nonConjSymmShrinkageTarget)) k
        Ukᴴ * Uk = 1 ∧ Uk * Ukᴴ = 1 ∧ Vkᴴ * Vk = 1 ∧ Vk * Vkᴴ = 1 ∧
        Sk 0 0 = ((Matrix.toEuclideanLin Tk).singularValues 0 : ℂ) ∧
        Spk 0 0 = ((softThresholding η ((Matrix.toEuclideanLin Tk).singularValues 0) : ℝ) : ℂ) ∧
        Tk = Uk * Sk * Vkᴴ ∧ Gk = Uk * Spk * Vkᴴ) ∧
    (∀ G : ComplexTensorSpace dims112,
      tensorFPenaltyC (by omega) nonConjSymmTransform abs nonConjSymmShrinkageTarget +
          (2 * η)⁻¹ * ‖nonConjSymmShrinkageTarget - realToComplexTensor unitFirstSliceTensor‖ ^ 2 ≤
        tensorFPenaltyC (by omega) nonConjSymmTransform abs G +
          (2 * η)⁻¹ * ‖G - realToComplexTensor unitFirstSliceTensor‖ ^ 2) ∧
    (∀ G : ComplexTensorSpace dims112,
      tensorFPenaltyC (by omega) nonConjSymmTransform abs G +
          (2 * η)⁻¹ * ‖G - realToComplexTensor unitFirstSliceTensor‖ ^ 2 ≤
        tensorFPenaltyC (by omega) nonConjSymmTransform abs nonConjSymmShrinkageTarget +
          (2 * η)⁻¹ * ‖nonConjSymmShrinkageTarget - realToComplexTensor unitFirstSliceTensor‖ ^ 2 →
      G = nonConjSymmShrinkageTarget) ∧
    (nonConjSymmShrinkageTarget (idx112 1)).im = -(1 / 10 : ℝ) ∧
    ¬ ∃ G_real : TensorSpace dims112,
      realToComplexTensor G_real = nonConjSymmShrinkageTarget := by
  intro η
  have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have htsvd :
      ∃ (U S S_prox V : ComplexTensorSpace dims112),
        ∀ k : FaceIdx dims112,
          let Uk : Matrix (Fin 1) (Fin 1) ℂ :=
            faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform U)) k
          let Sk : Matrix (Fin 1) (Fin 1) ℂ :=
            faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform S)) k
          let Spk : Matrix (Fin 1) (Fin 1) ℂ :=
            faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform S_prox)) k
          let Vk : Matrix (Fin 1) (Fin 1) ℂ :=
            faceSlice (by omega) (WithLp.ofLp (transformC nonConjSymmTransform V)) k
          let Tk : Matrix (Fin 1) (Fin 1) ℂ :=
            faceSlice (by omega)
              (WithLp.ofLp (transformR nonConjSymmTransform unitFirstSliceTensor)) k
          let Gk : Matrix (Fin 1) (Fin 1) ℂ :=
            faceSlice (by omega)
              (WithLp.ofLp (transformC nonConjSymmTransform nonConjSymmShrinkageTarget)) k
          Ukᴴ * Uk = 1 ∧ Uk * Ukᴴ = 1 ∧ Vkᴴ * Vk = 1 ∧ Vk * Vkᴴ = 1 ∧
          Sk 0 0 = ((Matrix.toEuclideanLin Tk).singularValues 0 : ℂ) ∧
          Spk 0 0 = ((softThresholding η ((Matrix.toEuclideanLin Tk).singularValues 0) : ℝ) : ℂ) ∧
          Tk = Uk * Sk * Vkᴴ ∧ Gk = Uk * Spk * Vkᴴ := by
    let U := invTransformC nonConjSymmTransform <|
      WithLp.toLp 2 fun idx ↦ if idx 2 = 0 then (1 : ℂ) else Complex.I
    let V := invTransformC nonConjSymmTransform <| WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let S := invTransformC nonConjSymmTransform <|
      WithLp.toLp 2 fun idx ↦
        if idx 2 = 0 then ((2 / Real.sqrt 5 : ℝ) : ℂ) else (((Real.sqrt 5)⁻¹ : ℝ) : ℂ)
    let S_prox := invTransformC nonConjSymmTransform <|
      WithLp.toLp 2 fun idx ↦
        if idx 2 = 0 then ((3 / (2 * Real.sqrt 5) : ℝ) : ℂ)
        else (((2 * Real.sqrt 5)⁻¹ : ℝ) : ℂ)
    have hsoft0 : softThresholding η (2 / Real.sqrt 5) = 3 / (2 * Real.sqrt 5) := by
      rw [softThresholding_def, max_eq_left]
      · dsimp only [η]; field_simp [hsqrt5.ne']; ring
      · dsimp only [η]; rw [sub_nonneg]; field_simp [hsqrt5.ne']; norm_num
    have hsoft1 : softThresholding η (Real.sqrt 5)⁻¹ = (2 * Real.sqrt 5)⁻¹ := by
      rw [softThresholding_def, max_eq_left]
      · dsimp only [η]; field_simp [hsqrt5.ne']; ring
      · dsimp only [η]; rw [sub_nonneg]; field_simp [hsqrt5.ne']; norm_num
    have hT0 : transformR nonConjSymmTransform unitFirstSliceTensor (idx112 0) =
        ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
      simpa only [faceSlice_apply, mkTensorIdx_112] using transformR_unitFirstSliceTensor_slice0
    have hT1 : transformR nonConjSymmTransform unitFirstSliceTensor (idx112 1) =
        (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * Complex.I := by
      simpa only [faceSlice_apply, mkTensorIdx_112] using transformR_unitFirstSliceTensor_slice1
    refine ⟨U, S, S_prox, V, fun k ↦ ?_⟩
    have hk := face112Equiv.apply_symm_apply k
    generalize hb : face112Equiv.symm k = b at hk
    rw [← hk, face112Equiv_apply]
    fin_cases b
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i; fin_cases j
        simp [U, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112, idx112_two,
          Matrix.mul_apply, Matrix.conjTranspose_apply]
      · ext i j; fin_cases i; fin_cases j
        simp [U, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112, idx112_two,
          Matrix.mul_apply, Matrix.conjTranspose_apply]
      · ext i j; fin_cases i; fin_cases j
        simp [V, transformC_invTransformC, faceSlice_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
      · ext i j; fin_cases i; fin_cases j
        simp [V, transformC_invTransformC, faceSlice_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
      · simp only [Fin.zero_eta, S, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112,
          idx112_two, ↓reduceIte]
        rw [singularValue_unitFirstSliceTensor_slice0]
      · simp only [Fin.zero_eta, S_prox, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112,
          idx112_two, ↓reduceIte]
        rw [singularValue_unitFirstSliceTensor_slice0, hsoft0]
      · ext i j; fin_cases i; fin_cases j
        simp [U, S, V, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112, idx112_two,
          Matrix.mul_apply, Matrix.conjTranspose_apply, hT0]
      · ext i j; fin_cases i; fin_cases j
        simp [U, S_prox, V, nonConjSymmShrinkageTarget_def, transformC_invTransformC,
          faceSlice_apply, mkTensorIdx_112, idx112_two, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i; fin_cases j
        simp [U, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112, idx112_two,
          Matrix.mul_apply, Matrix.conjTranspose_apply]
      · ext i j; fin_cases i; fin_cases j
        simp [U, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112, idx112_two,
          Matrix.mul_apply, Matrix.conjTranspose_apply]
      · ext i j; fin_cases i; fin_cases j
        simp [V, transformC_invTransformC, faceSlice_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
      · ext i j; fin_cases i; fin_cases j
        simp [V, transformC_invTransformC, faceSlice_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
      · simp only [Fin.mk_one, S, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112,
          idx112_two, Fin.reduceEq, ↓reduceIte]
        rw [singularValue_unitFirstSliceTensor_slice1]
      · simp only [Fin.mk_one, S_prox, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112,
          idx112_two, Fin.reduceEq, ↓reduceIte]
        rw [singularValue_unitFirstSliceTensor_slice1, hsoft1]
      · ext i j; fin_cases i; fin_cases j
        simp [U, S, V, transformC_invTransformC, faceSlice_apply, mkTensorIdx_112, idx112_two,
          Matrix.mul_apply, Matrix.conjTranspose_apply, hT1, mul_comm]
      · ext i j; fin_cases i; fin_cases j
        simp [U, S_prox, V, nonConjSymmShrinkageTarget_def, transformC_invTransformC,
          faceSlice_apply, mkTensorIdx_112, idx112_two, Matrix.mul_apply,
          Matrix.conjTranspose_apply, mul_comm]
  have him : (nonConjSymmShrinkageTarget (idx112 1)).im = -(1 / 10 : ℝ) := by
    have hface : nonConjSymmShrinkageTarget (idx112 1) =
        faceSlice (by omega) (WithLp.ofLp nonConjSymmShrinkageTarget) (face112 1) 0 0 := by
      rw [faceSlice_apply, mkTensorIdx_112]
    rw [hface, nonConjSymmShrinkageTarget_def, faceSlice_invTransformC_nonConjSymm]
    simp only [idx112_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.conjTranspose_apply, nonConjSymmMat_apply, star_mul', RCLike.star_def,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.add_im, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 5 ≠ 0 := hsqrt5.ne'
    field_simp [hne]; rw [hsq]; ring
  have hnot_real :
      ¬ ∃ G_real : TensorSpace dims112,
        realToComplexTensor G_real = nonConjSymmShrinkageTarget := by
    rintro ⟨G_real, hG⟩
    have h := congrArg (fun X : ComplexTensorSpace dims112 ↦ (X (idx112 1)).im) hG
    rw [realToComplexTensor_apply, Complex.ofReal_im, him] at h; norm_num at h
  have habs_wc : IsWeaklyConvex 0 (abs : ℝ → ℝ) := by
    rw [isWeaklyConvex_iff]
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [zero_div, zero_mul, add_zero, smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨hη, abs_nonneg, habs_wc,
    fun _ _ ↦ le_max_right _ _, fun _ _ _ _ hle ↦ max_le_max_right 0 (sub_le_sub_right hle η),
    fun _ ht _ _ ↦ softThresholding_prox_min hη ht, htsvd,
    fun G ↦ by
      have hq := nonConjSymmShrinkageTarget_obj_quad G
      have hnn : 0 ≤ (2 * η)⁻¹ * ‖G - nonConjSymmShrinkageTarget‖ ^ 2 := by positivity
      linarith,
    fun G hle ↦ by
      have hq := nonConjSymmShrinkageTarget_obj_quad G
      have hsq0 : ‖G - nonConjSymmShrinkageTarget‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith) (inv_pos.mpr (by positivity))
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))),
    him, hnot_real⟩

end Counterexample3

end Papers.arxiv_2510_12425
