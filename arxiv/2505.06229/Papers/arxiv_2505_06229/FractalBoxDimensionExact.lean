module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, M. Mursaleen,
   "Neural Network Operator-Based Fractal Approximation: Smoothness Preservation and Convergence
   Analysis", arXiv:2505.06229 (v2), https://arxiv.org/licenses/by/4.0/ (CC BY 4.0) —
   https://arxiv.org/abs/2505.06229. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2505_06229.FractalBoxDimension

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_06229.SigmoidalKernel

/-!
# Exact Box-Counting Dimension Lower Bounds for $\alpha$-Fractal Graphs

Complements `Papers.arxiv_2505_06229.FractalBoxDimension` by establishing the matching lower bound
and exact box-counting dimension formula
$\underline{\dim}_{\mathrm{B}}(G(f^\alpha)) = \overline{\dim}_{\mathrm{B}}(G(f^\alpha)) =
1 + \log_N \kappa$ for $\kappa = \sum_{i=0}^{N-1} |\alpha_i| > 1$ in Proposition 4.1
(`AA_AK_MI_Fractal_2026.tex`, lines 503–512) under faithful non-cancellation
hypotheses.

As shown by `Papers.arxiv_2505_06229.counterexample_proposition4_1_boxDim_formula` (and smooth
cancellation constructions), the literal equality $D = 1 + \log_N \kappa$ can fail even on uniform
partitions with Lipschitz $f, \ss$ ($\ss \ne f$) and noncollinear nodes. Here we formalize:
1. **General Lipschitz non-cancellation regime**
   (`Papers.arxiv_2505_06229.lowerBoxDim_alphaFractalGraph_ge_log_of_nondegenerate`,
   `Papers.arxiv_2505_06229.boxDim_alphaFractalGraph_eq_of_lipschitzOn_of_nondegenerate`):
   whenever at some cylinder level $k_0$ and triple $u_0 < u_1 < u_2$ in $[p_0, p_N]$ the
   total three-point non-affinity exceeds the Lipschitz drift threshold
   $\frac{1}{2}(K_f + \kappa K_s)(p_N - p_0) / (\kappa - 1)$, the level-$k$ non-affinity grows
   at least as $\kappa^k$, forcing
   $1 + \log_N \kappa \le \underline{\dim}_{\mathrm{B}}(G(f^\alpha))$ via an IVT +
   even/odd-parity cylinder packing argument, and hence exact equality.
2. **Classical Barnsley piecewise-affine/affine regime**
   (`Papers.arxiv_2505_06229.boxDim_alphaFractalGraph_eq_of_piecewiseAffine`): when $f$ is
   piecewise affine on each subinterval $[p_i, p_{i+1}]$, $\ss$ is affine on $[p_0, p_N]$ matching
   endpoints, the interpolation nodes $\{(p_k, f(p_k))\}_{k=0}^N$ are noncollinear, and
   $\kappa > 1$, the drift term vanishes identically and exact dimension $1 + \log_N \kappa$ holds
   unconditionally.
3. **Non-degenerate $N = 3$ exact-dimension witness**
   (`Papers.arxiv_2505_06229.exists_alphaFractalGraph_boxDim_eq_log_witness`): verifies
   $\underline{\dim}_{\mathrm{B}}(G(f^\alpha)) = \overline{\dim}_{\mathrm{B}}(G(f^\alpha)) =
   1 + \log_3(3/2)$ for $\alpha_i = 1/2$, $\ss \equiv 0$, and $f(x) = \max(0, 1 - |x - 1|)$ on
   $[0, 3]$.

## Main declarations

- `Papers.arxiv_2505_06229.fifCylMap`, `Papers.arxiv_2505_06229.linDev`.
- `Papers.arxiv_2505_06229.lowerBoxDim_alphaFractalGraph_ge_log_of_nondegenerate`.
- `Papers.arxiv_2505_06229.boxDim_alphaFractalGraph_eq_of_lipschitzOn_of_nondegenerate`.
- `Papers.arxiv_2505_06229.boxDim_alphaFractalGraph_eq_of_piecewiseAffine`.
- `Papers.arxiv_2505_06229.exists_alphaFractalGraph_boxDim_eq_log_witness`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, Section 4):
  - Repaired Proposition 4.1 (lines 503–512, matching lower bound and exact
    equality):
    `Papers.arxiv_2505_06229.lowerBoxDim_alphaFractalGraph_ge_log_of_nondegenerate`,
    `Papers.arxiv_2505_06229.boxDim_alphaFractalGraph_eq_of_lipschitzOn_of_nondegenerate`,
    `Papers.arxiv_2505_06229.boxDim_alphaFractalGraph_eq_of_piecewiseAffine`.
-/

public section

namespace Papers.arxiv_2505_06229

section CylinderMapsAndDeviation

open Dynamics Set

/-- Level-$k$ cylinder composition of the affine horizontal contractions `fifSubMap p (w j)` along
a finite word `w : Fin k → Fin N`. -/
noncomputable def fifCylMap {N : ℕ} (p : Fin (N + 1) → ℝ) :
    ∀ k : ℕ, (Fin k → Fin N) → ℝ → ℝ
  | 0, _, t => t
  | k + 1, w, t => fifSubMap p (w 0) (fifCylMap p k (Fin.tail w) t)

/-- Base-case evaluation of `fifCylMap` at cylinder depth $0$. -/
theorem fifCylMap_zero {N : ℕ} (p : Fin (N + 1) → ℝ) (w : Fin 0 → Fin N) (t : ℝ) :
    fifCylMap p 0 w t = t := by
  dsimp [fifCylMap]

/-- Inductive evaluation of `fifCylMap` at cylinder depth $k + 1$. -/
theorem fifCylMap_succ {N : ℕ} (p : Fin (N + 1) → ℝ) {k : ℕ} (w : Fin (k + 1) → Fin N)
    (t : ℝ) :
    fifCylMap p (k + 1) w t = fifSubMap p (w 0) (fifCylMap p k (Fin.tail w) t) := by
  dsimp [fifCylMap]

/-- Recursive unfolding of `fifCylMap`. -/
theorem fifCylMap_eq {N : ℕ} (p : Fin (N + 1) → ℝ) :
    ∀ k : ℕ,
      fifCylMap p k =
        match k with
        | 0 => fun _ t ↦ t
        | _ + 1 => fun w t ↦ fifSubMap p (w 0) (fifCylMap p _ (Fin.tail w) t) := by
  intro k
  cases k <;> rfl

/-- Three-point vertical deviation of $g$ at $u_1$ from the secant chord through $(u_0, g(u_0))$
and $(u_2, g(u_2))$: $g(u_1) - \bigl((1 - \theta) g(u_0) + \theta g(u_2)\bigr)$ where
$\theta = (u_1 - u_0)/(u_2 - u_0)$. -/
noncomputable def linDev (g : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) : ℝ :=
  g u₁ - ((1 - (u₁ - u₀) / (u₂ - u₀)) * g u₀ + ((u₁ - u₀) / (u₂ - u₀)) * g u₂)

/-- Definitional unfolding of `linDev`. -/
theorem linDev_apply (g : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    linDev g u₀ u₁ u₂ =
      g u₁ - ((1 - (u₁ - u₀) / (u₂ - u₀)) * g u₀ + ((u₁ - u₀) / (u₂ - u₀)) * g u₂) := by
  dsimp [linDev]

private noncomputable def fifCylSet {N : ℕ} (p : Fin (N + 1) → ℝ) (k : ℕ) (w : Fin k → Fin N) :
    Set ℝ :=
  fifCylMap p k w '' Set.Icc (p 0) (p (Fin.last N))

private lemma fifScaleCoeff_eq_inv_of_uniform {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (i : Fin N) :
    fifScaleCoeff p i = (N : ℝ)⁻¹ := by
  have hba : p (Fin.last N) - p 0 ≠ 0 :=
    (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fifScaleCoeff_apply, hp_unif i.succ, hp_unif i.castSucc]
  have hnum :
      (p 0 + ((i.succ : ℕ) : ℝ) * ((p (Fin.last N) - p 0) / N)) -
        (p 0 + ((i.castSucc : ℕ) : ℝ) * ((p (Fin.last N) - p 0) / N)) =
        (p (Fin.last N) - p 0) / N := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hnum]
  field_simp [hba, hN0]

private lemma fifSubMap_sub_of_uniform {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (i : Fin N) (t₁ t₂ : ℝ) :
    fifSubMap p i t₁ - fifSubMap p i t₂ = (N : ℝ)⁻¹ * (t₁ - t₂) := by
  rw [fifSubMap_apply, fifSubMap_apply, fifScaleCoeff_eq_inv_of_uniform hp hp_unif i]
  ring

private lemma fifCylMap_mem_Icc {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p) :
    ∀ (k : ℕ) (w : Fin k → Fin N) {t : ℝ},
      t ∈ Set.Icc (p 0) (p (Fin.last N)) →
      fifCylMap p k w t ∈ Set.Icc (p 0) (p (Fin.last N))
  | 0, _, _, ht => ht
  | k + 1, w, t, ht => by
      have hsub : fifCylMap p k (Fin.tail w) t ∈ Set.Icc (p 0) (p (Fin.last N)) :=
        fifCylMap_mem_Icc hp k (Fin.tail w) ht
      have himg : fifSubMap p (w 0) (fifCylMap p k (Fin.tail w) t) ∈
          Set.Icc (p (w 0).castSucc) (p (w 0).succ) :=
        (image_fifSubMap_Icc hp (w 0)) ▸ mem_image_of_mem _ hsub
      exact Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _)) himg

private lemma fifCylSet_subset_Icc {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (k : ℕ) (w : Fin k → Fin N) :
    fifCylSet p k w ⊆ Set.Icc (p 0) (p (Fin.last N)) := by
  rintro _ ⟨t, ht, rfl⟩
  exact fifCylMap_mem_Icc hp k w ht

private lemma fifCylMap_sub {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N)) :
    ∀ (k : ℕ) (w : Fin k → Fin N) (t₁ t₂ : ℝ),
      fifCylMap p k w t₁ - fifCylMap p k w t₂ = ((N : ℝ)⁻¹) ^ k * (t₁ - t₂)
  | 0, _, t₁, t₂ => by simp [fifCylMap]
  | k + 1, w, t₁, t₂ => by
      rw [fifCylMap, fifCylMap, fifSubMap_sub_of_uniform hp hp_unif (w 0),
        fifCylMap_sub hp hp_unif k (Fin.tail w), pow_succ']
      ring

private lemma dist_le_of_mem_fifCylSet {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (k : ℕ) (w : Fin k → Fin N) {x y : ℝ}
    (hx : x ∈ fifCylSet p k w) (hy : y ∈ fifCylSet p k w) :
    dist x y ≤ (p (Fin.last N) - p 0) / (N : ℝ) ^ k := by
  obtain ⟨t₁, ht₁, rfl⟩ := hx
  obtain ⟨t₂, ht₂, rfl⟩ := hy
  rw [Real.dist_eq, fifCylMap_sub hp hp_unif k w, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) k)]
  have hdiff : |t₁ - t₂| ≤ p (Fin.last N) - p 0 :=
    abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  calc
    ((N : ℝ)⁻¹) ^ k * |t₁ - t₂|
      ≤ ((N : ℝ)⁻¹) ^ k * (p (Fin.last N) - p 0) :=
        mul_le_mul_of_nonneg_left hdiff (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) k)
    _ = (p (Fin.last N) - p 0) / (N : ℝ) ^ k := by rw [inv_pow]; ring

private def wordConsEquiv (N k : ℕ) : Fin N × (Fin k → Fin N) ≃ (Fin (k + 1) → Fin N) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by ext <;> simp
  right_inv w := by
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

end CylinderMapsAndDeviation

section LowerBoundProposition41

open Dynamics Filter Set
open scoped NNReal Topology

private def wordIdx {N : ℕ} : ∀ {k : ℕ}, (Fin k → Fin N) → ℕ
  | 0, _ => 0
  | k + 1, w => (w 0 : ℕ) * N ^ k + wordIdx (Fin.tail w)

private lemma wordIdx_lt {N : ℕ} : ∀ {k : ℕ} (w : Fin k → Fin N), wordIdx w < N ^ k
  | 0, _ => by simp [wordIdx]
  | k + 1, w => by
    have htail : wordIdx (Fin.tail w) < N ^ k := wordIdx_lt (Fin.tail w)
    have h0 : (w 0 : ℕ) + 1 ≤ N := (w 0).isLt
    calc
      wordIdx w = (w 0 : ℕ) * N ^ k + wordIdx (Fin.tail w) := rfl
      _ < (w 0 : ℕ) * N ^ k + N ^ k := Nat.add_lt_add_left htail _
      _ = ((w 0 : ℕ) + 1) * N ^ k := by ring
      _ ≤ N * N ^ k := Nat.mul_le_mul_right _ h0
      _ = N ^ (k + 1) := by rw [pow_succ']

private lemma wordIdx_injective {N : ℕ} :
    ∀ {k : ℕ}, Function.Injective (wordIdx (N := N) (k := k))
  | 0, w₁, w₂, _ => Subsingleton.elim w₁ w₂
  | k + 1, w₁, w₂, h => by
    have ht1 : wordIdx (Fin.tail w₁) < N ^ k := wordIdx_lt (Fin.tail w₁)
    have ht2 : wordIdx (Fin.tail w₂) < N ^ k := wordIdx_lt (Fin.tail w₂)
    have h0_eq : (w₁ 0 : ℕ) = (w₂ 0 : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (w₁ 0 : ℕ) * N ^ k + wordIdx (Fin.tail w₁) < ((w₁ 0 : ℕ) + 1) * N ^ k := by
          linarith
        have h2 : ((w₁ 0 : ℕ) + 1) * N ^ k ≤ (w₂ 0 : ℕ) * N ^ k :=
          Nat.mul_le_mul_right _ hlt
        change (w₁ 0 : ℕ) * N ^ k + wordIdx (Fin.tail w₁) =
          (w₂ 0 : ℕ) * N ^ k + wordIdx (Fin.tail w₂) at h
        omega
      · have h1 : (w₂ 0 : ℕ) * N ^ k + wordIdx (Fin.tail w₂) < ((w₂ 0 : ℕ) + 1) * N ^ k := by
          linarith
        have h2 : ((w₂ 0 : ℕ) + 1) * N ^ k ≤ (w₁ 0 : ℕ) * N ^ k :=
          Nat.mul_le_mul_right _ hgt
        change (w₁ 0 : ℕ) * N ^ k + wordIdx (Fin.tail w₁) =
          (w₂ 0 : ℕ) * N ^ k + wordIdx (Fin.tail w₂) at h
        omega
    have htail_eq : wordIdx (Fin.tail w₁) = wordIdx (Fin.tail w₂) := by
      change (w₁ 0 : ℕ) * N ^ k + wordIdx (Fin.tail w₁) =
        (w₂ 0 : ℕ) * N ^ k + wordIdx (Fin.tail w₂) at h
      rw [h0_eq] at h
      omega
    have htail : Fin.tail w₁ = Fin.tail w₂ := wordIdx_injective htail_eq
    exact funext (Fin.cases (Fin.ext h0_eq) (fun j ↦ congrFun htail j))

private lemma fifCylMap_zero_eq {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N)) :
    ∀ (k : ℕ) (w : Fin k → Fin N),
      fifCylMap p k w (p 0) = p 0 + (wordIdx w : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k)
  | 0, _ => by simp [fifCylMap, wordIdx]
  | k + 1, w => by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hih := fifCylMap_zero_eq hp hp_unif k (Fin.tail w)
    rw [fifCylMap, fifSubMap_apply, fifShiftCoeff_apply,
      fifScaleCoeff_eq_inv_of_uniform hp hp_unif]
    rw [hp_unif (w 0).castSucc, hih]
    simp only [wordIdx, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Fin.val_castSucc, pow_succ']
    field_simp [hN0]
    ring

private lemma mem_Icc_of_mem_fifCylSet {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    {k : ℕ} {w : Fin k → Fin N} {x : ℝ} (hx : x ∈ fifCylSet p k w) :
    p 0 + (wordIdx w : ℝ) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) ≤ x ∧
      x ≤ p 0 + ((wordIdx w : ℝ) + 1) * ((p (Fin.last N) - p 0) / (N : ℝ) ^ k) := by
  obtain ⟨t, ht, rfl⟩ := hx
  have hsub := fifCylMap_sub hp hp_unif k w t (p 0)
  have h0 := fifCylMap_zero_eq hp hp_unif k w
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) k
  have hdiff_nn : 0 ≤ t - p 0 := sub_nonneg.mpr ht.1
  have hdiff_le : t - p 0 ≤ p (Fin.last N) - p 0 := sub_le_sub_right ht.2 (p 0)
  have hmul_nn : 0 ≤ (N : ℝ)⁻¹ ^ k * (t - p 0) := mul_nonneg hN_nonneg hdiff_nn
  have hmul_le : (N : ℝ)⁻¹ ^ k * (t - p 0) ≤ (p (Fin.last N) - p 0) / (N : ℝ) ^ k := by
    calc
      (N : ℝ)⁻¹ ^ k * (t - p 0) ≤ (N : ℝ)⁻¹ ^ k * (p (Fin.last N) - p 0) :=
        mul_le_mul_of_nonneg_left hdiff_le hN_nonneg
      _ = (p (Fin.last N) - p 0) / (N : ℝ) ^ k := by rw [inv_pow]; ring
  constructor <;> linarith

private lemma dist_ge_of_mem_fifCylSet_of_parity {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    {k : ℕ} {w₁ w₂ : Fin k → Fin N} (hne : w₁ ≠ w₂)
    (hpar : wordIdx w₁ % 2 = wordIdx w₂ % 2)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ fifCylSet p k w₁) (hx₂ : x₂ ∈ fifCylSet p k w₂) :
    (p (Fin.last N) - p 0) / (N : ℝ) ^ k ≤ dist x₁ x₂ := by
  have hidx_ne : wordIdx w₁ ≠ wordIdx w₂ := fun h ↦ hne (wordIdx_injective h)
  have hb1 := mem_Icc_of_mem_fifCylSet hp hp_unif hx₁
  have hb2 := mem_Icc_of_mem_fifCylSet hp hp_unif hx₂
  set δ : ℝ := (p (Fin.last N) - p 0) / (N : ℝ) ^ k
  have hδ_pos : 0 < δ :=
    div_pos (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N))))
      (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) k)
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · have hstep : (wordIdx w₁ : ℝ) + 2 ≤ (wordIdx w₂ : ℝ) := by
      exact_mod_cast (by omega : wordIdx w₁ + 2 ≤ wordIdx w₂)
    have hmul : ((wordIdx w₁ : ℝ) + 2) * δ ≤ (wordIdx w₂ : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hstep hδ_pos.le
    have h1' : x₁ ≤ p 0 + ((wordIdx w₁ : ℝ) + 1) * δ := hb1.2
    have h2' : p 0 + (wordIdx w₂ : ℝ) * δ ≤ x₂ := hb2.1
    have hgap : δ ≤ x₂ - x₁ := by linarith
    exact hgap.trans (le_abs_self (x₂ - x₁) |>.trans_eq (abs_sub_comm x₂ x₁))
  · have hstep : (wordIdx w₂ : ℝ) + 2 ≤ (wordIdx w₁ : ℝ) := by
      exact_mod_cast (by omega : wordIdx w₂ + 2 ≤ wordIdx w₁)
    have hmul : ((wordIdx w₂ : ℝ) + 2) * δ ≤ (wordIdx w₁ : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hstep hδ_pos.le
    have h1' : p 0 + (wordIdx w₁ : ℝ) * δ ≤ x₁ := hb1.1
    have h2' : x₂ ≤ p 0 + ((wordIdx w₂ : ℝ) + 1) * δ := hb2.2
    have hgap : δ ≤ x₁ - x₂ := by linarith
    exact hgap.trans (le_abs_self (x₁ - x₂))

private lemma continuous_fifCylMap {N : ℕ} (p : Fin (N + 1) → ℝ) :
    ∀ (k : ℕ) (w : Fin k → Fin N), Continuous (fifCylMap p k w)
  | 0, _ => continuous_id
  | k + 1, w => by
    change Continuous (fun t ↦ fifSubMap p (w 0) (fifCylMap p k (Fin.tail w) t))
    exact (continuous_fifSubMap p (w 0)).comp (continuous_fifCylMap p k (Fin.tail w))

private lemma exists_vert_sep_in_fifCylSet {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (p 0) (p (Fin.last N))))
    {k : ℕ} (w : Fin k → Fin N) {δ Δ : ℝ} (hδ_pos : 0 < δ) (hΔ_nn : 0 ≤ Δ)
    (hosc : ∃ u ∈ fifCylSet p k w, ∃ v ∈ fifCylSet p k w, Δ ≤ |g u - g v|) :
    ∃ xpt : Fin (⌊Δ / δ⌋₊ + 1) → ℝ,
      (∀ j, xpt j ∈ fifCylSet p k w) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → δ ≤ |g (xpt j₁) - g (xpt j₂)|) := by
  obtain ⟨u, ⟨tu, htu, rfl⟩, v, ⟨tv, htv, rfl⟩, huv⟩ := hosc
  let M : ℕ := ⌊Δ / δ⌋₊
  have hM_mul : (M : ℝ) * δ ≤ Δ :=
    (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hΔ_nn hδ_pos.le))
  have hcomp_cont : ContinuousOn (fun t ↦ g (fifCylMap p k w t))
      (Set.Icc (p 0) (p (Fin.last N))) :=
    hg.comp (continuous_fifCylMap p k w).continuousOn fun t ht ↦ fifCylMap_mem_Icc hp k w ht
  have hchoose : ∀ (ta tb : ℝ), ta ∈ Set.Icc (p 0) (p (Fin.last N)) →
      tb ∈ Set.Icc (p 0) (p (Fin.last N)) →
      g (fifCylMap p k w ta) + Δ ≤ g (fifCylMap p k w tb) →
      ∃ xpt : Fin (M + 1) → ℝ,
        (∀ j, xpt j ∈ fifCylSet p k w) ∧
        (∀ j : Fin (M + 1), g (xpt j) = g (fifCylMap p k w ta) + (j : ℝ) * δ) := by
    intro ta tb hta htb hgap
    have huIcc : Set.uIcc ta tb ⊆ Set.Icc (p 0) (p (Fin.last N)) :=
      Set.uIcc_subset_Icc hta htb
    have hcont_uIcc : ContinuousOn (fun t ↦ g (fifCylMap p k w t)) (Set.uIcc ta tb) :=
      hcomp_cont.mono huIcc
    have himg : ∀ j : Fin (M + 1),
        g (fifCylMap p k w ta) + (j : ℝ) * δ ∈
          Set.Icc (g (fifCylMap p k w ta)) (g (fifCylMap p k w tb)) := by
      intro j
      have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hj_nn : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
      have hj_mul : (j : ℝ) * δ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hj_le hδ_pos.le
      exact ⟨by linarith, by linarith⟩
    have hex : ∀ j : Fin (M + 1), ∃ t ∈ Set.uIcc ta tb,
        g (fifCylMap p k w t) = g (fifCylMap p k w ta) + (j : ℝ) * δ := fun j ↦
      intermediate_value_uIcc hcont_uIcc (Set.Icc_subset_uIcc (himg j))
    choose t ht_mem ht_eq using hex
    exact ⟨fun j ↦ fifCylMap p k w (t j), fun j ↦ ⟨t j, huIcc (ht_mem j), rfl⟩, ht_eq⟩
  have hgap_step : ∀ {c : ℝ} {j₁ j₂ : Fin (M + 1)}, j₁ ≠ j₂ →
      δ ≤ |(c + (j₁ : ℝ) * δ) - (c + (j₂ : ℝ) * δ)| := by
    intro c j₁ j₂ hne
    rw [show (c + (j₁ : ℝ) * δ) - (c + (j₂ : ℝ) * δ) = ((j₁ : ℝ) - (j₂ : ℝ)) * δ by ring,
      abs_mul, abs_of_pos hδ_pos]
    have hdiff1 : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
      have hj_ne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hj_ne with h1 | h1
      · have : ((j₁ : ℕ) : ℝ) + 1 ≤ ((j₂ : ℕ) : ℝ) := by exact_mod_cast h1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : ((j₂ : ℕ) : ℝ) + 1 ≤ ((j₁ : ℕ) : ℝ) := by exact_mod_cast h1
        rw [abs_of_nonneg (by linarith)]; linarith
    exact (one_mul δ).symm.le.trans (mul_le_mul_of_nonneg_right hdiff1 hδ_pos.le)
  rcases le_total (g (fifCylMap p k w tu)) (g (fifCylMap p k w tv)) with hle | hge
  · have hgap : g (fifCylMap p k w tu) + Δ ≤ g (fifCylMap p k w tv) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at huv
      linarith
    obtain ⟨xpt, hxpt_mem, hxpt_eq⟩ := hchoose tu tv htu htv hgap
    refine ⟨xpt, hxpt_mem, fun j₁ j₂ hne ↦ ?_⟩
    rw [hxpt_eq j₁, hxpt_eq j₂]
    exact hgap_step hne
  · have hgap : g (fifCylMap p k w tv) + Δ ≤ g (fifCylMap p k w tu) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at huv
      linarith
    obtain ⟨xpt, hxpt_mem, hxpt_eq⟩ := hchoose tv tu htv htu hgap
    refine ⟨xpt, hxpt_mem, fun j₁ j₂ hne ↦ ?_⟩
    rw [hxpt_eq j₁, hxpt_eq j₂]
    exact hgap_step hne

private lemma packingNumber_alphaFractalGraph_ne_top {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε (alphaFractalGraph hp hα hs hf h0 hN) ≠ ⊤ := by
  let G := alphaFractalGraph hp hα hs hf h0 hN
  have hG_tb : TotallyBounded G := (isCompact_univariateFIFGraph hp hα _ _).totallyBounded
  obtain ⟨D, hDG, hD_fin, hD_cov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded (half_pos hε).ne' hG_tb
  have hcov : Metric.coveringNumber (ε / 2) G ≠ ⊤ :=
    ((hD_cov.coveringNumber_le_encard hDG).trans_lt hD_fin.encard_lt_top).ne
  have h1 : Metric.packingNumber ε G ≤ Metric.externalCoveringNumber (ε / 2) G := by
    have h2 : 2 * (ε / 2) = ε := by ext; push_cast; ring
    simpa only [h2] using Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) G
  exact ((h1.trans (Metric.externalCoveringNumber_le_coveringNumber _ _)).trans_lt
    (lt_top_iff_ne_top.mpr hcov)).ne

private lemma packingNumber_alphaFractalGraph_ge {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    (k : ℕ) (Δ : (Fin k → Fin N) → ℝ) (hΔ_nn : ∀ w, 0 ≤ Δ w)
    (hΔ : ∀ w, ∃ u ∈ fifCylSet p k w, ∃ v ∈ fifCylSet p k w,
      Δ w ≤ |alphaFractalFun hp hα hs hf h0 hN u - alphaFractalFun hp hα hs hf h0 hN v|) :
    let L := p (Fin.last N) - p 0
    let G := alphaFractalGraph hp hα hs hf h0 hN
    ((N : ℝ) ^ k / (2 * L)) * ∑ w : Fin k → Fin N, Δ w ≤
      ((Metric.packingNumber (Real.toNNReal (L / 2 * (N : ℝ)⁻¹ ^ k)) G).toNat : ℝ) := by
  intro L G
  let g := alphaFractalFun hp hα hs hf h0 hN
  have hg_cont : ContinuousOn g (Set.Icc (p 0) (p (Fin.last N))) :=
    continuousOn_alphaFractalFun hp hα hs hf h0 hN
  have hL_pos : 0 < L := sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) k
  let δ : ℝ := L / (N : ℝ) ^ k
  have hδ_pos : 0 < δ := div_pos hL_pos hNk_pos
  let r_nn : ℝ≥0 := Real.toNNReal (L / 2 * (N : ℝ)⁻¹ ^ k)
  have hr_eq : (r_nn : ℝ) = δ / 2 := by
    rw [Real.coe_toNNReal _ (by positivity), inv_pow]
    dsimp [δ]
    ring
  have hr_lt_δ : (r_nn : ℝ) < δ := by linarith [hr_eq]
  have hr_pos : 0 < r_nn := by
    rw [← NNReal.coe_pos, hr_eq]
    exact div_pos hδ_pos two_pos
  have hpack_ne_top : Metric.packingNumber r_nn G ≠ ⊤ :=
    packingNumber_alphaFractalGraph_ne_top hp hα hs hf h0 hN hr_pos
  let M : (Fin k → Fin N) → ℕ := fun w ↦ ⌊Δ w / δ⌋₊
  have hchoose := fun w ↦ exists_vert_sep_in_fifCylSet hp hg_cont w hδ_pos (hΔ_nn w) (hΔ w)
  choose xpt hxpt_mem hxpt_sep using hchoose
  have hpar_le : ∀ r : ℕ,
      ((∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin N ↦ wordIdx w % 2 = r), (M w + 1) : ℕ) :
        ℝ) ≤ (Metric.packingNumber r_nn G).toNat := by
    intro r
    let Wr := {w : Fin k → Fin N // wordIdx w % 2 = r}
    let idxT := Σ w : Wr, Fin (M w.1 + 1)
    let pt : idxT → ℝ × ℝ := fun z ↦ (xpt z.1.1 z.2, g (xpt z.1.1 z.2))
    have hsep_aux : ∀ z₁ z₂ : idxT, z₁ ≠ z₂ → δ ≤ dist (pt z₁) (pt z₂) := by
      intro z₁ z₂ hne
      by_cases hw : z₁.1.1 = z₂.1.1
      · rcases z₁ with ⟨⟨w₁, hw₁⟩, j₁⟩
        rcases z₂ with ⟨⟨w₂, hw₂⟩, j₂⟩
        dsimp at hw
        subst hw
        have hj : j₁ ≠ j₂ := fun hj_eq ↦ hne (by subst hj_eq; rfl)
        have hvert : δ ≤ dist (g (xpt w₁ j₁)) (g (xpt w₁ j₂)) := by
          rw [Real.dist_eq]
          exact hxpt_sep w₁ j₁ j₂ hj
        exact hvert.trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
      · have hpar : wordIdx z₁.1.1 % 2 = wordIdx z₂.1.1 % 2 := z₁.1.2.trans z₂.1.2.symm
        have hhoriz : δ ≤ dist (xpt z₁.1.1 z₁.2) (xpt z₂.1.1 z₂.2) :=
          dist_ge_of_mem_fifCylSet_of_parity hp hp_unif hw hpar
            (hxpt_mem z₁.1.1 z₁.2) (hxpt_mem z₂.1.1 z₂.2)
        exact hhoriz.trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
    have hpt_inj : Function.Injective pt := by
      intro z₁ z₂ heq
      by_contra hne
      have h1 := hsep_aux z₁ z₂ hne
      rw [heq, dist_self] at h1
      linarith
    let S_fin : Finset (ℝ × ℝ) := Finset.univ.image pt
    let S : Set (ℝ × ℝ) := (S_fin : Set (ℝ × ℝ))
    have hS_sub : S ⊆ G := by
      rintro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨z, _, rfl⟩ := hmem
      exact (mem_alphaFractalGraph_iff hp hα hs hf h0 hN).mpr
        ⟨xpt z.1.1 z.2, fifCylSet_subset_Icc hp k z.1.1 (hxpt_mem z.1.1 z.2), rfl⟩
    have hS_sep : Metric.IsSeparated r_nn S := by
      rintro _ hm₁ _ hm₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hm₁ hm₂
      obtain ⟨z₁, _, rfl⟩ := hm₁
      obtain ⟨z₂, _, rfl⟩ := hm₂
      have hz_ne : z₁ ≠ z₂ := fun h ↦ hne (congrArg pt h)
      have hlt : (r_nn : ℝ) < dist (pt z₁) (pt z₂) := hr_lt_δ.trans_le (hsep_aux z₁ z₂ hz_ne)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff ((NNReal.coe_pos.mpr hr_pos).trans hlt)).mpr hlt
    have hpack_ge : S.encard ≤ Metric.packingNumber r_nn G :=
      hS_sep.encard_le_packingNumber hS_sub
    have hS_card : S.encard = (S_fin.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S_fin
    have himg_card : S_fin.card =
        ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin N ↦ wordIdx w % 2 = r), (M w + 1) := by
      rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp)
        (fun w : Wr ↦ M w.1 + 1)
        (fun w : ↥(Finset.univ.filter fun w : Fin k → Fin N ↦ wordIdx w % 2 = r) ↦ M w.1 + 1)
        (fun _ ↦ rfl)]
      exact Finset.sum_coe_sort _ (fun w ↦ M w + 1)
    rw [hS_card, himg_card, ← ENat.natCast_toNat hpack_ne_top, Nat.cast_le] at hpack_ge
    exact_mod_cast hpack_ge
  have hsum_split :
      (∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin N ↦ wordIdx w % 2 = 0),
          ((M w : ℝ) + 1)) +
        (∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin N ↦ wordIdx w % 2 = 1),
          ((M w : ℝ) + 1)) =
      ∑ w : Fin k → Fin N, ((M w : ℝ) + 1) := by
    have hfilt : Finset.univ.filter (fun w : Fin k → Fin N ↦ wordIdx w % 2 = 1) =
        Finset.univ.filter (fun w : Fin k → Fin N ↦ ¬ wordIdx w % 2 = 0) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilt, Finset.sum_filter_add_sum_filter_not]
  have hsum_ge : ∑ w : Fin k → Fin N, Δ w / δ ≤ ∑ w : Fin k → Fin N, ((M w : ℝ) + 1) :=
    Finset.sum_le_sum fun w _ ↦ (Nat.lt_floor_add_one (Δ w / δ)).le
  have hmax_le : (∑ w : Fin k → Fin N, Δ w / δ) / 2 ≤
      ((Metric.packingNumber r_nn G).toNat : ℝ) := by
    have h0' : (∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin N ↦ wordIdx w % 2 = 0),
        ((M w : ℝ) + 1)) ≤ (Metric.packingNumber r_nn G).toNat := by
      simpa using hpar_le 0
    have h1' : (∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin N ↦ wordIdx w % 2 = 1),
        ((M w : ℝ) + 1)) ≤ (Metric.packingNumber r_nn G).toNat := by
      simpa using hpar_le 1
    linarith
  have hlhs_eq : ((N : ℝ) ^ k / (2 * L)) * ∑ w : Fin k → Fin N, Δ w =
      (∑ w : Fin k → Fin N, Δ w / δ) / 2 := by
    have hterm : ∀ w : Fin k → Fin N, Δ w / δ = ((N : ℝ) ^ k / L) * Δ w := fun w ↦ by
      dsimp [δ]
      field_simp [hL_pos.ne', hNk_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp [hL_pos.ne']
  exact hlhs_eq.symm ▸ hmax_le

private lemma linDev_fifSubMap {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    {α : Fin N → ℝ} {s f : ℝ → ℝ} (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    (i : Fin N) {u₀ u₁ u₂ : ℝ} (hu₀ : u₀ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hu₁ : u₁ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hu₂ : u₂ ∈ Set.Icc (p 0) (p (Fin.last N))) (_h02 : u₀ < u₂) :
    let g := alphaFractalFun hp hα hs hf h0 hN
    linDev g (fifSubMap p i u₀) (fifSubMap p i u₁) (fifSubMap p i u₂) =
      α i * linDev g u₀ u₁ u₂ +
        linDev f (fifSubMap p i u₀) (fifSubMap p i u₁) (fifSubMap p i u₂) -
        α i * linDev s u₀ u₁ u₂ := by
  intro g
  have ha_pos : 0 < fifScaleCoeff p i := fifScaleCoeff_pos hp i
  have hθ : (fifSubMap p i u₁ - fifSubMap p i u₀) / (fifSubMap p i u₂ - fifSubMap p i u₀) =
      (u₁ - u₀) / (u₂ - u₀) := by
    have h1 : fifSubMap p i u₁ - fifSubMap p i u₀ = fifScaleCoeff p i * (u₁ - u₀) := by
      simp only [fifSubMap_apply]; ring
    have h2 : fifSubMap p i u₂ - fifSubMap p i u₀ = fifScaleCoeff p i * (u₂ - u₀) := by
      simp only [fifSubMap_apply]; ring
    rw [h1, h2, mul_div_mul_left _ _ ha_pos.ne']
  have hg0 := alphaFractalFun_fifSubMap_eq hp hα hs hf h0 hN i hu₀
  have hg1 := alphaFractalFun_fifSubMap_eq hp hα hs hf h0 hN i hu₁
  have hg2 := alphaFractalFun_fifSubMap_eq hp hα hs hf h0 hN i hu₂
  dsimp only [linDev]
  rw [hθ]
  change g (fifSubMap p i u₁) - ((1 - (u₁ - u₀) / (u₂ - u₀)) * g (fifSubMap p i u₀) +
    (u₁ - u₀) / (u₂ - u₀) * g (fifSubMap p i u₂)) = _
  dsimp only [g]
  rw [hg0, hg1, hg2]
  ring

private lemma abs_linDev_le_pair {g : ℝ → ℝ} {u₀ u₁ u₂ : ℝ} (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂)
    (h02 : u₀ < u₂) :
    |linDev g u₀ u₁ u₂| ≤ |g u₁ - g u₀| ∨ |linDev g u₀ u₁ u₂| ≤ |g u₁ - g u₂| := by
  set θ : ℝ := (u₁ - u₀) / (u₂ - u₀)
  have h02_pos : 0 < u₂ - u₀ := sub_pos.mpr h02
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h01) h02_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one h02_pos).mpr (by linarith)
  have hsplit : linDev g u₀ u₁ u₂ = (1 - θ) * (g u₁ - g u₀) + θ * (g u₁ - g u₂) := by
    dsimp [linDev]; ring
  have htri : |linDev g u₀ u₁ u₂| ≤ (1 - θ) * |g u₁ - g u₀| + θ * |g u₁ - g u₂| := by
    rw [hsplit]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
  have hmax : (1 - θ) * |g u₁ - g u₀| + θ * |g u₁ - g u₂| ≤
      max |g u₁ - g u₀| |g u₁ - g u₂| := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left |g u₁ - g u₀| |g u₁ - g u₂|)
      (sub_nonneg.mpr hθ1)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right |g u₁ - g u₀| |g u₁ - g u₂|) hθ0
    linarith
  rcases le_max_iff.mp (htri.trans hmax) with h | h
  · exact Or.inl h
  · exact Or.inr h

private lemma abs_linDev_le_lipschitz {K : ℝ≥0} {h : ℝ → ℝ} {S : Set ℝ}
    (hh : LipschitzOnWith K h S) {u₀ u₁ u₂ : ℝ} (hu₀ : u₀ ∈ S) (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂) (h02 : u₀ < u₂) :
    |linDev h u₀ u₁ u₂| ≤ (K : ℝ) * (u₂ - u₀) / 2 := by
  set θ : ℝ := (u₁ - u₀) / (u₂ - u₀)
  have h02_pos : 0 < u₂ - u₀ := sub_pos.mpr h02
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h01) h02_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one h02_pos).mpr (by linarith)
  have hsplit : linDev h u₀ u₁ u₂ = (1 - θ) * (h u₁ - h u₀) + θ * (h u₁ - h u₂) := by
    dsimp [linDev]; ring
  have hd1 : |h u₁ - h u₀| ≤ (K : ℝ) * (u₁ - u₀) := by
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h01)] using hh.dist_le_mul u₁ hu₁ u₀ hu₀
  have hd2 : |h u₁ - h u₂| ≤ (K : ℝ) * (u₂ - u₁) := by
    simpa [Real.dist_eq, abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr h12)] using
      hh.dist_le_mul u₁ hu₁ u₂ hu₂
  have htri : |linDev h u₀ u₁ u₂| ≤ (1 - θ) * |h u₁ - h u₀| + θ * |h u₁ - h u₂| := by
    rw [hsplit]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
  have hsum : (1 - θ) * ((K : ℝ) * (u₁ - u₀)) + θ * ((K : ℝ) * (u₂ - u₁)) =
      2 * θ * (1 - θ) * ((K : ℝ) * (u₂ - u₀)) := by
    have h10 : u₁ - u₀ = θ * (u₂ - u₀) := by dsimp [θ]; field_simp [h02_pos.ne']
    have h21 : u₂ - u₁ = (1 - θ) * (u₂ - u₀) := by dsimp [θ]; field_simp [h02_pos.ne']; ring
    rw [h10, h21]
    ring
  have hquad : 2 * θ * (1 - θ) ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - 2 * θ)]
  have hK_nn : 0 ≤ (K : ℝ) * (u₂ - u₀) := mul_nonneg K.coe_nonneg h02_pos.le
  calc
    |linDev h u₀ u₁ u₂| ≤ (1 - θ) * ((K : ℝ) * (u₁ - u₀)) + θ * ((K : ℝ) * (u₂ - u₁)) :=
      htri.trans (add_le_add (mul_le_mul_of_nonneg_left hd1 (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left hd2 hθ0))
    _ = 2 * θ * (1 - θ) * ((K : ℝ) * (u₂ - u₀)) := hsum
    _ ≤ (1 / 2) * ((K : ℝ) * (u₂ - u₀)) := mul_le_mul_of_nonneg_right hquad hK_nn
    _ = (K : ℝ) * (u₂ - u₀) / 2 := by ring

private lemma fifCylMap_strictMono {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (k : ℕ) (w : Fin k → Fin N) : StrictMono (fifCylMap p k w) := by
  intro t₁ t₂ ht
  have hsub := fifCylMap_sub hp hp_unif k w t₁ t₂
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ ^ k := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))) k
  have hmul : (N : ℝ)⁻¹ ^ k * (t₁ - t₂) < 0 := mul_neg_of_pos_of_neg hpos (sub_neg.mpr ht)
  linarith

private lemma lowerBoxDim_alphaFractalGraph_ge_log_of_growth {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    (hκ : 1 < ∑ i : Fin N, |α i|)
    {u₀ u₁ u₂ : ℝ} (hu₀ : u₀ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hu₁ : u₁ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hu₂ : u₂ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂) (h02 : u₀ < u₂)
    {k₀ : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgrowth : ∀ k : ℕ, k₀ ≤ k →
      c₀ * (∑ i : Fin N, |α i|) ^ k ≤
        ∑ w : Fin k → Fin N,
          |linDev (alphaFractalFun hp hα hs hf h0 hN)
            (fifCylMap p k w u₀) (fifCylMap p k w u₁) (fifCylMap p k w u₂)|) :
    ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N) ≤
      Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) := by
  let κ : ℝ := ∑ i : Fin N, |α i|
  let G := alphaFractalGraph hp hα hs hf h0 hN
  let g := alphaFractalFun hp hα hs hf h0 hN
  let L : ℝ := p (Fin.last N) - p 0
  have hL_pos : 0 < L := sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  let Npack : ℝ → ℕ := fun ρ ↦ (Metric.packingNumber (Real.toNNReal ((L / 2) * ρ)) G).toNat
  have hNpack_le : ∀ ρ ∈ Set.Ioo 0 (1 : ℝ),
      (Npack ρ : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal ((L / 2) * ρ)) G := fun ρ _ ↦
    ENat.natCast_toNat_le_self _
  have hNpack_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → Npack ρ₂ ≤ Npack ρ₁ :=
    fun ρ₁ ρ₂ hρ₁ hρ₁₂ _ ↦ by
      have hle : Real.toNNReal ((L / 2) * ρ₁) ≤ Real.toNNReal ((L / 2) * ρ₂) :=
        Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hρ₁₂ (by positivity))
      have hε₁ : 0 < Real.toNNReal ((L / 2) * ρ₁) := Real.toNNReal_pos.mpr (by positivity)
      have hε₂ : 0 < Real.toNNReal ((L / 2) * ρ₂) :=
        Real.toNNReal_pos.mpr (mul_pos (by positivity) (hρ₁.trans_le hρ₁₂))
      have hanti : Metric.packingNumber (Real.toNNReal ((L / 2) * ρ₂)) G ≤
          Metric.packingNumber (Real.toNNReal ((L / 2) * ρ₁)) G := by
        simp only [Metric.packingNumber, iSup_le_iff]
        exact fun C hC_sub hC_sep ↦ le_iSup₂_of_le C hC_sub
          (le_iSup_of_le (fun x hx y hy hxy ↦
            lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hle) (hC_sep hx hy hxy)) le_rfl)
      rwa [← ENat.natCast_le_natCast,
        ENat.natCast_toNat (packingNumber_alphaFractalGraph_ne_top hp hα hs hf h0 hN hε₂),
        ENat.natCast_toNat (packingNumber_alphaFractalGraph_ne_top hp hα hs hf h0 hN hε₁)]
  have hr0 : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have hr1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN_gt1
  have hlim_le : liminf (fun k : ℕ ↦
      ENNReal.ofReal (Real.log (Npack ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * (-Real.log (N : ℝ)⁻¹))))
      atTop ≤ Metric.lowerBoxDim G := by
    have h1 := Metric.liminf_log_div_neg_log_le_lowerBoxDim (A := G)
      (by positivity : 0 < L / 2) one_pos hNpack_le
    rwa [Metric.liminf_log_div_neg_log_eq_liminf_pow hr0 hr1 hNpack_anti] at h1
  let v : ℕ → ℝ := fun k ↦
    (Real.log (c₀ / (2 * L)) / (k : ℝ)) / Real.log N + (1 + Real.log κ / Real.log N)
  have hev : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (v k) ≤
        ENNReal.ofReal
          (Real.log (Npack ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * (-Real.log (N : ℝ)⁻¹))) := by
    filter_upwards [eventually_ge_atTop (max k₀ 1)] with k hk
    have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    let Δ : (Fin k → Fin N) → ℝ := fun w ↦
      |linDev g (fifCylMap p k w u₀) (fifCylMap p k w u₁) (fifCylMap p k w u₂)|
    have hΔ_osc : ∀ w : Fin k → Fin N,
        ∃ u ∈ fifCylSet p k w, ∃ v ∈ fifCylSet p k w, Δ w ≤ |g u - g v| := fun w ↦ by
      have hm := fifCylMap_strictMono hp hp_unif k w
      have hc01 : fifCylMap p k w u₀ ≤ fifCylMap p k w u₁ := hm.monotone h01
      have hc12 : fifCylMap p k w u₁ ≤ fifCylMap p k w u₂ := hm.monotone h12
      have hc02 : fifCylMap p k w u₀ < fifCylMap p k w u₂ := hm h02
      rcases abs_linDev_le_pair (g := g) hc01 hc12 hc02 with h | h
      · exact ⟨fifCylMap p k w u₁, ⟨u₁, hu₁, rfl⟩, fifCylMap p k w u₀, ⟨u₀, hu₀, rfl⟩, h⟩
      · exact ⟨fifCylMap p k w u₁, ⟨u₁, hu₁, rfl⟩, fifCylMap p k w u₂, ⟨u₂, hu₂, rfl⟩, h⟩
    have hpack_bound := packingNumber_alphaFractalGraph_ge hp hp_unif hα hs hf h0 hN k Δ
      (fun _ ↦ abs_nonneg _) hΔ_osc
    have hgrow := hgrowth k hk0
    have hcomb : (c₀ / (2 * L)) * ((N : ℝ) * κ) ^ k ≤ (Npack ((N : ℝ)⁻¹ ^ k) : ℝ) := by
      have h1 : (c₀ / (2 * L)) * ((N : ℝ) * κ) ^ k = ((N : ℝ) ^ k / (2 * L)) * (c₀ * κ ^ k) := by
        rw [mul_pow]; ring
      have h2 : ((N : ℝ) ^ k / (2 * L)) * (c₀ * κ ^ k) ≤
          ((N : ℝ) ^ k / (2 * L)) * ∑ w : Fin k → Fin N, Δ w :=
        mul_le_mul_of_nonneg_left hgrow (by positivity)
      exact h1 ▸ h2.trans hpack_bound
    have hNκ_pos : 0 < (N : ℝ) * κ := mul_pos hN_pos hκ_pos
    have hLHS_pos : 0 < (c₀ / (2 * L)) * ((N : ℝ) * κ) ^ k := by positivity
    have hlog_ge : Real.log (c₀ / (2 * L)) + (k : ℝ) * Real.log ((N : ℝ) * κ) ≤
        Real.log (Npack ((N : ℝ)⁻¹ ^ k) : ℝ) := by
      have h1 := Real.log_le_log hLHS_pos hcomb
      rwa [Real.log_mul (by positivity) (pow_pos hNκ_pos k).ne', Real.log_pow] at h1
    have hneg_log : -Real.log (N : ℝ)⁻¹ = Real.log (N : ℝ) := by rw [Real.log_inv, neg_neg]
    have hdiv_ge : v k ≤
        Real.log (Npack ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * (-Real.log (N : ℝ)⁻¹)) := by
      rw [hneg_log]
      have hlogNκ : Real.log ((N : ℝ) * κ) = Real.log (N : ℝ) + Real.log κ :=
        Real.log_mul hN_pos.ne' hκ_pos.ne'
      have hdiv := div_le_div_of_nonneg_right hlog_ge (mul_pos hk_pos hlogN_pos).le
      refine le_trans ?_ hdiv
      dsimp [v]
      rw [hlogNκ]
      field_simp [hk_pos.ne', hlogN_pos.ne']
      linarith
    exact ENNReal.ofReal_le_ofReal hdiv_ge
  have htend_const_div : Tendsto (fun k : ℕ ↦ Real.log (c₀ / (2 * L)) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend_v : Tendsto v atTop (𝓝 (1 + Real.log κ / Real.log N)) := by
    have hfrac := htend_const_div.div_const (Real.log (N : ℝ))
    simpa only [zero_div, zero_add] using hfrac.add tendsto_const_nhds
  have htend_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (v k)) atTop
      (𝓝 (ENNReal.ofReal (1 + Real.log κ / Real.log N))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend_v
  exact (htend_enn.liminf_eq.symm.trans_le (liminf_le_liminf hev)).trans hlim_le

/-- Repaired Proposition 4.1 (matching lower bound under non-cancellation): on a uniform
$N$-subinterval partition ($N \ge 2$) with Lipschitz data $f, \ss$ and $\kappa = \sum_i |\alpha_i|
> 1$, if at some cylinder level $k_0$ and triple $u_0 < u_1 < u_2$ in $[p_0, p_N]$ the total
three-point non-affinity exceeds the Lipschitz drift threshold
$\frac{1}{2}(K_f + \kappa K_s)(p_N - p_0) / (\kappa - 1)$, then
$1 + \log_N \kappa \le \underline{\dim}_{\mathrm{B}}(G(f^\alpha))$. -/
theorem lowerBoxDim_alphaFractalGraph_ge_log_of_nondegenerate {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks : ℝ≥0}
    (hf_lip : LipschitzOnWith Kf f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_lip : LipschitzOnWith Ks s (Set.Icc (p 0) (p (Fin.last N))))
    (hκ : 1 < ∑ i : Fin N, |α i|)
    {u₀ u₁ u₂ : ℝ} (hu₀ : u₀ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hu₁ : u₁ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hu₂ : u₂ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂) (h02 : u₀ < u₂) (k₀ : ℕ)
    (hnondeg : ((Kf : ℝ) + (∑ i : Fin N, |α i|) * (Ks : ℝ)) * (p (Fin.last N) - p 0) / 2 <
      ((∑ i : Fin N, |α i|) - 1) *
        ∑ w : Fin k₀ → Fin N,
          |linDev (alphaFractalFun hp hα hs hf h0 hN)
            (fifCylMap p k₀ w u₀) (fifCylMap p k₀ w u₁) (fifCylMap p k₀ w u₂)|) :
    ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N) ≤
      Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) := by
  let κ : ℝ := ∑ i : Fin N, |α i|
  let g := alphaFractalFun hp hα hs hf h0 hN
  let L : ℝ := p (Fin.last N) - p 0
  let C : ℝ := ((Kf : ℝ) + κ * (Ks : ℝ)) * L / 2
  let E : ℕ → ℝ := fun k ↦
    ∑ w : Fin k → Fin N,
      |linDev g (fifCylMap p k w u₀) (fifCylMap p k w u₁) (fifCylMap p k w u₂)|
  have hL_pos : 0 < L := sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hκ_sub : 0 < κ - 1 := sub_pos.mpr hκ
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hstep : ∀ k : ℕ, κ * E k - C ≤ E (k + 1) := by
    intro k
    have hsplit : E (k + 1) = ∑ i : Fin N, ∑ w' : Fin k → Fin N,
        |linDev g (fifSubMap p i (fifCylMap p k w' u₀))
          (fifSubMap p i (fifCylMap p k w' u₁))
          (fifSubMap p i (fifCylMap p k w' u₂))| := by
      dsimp [E]
      rw [← Fintype.sum_equiv (wordConsEquiv N k)
        (fun q ↦ |linDev g (fifCylMap p (k + 1) (Fin.cons q.1 q.2) u₀)
          (fifCylMap p (k + 1) (Fin.cons q.1 q.2) u₁)
          (fifCylMap p (k + 1) (Fin.cons q.1 q.2) u₂)|)
        (fun w ↦ |linDev g (fifCylMap p (k + 1) w u₀) (fifCylMap p (k + 1) w u₁)
          (fifCylMap p (k + 1) w u₂)|) (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
      simp [fifCylMap]
    have hterm_ge : ∀ (i : Fin N) (w' : Fin k → Fin N),
        |α i| *
            |linDev g (fifCylMap p k w' u₀) (fifCylMap p k w' u₁) (fifCylMap p k w' u₂)| -
          (|linDev f (fifSubMap p i (fifCylMap p k w' u₀))
              (fifSubMap p i (fifCylMap p k w' u₁))
              (fifSubMap p i (fifCylMap p k w' u₂))| +
            |α i| * |linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
              (fifCylMap p k w' u₂)|) ≤
        |linDev g (fifSubMap p i (fifCylMap p k w' u₀))
          (fifSubMap p i (fifCylMap p k w' u₁))
          (fifSubMap p i (fifCylMap p k w' u₂))| := by
      intro i w'
      have hm := fifCylMap_strictMono hp hp_unif k w'
      have hcw0 := fifCylMap_mem_Icc hp k w' hu₀
      have hcw1 := fifCylMap_mem_Icc hp k w' hu₁
      have hcw2 := fifCylMap_mem_Icc hp k w' hu₂
      have heq := linDev_fifSubMap hp hα hs hf h0 hN i hcw0 hcw1 hcw2 (hm h02)
      change |linDev g (fifSubMap p i (fifCylMap p k w' u₀))
          (fifSubMap p i (fifCylMap p k w' u₁))
          (fifSubMap p i (fifCylMap p k w' u₂))| ≥ _
      rw [heq]
      have h1 : |α i * linDev g (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
            (fifCylMap p k w' u₂)| ≤
          |α i * linDev g (fifCylMap p k w' u₀) (fifCylMap p k w' u₁) (fifCylMap p k w' u₂) +
            linDev f (fifSubMap p i (fifCylMap p k w' u₀))
              (fifSubMap p i (fifCylMap p k w' u₁))
              (fifSubMap p i (fifCylMap p k w' u₂)) -
            α i * linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
              (fifCylMap p k w' u₂)| +
          |linDev f (fifSubMap p i (fifCylMap p k w' u₀))
              (fifSubMap p i (fifCylMap p k w' u₁))
              (fifSubMap p i (fifCylMap p k w' u₂)) -
            α i * linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
              (fifCylMap p k w' u₂)| := by
        have htri := abs_add_le
          (α i * linDev g (fifCylMap p k w' u₀) (fifCylMap p k w' u₁) (fifCylMap p k w' u₂) +
            linDev f (fifSubMap p i (fifCylMap p k w' u₀))
              (fifSubMap p i (fifCylMap p k w' u₁))
              (fifSubMap p i (fifCylMap p k w' u₂)) -
            α i * linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
              (fifCylMap p k w' u₂))
          (-(linDev f (fifSubMap p i (fifCylMap p k w' u₀))
              (fifSubMap p i (fifCylMap p k w' u₁))
              (fifSubMap p i (fifCylMap p k w' u₂)) -
            α i * linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
              (fifCylMap p k w' u₂)))
        rw [abs_neg] at htri
        convert htri using 2
        ring
      have h2 : |linDev f (fifSubMap p i (fifCylMap p k w' u₀))
            (fifSubMap p i (fifCylMap p k w' u₁))
            (fifSubMap p i (fifCylMap p k w' u₂)) -
          α i * linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
            (fifCylMap p k w' u₂)| ≤
          |linDev f (fifSubMap p i (fifCylMap p k w' u₀))
            (fifSubMap p i (fifCylMap p k w' u₁))
            (fifSubMap p i (fifCylMap p k w' u₂))| +
          |α i| * |linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
            (fifCylMap p k w' u₂)| := by
        simpa [abs_mul] using abs_sub
          (linDev f (fifSubMap p i (fifCylMap p k w' u₀))
            (fifSubMap p i (fifCylMap p k w' u₁))
            (fifSubMap p i (fifCylMap p k w' u₂)))
          (α i * linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁) (fifCylMap p k w' u₂))
      rw [abs_mul] at h1
      linarith
    have hcard : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
      simp [Fintype.card_fin]
    have herr_f : (∑ i : Fin N, ∑ w' : Fin k → Fin N,
        |linDev f (fifSubMap p i (fifCylMap p k w' u₀))
          (fifSubMap p i (fifCylMap p k w' u₁))
          (fifSubMap p i (fifCylMap p k w' u₂))|) ≤ (Kf : ℝ) * L / 2 := by
      have hbound : ∀ (i : Fin N) (w' : Fin k → Fin N),
          |linDev f (fifSubMap p i (fifCylMap p k w' u₀))
            (fifSubMap p i (fifCylMap p k w' u₁))
            (fifSubMap p i (fifCylMap p k w' u₂))| ≤
          (Kf : ℝ) * (L / (N : ℝ) ^ (k + 1)) / 2 := fun i w' ↦ by
        let w : Fin (k + 1) → Fin N := Fin.cons i w'
        have hm := fifCylMap_strictMono hp hp_unif (k + 1) w
        have hcw0 := fifCylMap_mem_Icc hp (k + 1) w hu₀
        have hcw1 := fifCylMap_mem_Icc hp (k + 1) w hu₁
        have hcw2 := fifCylMap_mem_Icc hp (k + 1) w hu₂
        have hlip := abs_linDev_le_lipschitz hf_lip hcw0 hcw1 hcw2
          (hm.monotone h01) (hm.monotone h12) (hm h02)
        have hd : fifCylMap p (k + 1) w u₂ - fifCylMap p (k + 1) w u₀ ≤
            L / (N : ℝ) ^ (k + 1) := by
          have hsub := dist_le_of_mem_fifCylSet hp hp_unif (k + 1) w
            ⟨u₂, hu₂, rfl⟩ ⟨u₀, hu₀, rfl⟩
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hm h02))] at hsub
          exact hsub
        have heq0 : fifCylMap p (k + 1) w u₀ = fifSubMap p i (fifCylMap p k w' u₀) := rfl
        have heq1 : fifCylMap p (k + 1) w u₁ = fifSubMap p i (fifCylMap p k w' u₁) := rfl
        have heq2 : fifCylMap p (k + 1) w u₂ = fifSubMap p i (fifCylMap p k w' u₂) := rfl
        rw [← heq0, ← heq1, ← heq2]
        exact hlip.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd Kf.coe_nonneg)
          two_pos.le)
      have hsum_le : (∑ i : Fin N, ∑ w' : Fin k → Fin N,
          |linDev f (fifSubMap p i (fifCylMap p k w' u₀))
            (fifSubMap p i (fifCylMap p k w' u₁))
            (fifSubMap p i (fifCylMap p k w' u₂))|) ≤
          ∑ _i : Fin N, ∑ _w' : Fin k → Fin N,
            (Kf : ℝ) * (L / (N : ℝ) ^ (k + 1)) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun w' _ ↦ hbound i w'
      refine hsum_le.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
      have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
      rw [pow_succ]
      field_simp [hN0]
    have herr_s : (∑ i : Fin N, ∑ w' : Fin k → Fin N,
        |α i| * |linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
          (fifCylMap p k w' u₂)|) ≤ κ * (Ks : ℝ) * L / 2 := by
      have hbound : ∀ (i : Fin N) (w' : Fin k → Fin N),
          |α i| * |linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
            (fifCylMap p k w' u₂)| ≤
          |α i| * ((Ks : ℝ) * (L / (N : ℝ) ^ k) / 2) := fun i w' ↦ by
        have hm := fifCylMap_strictMono hp hp_unif k w'
        have hcw0 := fifCylMap_mem_Icc hp k w' hu₀
        have hcw1 := fifCylMap_mem_Icc hp k w' hu₁
        have hcw2 := fifCylMap_mem_Icc hp k w' hu₂
        have hlip := abs_linDev_le_lipschitz hs_lip hcw0 hcw1 hcw2
          (hm.monotone h01) (hm.monotone h12) (hm h02)
        have hd : fifCylMap p k w' u₂ - fifCylMap p k w' u₀ ≤ L / (N : ℝ) ^ k := by
          have hsub := dist_le_of_mem_fifCylSet hp hp_unif k w' ⟨u₂, hu₂, rfl⟩ ⟨u₀, hu₀, rfl⟩
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hm h02))] at hsub
          exact hsub
        exact mul_le_mul_of_nonneg_left
          (hlip.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd Ks.coe_nonneg)
            two_pos.le)) (abs_nonneg _)
      have hsum_le : (∑ i : Fin N, ∑ w' : Fin k → Fin N,
          |α i| * |linDev s (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
            (fifCylMap p k w' u₂)|) ≤
          ∑ i : Fin N, ∑ _w' : Fin k → Fin N, |α i| * ((Ks : ℝ) * (L / (N : ℝ) ^ k) / 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun w' _ ↦ hbound i w'
      refine hsum_le.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      change (N : ℝ) ^ k * (κ * ((Ks : ℝ) * (L / (N : ℝ) ^ k) / 2)) = _
      have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp [hN0]
    have hmain : (∑ i : Fin N, ∑ w' : Fin k → Fin N,
        |α i| * |linDev g (fifCylMap p k w' u₀) (fifCylMap p k w' u₁)
          (fifCylMap p k w' u₂)|) = κ * E k := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    have hsum_term := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N)))
      fun i _ ↦ Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → Fin N)))
        fun w' _ ↦ hterm_ge i w'
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_term
    rw [← hsplit, hmain] at hsum_term
    have hC_eq : (Kf : ℝ) * L / 2 + κ * (Ks : ℝ) * L / 2 = C := by dsimp [C]; ring
    linarith
  let δ₀ : ℝ := E k₀ - C / (κ - 1)
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    rw [sub_pos, div_lt_iff₀ hκ_sub]
    simpa only [mul_comm (E k₀) (κ - 1)] using hnondeg
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hshift : ∀ m : ℕ, δ₀ * κ ^ m ≤ E (k₀ + m) - C / (κ - 1) := by
    intro m
    induction m with
    | zero => simp [δ₀]
    | succ m ih =>
      have hm : κ * E (k₀ + m) - C ≤ E (k₀ + (m + 1)) := by
        rw [← add_assoc]
        exact hstep (k₀ + m)
      have hmul : κ * (δ₀ * κ ^ m) ≤ κ * (E (k₀ + m) - C / (κ - 1)) :=
        mul_le_mul_of_nonneg_left ih hκ_pos.le
      have hmul' : κ * (δ₀ * κ ^ m) ≤ κ * E (k₀ + m) - κ * (C / (κ - 1)) :=
        hmul.trans_eq (mul_sub _ _ _)
      have hC_id : κ * (C / (κ - 1)) - C = C / (κ - 1) := by
        field_simp [hκ_sub.ne']; ring
      have hpow : δ₀ * κ ^ (m + 1) = κ * (δ₀ * κ ^ m) := by rw [pow_succ']; ring
      rw [hpow]
      linarith [hm, hmul', hC_id]
  let c₀ : ℝ := δ₀ / κ ^ k₀
  have hc₀_pos : 0 < c₀ := div_pos hδ₀_pos (pow_pos hκ_pos k₀)
  refine lowerBoxDim_alphaFractalGraph_ge_log_of_growth hN2 hp hp_unif hα hs hf h0 hN hκ
    hu₀ hu₁ hu₂ h01 h12 h02 (k₀ := k₀) hc₀_pos (fun k hk ↦ ?_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm := hshift m
  have hCdiv_nn : 0 ≤ C / (κ - 1) := div_nonneg hC_nn hκ_sub.le
  have heq : c₀ * κ ^ (k₀ + m) = δ₀ * κ ^ m := by
    dsimp [c₀]; rw [pow_add]; field_simp [(pow_pos hκ_pos k₀).ne']
  linarith

/-- Repaired Proposition 4.1 (exact equality for general Lipschitz data under non-cancellation):
on a uniform $N$-subinterval partition ($N \ge 2$) with Lipschitz data $f, \ss$ and
$\kappa = \sum_i |\alpha_i| > 1$, if at some cylinder level $k_0$ and triple $u_0 < u_1 < u_2$ in
$[p_0, p_N]$ the total three-point non-affinity exceeds the Lipschitz drift threshold, then
$\underline{\dim}_{\mathrm{B}}(G(f^\alpha)) = \overline{\dim}_{\mathrm{B}}(G(f^\alpha)) =
1 + \log_N \kappa$. -/
theorem boxDim_alphaFractalGraph_eq_of_lipschitzOn_of_nondegenerate {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    {Kf Ks : ℝ≥0}
    (hf_lip : LipschitzOnWith Kf f (Set.Icc (p 0) (p (Fin.last N))))
    (hs_lip : LipschitzOnWith Ks s (Set.Icc (p 0) (p (Fin.last N))))
    (hκ : 1 < ∑ i : Fin N, |α i|)
    {u₀ u₁ u₂ : ℝ} (hu₀ : u₀ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hu₁ : u₁ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (hu₂ : u₂ ∈ Set.Icc (p 0) (p (Fin.last N)))
    (h01 : u₀ ≤ u₁) (h12 : u₁ ≤ u₂) (h02 : u₀ < u₂) (k₀ : ℕ)
    (hnondeg : ((Kf : ℝ) + (∑ i : Fin N, |α i|) * (Ks : ℝ)) * (p (Fin.last N) - p 0) / 2 <
      ((∑ i : Fin N, |α i|) - 1) *
        ∑ w : Fin k₀ → Fin N,
          |linDev (alphaFractalFun hp hα hs hf h0 hN)
            (fifCylMap p k₀ w u₀) (fifCylMap p k₀ w u₁) (fifCylMap p k₀ w u₂)|) :
    Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) =
        ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N) ∧
      Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) =
        ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N) := by
  have hlo := lowerBoxDim_alphaFractalGraph_ge_log_of_nondegenerate hN2 hp hp_unif hα hs hf h0 hN
    hf_lip hs_lip hκ hu₀ hu₁ hu₂ h01 h12 h02 k₀ hnondeg
  have hhi := upperBoxDim_alphaFractalGraph_le_of_lipschitzOn_of_one_lt hN2 hp hp_unif hα hs hf
    h0 hN hf_lip hs_lip hκ
  have hmid := Metric.lowerBoxDim_le_upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN)
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

private lemma lipschitzOnWith_of_piecewiseAffine {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p) {f : ℝ → ℝ}
    (hf_aff : ∀ i : Fin N, ∃ a b : ℝ,
      Set.EqOn f (fun x ↦ a * x + b) (Set.Icc (p i.castSucc) (p i.succ))) :
    ∃ Kf : ℝ≥0, LipschitzOnWith Kf f (Set.Icc (p 0) (p (Fin.last N))) := by
  choose a b hab using hf_aff
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ |a i|
  have hK_nn : 0 ≤ K := (abs_nonneg (a ⟨0, NeZero.pos N⟩)).trans
    (Finset.le_sup' (fun i : Fin N ↦ |a i|) (Finset.mem_univ ⟨0, NeZero.pos N⟩))
  have hsub : ∀ (i : Fin N) {u v : ℝ},
      u ∈ Set.Icc (p i.castSucc) (p i.succ) → v ∈ Set.Icc (p i.castSucc) (p i.succ) →
      |f u - f v| ≤ K * |u - v| := fun i {u v} hu hv ↦ by
    rw [hab i hu, hab i hv, show (a i * u + b i) - (a i * v + b i) = a i * (u - v) by ring, abs_mul]
    have ha_le : |a i| ≤ K := Finset.le_sup' (fun j : Fin N ↦ |a j|) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right ha_le (abs_nonneg _)
  have hmono : ∀ {u v : ℝ}, u ∈ Set.Icc (p 0) (p (Fin.last N)) →
      v ∈ Set.Icc (p 0) (p (Fin.last N)) → u ≤ v → |f u - f v| ≤ K * |u - v| := by
    intro u v hu hv huv
    have hrec : ∀ m : ℕ, ∀ {u : ℝ} {i j : Fin N}, (j : ℕ) = (i : ℕ) + m →
        u ≤ v → u ∈ Set.Icc (p i.castSucc) (p i.succ) → v ∈ Set.Icc (p j.castSucc) (p j.succ) →
        |f u - f v| ≤ K * (v - u) := by
      intro m
      induction m with
      | zero =>
        intro u i j hm huv' hu_i hv_j
        have hij_eq : i = j := Fin.ext (by omega)
        subst hij_eq
        have h1 := hsub i hu_i hv_j
        rwa [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv')] at h1
      | succ m ih =>
        intro u i j hm _ hu_i hv_j
        have hj_lt : (j : ℕ) < N := j.isLt
        have hij : (i : ℕ) < (j : ℕ) := by omega
        let i1 : Fin N := ⟨i + 1, by omega⟩
        have hp_le : p i.succ ≤ v := by
          have : i.succ ≤ j.castSucc := by
            rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega
          exact (hp.monotone this).trans hv_j.1
        have hi_succ_mem : p i.succ ∈ Set.Icc (p i.castSucc) (p i.succ) :=
          ⟨(hp i.castSucc_lt_succ).le, le_rfl⟩
        have hi1_mem : p i.succ ∈ Set.Icc (p i1.castSucc) (p i1.succ) := by
          have heq : i.succ = i1.castSucc := Fin.ext rfl
          rw [heq]
          exact ⟨le_rfl, (hp i1.castSucc_lt_succ).le⟩
        have h1 : |f u - f (p i.succ)| ≤ K * (p i.succ - u) := by
          simpa [abs_of_nonpos (sub_nonpos.mpr hu_i.2)] using hsub i hu_i hi_succ_mem
        have h2 : |f (p i.succ) - f v| ≤ K * (v - p i.succ) :=
          ih (by dsimp [i1]; omega) hp_le hi1_mem hv_j
        have htri : |f u - f v| ≤ |f u - f (p i.succ)| + |f (p i.succ) - f v| :=
          abs_sub_le _ _ _
        linarith
    have huU : u ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) := by
      rw [iUnion_Icc_eq_Icc hp.monotone]; exact hu
    have hvU : v ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) := by
      rw [iUnion_Icc_eq_Icc hp.monotone]; exact hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp huU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hvU
    rcases le_or_gt (i : ℕ) (j : ℕ) with hij | hji
    · have h1 := hrec ((j : ℕ) - (i : ℕ)) (by omega) huv hi hj
      rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact h1
    · have h_eq_pts : u = v := by
        have hp_le : p j.succ ≤ p i.castSucc := hp.monotone <| by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega
        linarith [hi.1, hj.2]
      subst h_eq_pts
      simp
  refine ⟨Real.toNNReal K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal K hK_nn]
  rcases le_total x y with hxy | hyx
  · exact hmono hx hy hxy
  · rw [abs_sub_comm (f x), abs_sub_comm x]; exact hmono hy hx hyx

/-- Repaired Proposition 4.1 (classical Barnsley affine/piecewise-affine exact equality): on a
uniform $N$-subinterval partition ($N \ge 2$), if $f$ is piecewise affine on each subinterval
$[p_i, p_{i+1}]$, $\ss$ is affine on $[p_0, p_N]$ matching endpoints, the data points
$\{(p_k, f(p_k))\}_{k=0}^N$ are noncollinear, and $\kappa = \sum_{i=0}^{N-1} |\alpha_i| > 1$, then
both the lower and upper box-counting dimensions of $G(f^\alpha)$ equal $1 + \log_N \kappa$. -/
theorem boxDim_alphaFractalGraph_eq_of_piecewiseAffine {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ} (hp : StrictMono p)
    (hp_unif : ∀ k : Fin (N + 1), p k = p 0 + (k : ℝ) * ((p (Fin.last N) - p 0) / N))
    (hα : IsRBVerticallyContractive α)
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    (hf_aff : ∀ i : Fin N, ∃ a b : ℝ,
      Set.EqOn f (fun x ↦ a * x + b) (Set.Icc (p i.castSucc) (p i.succ)))
    (hs_aff : ∃ a b : ℝ, Set.EqOn s (fun x ↦ a * x + b) (Set.Icc (p 0) (p (Fin.last N))))
    (hnoncol : ¬ ∃ a b : ℝ, ∀ k : Fin (N + 1), f (p k) = a * p k + b)
    (hκ : 1 < ∑ i : Fin N, |α i|) :
    Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) =
        ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N) ∧
      Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) =
        ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |α i|) / Real.log N) := by
  obtain ⟨Kf, hf_lip⟩ := lipschitzOnWith_of_piecewiseAffine hp hf_aff
  obtain ⟨as, bs, hs_eq⟩ := hs_aff
  have hs_lip : LipschitzOnWith (Real.toNNReal |as|) s (Set.Icc (p 0) (p (Fin.last N))) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _), hs_eq hx, hs_eq hy,
      show (as * x + bs) - (as * y + bs) = as * (x - y) by ring, abs_mul]
  have hhi := upperBoxDim_alphaFractalGraph_le_of_lipschitzOn_of_one_lt hN2 hp hp_unif hα hs hf
    h0 hN hf_lip hs_lip hκ
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  let m0 : ℝ := (f (p (Fin.last N)) - f (p 0)) / (p (Fin.last N) - p 0)
  let c0 : ℝ := f (p 0) - m0 * p 0
  have hcol_0 : f (p 0) = m0 * p 0 + c0 := by dsimp [c0]; ring
  have hcol_N : f (p (Fin.last N)) = m0 * p (Fin.last N) + c0 := by
    dsimp [m0, c0]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hnot_all : ¬ ∀ k : Fin (N + 1), f (p k) = m0 * p k + c0 := fun h ↦ hnoncol ⟨m0, c0, h⟩
  push Not at hnot_all
  obtain ⟨j, hj⟩ := hnot_all
  have hj0 : j ≠ 0 := fun h ↦ hj (h ▸ hcol_0)
  have hjN : j ≠ Fin.last N := fun h ↦ hj (h ▸ hcol_N)
  have hj_lt0 : p 0 < p j := hp (Fin.pos_iff_ne_zero.mpr hj0)
  have hj_ltN : p j < p (Fin.last N) := hp (lt_of_le_of_ne (Fin.le_last j) hjN)
  let g := alphaFractalFun hp hα hs hf h0 hN
  have hg_node : ∀ q : Fin (N + 1), g (p q) = f (p q) :=
    fun q ↦ alphaFractalFun_node hp hα hs hf h0 hN q
  have hlinDev_g0 : linDev g (p 0) (p j) (p (Fin.last N)) ≠ 0 := by
    dsimp only [linDev]
    rw [hg_node 0, hg_node j, hg_node (Fin.last N)]
    have hline : (1 - (p j - p 0) / (p (Fin.last N) - p 0)) * f (p 0) +
        (p j - p 0) / (p (Fin.last N) - p 0) * f (p (Fin.last N)) = m0 * p j + c0 := by
      dsimp [m0, c0]; field_simp [(sub_pos.mpr hab).ne']; ring
    rw [hline]
    exact sub_ne_zero.mpr hj
  have hlinDev_f0 : ∀ (i : Fin N) (x₀ x₁ x₂ : ℝ),
      x₀ ∈ Set.Icc (p 0) (p (Fin.last N)) → x₁ ∈ Set.Icc (p 0) (p (Fin.last N)) →
      x₂ ∈ Set.Icc (p 0) (p (Fin.last N)) → x₀ < x₂ →
      linDev f (fifSubMap p i x₀) (fifSubMap p i x₁) (fifSubMap p i x₂) = 0 := by
    intro i x₀ x₁ x₂ hx₀ hx₁ hx₂ hx02
    obtain ⟨ai, bi, hi_eq⟩ := hf_aff i
    have hy0 : fifSubMap p i x₀ ∈ Set.Icc (p i.castSucc) (p i.succ) :=
      (image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ hx₀
    have hy1 : fifSubMap p i x₁ ∈ Set.Icc (p i.castSucc) (p i.succ) :=
      (image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ hx₁
    have hy2 : fifSubMap p i x₂ ∈ Set.Icc (p i.castSucc) (p i.succ) :=
      (image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ hx₂
    dsimp [linDev]
    rw [hi_eq hy0, hi_eq hy1, hi_eq hy2]
    have hne : fifSubMap p i x₂ - fifSubMap p i x₀ ≠ 0 := by
      have ha_pos : 0 < fifScaleCoeff p i := fifScaleCoeff_pos hp i
      have : fifSubMap p i x₂ - fifSubMap p i x₀ = fifScaleCoeff p i * (x₂ - x₀) := by
        simp [fifSubMap_apply]; ring
      rw [this]
      exact (mul_pos ha_pos (sub_pos.mpr hx02)).ne'
    field_simp [hne]
    ring
  have hlinDev_s0 : ∀ (x₀ x₁ x₂ : ℝ),
      x₀ ∈ Set.Icc (p 0) (p (Fin.last N)) → x₁ ∈ Set.Icc (p 0) (p (Fin.last N)) →
      x₂ ∈ Set.Icc (p 0) (p (Fin.last N)) → x₀ < x₂ →
      linDev s x₀ x₁ x₂ = 0 := by
    intro x₀ x₁ x₂ hx₀ hx₁ hx₂ hx02
    dsimp [linDev]
    rw [hs_eq hx₀, hs_eq hx₁, hs_eq hx₂]
    field_simp [(sub_pos.mpr hx02).ne']
    ring
  have hgrowth : ∀ k : ℕ,
      |linDev g (p 0) (p j) (p (Fin.last N))| * (∑ i : Fin N, |α i|) ^ k ≤
        ∑ w : Fin k → Fin N,
          |linDev g (fifCylMap p k w (p 0)) (fifCylMap p k w (p j))
            (fifCylMap p k w (p (Fin.last N)))| := by
    intro k
    induction k with
    | zero =>
      simp [fifCylMap]
    | succ k ih =>
      have hsplit : (∑ w : Fin (k + 1) → Fin N,
          |linDev g (fifCylMap p (k + 1) w (p 0)) (fifCylMap p (k + 1) w (p j))
            (fifCylMap p (k + 1) w (p (Fin.last N)))|) =
          ∑ i : Fin N, ∑ w' : Fin k → Fin N,
            |linDev g (fifSubMap p i (fifCylMap p k w' (p 0)))
              (fifSubMap p i (fifCylMap p k w' (p j)))
              (fifSubMap p i (fifCylMap p k w' (p (Fin.last N))))| := by
        rw [← Fintype.sum_equiv (wordConsEquiv N k)
          (fun q ↦ |linDev g (fifCylMap p (k + 1) (Fin.cons q.1 q.2) (p 0))
            (fifCylMap p (k + 1) (Fin.cons q.1 q.2) (p j))
            (fifCylMap p (k + 1) (Fin.cons q.1 q.2) (p (Fin.last N)))|)
          (fun w ↦ |linDev g (fifCylMap p (k + 1) w (p 0)) (fifCylMap p (k + 1) w (p j))
            (fifCylMap p (k + 1) w (p (Fin.last N)))|) (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
        simp [fifCylMap]
      have hterm : ∀ (i : Fin N) (w' : Fin k → Fin N),
          |linDev g (fifSubMap p i (fifCylMap p k w' (p 0)))
            (fifSubMap p i (fifCylMap p k w' (p j)))
            (fifSubMap p i (fifCylMap p k w' (p (Fin.last N))))| =
          |α i| * |linDev g (fifCylMap p k w' (p 0)) (fifCylMap p k w' (p j))
            (fifCylMap p k w' (p (Fin.last N)))| := by
        intro i w'
        have hm := fifCylMap_strictMono hp hp_unif k w'
        have hcw0 := fifCylMap_mem_Icc hp k w' (left_mem_Icc.mpr hab.le)
        have hcw1 := fifCylMap_mem_Icc hp k w' ⟨hj_lt0.le, hj_ltN.le⟩
        have hcw2 := fifCylMap_mem_Icc hp k w' (right_mem_Icc.mpr hab.le)
        have heq := linDev_fifSubMap hp hα hs hf h0 hN i hcw0 hcw1 hcw2 (hm hab)
        change |linDev g (fifSubMap p i (fifCylMap p k w' (p 0)))
            (fifSubMap p i (fifCylMap p k w' (p j)))
            (fifSubMap p i (fifCylMap p k w' (p (Fin.last N))))| = _
        rw [heq, hlinDev_f0 i _ _ _ hcw0 hcw1 hcw2 (hm hab),
          hlinDev_s0 _ _ _ hcw0 hcw1 hcw2 (hm hab), add_zero, mul_zero, sub_zero, abs_mul]
      rw [hsplit]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [pow_succ]
      calc
        |linDev g (p 0) (p j) (p (Fin.last N))| *
            ((∑ i : Fin N, |α i|) ^ k * ∑ i : Fin N, |α i|) =
          (∑ i : Fin N, |α i|) *
            (|linDev g (p 0) (p j) (p (Fin.last N))| * (∑ i : Fin N, |α i|) ^ k) := by ring
        _ ≤ (∑ i : Fin N, |α i|) *
            ∑ w' : Fin k → Fin N,
              |linDev g (fifCylMap p k w' (p 0)) (fifCylMap p k w' (p j))
                (fifCylMap p k w' (p (Fin.last N)))| :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hlo := lowerBoxDim_alphaFractalGraph_ge_log_of_growth hN2 hp hp_unif hα hs hf h0 hN hκ
    (left_mem_Icc.mpr hab.le) ⟨hj_lt0.le, hj_ltN.le⟩ (right_mem_Icc.mpr hab.le)
    hj_lt0.le hj_ltN.le hab (k₀ := 0) (abs_pos.mpr hlinDev_g0) (fun k _ ↦ hgrowth k)
  have hmid := Metric.lowerBoxDim_le_upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN)
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

end LowerBoundProposition41

section ExactWitness

open Dynamics

private noncomputable def exactBoxWitnessScales : Fin 3 → ℝ := fun _ ↦ 1 / 2

private lemma strictMono_exactBoxWitnessNodes : StrictMono (uniformPartition 0 3 3) :=
  strictMono_uniformPartition (by norm_num) 3

private lemma isRBVerticallyContractive_exactBoxWitnessScales :
    IsRBVerticallyContractive exactBoxWitnessScales := by
  intro _
  norm_num [exactBoxWitnessScales]

/-- Non-degenerate $N = 3$ classical affine witness ($\kappa = 3/2 > 1$, $\alpha_i = 1/2$,
$\ss \equiv 0$, piecewise-linear $f(x) = \max(0, 1 - |x - 1|)$ on $[0, 3]$) verifying exact
box-counting dimension $\underline{\dim}_{\mathrm{B}}(G(f^\alpha)) =
\overline{\dim}_{\mathrm{B}}(G(f^\alpha)) = 1 + \log_3(3/2)$. -/
theorem exists_alphaFractalGraph_boxDim_eq_log_witness :
    ∃ (p : Fin 4 → ℝ) (α : Fin 3 → ℝ) (s f : ℝ → ℝ)
      (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
      (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))))
      (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))))
      (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last 3)) = f (p (Fin.last 3))),
      s 1 ≠ f 1 ∧
      Metric.lowerBoxDim (alphaFractalGraph hp hα hs hf h0 hN) =
        ENNReal.ofReal (1 + Real.log (3 / 2) / Real.log 3) ∧
      Metric.upperBoxDim (alphaFractalGraph hp hα hs hf h0 hN) =
        ENNReal.ofReal (1 + Real.log (3 / 2) / Real.log 3) := by
  let p := uniformPartition 0 3 3
  let s : ℝ → ℝ := fun _ ↦ 0
  let f : ℝ → ℝ := fun x ↦ max 0 (1 - |x - 1|)
  have hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))) := by fun_prop
  have hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))) := by fun_prop
  have hp_val : ∀ k : Fin 4, p k = (k : ℝ) := fun k ↦ by
    change uniformPartition 0 3 3 k = (k : ℝ)
    rw [uniformPartition_eq_linear 0 3 (by norm_num) k, uniformPartition_zero,
      uniformPartition_last 0 3 (by norm_num)]
    ring
  have h0 : s (p 0) = f (p 0) := by
    rw [hp_val 0]; norm_num [s, f]
  have hN : s (p (Fin.last 3)) = f (p (Fin.last 3)) := by
    rw [hp_val (Fin.last 3)]; norm_num [s, f]
  have hf_aff : ∀ i : Fin 3, ∃ a b : ℝ,
      Set.EqOn f (fun x ↦ a * x + b) (Set.Icc (p i.castSucc) (p i.succ)) := by
    intro i
    fin_cases i
    · refine ⟨1, 0, fun x hx ↦ ?_⟩
      change x ∈ Set.Icc (p 0) (p 1) at hx
      rw [hp_val 0, hp_val 1] at hx
      norm_num at hx
      dsimp [f] at *
      have hx1 : x - 1 ≤ 0 := by linarith [hx.2]
      rw [abs_of_nonpos hx1, max_eq_right (by linarith [hx.1])]
      ring
    · refine ⟨-1, 2, fun x hx ↦ ?_⟩
      change x ∈ Set.Icc (p 1) (p 2) at hx
      rw [hp_val 1, hp_val 2] at hx
      norm_num at hx
      dsimp [f] at *
      have hx1 : 0 ≤ x - 1 := by linarith [hx.1]
      rw [abs_of_nonneg hx1, max_eq_right (by linarith [hx.2])]
      ring
    · refine ⟨0, 0, fun x hx ↦ ?_⟩
      change x ∈ Set.Icc (p 2) (p 3) at hx
      rw [hp_val 2, hp_val 3] at hx
      norm_num at hx
      dsimp [f] at *
      have hx1 : 0 ≤ x - 1 := by linarith [hx.1]
      rw [abs_of_nonneg hx1, max_eq_left (by linarith [hx.1])]
      ring
  have hs_aff : ∃ a b : ℝ, Set.EqOn s (fun x ↦ a * x + b) (Set.Icc (p 0) (p (Fin.last 3))) :=
    ⟨0, 0, fun x _ ↦ by simp [s]⟩
  have hnoncol : ¬ ∃ a b : ℝ, ∀ k : Fin 4, f (p k) = a * p k + b := by
    rintro ⟨a, b, h⟩
    have h0' := h 0
    have h1' := h 1
    have h2' := h 2
    rw [hp_val 0] at h0'
    rw [hp_val 1] at h1'
    rw [hp_val 2] at h2'
    dsimp [f] at h0' h1' h2'
    norm_num at h0' h1' h2'
    linarith
  have hκ_eq : ∑ i : Fin 3, |exactBoxWitnessScales i| = 3 / 2 := by
    norm_num [Fin.sum_univ_three, exactBoxWitnessScales]
  have hκ : 1 < ∑ i : Fin 3, |exactBoxWitnessScales i| := by
    rw [hκ_eq]; norm_num
  have hdim := boxDim_alphaFractalGraph_eq_of_piecewiseAffine (by norm_num : 2 ≤ 3)
    strictMono_exactBoxWitnessNodes (uniformPartition_eq_linear 0 3 (by norm_num))
    isRBVerticallyContractive_exactBoxWitnessScales hs hf h0 hN hf_aff hs_aff hnoncol hκ
  rw [hκ_eq] at hdim
  refine ⟨p, exactBoxWitnessScales, s, f, strictMono_exactBoxWitnessNodes,
    isRBVerticallyContractive_exactBoxWitnessScales, hs, hf, h0, hN, ?_, ?_, ?_⟩
  · norm_num [s, f]
  · simpa using hdim.1
  · simpa using hdim.2

end ExactWitness

end Papers.arxiv_2505_06229
