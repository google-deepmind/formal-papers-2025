module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "A study on
   $\mr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces",
   arXiv:2501.03347, https://arxiv.org/abs/2501.03347, DOI:
   https://doi.org/10.1134/S1234567826010015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03347.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Smoothness, Rotundity, and $\ell_\gamma^N(X)$ Spaces for $\tau$-$\mathscr{F}$-SACP

This module formalizes the first part of Section 3 of Das and Paul (`arXiv:2501.03347v1`,
Section 3, the two unnumbered Notation blocks and Theorems 3.1, 3.2, and 3.3), developing finite
monotone-norm product spaces $\ell_\gamma^N(X)$, their dual identification with
$\ell_{\gamma^\circ}^N(X^*)$, and the characterizations of $\tau$-$\mathscr{F}$-SACP and Fréchet
smoothness.

## Main declarations

- `IsRnNorm`, `IsMonotoneNorm`, `IsSmoothRnNorm`, `IsStrictConvexRnNorm`, `IsMonotoneRnNorm`,
  `IsMonotoneSmoothRnNorm`, `IsMonotoneStrictConvexRnNorm`: monotone, smooth, and strictly
  convex norms on $\mathbb{R}^N$.
- `dualRnNorm`, `holder_sum_le`, `exists_dualRnNorm_eq`, `unique_support_of_isSmoothRnNorm`:
  the dual norm $\gamma^\circ$ on $\mathbb{R}^N$, Hölder's inequality, unit-ball attainment, and
  uniqueness of support vectors for smooth norms on $\mathbb{R}^N$.
- `GammaLp`, `diagSet`, `gammaDualPair`: the product Banach space $\ell_\gamma^N(X)$, the
  diagonal subspace $\Delta_\gamma(V, N)$, and the canonical isometric isomorphism
  $\ell_{\gamma^\circ}^N(X^*) \simeq_{\mathrm{li}} (\ell_\gamma^N(X))^*$.
- `gammaFn`, `gammaFamily`, `hasTauFSACP_gammaFamily_iff`: Theorem 3.1 characterizing
  $\tau$-$\mathscr{G}$-SACP in terms of approximative $\tau$-compactness of $\Delta_\gamma(V, N)$
  and singleton restricted centers.
- `isFrechetSmooth_of_smulian`, `isFrechetSmooth_gammaLp`: Theorem 3.2 proving that
  $\ell_\gamma^N(X)$ is Fréchet smooth whenever $X$ is Fréchet smooth and $\gamma$ is monotone
  and smooth.
- `isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_dual`, `isFrechetSmooth_of_wstar_chebyshev`,
  `isFrechetSmooth_of_hasTauFSACP_dual`, `isFrechetSmooth_tfae`: Theorem 3.3 proving `(b) → (c)`,
  `(c) → (a)`, and `(b) → (a)` unconditionally, and the full equivalence under reflexivity of
  $X$ (with dual norms $\gamma^\circ$ in `(b)`).

## Source correspondence

- Section 3 (`arXiv:2501.03347v1`, Section 3): unnumbered Notation blocks, Theorem 3.1,
  Theorem 3.2, and Theorem 3.3.

## Formalization notes

- Theorem 3.3 (`main.tex`, lines 357–373): `isFrechetSmooth_tfae` incorporates reflexivity of $X$
  and dual norms $\gamma^\circ$ in `(b)` (following `main.tex:372`); `(b) → (c)`, `(c) → (a)`, and
  `(b) → (a)` hold without reflexivity. See
  [`README.md#formalization-notes`](../../README.md#formalization-notes) Section 1 and
  [`ErrataCounterexamples.lean`](ErrataCounterexamples.lean).
-/

public section

open Bornology Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2501_03347

/-! ### Monotone, smooth, and strictly convex norms on `Fin N → ℝ` and dual norm $\gamma^\circ$ -/

section RnNorms

/-- Norm axioms for a real-valued function $\gamma : \mathbb{R}^N \to \mathbb{R}$. -/
@[expose] def IsRnNorm {N : ℕ} (γ : (Fin N → ℝ) → ℝ) : Prop :=
  (∀ u : Fin N → ℝ, γ u = 0 ↔ u = 0) ∧ (∀ (c : ℝ) (u : Fin N → ℝ), γ (c • u) = |c| * γ u) ∧
  (∀ u v : Fin N → ℝ, γ (u + v) ≤ γ u + γ v)

/-- Bauer--Stoer--Witzgall monotonicity of a norm on $\mathbb{R}^N$:
$\gamma(u) \le \gamma(v)$ whenever $|u_i| \le |v_i|$ for all $i$. -/
@[expose] def IsMonotoneNorm {N : ℕ} (γ : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ u v, (∀ i, |u i| ≤ |v i|) → γ u ≤ γ v

/-- Fréchet smoothness of a norm $\gamma$ on $\mathbb{R}^N$ on its unit sphere. -/
@[expose] def IsSmoothRnNorm {N : ℕ} (γ : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ u, γ u = 1 → DifferentiableAt ℝ γ u

/-- Strict convexity of a norm $\gamma$ on $\mathbb{R}^N$. -/
@[expose] def IsStrictConvexRnNorm {N : ℕ} (γ : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ u v : Fin N → ℝ, γ u = 1 → γ v = 1 → u ≠ v → γ ((2 : ℝ)⁻¹ • (u + v)) < 1

/-- Bundled typeclass predicate for a monotone norm on `Fin N → ℝ` (Section 3 Notation(1)). -/
class IsMonotoneRnNorm {N : ℕ} (γ : (Fin N → ℝ) → ℝ) : Prop where
  /-- Norm axioms on `Fin N → ℝ`. -/
  isRnNorm : IsRnNorm γ
  /-- Coordinatewise absolute-value monotonicity. -/
  isMonotoneNorm : IsMonotoneNorm γ

/-- Monotone smooth norm predicate on `Fin N → ℝ` (Section 3 Notation(2)). -/
@[expose] def IsMonotoneSmoothRnNorm {N : ℕ} (γ : (Fin N → ℝ) → ℝ) : Prop :=
  IsRnNorm γ ∧ IsMonotoneNorm γ ∧ IsSmoothRnNorm γ

/-- Monotone strictly convex norm predicate on `Fin N → ℝ` (Section 3 Notation(3)). -/
@[expose] def IsMonotoneStrictConvexRnNorm {N : ℕ} (γ : (Fin N → ℝ) → ℝ) : Prop :=
  IsRnNorm γ ∧ IsMonotoneNorm γ ∧ IsStrictConvexRnNorm γ

theorem IsRnNorm.zero {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) : γ 0 = 0 := (hγ.1 0).mpr rfl
theorem IsRnNorm.eq_zero_iff {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) (u : Fin N → ℝ) :
    γ u = 0 ↔ u = 0 := hγ.1 u
theorem IsRnNorm.smul {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) (c : ℝ) (u : Fin N → ℝ) :
    γ (c • u) = |c| * γ u := hγ.2.1 c u
theorem IsRnNorm.add_le {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) (u v : Fin N → ℝ) :
    γ (u + v) ≤ γ u + γ v := hγ.2.2 u v
theorem IsRnNorm.neg {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) (u : Fin N → ℝ) :
    γ (-u) = γ u := by rw [show -u = (-1 : ℝ) • u by simp, hγ.smul]; norm_num
theorem IsRnNorm.nonneg {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) (u) : 0 ≤ γ u := by
  have h0 : γ 0 ≤ γ u + γ (-u) := by simpa using hγ.add_le u (-u)
  rw [hγ.zero, hγ.neg] at h0; linarith
theorem IsRnNorm.pos_of_ne_zero {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) {u : Fin N → ℝ}
    (hu : u ≠ 0) : 0 < γ u := lt_of_le_of_ne (hγ.nonneg u) (Ne.symm (mt (hγ.eq_zero_iff u).mp hu))
theorem IsRnNorm.abs_sub_le {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) (u v : Fin N → ℝ) :
    |γ u - γ v| ≤ γ (u - v) := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have h : γ v ≤ γ (v - u) + γ u := by simpa using hγ.add_le (v - u) u
    have hneg : γ (v - u) = γ (u - v) := by rw [← hγ.neg (u - v), neg_sub]
    linarith
  · have h : γ u ≤ γ (u - v) + γ v := by simpa using hγ.add_le (u - v) v
    linarith
theorem IsRnNorm.sum_le {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ)
    (s : Finset (Fin N)) (f : Fin N → (Fin N → ℝ)) : γ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, γ (f i) := by
  induction s using Finset.induction_on with | empty => simp [hγ.zero] | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; linarith [hγ.add_le (f a) (∑ i ∈ s, f i), ih]
theorem IsMonotoneNorm.norm_abs {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hmon : IsMonotoneNorm γ) (u) :
    γ (fun i ↦ |u i|) = γ u := le_antisymm (hmon _ _ fun _ ↦ by simp) (hmon _ _ fun _ ↦ by simp)
private lemma pi_single_one_ne_zero {N : ℕ} (i : Fin N) : (Pi.single i (1 : ℝ) : Fin N → ℝ) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h i)
theorem IsMonotoneRnNorm.coord_le {N : ℕ} {γ : (Fin N → ℝ) → ℝ} [h : IsMonotoneRnNorm γ] (u) (i) :
    |u i| * γ (Pi.single i 1) ≤ γ u := by
  rw [← h.isRnNorm.smul]; refine h.isMonotoneNorm _ _ fun j ↦ ?_
  by_cases hji : j = i; · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]
theorem IsMonotoneRnNorm.exists_coord_bound {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ}
    [h : IsMonotoneRnNorm γ] : ∃ C : ℝ, 0 < C ∧ ∀ (u : Fin N → ℝ) (i : Fin N), |u i| ≤ C * γ u := by
  let f : Fin N → ℝ := fun i ↦ (γ (Pi.single i 1))⁻¹
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hpos_i (i : Fin N) : 0 < γ (Pi.single i 1) :=
    h.isRnNorm.pos_of_ne_zero (pi_single_one_ne_zero i)
  refine ⟨C, lt_of_lt_of_le (inv_pos.mpr (hpos_i 0)) (Finset.le_sup' (f := f) (Finset.mem_univ 0)),
    fun u i ↦ ?_⟩
  have h1 : |u i| ≤ f i * γ u := by
    dsimp [f]; conv_lhs => rw [← mul_one |u i|, ← mul_inv_cancel₀ (hpos_i i).ne', ← mul_assoc]
    rw [mul_comm _ (γ u)]
    exact mul_le_mul_of_nonneg_right (IsMonotoneRnNorm.coord_le (γ := γ) u i)
      (inv_nonneg.mpr (hpos_i i).le)
  exact h1.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' (f := f) (Finset.mem_univ i))
    (h.isRnNorm.nonneg u))
theorem IsRnNorm.lipschitz {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : Fin N → ℝ, |γ u - γ v| ≤ L * ‖u - v‖ := by
  let L : ℝ := ∑ i : Fin N, γ (Pi.single i 1)
  refine ⟨L, Finset.sum_nonneg fun i _ ↦ hγ.nonneg _, fun u v ↦ ?_⟩
  have hdecomp : u - v = ∑ i : Fin N, (u - v) i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hbound : γ (u - v) ≤ L * ‖u - v‖ := by
    calc γ (u - v) = γ (∑ i : Fin N, (u - v) i • Pi.single i (1 : ℝ)) := congrArg γ hdecomp
      _ ≤ ∑ i : Fin N, γ ((u - v) i • Pi.single i (1 : ℝ)) := hγ.sum_le _ _
      _ = ∑ i : Fin N, |(u - v) i| * γ (Pi.single i 1) := by simp [hγ.smul]
      _ ≤ ∑ i : Fin N, ‖u - v‖ * γ (Pi.single i 1) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (u - v) i))
          (hγ.nonneg _)
      _ = L * ‖u - v‖ := by dsimp [L]; rw [← Finset.mul_sum, mul_comm]
  exact (hγ.abs_sub_le u v).trans hbound
theorem IsRnNorm.continuous {N : ℕ} {γ : (Fin N → ℝ) → ℝ} (hγ : IsRnNorm γ) : Continuous γ := by
  obtain ⟨L, _, hlip⟩ := hγ.lipschitz; rw [Metric.continuous_iff]; intro u ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun v hv ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hv; calc |γ v - γ u| ≤ L * ‖v - u‖ := hlip v u
    _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)
theorem IsMonotoneRnNorm.isCompact_unitBall {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ}
    [h : IsMonotoneRnNorm γ] : IsCompact {z : Fin N → ℝ | γ z ≤ 1} := by
  rw [isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_le h.isRnNorm.continuous continuous_const, ?_⟩
  obtain ⟨C, hC0, hC⟩ := IsMonotoneRnNorm.exists_coord_bound (γ := γ)
  rw [isBounded_iff_forall_norm_le]; refine ⟨C, fun z hz ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg hC0.le]; intro i; rw [Real.norm_eq_abs]
  calc |z i| ≤ C * γ z := hC z i
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hz hC0.le
    _ = C := mul_one C
/-- The dual norm $\gamma^\circ(y) = \sup \{ \sum_i y_i z_i \mid \gamma(z) \le 1 \}$ on
$\mathbb{R}^N$. -/
@[expose] noncomputable def dualRnNorm {N : ℕ} (γ : (Fin N → ℝ) → ℝ) (y : Fin N → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ z : Fin N → ℝ, γ z ≤ 1 ∧ r = ∑ i : Fin N, y i * z i}
theorem dualRnNorm_bddAbove {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [h : IsMonotoneRnNorm γ]
    (y : Fin N → ℝ) : BddAbove {r : ℝ | ∃ z : Fin N → ℝ, γ z ≤ 1 ∧ r = ∑ i : Fin N, y i * z i} := by
  obtain ⟨C, _, hC⟩ := IsMonotoneRnNorm.exists_coord_bound (γ := γ)
  refine ⟨∑ i : Fin N, |y i| * C, ?_⟩; rintro _ ⟨z, hz, rfl⟩; refine Finset.sum_le_sum fun i _ ↦ ?_
  calc y i * z i ≤ |y i| * |z i| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |y i| * (C * γ z) := mul_le_mul_of_nonneg_left (hC z i) (abs_nonneg _)
    _ ≤ |y i| * C := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
theorem sum_le_dualRnNorm_of_le_one {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [IsMonotoneRnNorm γ]
    (y z : Fin N → ℝ) (hz : γ z ≤ 1) : ∑ i : Fin N, y i * z i ≤ dualRnNorm γ y :=
  le_csSup (dualRnNorm_bddAbove y) ⟨z, hz, rfl⟩
/-- Hölder's inequality for $\gamma^\circ$ and $\gamma$ on $\mathbb{R}^N$. -/
theorem holder_sum_le {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [h : IsMonotoneRnNorm γ]
    (y z : Fin N → ℝ) : ∑ i : Fin N, y i * z i ≤ dualRnNorm γ y * γ z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp [h.isRnNorm.zero]
  · have hpos : 0 < γ z := h.isRnNorm.pos_of_ne_zero hz; let w : Fin N → ℝ := (γ z)⁻¹ • z
    have hw : γ w ≤ 1 := by
      rw [h.isRnNorm.smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have h1 := sum_le_dualRnNorm_of_le_one y w hw
    have hsum : ∑ i : Fin N, y i * w i = (γ z)⁻¹ * ∑ i : Fin N, y i * z i := by
      simp only [w, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [hsum, inv_mul_le_iff₀ hpos, mul_comm] at h1
/-- Coordinatewise absolute Hölder inequality: $\sum_i |y_i z_i| \le \gamma^\circ(y)\,\gamma(z)$. -/
theorem holder_abs_sum_le {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [h : IsMonotoneRnNorm γ]
    (y z : Fin N → ℝ) : ∑ i : Fin N, |y i * z i| ≤ dualRnNorm γ y * γ z := by
  let z' : Fin N → ℝ := fun i ↦ if 0 ≤ y i then |z i| else -|z i|
  have hγz' : γ z' = γ z := le_antisymm
    (h.isMonotoneNorm _ _ fun i ↦ by dsimp [z']; split_ifs <;> simp)
    (h.isMonotoneNorm _ _ fun i ↦ by dsimp [z']; split_ifs <;> simp)
  have hterm : ∑ i : Fin N, |y i * z i| = ∑ i : Fin N, y i * z' i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [abs_mul]; dsimp [z']; split_ifs with hy
    · rw [abs_of_nonneg hy]
    · push Not at hy; rw [abs_of_neg hy]; ring
  rw [hterm, ← hγz']; exact holder_sum_le y z'
/-- Attainment of the dual norm $\gamma^\circ(y)$ on the closed unit ball of $\gamma$. -/
theorem exists_dualRnNorm_eq {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [h : IsMonotoneRnNorm γ]
    (y : Fin N → ℝ) : ∃ z : Fin N → ℝ, γ z ≤ 1 ∧ ∑ i : Fin N, y i * z i = dualRnNorm γ y := by
  have hcomp : IsCompact {z : Fin N → ℝ | γ z ≤ 1} := IsMonotoneRnNorm.isCompact_unitBall
  have hne : {z : Fin N → ℝ | γ z ≤ 1}.Nonempty := ⟨0, by simp [h.isRnNorm.zero]⟩
  have hcont : Continuous (fun z : Fin N → ℝ ↦ ∑ i : Fin N, y i * z i) := by fun_prop
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨z, hz, le_antisymm (sum_le_dualRnNorm_of_le_one y z hz) ?_⟩
  refine csSup_le ⟨0, ⟨0, by simp [h.isRnNorm.zero], by simp⟩⟩ ?_
  rintro _ ⟨w, hw, rfl⟩; exact hmax hw
theorem dualRnNorm_nonneg {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [h : IsMonotoneRnNorm γ]
    (y : Fin N → ℝ) : 0 ≤ dualRnNorm γ y := by
  simpa using sum_le_dualRnNorm_of_le_one (γ := γ) y 0 (by simp [h.isRnNorm.zero])
theorem dualRnNorm_isRnNorm {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ} [h : IsMonotoneRnNorm γ] :
    IsRnNorm (dualRnNorm γ) := by
  refine ⟨fun y ↦ ⟨fun hy ↦ ?_, ?_⟩, fun c y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · ext i; have h1 := holder_abs_sum_le (γ := γ) y (Pi.single i 1); rw [hy, zero_mul] at h1
    simpa using (Finset.single_le_sum
      (fun (j : Fin N) _ ↦ abs_nonneg (y j * ((Pi.single i (1 : ℝ) : Fin N → ℝ) j)))
      (Finset.mem_univ i)).trans h1
  · rintro rfl; refine le_antisymm ?_ (dualRnNorm_nonneg 0)
    refine csSup_le ⟨0, ⟨0, by simp [h.isRnNorm.zero], by simp⟩⟩ ?_; rintro _ ⟨z, _, rfl⟩; simp
  · obtain ⟨z, hz, hzeq⟩ := exists_dualRnNorm_eq (γ := γ) (c • y)
    have hle1 : dualRnNorm γ (c • y) ≤ |c| * dualRnNorm γ y := by
      rw [← hzeq, show ∑ i : Fin N, (c • y) i * z i = c * ∑ i : Fin N, y i * z i by
        simp [Finset.mul_sum, mul_assoc]]
      have h1 : c * ∑ i : Fin N, y i * z i ≤ |c| * ∑ i : Fin N, |y i * z i| :=
        ((le_abs_self _).trans_eq (abs_mul _ _)).trans
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _))
      have h2 : ∑ i : Fin N, |y i * z i| ≤ dualRnNorm γ y :=
        (holder_abs_sum_le y z).trans (mul_le_of_le_one_right (dualRnNorm_nonneg y) hz)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_smul, abs_zero, zero_mul] at hle1 ⊢
      exact le_antisymm hle1 (dualRnNorm_nonneg 0)
    · refine le_antisymm hle1 ?_; obtain ⟨w, hw, hweq⟩ := exists_dualRnNorm_eq (γ := γ) y
      let w' : Fin N → ℝ := (if 0 ≤ c then (1 : ℝ) else -1) • w
      have hw' : γ w' ≤ 1 := by dsimp [w']; rw [h.isRnNorm.smul]; split_ifs <;> simp [hw]
      have h2 := sum_le_dualRnNorm_of_le_one (γ := γ) (c • y) w' hw'
      have hsum' : ∑ i : Fin N, (c • y) i * w' i = |c| * ∑ i : Fin N, y i * w i := by
        dsimp [w']; split_ifs with hc0
        · rw [abs_of_nonneg hc0]; simp [Finset.mul_sum, mul_assoc]
        · push Not at hc0; rw [abs_of_neg hc0]; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
      rwa [hsum', hweq] at h2
  · obtain ⟨z, hz, hzeq⟩ := exists_dualRnNorm_eq (γ := γ) (y₁ + y₂)
    rw [← hzeq, show ∑ i : Fin N, (y₁ + y₂) i * z i =
        (∑ i : Fin N, y₁ i * z i) + ∑ i : Fin N, y₂ i * z i by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [add_mul]]
    exact add_le_add (sum_le_dualRnNorm_of_le_one y₁ z hz) (sum_le_dualRnNorm_of_le_one y₂ z hz)

theorem dualRnNorm_isMonotoneNorm {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ}
    [h : IsMonotoneRnNorm γ] : IsMonotoneNorm (dualRnNorm γ) := by
  intro y₁ y₂ hle; obtain ⟨z, hz, hzeq⟩ := exists_dualRnNorm_eq (γ := γ) y₁; rw [← hzeq]
  have h1 : ∑ i : Fin N, y₁ i * z i ≤ ∑ i : Fin N, |y₂ i * z i| := Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hle i) (abs_nonneg _)))
  exact h1.trans ((holder_abs_sum_le y₂ z).trans (mul_le_of_le_one_right (dualRnNorm_nonneg y₂) hz))

instance instIsMonotoneRnNormDual {N : ℕ} [NeZero N] (γ : (Fin N → ℝ) → ℝ)
    [IsMonotoneRnNorm γ] : IsMonotoneRnNorm (dualRnNorm γ) where
  isRnNorm := dualRnNorm_isRnNorm; isMonotoneNorm := dualRnNorm_isMonotoneNorm

/-- Uniqueness of the support vector in $J_{\mathbb{R}^N}(u)$ when $\gamma$ is smooth. -/
theorem unique_support_of_isSmoothRnNorm {N : ℕ} [NeZero N] {γ : (Fin N → ℝ) → ℝ}
    [h : IsMonotoneRnNorm γ] (hsm : IsSmoothRnNorm γ) {u y₁ y₂ : Fin N → ℝ}
    (hu : γ u = 1) (hy₁_norm : dualRnNorm γ y₁ ≤ 1) (hy₁_app : ∑ i : Fin N, y₁ i * u i = 1)
    (hy₂_norm : dualRnNorm γ y₂ ≤ 1) (hy₂_app : ∑ i : Fin N, y₂ i * u i = 1) : y₁ = y₂ := by
  set L : StrongDual ℝ (Fin N → ℝ) := fderiv ℝ γ u
  have hhas : HasFDerivAt γ L u := (hsm u hu).hasFDerivAt
  have hgrad (y : Fin N → ℝ) (_ : dualRnNorm γ y ≤ 1)
      (hy_app : ∑ i : Fin N, y i * u i = 1) (z : Fin N → ℝ) : L z = ∑ i : Fin N, y i * z i := by
    have hge (w : Fin N → ℝ) : ∑ i : Fin N, y i * w i ≤ L w := by
      by_cases hw : w = 0; · simp [hw]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw; let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
        have ht_pos (n : ℕ) : 0 < t n := by positivity
        have h0 : Tendsto (fun n ↦ u + t n • w) atTop (𝓝 u) := by
          have hlim : Tendsto (fun n : ℕ ↦ u + (1 / ((n : ℝ) + 1)) • w) atTop
              (𝓝 (u + (0 : ℝ) • w)) :=
            tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
              (tendsto_const_nhds (x := w)))
          rw [zero_smul, add_zero] at hlim; exact hlim
        have h1 := ((hasFDerivAt_iff_tendsto.mp hhas).comp h0).norm.const_mul ‖w‖
        rw [norm_zero, mul_zero] at h1
        have hslope : Tendsto (fun n ↦ |(t n)⁻¹ * (γ (u + t n • w) - γ u) - L w|) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h1; dsimp only [Function.comp_def]
          rw [show ‖u + t n • w - u‖ = t n * ‖w‖ by simp [norm_smul, abs_of_pos (ht_pos n)],
            add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]
          have habs_inv : |(t n)⁻¹| = (t n)⁻¹ := abs_of_pos (inv_pos.mpr (ht_pos n))
          have hrew : ‖w‖ * ((t n * ‖w‖)⁻¹ * ‖γ (u + t n • w) - γ u - L (t n • w)‖) =
              |(t n)⁻¹ * (γ (u + t n • w) - γ u) - L w| := by
            rw [Real.norm_eq_abs, mul_inv, mul_comm (t n)⁻¹, ← mul_assoc, ← mul_assoc,
              mul_inv_cancel₀ hw_pos.ne', one_mul, ← habs_inv, ← abs_mul, mul_sub, map_smul,
              smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ht_pos n).ne', one_mul, habs_inv]
          exact hrew.ge
        have hslope_lim : Tendsto (fun n ↦ (t n)⁻¹ * (γ (u + t n • w) - γ u)) atTop (𝓝 (L w)) :=
          tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hslope)
        refine ge_of_tendsto' hslope_lim fun n ↦ ?_
        have hpair : ∑ i : Fin N, y i * (u + t n • w) i ≤ γ (u + t n • w) :=
          (holder_sum_le y _).trans (by nlinarith [h.isRnNorm.nonneg (u + t n • w)])
        have hpair_exp : ∑ i : Fin N, y i * (u + t n • w) i = 1 + t n * ∑ i : Fin N, y i * w i := by
          rw [← hy_app, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hpair_exp] at hpair; rw [hu]
        have hmul := mul_le_mul_of_nonneg_left (by linarith : t n * ∑ i : Fin N, y i * w i ≤
          γ (u + t n • w) - 1) (inv_nonneg.mpr (ht_pos n).le)
        rwa [← mul_assoc, inv_mul_cancel₀ (ht_pos n).ne', one_mul] at hmul
    refine le_antisymm ?_ (hge z); have hneg := hge (-z)
    simp only [map_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hneg; linarith
  ext i; have h1 := hgrad y₁ hy₁_norm hy₁_app (Pi.single i 1)
  have h2 := hgrad y₂ hy₂_norm hy₂_app (Pi.single i 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h1 h2; linarith

end RnNorms

/-! ### The product space $\ell_\gamma^N(X)$, diagonal subspace, and dual identification -/

section GammaLpSpace

/-- Section 3 Notation(1): the product space $\ell_\gamma^N(X)$ of `N`-tuples in `X` equipped
with the norm $\|(x_0, \dots, x_{N-1})\|_\gamma = \gamma(\|x_0\|, \dots, \|x_{N-1}\|)$. -/
structure GammaLp (N : ℕ) (γ : (Fin N → ℝ) → ℝ) (X : Type*) where
  /-- Construct an element of $\ell_\gamma^N(X)$ from its coordinate tuple. -/
  ofFun ::
  /-- The underlying coordinate tuple in `Fin N → X`. -/
  toFun : Fin N → X

namespace GammaLp

variable {N : ℕ} {γ : (Fin N → ℝ) → ℝ} {X : Type*}

@[ext]
theorem ext {x y : GammaLp N γ X} (h : ∀ i : Fin N, x.toFun i = y.toFun i) : x = y := by
  cases x; cases y; congr 1; exact funext h

instance [AddCommGroup X] : AddCommGroup (GammaLp N γ X) where
  zero := ⟨0⟩; add x y := ⟨x.toFun + y.toFun⟩; neg x := ⟨-x.toFun⟩; sub x y := ⟨x.toFun - y.toFun⟩
  nsmul n x := ⟨n • x.toFun⟩; zsmul z x := ⟨z • x.toFun⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _; zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n x := ext fun i ↦ SubNegMonoid.zsmul_succ' n (x.toFun i)
  zsmul_neg' n x := ext fun i ↦ SubNegMonoid.zsmul_neg' n (x.toFun i)
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _; add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

instance [AddCommGroup X] [Module ℝ X] : Module ℝ (GammaLp N γ X) where
  smul c x := ⟨c • x.toFun⟩
  one_smul _ := ext fun _ ↦ one_smul ℝ _; mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _; smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _; zero_smul _ := ext fun _ ↦ zero_smul ℝ _

instance [h : IsMonotoneRnNorm γ] [NormedAddCommGroup X] :
    NormedAddCommGroup (GammaLp N γ X) where
  norm x := γ (fun i ↦ ‖x.toFun i‖)
  dist x y := γ (fun i ↦ ‖x.toFun i - y.toFun i‖)
  dist_self x := by
    rw [show (fun i : Fin N ↦ ‖x.toFun i - x.toFun i‖) = 0 from funext fun _ ↦ by simp,
      h.isRnNorm.zero]
  dist_comm x y := by simp only [norm_sub_rev]
  dist_triangle x y z :=
    (h.isMonotoneNorm _ _ fun i ↦ by
      simp only [Pi.add_apply, abs_norm,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (h.isRnNorm.add_le _ _)
  dist_eq x y := by
    change γ (fun i ↦ ‖x.toFun i - y.toFun i‖) = γ (fun i ↦ ‖(-x + y).toFun i‖)
    refine congrArg γ (funext fun i ↦ ?_)
    change ‖x.toFun i - y.toFun i‖ = ‖-x.toFun i + y.toFun i‖
    rw [← norm_neg, neg_sub, sub_eq_add_neg, add_comm]
  eq_of_dist_eq_zero {x y} hxy := by
    change γ (fun i ↦ ‖x.toFun i - y.toFun i‖) = 0 at hxy
    rw [h.isRnNorm.eq_zero_iff] at hxy
    exact ext fun i ↦ sub_eq_zero.mp (norm_eq_zero.mp (congr_fun hxy i))

theorem norm_def [IsMonotoneRnNorm γ] [NormedAddCommGroup X] (x : GammaLp N γ X) :
    ‖x‖ = γ (fun i ↦ ‖x.toFun i‖) := rfl

instance [h : IsMonotoneRnNorm γ] [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (GammaLp N γ X) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, Real.norm_eq_abs]
    have hfun : (fun i ↦ ‖(c • x).toFun i‖) = |c| • (fun i ↦ ‖x.toFun i‖) := by
      ext i; change ‖c • x.toFun i‖ = |c| * ‖x.toFun i‖; rw [norm_smul, Real.norm_eq_abs]
    rw [hfun, h.isRnNorm.smul, abs_abs]

@[simp] theorem zero_toFun [AddCommGroup X] (i : Fin N) : (0 : GammaLp N γ X).toFun i = 0 := rfl
@[simp] theorem add_toFun [AddCommGroup X] (x y : GammaLp N γ X) (i : Fin N) :
    (x + y).toFun i = x.toFun i + y.toFun i := rfl
@[simp] theorem neg_toFun [AddCommGroup X] (x : GammaLp N γ X) (i : Fin N) :
    (-x).toFun i = -(x.toFun i) := rfl
@[simp] theorem sub_toFun [AddCommGroup X] (x y : GammaLp N γ X) (i : Fin N) :
    (x - y).toFun i = x.toFun i - y.toFun i := rfl
@[simp] theorem smul_toFun [AddCommGroup X] [Module ℝ X] (c : ℝ) (x : GammaLp N γ X) (i : Fin N) :
    (c • x).toFun i = c • x.toFun i := rfl

/-- The diagonal embedding $v \mapsto (v, \dots, v)$ into $\ell_\gamma^N(X)$. -/
@[expose] def diagElem (γ : (Fin N → ℝ) → ℝ) (v : X) : GammaLp N γ X := ⟨fun _ ↦ v⟩
@[simp] theorem diagElem_toFun (γ : (Fin N → ℝ) → ℝ) (v : X) (i : Fin N) :
    (diagElem γ v).toFun i = v := rfl

/-- Section 3 Notation(2): $\Delta_\gamma(V, N) = \{(v, \dots, v) : v \in V\}$. -/
@[expose] def diagSet (N : ℕ) (γ : (Fin N → ℝ) → ℝ) (V : Set X) : Set (GammaLp N γ X) :=
  {x : GammaLp N γ X | ∃ v ∈ V, x = diagElem γ v}
theorem diagElem_mem_diagSet_iff [NeZero N] {V : Set X} {v : X} :
    diagElem γ v ∈ diagSet N γ V ↔ v ∈ V :=
  ⟨fun ⟨w, hw, hEq⟩ ↦ by
    have h0 : v = w := congr_fun (congrArg GammaLp.toFun hEq) 0; subst h0; exact hw,
   fun hv ↦ ⟨v, hv, rfl⟩⟩
theorem norm_diagElem_sub (μ : (Fin N → ℝ) → ℝ) [hμ : IsMonotoneRnNorm μ]
    [NormedAddCommGroup X] (v w : X) :
    ‖diagElem μ v - diagElem μ w‖ = ‖v - w‖ * μ (fun _ ↦ 1) := by
  rw [norm_def, show (fun i : Fin N ↦ ‖(diagElem μ v - diagElem μ w).toFun i‖) =
      ‖v - w‖ • (fun _ : Fin N ↦ (1 : ℝ)) by ext _; simp, hμ.isRnNorm.smul, abs_norm, mul_comm]

/-- Coordinate projection $\pi_i : \ell_\gamma^N(X) \to X$ as a continuous linear map. -/
@[expose] noncomputable def coordProj [NeZero N] (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (i : Fin N) : GammaLp N γ X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.toFun i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (IsMonotoneRnNorm.exists_coord_bound (γ := γ)).choose (fun x ↦ by
      simpa [Real.norm_eq_abs, abs_norm, norm_def] using
        (IsMonotoneRnNorm.exists_coord_bound (γ := γ)).choose_spec.2 (fun j ↦ ‖x.toFun j‖) i)

/-- Coordinate injection $\iota_i : X \to \ell_\gamma^N(X)$ sending $u \mapsto u e_i$. -/
@[expose] def singleCoord (γ : (Fin N → ℝ) → ℝ) [h : IsMonotoneRnNorm γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (i : Fin N) : X →L[ℝ] GammaLp N γ X :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (⟨Pi.single i u⟩ : GammaLp N γ X)
      map_add' := fun _ _ ↦ by ext j; by_cases hji : j = i <;> simp [hji]
      map_smul' := fun _ _ ↦ by ext j; by_cases hji : j = i <;> simp [hji] }
    (γ (Pi.single i 1)) (fun u ↦ by
      change ‖(⟨Pi.single i u⟩ : GammaLp N γ X)‖ ≤ γ (Pi.single i 1) * ‖u‖; rw [norm_def]
      have hfun : (fun j : Fin N ↦ ‖(Pi.single i u : Fin N → X) j‖) =
          ‖u‖ • Pi.single i (1 : ℝ) := by
        ext j; by_cases hji : j = i; · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      rw [hfun, h.isRnNorm.smul, abs_norm, mul_comm])

theorem sum_singleCoord_coordProj [NeZero N] (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (x : GammaLp N γ X) :
    ∑ i : Fin N, singleCoord γ i (coordProj γ i x) = x := by
  ext j; have h1 : (∑ i : Fin N, singleCoord γ i (coordProj γ i x)).toFun j =
      ∑ i : Fin N, (singleCoord γ i (coordProj γ i x)).toFun j := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, add_toFun, ih, Finset.sum_insert ha]
  rw [h1]; simp [singleCoord, coordProj, Pi.single_apply]

/-- Canonical dual pairing $\ell_{\gamma^\circ}^N(X^*) \to (\ell_\gamma^N(X))^*$ sending
$(f_0, \dots, f_{N-1})$ to $x \mapsto \sum_i f_i(x_i)$. -/
@[expose] noncomputable def gammaDualLinear [NeZero N] (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    GammaLp N (dualRnNorm γ) (StrongDual ℝ X) →ₗ[ℝ] StrongDual ℝ (GammaLp N γ X) where
  toFun f := LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ i : Fin N, f.toFun i (x.toFun i)
      map_add' := fun _ _ ↦ by simp only [add_toFun, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [smul_toFun, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    ‖f‖ (fun x ↦ by
      rw [Real.norm_eq_abs]; exact ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (f.toFun i).le_opNorm (x.toFun i))).trans
        (holder_sum_le (fun i ↦ ‖f.toFun i‖) (fun i ↦ ‖x.toFun i‖)))
  map_add' _ _ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext x; simp [Finset.mul_sum]

theorem gammaDualLinear_apply [NeZero N] (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X)) (x : GammaLp N γ X) :
    gammaDualLinear γ f x = ∑ i : Fin N, f.toFun i (x.toFun i) := rfl

theorem norm_gammaDualLinear [NeZero N] (γ : (Fin N → ℝ) → ℝ) [h : IsMonotoneRnNorm γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X)) : ‖gammaDualLinear γ f‖ = ‖f‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_) ?_
  · rw [Real.norm_eq_abs, gammaDualLinear_apply]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (f.toFun i).le_opNorm (x.toFun i))).trans (holder_sum_le _ _)
  · obtain ⟨z₀, hz₀, hzeq⟩ := exists_dualRnNorm_eq (γ := γ) (fun i ↦ ‖f.toFun i‖)
    let z : Fin N → ℝ := fun i ↦ |z₀ i|
    have hz : γ z ≤ 1 := by rwa [IsMonotoneNorm.norm_abs h.isMonotoneNorm]
    have hzeq' : ∑ i : Fin N, ‖f.toFun i‖ * z i = ‖f‖ := by
      refine le_antisymm
        ((holder_sum_le (γ := γ) _ _).trans (mul_le_of_le_one_right (norm_nonneg f) hz)) ?_
      calc ‖f‖ = ∑ i : Fin N, ‖f.toFun i‖ * z₀ i := hzeq.symm
        _ ≤ ∑ i : Fin N, ‖f.toFun i‖ * z i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hsum_nn : 0 ≤ ∑ i : Fin N, z i := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    let δ : ℝ := ε / ((N : ℝ) * (∑ i : Fin N, z i + 1)); have hδ : 0 < δ := by positivity
    have hex_u (i : Fin N) : ∃ u : X, ‖u‖ ≤ 1 ∧ ‖f.toFun i‖ - δ ≤ f.toFun i u := by
      by_cases hfi : f.toFun i = 0
      · exact ⟨0, by simp, by simp [hfi, hδ.le]⟩
      · by_contra! hall; have hpos : 0 < ‖f.toFun i‖ := norm_pos_iff.mpr hfi
        have h0_lt : 0 < ‖f.toFun i‖ - δ := by have h0 := hall 0 (by simp); simpa using h0
        have hle : ‖f.toFun i‖ ≤ ‖f.toFun i‖ - δ :=
          ContinuousLinearMap.opNorm_le_bound _ h0_lt.le fun w ↦ by
            by_cases hw : w = 0
            · simp [hw]
            · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw; let u := ‖w‖⁻¹ • w
              have hu1 : ‖u‖ ≤ 1 := by
                rw [norm_smul_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
              have hlt1 := hall u hu1; have hlt2 := hall (-u) (by simpa using hu1)
              simp only [map_neg] at hlt2
              have habs : |(f.toFun i) u| ≤ ‖f.toFun i‖ - δ := abs_le.mpr ⟨by linarith, hlt1.le⟩
              have hwu : ‖w‖ • u = w := by
                dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
              calc ‖(f.toFun i) w‖ = ‖(f.toFun i) (‖w‖ • u)‖ := by rw [hwu]
                _ = ‖w‖ * |(f.toFun i) u| := by
                  rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_pos.le]
                _ ≤ ‖w‖ * (‖f.toFun i‖ - δ) := mul_le_mul_of_nonneg_left habs (norm_nonneg w)
                _ = (‖f.toFun i‖ - δ) * ‖w‖ := mul_comm _ _
        linarith
    choose u hu_norm hu_val using hex_u
    let x : GammaLp N γ X := ⟨fun i ↦ z i • u i⟩; have hx_norm : ‖x‖ ≤ 1 := by
      rw [GammaLp.norm_def]; exact (h.isMonotoneNorm _ _ fun i ↦ by
        dsimp [x]; rw [abs_norm, abs_abs, norm_smul, Real.norm_eq_abs, abs_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hu_norm i)).trans hz
    have hpair : ‖f‖ - ε ≤ gammaDualLinear γ f x := by
      rw [gammaDualLinear_apply]
      have h1 : ∑ i : Fin N, z i * (‖f.toFun i‖ - δ) ≤ ∑ i : Fin N, f.toFun i (x.toFun i) :=
        Finset.sum_le_sum fun i _ ↦ by
          dsimp [x]; rw [map_smul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hu_val i) (abs_nonneg _)
      have h2 : ∑ i : Fin N, z i * (‖f.toFun i‖ - δ) = ‖f‖ - δ * ∑ i : Fin N, z i := by
        simp only [show ∀ i : Fin N, z i * (‖f.toFun i‖ - δ) = ‖f.toFun i‖ * z i - δ * z i by
          intro i; ring, Finset.sum_sub_distrib, hzeq', ← Finset.mul_sum]
      have h3 : δ * ∑ i : Fin N, z i ≤ ε := by
        dsimp [δ]; have hden : 0 < (N : ℝ) * (∑ i : Fin N, z i + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
        have hpos_eps : 0 < ε * (∑ i : Fin N, z i + 1) := mul_pos hε (by positivity); nlinarith
      linarith
    have hop : gammaDualLinear γ f x ≤ ‖gammaDualLinear γ f‖ :=
      (le_abs_self _).trans (((gammaDualLinear γ f).le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx_norm))
    linarith

/-- Isometric isomorphism $\ell_{\gamma^\circ}^N(X^*) \simeq_{\mathrm{li}} (\ell_\gamma^N(X))^*$
identifying the dual of $\ell_\gamma^N(X)$ with $\ell_{\gamma^\circ}^N(X^*)$. -/
@[expose] noncomputable def gammaDualPair [NeZero N] (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    GammaLp N (dualRnNorm γ) (StrongDual ℝ X) ≃ₗᵢ[ℝ] StrongDual ℝ (GammaLp N γ X) :=
  LinearIsometryEquiv.ofSurjective { gammaDualLinear γ with norm_map' := norm_gammaDualLinear γ }
    (fun Φ ↦ ⟨⟨fun i ↦ Φ.comp (singleCoord γ i)⟩, by
      ext x; conv_rhs => rw [← sum_singleCoord_coordProj γ x]
      simp [gammaDualLinear_apply, coordProj, map_sum]⟩)

theorem gammaDualPair_apply [NeZero N] (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X)) (x : GammaLp N γ X) :
    gammaDualPair γ f x = ∑ i : Fin N, f.toFun i (x.toFun i) := by
  change gammaDualLinear γ f x = ∑ i : Fin N, f.toFun i (x.toFun i); rfl
end GammaLp
end GammaLpSpace
/-! ### Theorem 3.1: $\tau$-$\mathscr{G}$-SACP and $\Delta_\gamma(V, N)$ -/
section Theorem3_1
/-- Evaluation of a norm $\gamma : \mathbb{R}^N \to \mathbb{R}$ on a tuple
$s : \mathrm{Fin}\,N \to F$ as a function on $\ell_\infty^+(F)$. -/
@[expose] def gammaFn {α : Type*} {F : Set α} {N : ℕ} (γ : (Fin N → ℝ) → ℝ) (s : Fin N → F)
    (φ : BoundedNonnegFn F) : ℝ := γ (fun i : Fin N ↦ φ (s i))

/-- The function family $\mathscr{G}(F)$ induced by a class $\mathscr{G}$ of monotone norms on
$\mathbb{R}^N$ ($N \ge 1$) over nonempty finite sets $F$. -/
@[expose] def gammaFamily {X : Type*} (𝒢 : ∀ N : ℕ, ((Fin N → ℝ) → ℝ) → Prop) :
    FunctionFamily X :=
  fun F ↦ {f : BoundedNonnegFn F → ℝ |
    ∃ (N : ℕ) (γ : (Fin N → ℝ) → ℝ) (s : Fin N → F),
      0 < N ∧ Function.Surjective s ∧ 𝒢 N γ ∧ f = gammaFn γ s}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem gammaFn_mem_familyCm {F : Set X} {N : ℕ} {γ : (Fin N → ℝ) → ℝ} [h : IsMonotoneRnNorm γ]
    (s : Fin N → F) : gammaFn γ s ∈ familyCm F := by
  refine ⟨fun φ ↦ h.isRnNorm.nonneg _, fun φ₁ φ₂ a b ha hb _ ↦ ?_, fun φ₁ φ₂ hle ↦ ?_⟩
  · have hvec : (fun i : Fin N ↦ BoundedNonnegFn.linComb a ha φ₁ b hb φ₂ (s i)) =
        a • (fun i ↦ φ₁ (s i)) + b • (fun i ↦ φ₂ (s i)) := by ext i; simp
    rw [gammaFn, hvec]; exact (h.isRnNorm.add_le _ _).trans (by
      rw [h.isRnNorm.smul, h.isRnNorm.smul, abs_of_nonneg ha, abs_of_nonneg hb]; rfl)
  · refine h.isMonotoneNorm _ _ fun i ↦ ?_
    simp only [abs_of_nonneg (φ₁.nonneg _), abs_of_nonneg (φ₂.nonneg _)]; exact hle (s i)

omit [NormedSpace ℝ X] in
theorem genRadius_gammaFn_eq_norm {F : Set X} (hF : IsBounded F) {N : ℕ} {γ : (Fin N → ℝ) → ℝ}
    [IsMonotoneRnNorm γ] (s : Fin N → F) (v : X) :
    genRadius (gammaFn γ s) v hF = ‖GammaLp.diagElem γ v - GammaLp.ofFun (fun i ↦ (s i : X))‖ := by
  rw [genRadius_def, GammaLp.norm_def, gammaFn]; simp

omit [NormedSpace ℝ X] in
theorem restrictedRad_gammaFn_eq_infDist {F : Set X} (hF : IsBounded F) {N : ℕ}
    {γ : (Fin N → ℝ) → ℝ} [IsMonotoneRnNorm γ] (s : Fin N → F) (V : Set X) :
    restrictedRad V (gammaFn γ s) hF =
      infDist (GammaLp.ofFun (fun i ↦ (s i : X))) (GammaLp.diagSet N γ V) := by
  rw [restrictedRad_def, Metric.infDist_eq_iInf]; let x₀ : GammaLp N γ X := ⟨fun i ↦ (s i : X)⟩
  have hrange : ((fun v : X ↦ genRadius (gammaFn γ s) v hF) '' V) =
      Set.range (fun p : GammaLp.diagSet N γ V ↦ dist x₀ (p : GammaLp N γ X)) := by
    ext r; simp only [mem_image, mem_range, Subtype.exists, GammaLp.diagSet, mem_ofPred_eq]
    exact ⟨fun ⟨v, hvV, h⟩ ↦ ⟨GammaLp.diagElem γ v, ⟨v, hvV, rfl⟩,
        h ▸ by rw [genRadius_gammaFn_eq_norm, dist_eq_norm, norm_sub_rev]⟩,
      fun ⟨_, ⟨v, hvV, rfl⟩, h⟩ ↦ ⟨v, hvV,
        h ▸ by rw [genRadius_gammaFn_eq_norm, dist_eq_norm, norm_sub_rev]⟩⟩
  by_cases hV : V.Nonempty
  · obtain ⟨v, hv⟩ := hV
    have : Nonempty (GammaLp.diagSet N γ V) := ⟨⟨GammaLp.diagElem γ v, v, hv, rfl⟩⟩
    rw [hrange, sInf_range]
  · rw [not_nonempty_iff_eq_empty] at hV; subst hV
    have hd : GammaLp.diagSet N γ (∅ : Set X) = ∅ := by ext z; simp [GammaLp.diagSet]
    simp [hd]

omit [NormedSpace ℝ X] in
theorem mem_restrictedCent_gammaFn_iff {F : Set X} (hF : IsBounded F) {N : ℕ} [NeZero N]
    {γ : (Fin N → ℝ) → ℝ} [IsMonotoneRnNorm γ] (s : Fin N → F) (V : Set X) (v : X) :
    v ∈ restrictedCent V (gammaFn γ s) hF ↔
      GammaLp.diagElem γ v ∈
        NormedSpace.metricProjSet (GammaLp.diagSet N γ V) (GammaLp.ofFun (fun i ↦ (s i : X))) := by
  rw [mem_restrictedCent_iff, NormedSpace.mem_metricProjSet_iff, genRadius_gammaFn_eq_norm,
    restrictedRad_gammaFn_eq_infDist, dist_eq_norm, norm_sub_rev, GammaLp.diagElem_mem_diagSet_iff]

/-- **Theorem 3.1**: Let $V$ be a $\tau$-closed subset of $X$ and
$\mathscr{G} \subseteq \mathscr{F}_{mn}$. Then $(X, V, \mathcal{F}(X))$ has
$\tau$-$\mathscr{G}$-SACP if and only if $\Delta_\gamma(V, N)$ is approximatively $\tau$-compact
in $\ell_\gamma^N(X)$ for every $N \ge 1$ and $\gamma \in \mathscr{G}(N)$; moreover, for
$F \in \mathcal{F}(X)$ with $\mathrm{card}(F) = N$ and enumeration $e : \mathrm{Fin}\,N \simeq F$,
$\mathrm{Cent}_V^\gamma(F)$ is a singleton if and only if
$P_{\Delta_\gamma(V, N)}((e(0), \dots, e(N-1)))$ is a singleton. -/
theorem hasTauFSACP_gammaFamily_iff (mode : TopologyMode) {V : Set X}
    (𝒢 : ∀ N : ℕ, ((Fin N → ℝ) → ℝ) → Prop) (h𝒢 : ∀ N γ, 𝒢 N γ → IsRnNorm γ ∧ IsMonotoneNorm γ) :
    (HasTauFSACP mode V (NonemptyFiniteSets X) (gammaFamily 𝒢) ↔
      ∀ (N : ℕ) (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ], 0 < N → 𝒢 N γ →
        IsApproxTauCompact mode (GammaLp.diagSet N γ V)) ∧
    (∀ (F : Set X) (hF : IsBounded F) (N : ℕ) (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ]
        (e : Fin N ≃ F), 0 < N → 𝒢 N γ →
      ((∃! v : X, v ∈ restrictedCent V (gammaFn γ e) hF) ↔
        ∃! z : GammaLp N γ X,
          z ∈ NormedSpace.metricProjSet (GammaLp.diagSet N γ V)
            (GammaLp.ofFun (fun i ↦ (e i : X))))) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hsacp N γ _ hN hγ
      have : NeZero N := ⟨Nat.ne_of_gt hN⟩
      intro x y hy_diag hy_lim; let F : Set X := Set.range x.toFun
      have hF_fin : F.Finite := Set.finite_range x.toFun
      have hF_bdd : IsBounded F := hF_fin.isBounded
      let s : Fin N → F := fun i ↦ ⟨x.toFun i, ⟨i, rfl⟩⟩
      have hf_mem : gammaFn γ s ∈ gammaFamily 𝒢 F :=
        ⟨N, γ, s, hN, fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩, hγ, rfl⟩
      choose v hvV hyv using fun n : ℕ ↦ (hy_diag n : ∃ v ∈ V, y n = GammaLp.diagElem γ v)
      have hx_eq : GammaLp.ofFun (fun i ↦ (s i : X)) = x := GammaLp.ext fun _ ↦ rfl
      have hrad_eq : infDist x (GammaLp.diagSet N γ V) = restrictedRad V (gammaFn γ s) hF_bdd := by
        rw [restrictedRad_gammaFn_eq_infDist hF_bdd s V, hx_eq]
      have hlim_v : Tendsto (fun n ↦ genRadius (gammaFn γ s) (v n) hF_bdd) atTop
          (𝓝 (restrictedRad V (gammaFn γ s) hF_bdd)) := by
        rw [← hrad_eq]; exact Filter.Tendsto.congr
          (fun n ↦ by rw [genRadius_gammaFn_eq_norm, hx_eq, ← hyv n, norm_sub_rev]) hy_lim
      obtain ⟨v₀, hv₀V, φ, hφ_mono, hφ_lim⟩ :=
        hsacp F ⟨⟨x.toFun 0, ⟨0, rfl⟩⟩, hF_fin⟩ hF_bdd _ hf_mem v hvV hlim_v
      refine ⟨GammaLp.diagElem γ v₀, ⟨v₀, hv₀V, rfl⟩, φ, hφ_mono, ?_⟩
      rw [show (y ∘ φ) = fun k ↦ GammaLp.diagElem γ (v (φ k)) from funext fun k ↦ hyv (φ k)]
      let diagCLM : X →L[ℝ] GammaLp N γ X := LinearMap.mkContinuous
        { toFun := GammaLp.diagElem γ, map_add' := fun _ _ ↦ GammaLp.ext fun _ ↦ rfl,
          map_smul' := fun _ _ ↦ by ext _; simp } (γ (fun _ ↦ 1)) (fun w ↦ by
          change ‖GammaLp.diagElem γ w‖ ≤ (γ fun _ ↦ 1) * ‖w‖; rw [GammaLp.norm_def]
          simp only [GammaLp.diagElem_toFun]
          rw [show (fun _ : Fin N ↦ ‖w‖) = ‖w‖ • (fun _ : Fin N ↦ (1 : ℝ)) by ext _; simp,
            (h𝒢 N γ hγ).1.smul, abs_norm, mul_comm])
      cases mode
      · rw [tendstoTau_norm_iff] at hφ_lim ⊢; exact (diagCLM.continuous.tendsto v₀).comp hφ_lim
      · rw [tendstoTau_weak_iff] at hφ_lim ⊢
        exact ((WeakSpace.map diagCLM).continuous.tendsto (toWeakSpace ℝ X v₀)).comp hφ_lim
    · intro hcomp F _ hF_bdd f hf v hvV hlim
      obtain ⟨N, γ, s, hN, _, hγ, rfl⟩ := hf
      have : IsMonotoneRnNorm γ := ⟨(h𝒢 N γ hγ).1, (h𝒢 N γ hγ).2⟩
      have : NeZero N := ⟨Nat.ne_of_gt hN⟩; let x₀ : GammaLp N γ X := ⟨fun i ↦ (s i : X)⟩
      let y : ℕ → GammaLp N γ X := fun n ↦ GammaLp.diagElem γ (v n)
      have hlim_y : Tendsto (fun n ↦ ‖x₀ - y n‖) atTop
          (𝓝 (infDist x₀ (GammaLp.diagSet N γ V))) := by
        rw [← restrictedRad_gammaFn_eq_infDist hF_bdd s V]
        exact hlim.congr fun n ↦ by rw [genRadius_gammaFn_eq_norm hF_bdd s (v n), norm_sub_rev]
      obtain ⟨_, ⟨v₀, hv₀V, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
        hcomp N γ hN hγ x₀ y (fun n ↦ ⟨v n, hvV n, rfl⟩) hlim_y
      refine ⟨v₀, hv₀V, φ, hφ_mono, ?_⟩; cases mode
      · rw [tendstoTau_norm_iff] at hφ_lim ⊢
        simpa [Function.comp_def, y, GammaLp.coordProj] using
          ((GammaLp.coordProj (X := X) γ 0).continuous.tendsto (GammaLp.diagElem γ v₀)).comp hφ_lim
      · rw [tendstoTau_weak_iff] at hφ_lim ⊢
        have hcomp_w := ((WeakSpace.map (GammaLp.coordProj (X := X) γ 0)).continuous.tendsto
          (toWeakSpace ℝ (GammaLp N γ X) (GammaLp.diagElem γ v₀))).comp hφ_lim
        exact hcomp_w
  · intro F hF_bdd N γ _ e hN hγ
    have : NeZero N := ⟨Nat.ne_of_gt hN⟩; constructor
    · rintro ⟨v, hv, hv_uniq⟩
      refine ⟨GammaLp.diagElem γ v, (mem_restrictedCent_gammaFn_iff hF_bdd e V v).mp hv, ?_⟩
      intro z hz; rw [NormedSpace.mem_metricProjSet_iff] at hz
      obtain ⟨⟨w, hwV, rfl⟩, hz_dist⟩ := hz
      rw [hv_uniq w ((mem_restrictedCent_gammaFn_iff hF_bdd e V w).mpr ⟨⟨w, hwV, rfl⟩, hz_dist⟩)]
    · rintro ⟨z, hz, hz_uniq⟩
      rw [NormedSpace.mem_metricProjSet_iff] at hz; obtain ⟨⟨v, hvV, rfl⟩, hz_dist⟩ := hz
      refine ⟨v, (mem_restrictedCent_gammaFn_iff hF_bdd e V v).mpr ⟨⟨v, hvV, rfl⟩, hz_dist⟩, ?_⟩
      intro w hw; exact congr_fun (congrArg GammaLp.toFun
        (hz_uniq _ ((mem_restrictedCent_gammaFn_iff hF_bdd e V w).mp hw))) 0

end Theorem3_1

/-! ### Theorem 3.2: Fréchet smoothness of $\ell_\gamma^N(X)$ -/

section Theorem3_2

private lemma tendsto_of_subseq_conv {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} {b : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 b)) :
    Tendsto u atTop (𝓝 b) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot; have hstep (m : ℕ) : ∃ n ≥ m, ε ≤ dist (u n) b := hfreq m
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev ↦ (hstep (prev + 1)).choose)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep _).choose_spec.1
  have hφ_ge (k : ℕ) : ε ≤ dist (u (φ k)) b := by cases k <;> exact (hstep _).choose_spec.2
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := h φ hφ_mono; obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_iff_dist_tendsto_zero.mp hψ_lim).eventually (Iio_mem_nhds hε))
  have h1 := hφ_ge (ψ M); have h2 : dist (u (φ (ψ M))) b < ε := hM M le_rfl; linarith

private lemma tendsto_of_isCompact_unique_subseq {α : Type*} [PseudoMetricSpace α]
    {K : Set α} (hcomp : IsCompact K) {u : ℕ → α} (hu : ∀ n, u n ∈ K) {b : α}
    (huniq : ∀ c ∈ K, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 c) → c = b) :
    Tendsto u atTop (𝓝 b) :=
  tendsto_of_subseq_conv fun φ hφ ↦ by
    obtain ⟨c, hcK, ψ, hψ, hψc⟩ := hcomp.tendsto_subseq (fun k ↦ hu (φ k))
    have hcb := huniq c hcK (φ ∘ ψ) (hφ.comp hψ) hψc; subst hcb; exact ⟨ψ, hψ, hψc⟩

private lemma eq_of_alternating_tendsto {α : Type*} [TopologicalSpace α] [T2Space α] {a b c : α}
    (h : Tendsto (fun n : ℕ ↦ if Even n then a else b) atTop (𝓝 c)) : a = b := by
  have heven : Tendsto (fun k : ℕ ↦ if Even (2 * k) then a else b) atTop (𝓝 c) :=
    h.comp (StrictMono.tendsto_atTop fun _ _ hab ↦ by omega)
  have hodd : Tendsto (fun k : ℕ ↦ if Even (2 * k + 1) then a else b) atTop (𝓝 c) :=
    h.comp (StrictMono.tendsto_atTop fun _ _ hab ↦ by omega)
  rw [show (fun k : ℕ ↦ if Even (2 * k) then a else b) = fun _ ↦ a from
    funext fun k ↦ by simp] at heven
  rw [show (fun k : ℕ ↦ if Even (2 * k + 1) then a else b) = fun _ ↦ b from
    funext fun k ↦ by simp] at hodd
  exact (tendsto_nhds_unique heven tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique hodd tendsto_const_nhds)

private lemma unique_unit_support_of_isFrechetSmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : IsFrechetSmooth E) {u : E} (hu : ‖u‖ = 1)
    {h₁ h₂ : StrongDual ℝ E} (hh₁_norm : ‖h₁‖ = 1) (hh₁_u : h₁ u = 1)
    (hh₂_norm : ‖h₂‖ = 1) (hh₂_u : h₂ u = 1) : h₁ = h₂ := by
  let fn : ℕ → StrongDual ℝ E := fun n ↦ if Even n then h₁ else h₂
  obtain ⟨h₃, _, _, h₃_lim⟩ := IsFrechetSmooth.tendsto_dual_of_tendsto_apply_one hE hu
    (fn := fn) (fun n ↦ by dsimp [fn]; split_ifs; exacts [hh₁_norm, hh₂_norm])
    (by rw [show (fun n ↦ fn n u) = fun _ ↦ (1 : ℝ) from funext fun n ↦ by
          dsimp [fn]; split_ifs; exacts [hh₁_u, hh₂_u]]; exact tendsto_const_nhds)
  exact eq_of_alternating_tendsto h₃_lim

/-- **Šmulian's sequential dual characterization (reverse direction)**: if at every $x \in S_E$
there is a support functional $f \in S_{E^*}$ ($f(x) = 1$) to which every sequence
$(f_n) \subseteq S_{E^*}$ with $f_n(x) \to 1$ converges in norm, then $E$ is Fréchet smooth. -/
theorem isFrechetSmooth_of_smulian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hsmul : ∀ x : E, ‖x‖ = 1 → ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f x = 1 ∧
      ∀ fn : ℕ → StrongDual ℝ E, (∀ n, ‖fn n‖ = 1) →
        Tendsto (fun n ↦ fn n x) atTop (𝓝 1) → Tendsto fn atTop (𝓝 f)) : IsFrechetSmooth E := by
  intro x hx; obtain ⟨f, hf_norm, hfx, hconv⟩ := hsmul x hx
  suffices hhas : HasFDerivAt (norm : E → ℝ) f x from ⟨f, hhas⟩
  by_contra hnot; rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot; have hex_y (n : ℕ) : ∃ y : E, dist y x < 1 / ((n : ℝ) + 1) ∧
      ε ≤ ‖y - x‖⁻¹ * ‖‖y‖ - ‖x‖ - f (y - x)‖ := by
    obtain ⟨y, hy_ge, hy_ball⟩ := (hfreq.and_eventually
      (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))).exists
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hy_ge; exact ⟨y, hy_ball, hy_ge⟩
  choose y hy_dist hy_ge using hex_y; have hy_lim : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ (hy_dist n).trans ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; have h1 : 1 / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
    rw [div_lt_iff₀ hδ] at h1; linarith
  have hynorm_lim : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 1) := by simpa [hx] using hy_lim.norm
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hynorm_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hex_fn (n : ℕ) : ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ g (y (n + N₀)) = ‖y (n + N₀)‖ := by
    have hpos_y : 0 < ‖y (n + N₀)‖ :=
      lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
    exact exists_dual_vector ℝ (y (n + N₀)) hpos_y.ne'
  choose fn hfn_norm hfn_y using hex_fn; have hfn_x : Tendsto (fun n ↦ fn n x) atTop (𝓝 1) := by
    have hdiff_lim : Tendsto (fun n ↦ fn n (x - y (n + N₀))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ ((fn n).le_opNorm _).trans (by rw [hfn_norm n, one_mul]))
        (by simpa using
          ((tendsto_const_nhds (x := x)).sub (hy_lim.comp (tendsto_add_atTop_nat N₀))).norm)
    rw [show (fun n ↦ fn n x) = fun n ↦ ‖y (n + N₀)‖ + fn n (x - y (n + N₀)) from
      funext fun n ↦ by rw [← hfn_y n, ← map_add, add_sub_cancel]]
    simpa using (hynorm_lim.comp (tendsto_add_atTop_nat N₀)).add hdiff_lim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_sub_nhds_zero_iff.mpr (hconv fn hfn_norm hfn_x))).eventually (Iio_mem_nhds hε))
  let m := N₁ + N₀; have hge_m := hy_ge m
  have hym_ne : ‖y m - x‖ ≠ 0 := by intro h0; rw [h0, inv_zero, zero_mul] at hge_m; linarith
  have hym_pos : 0 < ‖y m - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hym_ne)
  rw [le_inv_mul_iff₀ hym_pos] at hge_m; have hfn_m_x : fn N₁ x ≤ 1 :=
    (le_abs_self _).trans (((fn N₁).le_opNorm x).trans (by rw [hfn_norm N₁, hx, mul_one]))
  have hinner : ‖y m‖ - ‖x‖ - f (y m - x) ≤ ‖fn N₁ - f‖ * ‖y m - x‖ := by
    rw [show ‖y m‖ - ‖x‖ - f (y m - x) = (fn N₁ - f) (y m - x) + (fn N₁ x - 1) by
      have hm_eq : y m = y (N₁ + N₀) := by simp [m, Nat.add_comm]
      rw [hx, hm_eq, ← hfn_y N₁]; simp [map_sub]; ring]
    exact (add_le_of_nonpos_right (by linarith)).trans
      ((le_abs_self _).trans ((fn N₁ - f).le_opNorm _))
  have habs_inner : ‖‖y m‖ - ‖x‖ - f (y m - x)‖ = ‖y m‖ - ‖x‖ - f (y m - x) := by
    rw [Real.norm_eq_abs, abs_of_nonneg]; have hfy : f (y m) ≤ ‖y m‖ :=
      (le_abs_self _).trans ((f.le_opNorm _).trans (by rw [hf_norm, one_mul]))
    rw [hx, map_sub, hfx]; linarith
  rw [habs_inner] at hge_m; nlinarith [hN₁ N₁ le_rfl]

/-- **Theorem 3.2**: If $X$ is Fréchet smooth, then for every $N \in \mathbb{N}$ and
every monotone smooth norm $\gamma : \mathbb{R}^N \to \mathbb{R}_{\ge 0}$, $\ell_\gamma^N(X)$ is
Fréchet smooth. -/
theorem isFrechetSmooth_gammaLp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : IsFrechetSmooth X) {N : ℕ} {γ : (Fin N → ℝ) → ℝ} [hγ : IsMonotoneRnNorm γ]
    (hsm_γ : IsSmoothRnNorm γ) : IsFrechetSmooth (GammaLp N γ X) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro x hx; have hx0 : x = 0 := GammaLp.ext fun i ↦ Fin.elim0 i; subst hx0
    have h0 : ‖(0 : GammaLp 0 γ X)‖ = 0 := by
      rw [GammaLp.norm_def, show (fun i : Fin 0 ↦ ‖(0 : GammaLp 0 γ X).toFun i‖) = 0 from
        funext fun i ↦ Fin.elim0 i, hγ.isRnNorm.zero]
    linarith
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩; refine isFrechetSmooth_of_smulian fun x hx ↦ ?_
    obtain ⟨Φ, hΦ_norm, hΦ_x⟩ := exists_dual_vector ℝ x (by rw [hx]; exact one_ne_zero)
    have hΦ_x1 : Φ x = 1 := by simpa [hx] using hΦ_x
    let f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X) := (GammaLp.gammaDualPair (X := X) γ).symm Φ
    have hf_norm : ‖f‖ = 1 := by simpa [f] using hΦ_norm
    have hf_apply (y : GammaLp N γ X) : Φ y = ∑ i : Fin N, f.toFun i (y.toFun i) := by
      rw [← (GammaLp.gammaDualPair (X := X) γ).apply_symm_apply Φ]
      exact GammaLp.gammaDualPair_apply γ f y
    have hf_x : ∑ i : Fin N, f.toFun i (x.toFun i) = 1 := by rw [← hf_apply x, hΦ_x1]
    let a : Fin N → ℝ := fun i ↦ ‖x.toFun i‖; let b : Fin N → ℝ := fun i ↦ ‖f.toFun i‖
    have ha_norm : γ a = 1 := by rw [GammaLp.norm_def] at hx; exact hx
    have hb_norm : dualRnNorm γ b = 1 := by rw [GammaLp.norm_def] at hf_norm; exact hf_norm
    have hba_sum : ∑ i : Fin N, b i * a i = 1 :=
      le_antisymm ((holder_sum_le b a).trans (by rw [hb_norm, ha_norm, mul_one]))
        (hf_x ▸ Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ((f.toFun i).le_opNorm _))
    refine ⟨Φ, hΦ_norm, hΦ_x1, fun fn hfn_norm hfn_x ↦ ?_⟩
    let gn : ℕ → GammaLp N (dualRnNorm γ) (StrongDual ℝ X) :=
      fun n ↦ (GammaLp.gammaDualPair (X := X) γ).symm (fn n)
    have hgn_norm (n : ℕ) : ‖gn n‖ = 1 := by simpa [gn] using hfn_norm n
    have hgn_x : Tendsto (fun n ↦ ∑ i : Fin N, (gn n).toFun i (x.toFun i)) atTop (𝓝 1) :=
      hfn_x.congr fun n ↦ by
        rw [← (GammaLp.gammaDualPair (X := X) γ).apply_symm_apply (fn n)]
        exact GammaLp.gammaDualPair_apply γ (gn n) x
    let bn : ℕ → (Fin N → ℝ) := fun n i ↦ ‖(gn n).toFun i‖
    have hbn_norm (n : ℕ) : dualRnNorm γ (bn n) = 1 := by
      rw [← GammaLp.norm_def (x := gn n)]; exact hgn_norm n
    have hbn_a_lim : Tendsto (fun n ↦ ∑ i : Fin N, bn n i * a i) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hgn_x tendsto_const_nhds
        (fun n ↦ Finset.sum_le_sum fun i _ ↦
          (le_abs_self _).trans (((gn n).toFun i).le_opNorm (x.toFun i)))
        (fun n ↦ (holder_sum_le (bn n) a).trans (by rw [hbn_norm n, ha_norm, mul_one]))
    have hbn_lim : Tendsto bn atTop (𝓝 b) := by
      refine tendsto_of_isCompact_unique_subseq IsMonotoneRnNorm.isCompact_unitBall
        (fun n ↦ (hbn_norm n).le) fun c hc φ hφ hφc ↦ ?_
      have hc_sum : ∑ i : Fin N, c i * a i = 1 := by
        have hcont : Continuous (fun w : Fin N → ℝ ↦ ∑ i : Fin N, w i * a i) := by fun_prop
        exact tendsto_nhds_unique ((hcont.tendsto c).comp hφc) (hbn_a_lim.comp hφ.tendsto_atTop)
      exact unique_support_of_isSmoothRnNorm hsm_γ ha_norm hc hc_sum hb_norm.le hba_sum
    have hgn_coord (i : Fin N) : Tendsto (fun n ↦ (gn n).toFun i) atTop (𝓝 (f.toFun i)) := by
      have hbi_lim : Tendsto (fun n ↦ bn n i) atTop (𝓝 (b i)) :=
        (continuous_apply i).tendsto b |>.comp hbn_lim
      by_cases hxi : x.toFun i = 0
      · have hai : a i = 0 := by simp [a, hxi]
        let b' : Fin N → ℝ := Function.update b i 0; have hb'_norm : dualRnNorm γ b' ≤ 1 := by
          rw [← hb_norm]; refine dualRnNorm_isMonotoneNorm b' b fun j ↦ ?_
          by_cases hji : j = i; · subst hji; simp [b']
          · simp [b', Function.update_of_ne hji]
        have hb'_sum : ∑ j : Fin N, b' j * a j = 1 := by
          rw [← hba_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i; · subst hji; simp [hai]
          · simp [b', Function.update_of_ne hji]
        have hbi_zero : b i = 0 := by
          have := congr_fun (unique_support_of_isSmoothRnNorm hsm_γ ha_norm hb'_norm hb'_sum
            hb_norm.le hba_sum) i
          simpa [b'] using this.symm
        have hfi_zero : f.toFun i = 0 := norm_eq_zero.mp (by simpa [b] using hbi_zero)
        rw [hfi_zero, tendsto_zero_iff_norm_tendsto_zero]; simpa [bn, hbi_zero] using hbi_lim
      · by_cases hbi : b i = 0
        · have hfi_zero : f.toFun i = 0 := norm_eq_zero.mp (by simpa [b] using hbi)
          rw [hfi_zero, tendsto_zero_iff_norm_tendsto_zero]; simpa [bn, hbi] using hbi_lim
        · have hai_pos : 0 < a i := norm_pos_iff.mpr hxi
          have hbi_pos : 0 < b i := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hbi)
          have hterm_nn (n : ℕ) (j : Fin N) : 0 ≤ bn n j * a j - (gn n).toFun j (x.toFun j) := by
            have hle :=
              (le_abs_self ((gn n).toFun j (x.toFun j))).trans (((gn n).toFun j).le_opNorm _)
            dsimp [bn, a]; linarith
          have hgap_all : Tendsto (fun n ↦ ∑ j : Fin N, (bn n j * a j - (gn n).toFun j (x.toFun j)))
              atTop (𝓝 0) := by simp only [Finset.sum_sub_distrib]; simpa using hbn_a_lim.sub hgn_x
          have hgap_i : Tendsto (fun n ↦ bn n i * a i - (gn n).toFun i (x.toFun i)) atTop (𝓝 0) :=
            squeeze_zero (fun n ↦ hterm_nn n i)
              (fun n ↦ Finset.single_le_sum (fun j _ ↦ hterm_nn n j) (Finset.mem_univ i)) hgap_all
          have hpair_lim : Tendsto (fun n ↦ (gn n).toFun i (x.toFun i)) atTop (𝓝 (b i * a i)) := by
            simpa using ((hbi_lim.mul (tendsto_const_nhds (x := a i))).sub hgap_i)
          obtain ⟨M, hM⟩ :=
            eventually_atTop.mp (hbi_lim.eventually (Ioi_mem_nhds (half_lt_self hbi_pos)))
          let ui : X := (a i)⁻¹ • x.toFun i; have hui : ‖ui‖ = 1 := by
            rw [norm_smul_of_nonneg (inv_nonneg.mpr hai_pos.le), inv_mul_cancel₀ hai_pos.ne']
          let hn : ℕ → StrongDual ℝ X := fun k ↦ (bn (k + M) i)⁻¹ • (gn (k + M)).toFun i
          have hhn_norm (k : ℕ) : ‖hn k‖ = 1 := by
            have hpos : 0 < bn (k + M) i :=
              lt_trans (half_pos hbi_pos) (hM (k + M) (Nat.le_add_left M k))
            rw [norm_smul_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
          have hhn_ui : Tendsto (fun k ↦ hn k ui) atTop (𝓝 1) := by
            have heq (k : ℕ) :
                hn k ui = (bn (k + M) i * a i)⁻¹ * (gn (k + M)).toFun i (x.toFun i) := by
              dsimp [hn, ui]; simp only [smul_apply, map_smul, smul_eq_mul, mul_inv]; ring
            have hprod_ne : b i * a i ≠ 0 := mul_ne_zero hbi_pos.ne' hai_pos.ne'
            have hlim := (((hbi_lim.comp (tendsto_add_atTop_nat M)).mul
              (tendsto_const_nhds (x := a i))).inv₀ hprod_ne).mul
              (hpair_lim.comp (tendsto_add_atTop_nat M))
            rw [inv_mul_cancel₀ hprod_ne] at hlim; exact hlim.congr fun k ↦ (heq k).symm
          obtain ⟨h₀, hh₀_norm, hh₀_ui, hhn_lim⟩ :=
            IsFrechetSmooth.tendsto_dual_of_tendsto_apply_one hX hui hhn_norm hhn_ui
          have hf_unit_norm : ‖(b i)⁻¹ • f.toFun i‖ = 1 := by
            rw [norm_smul_of_nonneg (inv_nonneg.mpr hbi_pos.le), inv_mul_cancel₀ hbi_pos.ne']
          have hf_unit_ui : ((b i)⁻¹ • f.toFun i) ui = 1 := by
            have hft_nn (j : Fin N) : 0 ≤ b j * a j - f.toFun j (x.toFun j) := by
              have hle := (le_abs_self (f.toFun j (x.toFun j))).trans ((f.toFun j).le_opNorm _)
              dsimp [b, a]; linarith
            have hgap_f : ∑ j : Fin N, (b j * a j - f.toFun j (x.toFun j)) = 0 := by
              rw [Finset.sum_sub_distrib, hba_sum, hf_x, sub_self]
            have hterm_f : b i * a i - f.toFun i (x.toFun i) = 0 := le_antisymm
              ((Finset.single_le_sum (fun j _ ↦ hft_nn j) (Finset.mem_univ i)).trans_eq hgap_f)
              (hft_nn i)
            dsimp [ui]; simp only [smul_apply, map_smul, smul_eq_mul]
            rw [show f.toFun i (x.toFun i) = b i * a i by linarith]
            field_simp [hai_pos.ne', hbi_pos.ne']
          have hh₀_eq : h₀ = (b i)⁻¹ • f.toFun i :=
            unique_unit_support_of_isFrechetSmooth hX hui hh₀_norm hh₀_ui hf_unit_norm hf_unit_ui
          have hshift : Tendsto (fun k ↦ (gn (k + M)).toFun i) atTop (𝓝 (f.toFun i)) := by
            have hprod : Tendsto (fun k ↦ bn (k + M) i • hn k) atTop (𝓝 (b i • h₀)) :=
              (hbi_lim.comp (tendsto_add_atTop_nat M)).smul hhn_lim
            have heq : (fun k ↦ bn (k + M) i • hn k) = fun k ↦ (gn (k + M)).toFun i := by
              ext k; have hpos : 0 < bn (k + M) i :=
                lt_trans (half_pos hbi_pos) (hM (k + M) (Nat.le_add_left M k))
              dsimp [hn]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
            rw [heq, show b i • h₀ = f.toFun i by
              rw [hh₀_eq, smul_smul, mul_inv_cancel₀ hbi_pos.ne', one_smul]] at hprod; exact hprod
          exact (tendsto_add_atTop_iff_nat M).mp hshift
    have hgn_lim : Tendsto gn atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [GammaLp.norm_def, GammaLp.sub_toFun]
      have hvec_zero : Tendsto (fun n ↦ fun i : Fin N ↦ ‖(gn n).toFun i - f.toFun i‖) atTop (𝓝 0) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_sub_nhds_zero_iff.mpr (hgn_coord i))
      have hlim0 :=
        ((dualRnNorm_isRnNorm (γ := γ)).continuous.tendsto (0 : Fin N → ℝ)).comp hvec_zero
      rwa [(dualRnNorm_isRnNorm (γ := γ)).zero] at hlim0
    have hfn_lim := ((GammaLp.gammaDualPair (X := X) γ).continuous.tendsto f).comp hgn_lim
    rwa [show (⇑(GammaLp.gammaDualPair (X := X) γ) ∘ gn) = fn from
      funext fun n ↦ (GammaLp.gammaDualPair (X := X) γ).apply_symm_apply (fn n),
      (GammaLp.gammaDualPair (X := X) γ).apply_symm_apply Φ] at hfn_lim
end Theorem3_2

/-! ### Theorem 3.3: Fréchet smoothness and $\tau$-$\mathscr{F}$-SACP in dual spaces -/

section Theorem3_3

private lemma dualRnNorm_zero_dim (γ : (Fin 0 → ℝ) → ℝ) (hγ : IsRnNorm γ) :
    IsRnNorm (dualRnNorm γ) ∧ IsMonotoneNorm (dualRnNorm γ) := by
  have hval (y : Fin 0 → ℝ) : dualRnNorm γ y = 0 := by
    have hset : {r : ℝ | ∃ z : Fin 0 → ℝ, γ z ≤ 1 ∧ r = ∑ i : Fin 0, y i * z i} = {0} := by
      ext r; simp only [mem_ofPred_eq, mem_singleton_iff, Finset.univ_eq_empty, Finset.sum_empty]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hr ↦ ⟨0, by rw [hγ.zero]; exact zero_le_one, hr⟩⟩
    rw [dualRnNorm, hset, csSup_singleton]
  exact ⟨⟨fun u ↦ by simp [hval, Subsingleton.elim u 0], fun _ _ ↦ by simp [hval],
    fun _ _ ↦ by simp [hval]⟩, fun _ _ _ ↦ by simp [hval]⟩
private lemma completeSpace_gammaLp {N : ℕ} [NeZero N] (γ : (Fin N → ℝ) → ℝ)
    [IsMonotoneRnNorm γ] (X : Type*) [NormedAddCommGroup X] [CompleteSpace X] :
    CompleteSpace (GammaLp N γ X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_coord (i : Fin N) : CauchySeq (fun n ↦ (u n).toFun i) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨C, hC0, hC⟩ := IsMonotoneRnNorm.exists_coord_bound (γ := γ)
    obtain ⟨M, hM⟩ := hu (ε / C) (div_pos hε hC0); refine ⟨M, fun m hm n hn ↦ ?_⟩
    simp only [dist_eq_norm] at hM ⊢; have h1 := hC (fun j ↦ ‖(u m - u n).toFun j‖) i
    rw [abs_norm, ← GammaLp.norm_def (x := u m - u n)] at h1
    have h2 : C * ‖u m - u n‖ < ε :=
      (mul_lt_mul_of_pos_left (hM m hm n hn) hC0).trans_eq (mul_div_cancel₀ _ hC0.ne')
    exact h1.trans_lt h2
  choose x hx using fun i ↦ cauchySeq_tendsto_of_complete (hu_coord i); refine ⟨⟨x⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [GammaLp.norm_def, GammaLp.sub_toFun]
  have hvec : Tendsto (fun n ↦ (fun i : Fin N ↦ ‖(u n).toFun i - x i‖)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (hx i))
  have hcomp_lim : Tendsto (fun n ↦ γ (fun i : Fin N ↦ ‖(u n).toFun i - x i‖)) atTop (𝓝 (γ 0)) :=
    ((IsMonotoneRnNorm.isRnNorm (γ := γ)).continuous.tendsto 0).comp hvec
  rwa [(IsMonotoneRnNorm.isRnNorm (γ := γ)).zero] at hcomp_lim
private lemma exists_mem_dist_lt_of_infDist_lt {α : Type*} [PseudoMetricSpace α]
    {s : Set α} (hs : s.Nonempty) {x : α} {r : ℝ} (hr : infDist x s < r) :
    ∃ y ∈ s, dist x y < r := by
  have : Nonempty s := hs.to_subtype; rw [Metric.infDist_eq_iInf] at hr
  obtain ⟨⟨y, hy⟩, hlt⟩ := exists_lt_of_ciInf_lt hr; exact ⟨y, hy, hlt⟩
private lemma infDist_image_eq {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} (hs : s.Nonempty) (f : α → β) (x : α) (y : β)
    (hdist : ∀ a ∈ s, dist y (f a) = dist x a) : infDist y (f '' s) = infDist x s := by
  rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
  have : Nonempty s := hs.to_subtype; have : Nonempty (f '' s) := (hs.image f).to_subtype
  have hb1 : BddBelow (Set.range fun z : f '' s ↦ dist y z) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
  have hb2 : BddBelow (Set.range fun z : s ↦ dist x z) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun ⟨a, ha⟩ ↦ (ciInf_le hb1 ⟨f a, ⟨a, ha, rfl⟩⟩).trans_eq (hdist a ha)
  · refine le_ciInf fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ (ciInf_le hb2 ⟨a, ha⟩).trans_eq (hdist a ha).symm
private lemma isClosed_wstar_of_homeomorph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Set (StrongDual ℝ X)} (hV : IsClosed (StrongDual.toWeakDual '' V))
    (φ : StrongDual ℝ X → StrongDual ℝ X) (T : WeakDual ℝ X ≃ₜ WeakDual ℝ X)
    (hcomm : ∀ f : StrongDual ℝ X, StrongDual.toWeakDual (φ f) = T (StrongDual.toWeakDual f)) :
    IsClosed (StrongDual.toWeakDual '' (φ '' V)) := by
  have himg : StrongDual.toWeakDual '' (φ '' V) = T '' (StrongDual.toWeakDual '' V) := by
    ext w; simp only [mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨f, hfV, rfl⟩, rfl⟩; exact ⟨StrongDual.toWeakDual f, ⟨f, hfV, rfl⟩, (hcomm f).symm⟩
    · rintro ⟨_, ⟨f, hfV, rfl⟩, rfl⟩; exact ⟨φ f, ⟨f, hfV, rfl⟩, hcomm f⟩
  rw [himg]; exact T.isClosed_image.mpr hV
private lemma isClosed_of_toWeakDual_image {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Set (StrongDual ℝ X)} (hV : IsClosed (StrongDual.toWeakDual '' V)) : IsClosed V :=
  (show V = StrongDual.toWeakDual ⁻¹' (StrongDual.toWeakDual '' V) by ext f; simp) ▸
    hV.preimage NormedSpace.Dual.toWeakDual_continuous

private lemma surjective_inclusionInDoubleDual_gammaLp {N : ℕ} [NeZero N]
    (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (GammaLp N γ X)) := by
  intro Ψ; let eDual := GammaLp.gammaDualPair (X := X) γ
  choose x hx using fun i : Fin N ↦ hrefl (Ψ.comp (eDual.toLinearIsometry.toContinuousLinearMap.comp
    (GammaLp.singleCoord (X := StrongDual ℝ X) (dualRnNorm γ) i)))
  refine ⟨⟨x⟩, ?_⟩; ext Φ; let f : GammaLp N (dualRnNorm γ) (StrongDual ℝ X) := eDual.symm Φ
  rw [← eDual.apply_symm_apply Φ]
  have hf_sum : ∑ i : Fin N, GammaLp.singleCoord (dualRnNorm γ) i (f.toFun i) = f := by
    simpa [GammaLp.coordProj] using GammaLp.sum_singleCoord_coordProj (dualRnNorm γ) f
  change (NormedSpace.inclusionInDoubleDual ℝ (GammaLp N γ X) ⟨x⟩) (eDual f) = Ψ (eDual f)
  conv_rhs => rw [← hf_sum]; simp only [map_sum]
  have hterm (i : Fin N) :
      Ψ (eDual (GammaLp.singleCoord (dualRnNorm γ) i (f.toFun i))) = f.toFun i (x i) :=
    (DFunLike.congr_fun (hx i) (f.toFun i)).symm
  simp_rw [hterm]; change (eDual f) ⟨x⟩ = ∑ i : Fin N, f.toFun i (x i)
  have hx_sum : (⟨x⟩ : GammaLp N γ X) = ∑ i : Fin N, GammaLp.singleCoord γ i (x i) := by
    simpa [GammaLp.coordProj] using (GammaLp.sum_singleCoord_coordProj γ ⟨x⟩).symm
  rw [hx_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [eDual, GammaLp.gammaDualPair_apply, GammaLp.singleCoord, Pi.single_apply,
    apply_ite (f.toFun _)]

private lemma isApproxTauCompact_and_isChebyshev_of_isFrechetSmooth
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hsm : IsFrechetSmooth X) (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {V : Set (StrongDual ℝ X)} (hV_wstar : IsClosed (StrongDual.toWeakDual '' V))
    (hV_conv : Convex ℝ V) (hV_ne : V.Nonempty) :
    IsApproxTauCompact .norm V ∧ NormedSpace.IsChebyshev V := by
  suffices hseq_conv : ∀ (f₀ : StrongDual ℝ X) (fn : ℕ → StrongDual ℝ X),
      (∀ n, fn n ∈ V) → Tendsto (fun n ↦ ‖f₀ - fn n‖) atTop (𝓝 (infDist f₀ V)) →
      ∃ g ∈ V, Tendsto fn atTop (𝓝 g) ∧ dist f₀ g = infDist f₀ V by
    refine ⟨fun f₀ fn hfnV hlim ↦ ?_, fun f₀ ↦ ?_⟩
    · obtain ⟨g, hgV, hg_lim, _⟩ := hseq_conv f₀ fn hfnV hlim
      exact ⟨g, hgV, id, strictMono_id, hg_lim⟩
    · choose fn hfnV hfn_lt using fun n : ℕ ↦ exists_mem_dist_lt_of_infDist_lt hV_ne
        (lt_add_of_pos_right (infDist f₀ V) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      have hlim_hi :
          Tendsto (fun n : ℕ ↦ infDist f₀ V + 1 / ((n : ℝ) + 1)) atTop (𝓝 (infDist f₀ V)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hlim : Tendsto (fun n ↦ ‖f₀ - fn n‖) atTop (𝓝 (infDist f₀ V)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_hi
          (fun n ↦ by rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (hfnV n))
          (fun n ↦ by rw [← dist_eq_norm]; exact (hfn_lt n).le)
      obtain ⟨g, hgV, _, hg_dist⟩ := hseq_conv f₀ fn hfnV hlim
      refine ⟨g, ⟨hgV, hg_dist⟩, fun g' hg' ↦ ?_⟩
      have halt_lim : Tendsto (fun n : ℕ ↦ ‖f₀ - if Even n then g else g'‖) atTop
          (𝓝 (infDist f₀ V)) := by
        rw [show (fun n : ℕ ↦ ‖f₀ - if Even n then g else g'‖) = fun _ ↦ infDist f₀ V from
          funext fun n ↦ by split_ifs <;> simp [← dist_eq_norm, hg_dist, hg'.2]]
        exact tendsto_const_nhds
      obtain ⟨_, _, halt_g₀, _⟩ := hseq_conv f₀ (fun n : ℕ ↦ if Even n then g else g')
        (fun n ↦ by split_ifs; exacts [hgV, hg'.1]) halt_lim
      exact (eq_of_alternating_tendsto halt_g₀).symm
  intro f₀ fn hfnV hlim; let V₀ : Set (StrongDual ℝ X) := (fun f ↦ f - f₀) '' V
  have hV₀_ne : V₀.Nonempty := hV_ne.image _
  have hV₀_conv : Convex ℝ V₀ := by
    simpa [V₀, sub_eq_add_neg, add_comm] using hV_conv.translate (-f₀)
  have hV₀_wstar : IsClosed (StrongDual.toWeakDual '' V₀) := isClosed_wstar_of_homeomorph hV_wstar _
    (Homeomorph.subRight (StrongDual.toWeakDual f₀)) fun _ ↦ rfl
  have hd_eq : infDist (0 : StrongDual ℝ X) V₀ = infDist f₀ V :=
    infDist_image_eq hV_ne (fun f ↦ f - f₀) f₀ 0 fun f _ ↦ by simp [dist_eq_norm]
  let gn : ℕ → StrongDual ℝ X := fun n ↦ fn n - f₀
  have hgn_lim : Tendsto (fun n ↦ ‖gn n‖) atTop (𝓝 (infDist (0 : StrongDual ℝ X) V₀)) := by
    rw [hd_eq]; exact hlim.congr fun n ↦ by simp [gn, norm_sub_rev]
  suffices h0 : ∃ g₀ ∈ V₀, Tendsto gn atTop (𝓝 g₀) ∧ ‖g₀‖ = infDist (0 : StrongDual ℝ X) V₀ by
    obtain ⟨_, ⟨g, hgV, rfl⟩, hg_lim, hg_norm⟩ := h0; refine ⟨g, hgV, ?_, ?_⟩
    · simpa [gn, sub_add_cancel] using hg_lim.add (tendsto_const_nhds (x := f₀))
    · rw [dist_eq_norm, norm_sub_rev, ← hd_eq, hg_norm]
  let d : ℝ := infDist (0 : StrongDual ℝ X) V₀
  rcases eq_or_lt_of_le (infDist_nonneg (x := (0 : StrongDual ℝ X)) (s := V₀)) with hd0 | hd_pos
  · have hgn_zero : Tendsto gn atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [← hd0] using hgn_lim)
    exact ⟨0, (isClosed_of_toWeakDual_image hV₀_wstar).mem_of_tendsto hgn_zero
      (.of_forall fun n ↦ ⟨fn n, hfnV n, rfl⟩), hgn_zero, by simp [← hd0]⟩
  · have hd_pos' : 0 < d := hd_pos; let V₁ : Set (StrongDual ℝ X) := (fun f ↦ d⁻¹ • f) '' V₀
    have hV₁_ne : V₁.Nonempty := hV₀_ne.image _; have hV₁_conv : Convex ℝ V₁ := hV₀_conv.smul d⁻¹
    have hV₁_wstar : IsClosed (StrongDual.toWeakDual '' V₁) :=
      isClosed_wstar_of_homeomorph hV₀_wstar _
        (Homeomorph.smulOfNeZero d⁻¹ (inv_ne_zero hd_pos'.ne')) fun _ ↦ rfl
    have hV₁_closed : IsClosed V₁ := isClosed_of_toWeakDual_image hV₁_wstar
    have hd₁ : infDist (0 : StrongDual ℝ X) V₁ = 1 := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨g, hgV₀, hflt⟩ := exists_mem_dist_lt_of_infDist_lt hV₀_ne
          (show infDist (0 : StrongDual ℝ X) V₀ < d + d * ε by linarith [mul_pos hd_pos' hε])
        rw [dist_zero_left] at hflt
        refine (infDist_le_dist_of_mem (show d⁻¹ • g ∈ V₁ from ⟨g, hgV₀, rfl⟩)).trans ?_
        rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos'.le),
          inv_mul_le_iff₀ hd_pos']; linarith
      · rw [le_infDist hV₁_ne]; dsimp only [V₁]; rintro _ ⟨f, hfV₀, rfl⟩
        rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos'.le),
          le_inv_mul_iff₀ hd_pos', mul_one]
        have hle := infDist_le_dist_of_mem (x := (0 : StrongDual ℝ X)) hfV₀
        rwa [dist_zero_left] at hle
    have hdisj : Disjoint (Metric.ball (0 : StrongDual ℝ X) 1) V₁ := by
      rw [Set.disjoint_left]; intro f hfB hfV₁; have hfr : ‖f‖ < 1 := mem_ball_zero_iff.mp hfB
      have hle := infDist_le_dist_of_mem (x := (0 : StrongDual ℝ X)) hfV₁
      rw [dist_zero_left, hd₁] at hle; linarith
    obtain ⟨Φ, u, hBu, huV⟩ := geometric_hahn_banach_open
      (convex_ball (0 : StrongDual ℝ X) 1) Metric.isOpen_ball hV₁_conv hdisj
    obtain ⟨x₀, hx₀⟩ := hrefl Φ
    have hu_pos : 0 < u := by simpa using hBu 0 (mem_ball_zero_iff.mpr (by simp))
    have hx₀_le : ‖x₀‖ ≤ u := by
      refine NormedSpace.norm_le_dual_bound ℝ x₀ hu_pos.le fun g ↦ ?_
      rcases eq_or_ne g 0 with rfl | hg; · simp
      · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ := min (1 / 2 : ℝ) (ε / (2 * (u * ‖g‖ + 1)))
        have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
        have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let c := (1 - δ) * ‖g‖⁻¹; have hc_pos : 0 < c := mul_pos (by linarith) (inv_pos.mpr hg_pos)
        have hmem : c • g ∈ Metric.ball (0 : StrongDual ℝ X) 1 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
          dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ hg_pos.ne', mul_one]; linarith
        have hmem' : (-c) • g ∈ Metric.ball (0 : StrongDual ℝ X) 1 := by
          rw [neg_smul, mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hmem
        have h1 : (c • g) x₀ < u := by have := hBu (c • g) hmem; rwa [← hx₀] at this
        have h2 : ((-c) • g) x₀ < u := by have := hBu ((-c) • g) hmem'; rwa [← hx₀] at this
        simp only [smul_apply, neg_smul, neg_apply, smul_eq_mul] at h1 h2
        have habs : c * |g x₀| ≤ u := by
          rw [← abs_of_pos hc_pos, ← abs_mul]; exact abs_le.mpr ⟨by linarith, h1.le⟩
        dsimp [c] at habs; rw [mul_comm (1 - δ), mul_assoc, inv_mul_le_iff₀ hg_pos] at habs
        have hδug : δ * (u * ‖g‖) ≤ ε / 2 := by
          have h1' : δ * (u * ‖g‖ + 1) ≤ ε / 2 :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
          nlinarith
        have hδ_le : δ ≤ 1 / 2 := min_le_left _ _; rw [Real.norm_eq_abs]; nlinarith [norm_nonneg g]
    obtain ⟨f₁, hf₁V₁⟩ := hV₁_ne
    have hf₁_x₀ : u ≤ f₁ x₀ := by have := huV f₁ hf₁V₁; rwa [← hx₀] at this
    have hx₀_ne : x₀ ≠ 0 := by rintro rfl; simp at hf₁_x₀; linarith
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne; let x : X := ‖x₀‖⁻¹ • x₀
    have hx_norm : ‖x‖ = 1 := by
      dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le),
        inv_mul_cancel₀ hx₀_pos.ne']
    have hfx_ge (f : StrongDual ℝ X) (hfV₁ : f ∈ V₁) : 1 ≤ f x := by
      dsimp [x]; rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ hx₀_pos, mul_one]
      exact hx₀_le.trans (by have := huV f hfV₁; rwa [← hx₀] at this)
    let hn : ℕ → StrongDual ℝ X := fun n ↦ d⁻¹ • gn n
    have hhnV₁ (n : ℕ) : hn n ∈ V₁ := ⟨gn n, ⟨fn n, hfnV n, rfl⟩, rfl⟩
    have hhn_lim : Tendsto (fun n ↦ ‖hn n‖) atTop (𝓝 1) := by
      have heq (n : ℕ) : d⁻¹ * ‖gn n‖ = ‖hn n‖ := by
        dsimp [hn]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos'.le)]
      have hmul := (hgn_lim.const_mul d⁻¹).congr heq; rwa [inv_mul_cancel₀ hd_pos'.ne'] at hmul
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hhn_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    let hn' : ℕ → StrongDual ℝ X := fun k ↦ ‖hn (k + N)‖⁻¹ • hn (k + N)
    have hpos (k : ℕ) : 0 < ‖hn (k + N)‖ :=
      lt_trans (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)) (hN (k + N) (Nat.le_add_left N k))
    have hhn'_norm (k : ℕ) : ‖hn' k‖ = 1 := by
      dsimp [hn']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le),
        inv_mul_cancel₀ (hpos k).ne']
    have hhn'_x : Tendsto (fun k ↦ hn' k x) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k ↦ ‖hn (k + N)‖⁻¹) atTop (𝓝 1) := by
        simpa using (hhn_lim.comp (tendsto_add_atTop_nat N)).inv₀ one_ne_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinv tendsto_const_nhds
        (fun k ↦ ?_) (fun k ↦ ?_)
      · dsimp [hn']; rw [smul_apply, smul_eq_mul]
        simpa using
          mul_le_mul_of_nonneg_left (hfx_ge _ (hhnV₁ (k + N))) (inv_nonneg.mpr (hpos k).le)
      · exact (le_abs_self _).trans
          (((hn' k).le_opNorm x).trans (by rw [hhn'_norm k, hx_norm, mul_one]))
    obtain ⟨g₁, _, _, hhn'_conv⟩ :=
      IsFrechetSmooth.tendsto_dual_of_tendsto_apply_one hsm hx_norm hhn'_norm hhn'_x
    have hhn_shift : Tendsto (fun k ↦ hn (k + N)) atTop (𝓝 g₁) := by
      have hprod : Tendsto (fun k ↦ ‖hn (k + N)‖ • hn' k) atTop (𝓝 ((1 : ℝ) • g₁)) :=
        (hhn_lim.comp (tendsto_add_atTop_nat N)).smul hhn'_conv
      have heq : (fun k ↦ ‖hn (k + N)‖ • hn' k) = fun k ↦ hn (k + N) := by
        ext k; dsimp [hn']; rw [smul_smul, mul_inv_cancel₀ (hpos k).ne', one_smul]
      rwa [heq, one_smul] at hprod
    have hhn_conv : Tendsto hn atTop (𝓝 g₁) := (tendsto_add_atTop_iff_nat N).mp hhn_shift
    refine ⟨d • g₁, ?_, ?_, ?_⟩
    · obtain ⟨g₀, hg₀V₀, rfl⟩ := hV₁_closed.mem_of_tendsto hhn_conv (.of_forall hhnV₁)
      rwa [smul_smul, mul_inv_cancel₀ hd_pos'.ne', one_smul]
    · have hprod : Tendsto (fun n ↦ d • hn n) atTop (𝓝 (d • g₁)) := tendsto_const_nhds.smul hhn_conv
      have heq : (fun n ↦ d • hn n) = gn := by
        ext n; dsimp [hn]; rw [smul_smul, mul_inv_cancel₀ hd_pos'.ne', one_smul]
      rwa [heq] at hprod
    · have hg₁_norm : ‖g₁‖ = 1 := tendsto_nhds_unique (Filter.Tendsto.norm hhn_conv) hhn_lim
      rw [norm_smul, Real.norm_of_nonneg hd_pos'.le, hg₁_norm, mul_one]

private def singletonFin1Equiv {α : Type*} (a : α) : Fin 1 ≃ ({a} : Set α) where
  toFun _ := ⟨a, rfl⟩; invFun _ := 0
  left_inv i := (Subsingleton.elim i 0).symm; right_inv := fun ⟨_, hb⟩ ↦ by subst hb; rfl

private lemma diagSet_approxTauCompact_and_chebyshev {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hsm : IsFrechetSmooth X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {V : Set (StrongDual ℝ X)} (hVw : IsClosed (StrongDual.toWeakDual '' V))
    (hVc : Convex ℝ V) (hVne : V.Nonempty) (N : ℕ) (γ : (Fin N → ℝ) → ℝ) [IsMonotoneRnNorm γ]
    [NeZero N] (hsm_γ : IsSmoothRnNorm γ) :
    IsApproxTauCompact .norm (GammaLp.diagSet N (dualRnNorm γ) V) ∧
      NormedSpace.IsChebyshev (GammaLp.diagSet N (dualRnNorm γ) V) := by
  have : CompleteSpace (GammaLp N γ X) := completeSpace_gammaLp γ X
  let eDual := GammaLp.gammaDualPair (X := X) γ; let D := GammaLp.diagSet N (dualRnNorm γ) V
  let W : Set (StrongDual ℝ (GammaLp N γ X)) := eDual '' D
  have hW_ne : W.Nonempty := by
    obtain ⟨v₀, hv₀V⟩ := hVne
    exact ⟨eDual (GammaLp.diagElem (dualRnNorm γ) v₀), ⟨_, ⟨v₀, hv₀V, rfl⟩, rfl⟩⟩
  have hW_conv : Convex ℝ W := by
    have hd_conv : Convex ℝ D := by
      rintro _ ⟨v₁, hv₁, hv₁_eq⟩ _ ⟨v₂, hv₂, hv₂_eq⟩ a b ha hb hab; subst hv₁_eq; subst hv₂_eq
      exact ⟨a • v₁ + b • v₂, hVc hv₁ hv₂ ha hb hab, GammaLp.ext fun _ ↦ by simp⟩
    exact hd_conv.linear_image eDual.toLinearEquiv.toLinearMap
  have hW_wstar : IsClosed (StrongDual.toWeakDual '' W) := by
    let proj : WeakDual ℝ (GammaLp N γ X) → (Fin N → WeakDual ℝ X) :=
      fun Φ i ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual Φ).comp (GammaLp.singleCoord γ i))
    have hproj_cont : Continuous proj :=
      continuous_pi fun i ↦ WeakDual.continuous_of_continuous_eval fun u ↦ by
        simpa [proj] using WeakDual.eval_continuous (GammaLp.singleCoord γ i u)
    let S_tgt : Set (Fin N → WeakDual ℝ X) :=
      {g | (∀ i : Fin N, g i ∈ StrongDual.toWeakDual '' V) ∧ ∀ i j : Fin N, g i = g j}
    have h1 : IsClosed {g : Fin N → WeakDual ℝ X | ∀ i, g i ∈ StrongDual.toWeakDual '' V} := by
      rw [show {g : Fin N → WeakDual ℝ X | ∀ i, g i ∈ StrongDual.toWeakDual '' V} =
            ⋂ i : Fin N, (fun g : Fin N → WeakDual ℝ X ↦ g i) ⁻¹' (StrongDual.toWeakDual '' V)
            from by ext g; simp]
      exact isClosed_iInter fun i ↦ hVw.preimage (continuous_apply i)
    have h2 : IsClosed {g : Fin N → WeakDual ℝ X | ∀ i j, g i = g j} := by
      rw [show {g : Fin N → WeakDual ℝ X | ∀ i j, g i = g j} =
            ⋂ (i : Fin N) (j : Fin N), {g : Fin N → WeakDual ℝ X | g i = g j} from by ext g; simp]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (continuous_apply i) (continuous_apply j)
    have hpre : StrongDual.toWeakDual '' W = proj ⁻¹' S_tgt := by
      ext Φ; simp only [W, D, proj, S_tgt, mem_image, mem_preimage, mem_ofPred_eq, GammaLp.diagSet]
      constructor
      · rintro ⟨_, ⟨_, ⟨v, hvV, rfl⟩, rfl⟩, hΦ⟩
        refine ⟨fun i ↦ ⟨v, hvV, DFunLike.ext _ _ fun u ↦ by
          rw [← hΦ]; simp [eDual, GammaLp.gammaDualPair_apply, GammaLp.singleCoord,
            Pi.single_apply, apply_ite v]⟩, fun i j ↦ DFunLike.ext _ _ fun u ↦ by
          rw [← hΦ]; simp [eDual, GammaLp.gammaDualPair_apply, GammaLp.singleCoord,
            Pi.single_apply, apply_ite v]⟩
      · rintro ⟨hmem, hconst⟩; obtain ⟨v₀, hv₀V, hv₀_eq⟩ := hmem 0
        let p₀ : GammaLp N (dualRnNorm γ) (StrongDual ℝ X) := GammaLp.diagElem (dualRnNorm γ) v₀
        refine ⟨eDual p₀, ⟨p₀, ⟨v₀, hv₀V, rfl⟩, rfl⟩, ?_⟩
        change eDual p₀ = WeakDual.toStrongDual Φ
        ext x; conv_rhs => rw [← GammaLp.sum_singleCoord_coordProj γ x]
        simp only [map_sum, eDual, p₀, GammaLp.gammaDualPair_apply, GammaLp.diagElem_toFun,
          GammaLp.coordProj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_eq : (WeakDual.toStrongDual Φ).comp (GammaLp.singleCoord γ i) = v₀ := by
          have hci := hconst i 0; rw [← hv₀_eq] at hci; exact hci
        exact (DFunLike.congr_fun hi_eq (x.toFun i)).symm
    rw [hpre]; exact (h1.inter h2).preimage hproj_cont
  obtain ⟨hW_comp, hW_cheb⟩ := isApproxTauCompact_and_isChebyshev_of_isFrechetSmooth
    (isFrechetSmooth_gammaLp hsm hsm_γ) (surjective_inclusionInDoubleDual_gammaLp γ X hrefl)
    hW_wstar hW_conv hW_ne
  have hD_ne : D.Nonempty := by
    obtain ⟨v₀, hv₀V⟩ := hVne; exact ⟨GammaLp.diagElem (dualRnNorm γ) v₀, v₀, hv₀V, rfl⟩
  have hinf_eq (z : GammaLp N (dualRnNorm γ) (StrongDual ℝ X)) :
      infDist z D = infDist (eDual z) W :=
    (infDist_image_eq hD_ne eDual z (eDual z) fun p _ ↦ eDual.isometry.dist_eq z p).symm
  refine ⟨fun z y hyD hlim ↦ ?_, fun z ↦ ?_⟩
  · have hlimW : Tendsto (fun n ↦ ‖eDual z - eDual (y n)‖) atTop (𝓝 (infDist (eDual z) W)) := by
      have hlim' : Tendsto (fun n ↦ ‖z - y n‖) atTop (𝓝 (infDist (eDual z) W)) := by
        simpa only [D, hinf_eq z] using hlim
      exact hlim'.congr fun n ↦ by rw [← eDual.norm_map (z - y n), map_sub]
    obtain ⟨_, ⟨p₀, hp₀D, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
      hW_comp (eDual z) (fun n ↦ eDual (y n)) (fun n ↦ ⟨y n, hyD n, rfl⟩) hlimW
    refine ⟨p₀, hp₀D, φ, hφ_mono, ?_⟩; rw [tendstoTau_norm_iff] at hφ_lim ⊢
    simpa [Function.comp_def] using (eDual.symm.continuous.tendsto (eDual p₀)).comp hφ_lim
  · obtain ⟨g, hg_mem, hp₀_uniq⟩ := hW_cheb (eDual z); obtain ⟨p₀, hp₀D, hp₀_eq⟩ := hg_mem.1
    have hp₀_dist' : dist (eDual z) (eDual p₀) = infDist (eDual z) W :=
      (congrArg (dist (eDual z)) hp₀_eq).trans hg_mem.2
    refine ⟨p₀, ?_, fun p hp ↦ ?_⟩
    · dsimp only; rw [NormedSpace.mem_metricProjSet_iff]
      simpa only [D, hinf_eq z, ← eDual.isometry.dist_eq] using ⟨hp₀D, hp₀_dist'⟩
    · refine eDual.injective ((hp₀_uniq (eDual p) ?_).trans hp₀_eq.symm)
      dsimp only; rw [NormedSpace.mem_metricProjSet_iff]
      simpa only [D, ← hinf_eq z, eDual.isometry.dist_eq] using ⟨⟨p, hp.1, rfl⟩, hp.2⟩

/-- Unconditional `(b) → (c)` of **Theorem 3.3** for any nonempty `V ⊆ X^*`. -/
theorem isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_dual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {V : Set (StrongDual ℝ X)} (hVne : V.Nonempty)
    (hsacp : HasTauFSACP .norm V (NonemptyFiniteSets (StrongDual ℝ X))
      (gammaFamily fun _ μ ↦ ∃ γ, IsMonotoneSmoothRnNorm γ ∧ μ = dualRnNorm γ))
    (hcent : ∀ (F : Set (StrongDual ℝ X)) (hF : IsBounded F) (N : ℕ)
      (γ : (Fin N → ℝ) → ℝ) (e : Fin N ≃ F), 0 < N → IsMonotoneSmoothRnNorm γ →
        ∃! v : StrongDual ℝ X, v ∈ restrictedCent V (gammaFn (dualRnNorm γ) e) hF) :
    IsApproxTauCompact .norm V ∧ NormedSpace.IsChebyshev V := by
  let γ₁ : (Fin 1 → ℝ) → ℝ := fun u ↦ |u 0|
  have hγ₁ : IsMonotoneSmoothRnNorm γ₁ := by
    refine ⟨⟨fun u ↦ ?_, fun _ _ ↦ by simp [γ₁, abs_mul], fun u v ↦ ?_⟩,
      fun _ _ hle ↦ by simpa [γ₁] using hle 0, fun u hu ↦ ?_⟩
    · simp only [γ₁, abs_eq_zero]
      exact ⟨fun h ↦ funext fun i ↦ (Subsingleton.elim i 0) ▸ h, fun h ↦ by simp [h]⟩
    · simp only [γ₁, Pi.add_apply]; exact abs_add_le _ _
    · have hu0 : u 0 ≠ 0 := by intro h0; simp [γ₁, h0] at hu
      let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      rcases lt_or_gt_of_ne hu0 with hneg | hpos
      · refine ⟨-p0, hasFDerivAt_iff_tendsto.mpr (tendsto_const_nhds.congr' ?_)⟩
        filter_upwards [(isOpen_Iio.preimage (continuous_apply 0)).mem_nhds hneg] with v hv
        simp only [γ₁, p0, ContinuousLinearMap.proj_apply, neg_apply, map_sub,
          abs_of_neg (hv : v 0 < 0), abs_of_neg hneg, sub_self, norm_zero, mul_zero]
      · refine ⟨p0, hasFDerivAt_iff_tendsto.mpr (tendsto_const_nhds.congr' ?_)⟩
        filter_upwards [(isOpen_Ioi.preimage (continuous_apply 0)).mem_nhds hpos] with v hv
        simp [γ₁, p0, abs_of_pos (hv : 0 < v 0), abs_of_pos hpos]
  have : IsMonotoneRnNorm γ₁ := ⟨hγ₁.1, hγ₁.2.1⟩; have hd1 : dualRnNorm γ₁ (fun _ ↦ 1) = 1 := by
    refine le_antisymm ?_ (by simpa using
      sum_le_dualRnNorm_of_le_one (γ := γ₁) (fun _ ↦ 1) (fun _ ↦ 1) (by simp [γ₁]))
    refine csSup_le ⟨0, ⟨0, by simp [γ₁], by simp⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; simpa [γ₁] using (le_abs_self (z 0)).trans hz
  let φ₁ (f₀ : StrongDual ℝ X) := gammaFn (dualRnNorm γ₁) (singletonFin1Equiv f₀)
  have hpt (f₀ : StrongDual ℝ X) : (∀ v, genRadius (φ₁ f₀) v isBounded_singleton = dist f₀ v) ∧
      restrictedRad V (φ₁ f₀) isBounded_singleton = infDist f₀ V := by
    have hgen (v : StrongDual ℝ X) : genRadius (φ₁ f₀) v isBounded_singleton = dist f₀ v := by
      dsimp only [φ₁]; rw [genRadius_def, gammaFn, dist_eq_norm, norm_sub_rev]
      have hfun : (fun i : Fin 1 ↦ (distProfile v isBounded_singleton)
          (singletonFin1Equiv f₀ i)) = ‖v - f₀‖ • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
        ext i; rw [Subsingleton.elim i 0]; simp [singletonFin1Equiv]
      rw [hfun, dualRnNorm_isRnNorm.smul, abs_norm, hd1, mul_one]
    refine ⟨hgen, ?_⟩; rw [restrictedRad_def, Metric.infDist_eq_iInf]
    have : Nonempty V := hVne.to_subtype
    rw [show ((fun v : StrongDual ℝ X ↦ genRadius (φ₁ f₀) v isBounded_singleton) '' V) =
        Set.range (fun v : V ↦ dist f₀ (v : StrongDual ℝ X)) from by ext r; simp [hgen], sInf_range]
  refine ⟨fun f₀ fn hfnV hlim ↦ ?_, fun f₀ ↦ ?_⟩
  · obtain ⟨hgen, hrad⟩ := hpt f₀
    refine hsacp {f₀} ⟨⟨f₀, rfl⟩, Set.finite_singleton f₀⟩ isBounded_singleton (φ₁ f₀)
      ⟨1, dualRnNorm γ₁, singletonFin1Equiv f₀, zero_lt_one,
        (singletonFin1Equiv f₀).surjective, ⟨γ₁, hγ₁, rfl⟩, rfl⟩ fn hfnV ?_
    rw [hrad]; exact hlim.congr fun n ↦ by rw [hgen, dist_eq_norm]
  · obtain ⟨hgen, hrad⟩ := hpt f₀
    obtain ⟨v₀, hv₀, hv₀_uniq⟩ := hcent {f₀} isBounded_singleton 1 γ₁
      (singletonFin1Equiv f₀) zero_lt_one hγ₁
    refine ⟨v₀, ?_, fun v hv ↦ hv₀_uniq v ?_⟩
    · dsimp only; rw [NormedSpace.mem_metricProjSet_iff, ← hgen, ← hrad]; exact hv₀
    · dsimp only; rw [mem_restrictedCent_iff, hgen, hrad]; exact hv

/-- Unconditional `(c) → (a)` of **Theorem 3.3** (without reflexivity). -/
theorem isFrechetSmooth_of_wstar_chebyshev {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (h3 : ∀ V : Set (StrongDual ℝ X),
      IsClosed (StrongDual.toWeakDual '' V) → Convex ℝ V → V.Nonempty →
        IsApproxTauCompact .norm V ∧ NormedSpace.IsChebyshev V) : IsFrechetSmooth X := by
  refine isFrechetSmooth_of_smulian fun x hx ↦ ?_
  let V : Set (StrongDual ℝ X) := {f : StrongDual ℝ X | f x = 1}
  have hV_conv : Convex ℝ V := fun f hf g hg a b _ _ hab ↦ by
    change (a • f + b • g) x = 1; simp only [add_apply, smul_apply, smul_eq_mul]
    rw [show f x = 1 from hf, show g x = 1 from hg]; linarith
  have hV_wstar : IsClosed (StrongDual.toWeakDual '' V) := by
    have himg : StrongDual.toWeakDual '' V = (fun w : WeakDual ℝ X ↦ w x) ⁻¹' {1} := by
      ext w; simp only [V, mem_image, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨by rintro ⟨f, hfx, rfl⟩; exact hfx, fun hwx ↦ ⟨WeakDual.toStrongDual w, hwx, rfl⟩⟩
    rw [himg]; exact isClosed_singleton.preimage (WeakDual.eval_continuous x)
  obtain ⟨f₀, hf₀_norm, hf₀_x⟩ := exists_dual_vector ℝ x (by rw [hx]; exact one_ne_zero)
  have hf₀_mem : f₀ ∈ V := by change f₀ x = 1; rwa [hx] at hf₀_x
  have hV_ne : V.Nonempty := ⟨f₀, hf₀_mem⟩; have hinf : infDist (0 : StrongDual ℝ X) V = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := infDist_le_dist_of_mem (x := (0 : StrongDual ℝ X)) hf₀_mem
      rwa [dist_zero_left, hf₀_norm] at hle
    · rw [le_infDist hV_ne]; intro f hfV; rw [dist_zero_left]
      have h1 : (1 : ℝ) ≤ ‖f‖ * ‖x‖ :=
        (show (1 : ℝ) = f x from hfV.symm) ▸ (le_abs_self (f x)).trans (f.le_opNorm x)
      rwa [hx, mul_one] at h1
  obtain ⟨hV_comp, hV_cheb⟩ := h3 V hV_wstar hV_conv hV_ne
  let f : StrongDual ℝ X := NormedSpace.chebyshevProj hV_cheb 0
  have hfV : f ∈ V := NormedSpace.chebyshevProj_mem hV_cheb 0; have hf_norm : ‖f‖ = 1 := by
    have hd := NormedSpace.dist_chebyshevProj_eq_infDist hV_cheb 0; rwa [dist_zero_left, hinf] at hd
  refine ⟨f, hf_norm, hfV, fun fn hfn_norm hfn_x ↦ ?_⟩; obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hfn_x.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let gn : ℕ → StrongDual ℝ X := fun k ↦ (fn (k + N) x)⁻¹ • fn (k + N)
  have hpos (k : ℕ) : 0 < fn (k + N) x :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hN (k + N) (Nat.le_add_left N k))
  have hgnV (k : ℕ) : gn k ∈ V := by
    change gn k x = 1; dsimp [gn]; simp [inv_mul_cancel₀ (hpos k).ne']
  have hgn_norm (k : ℕ) : ‖gn k‖ = (fn (k + N) x)⁻¹ := by
    dsimp [gn]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le), hfn_norm, mul_one]
  have hgn_lim : Tendsto (fun k ↦ ‖(0 : StrongDual ℝ X) - gn k‖) atTop
      (𝓝 (infDist (0 : StrongDual ℝ X) V)) := by
    rw [hinf]; have hinv : Tendsto (fun k ↦ (fn (k + N) x)⁻¹) atTop (𝓝 1) := by
      simpa using (hfn_x.comp (tendsto_add_atTop_nat N)).inv₀ one_ne_zero
    exact hinv.congr fun k ↦ by rw [zero_sub, norm_neg, hgn_norm]
  have hgn_conv : Tendsto gn atTop (𝓝 f) := by
    refine tendsto_of_subseq_conv fun φ hφ_mono ↦ ?_
    have hsub_lim : Tendsto (fun k ↦ ‖(0 : StrongDual ℝ X) - gn (φ k)‖) atTop
        (𝓝 (infDist (0 : StrongDual ℝ X) V)) := hgn_lim.comp hφ_mono.tendsto_atTop
    obtain ⟨g, hgV, ψ, hψ_mono, hψ_lim⟩ :=
      hV_comp 0 (fun k ↦ gn (φ k)) (fun k ↦ hgnV (φ k)) hsub_lim
    rw [tendstoTau_norm_iff] at hψ_lim
    have hg_dist : dist (0 : StrongDual ℝ X) g = infDist (0 : StrongDual ℝ X) V := by
      rw [dist_eq_norm]; exact tendsto_nhds_unique ((tendsto_const_nhds.sub hψ_lim).norm)
        (hsub_lim.comp hψ_mono.tendsto_atTop)
    have hgf : g = f := (hV_cheb 0).unique ⟨hgV, hg_dist⟩
      (NormedSpace.chebyshevProj_mem_metricProjSet hV_cheb 0)
    subst hgf; exact ⟨ψ, hψ_mono, hψ_lim⟩
  have hshift : Tendsto (fun k ↦ fn (k + N)) atTop (𝓝 f) := by
    have hprod : Tendsto (fun k ↦ fn (k + N) x • gn k) atTop (𝓝 ((1 : ℝ) • f)) :=
      (hfn_x.comp (tendsto_add_atTop_nat N)).smul hgn_conv
    have heq : (fun k ↦ fn (k + N) x • gn k) = fun k ↦ fn (k + N) := by
      ext k; dsimp [gn]; rw [smul_smul, mul_inv_cancel₀ (hpos k).ne', one_smul]
    rwa [heq, one_smul] at hprod
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- Unconditional `(b) → (a)` of **Theorem 3.3** (without reflexivity). -/
theorem isFrechetSmooth_of_hasTauFSACP_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h2 : ∀ V : Set (StrongDual ℝ X), IsClosed (StrongDual.toWeakDual '' V) → Convex ℝ V →
      V.Nonempty → HasTauFSACP .norm V (NonemptyFiniteSets (StrongDual ℝ X))
        (gammaFamily fun _ μ ↦ ∃ γ, IsMonotoneSmoothRnNorm γ ∧ μ = dualRnNorm γ) ∧
      ∀ (F : Set (StrongDual ℝ X)) (hF : IsBounded F) (N : ℕ) (γ : (Fin N → ℝ) → ℝ)
        (e : Fin N ≃ F), 0 < N → IsMonotoneSmoothRnNorm γ →
          ∃! v : StrongDual ℝ X, v ∈ restrictedCent V (gammaFn (dualRnNorm γ) e) hF) :
    IsFrechetSmooth X :=
  isFrechetSmooth_of_wstar_chebyshev fun V hVw hVc hVne ↦
    let ⟨hsacp, hcent⟩ := h2 V hVw hVc hVne
    isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_dual hVne hsacp hcent

/-- **Theorem 3.3**: For a reflexive real Banach space $X$, Fréchet smoothness of $X$,
norm-$\mathscr{G}$-SACP with singleton $\gamma^\circ$-centers on weak-$*$ closed convex
$V \subseteq X^*$ ($\gamma \in \mathscr{F}_{msn}$), and approximative norm-compactness plus
the Chebyshev property for nonempty weak-$*$ closed convex $V \subseteq X^*$ are equivalent. -/
theorem isFrechetSmooth_tfae (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    List.TFAE
      [ IsFrechetSmooth X,
        ∀ V : Set (StrongDual ℝ X),
          IsClosed (StrongDual.toWeakDual '' V) → Convex ℝ V → V.Nonempty →
            HasTauFSACP .norm V (NonemptyFiniteSets (StrongDual ℝ X))
              (gammaFamily fun _ μ ↦ ∃ γ, IsMonotoneSmoothRnNorm γ ∧ μ = dualRnNorm γ) ∧
            ∀ (F : Set (StrongDual ℝ X)) (hF : IsBounded F) (N : ℕ)
              (γ : (Fin N → ℝ) → ℝ) (e : Fin N ≃ F), 0 < N → IsMonotoneSmoothRnNorm γ →
                ∃! v : StrongDual ℝ X, v ∈ restrictedCent V (gammaFn (dualRnNorm γ) e) hF,
        ∀ V : Set (StrongDual ℝ X),
          IsClosed (StrongDual.toWeakDual '' V) → Convex ℝ V → V.Nonempty →
            IsApproxTauCompact .norm V ∧ NormedSpace.IsChebyshev V ] := by
  let 𝒢 : ∀ N : ℕ, ((Fin N → ℝ) → ℝ) → Prop :=
    fun _ μ ↦ ∃ γ, IsMonotoneSmoothRnNorm γ ∧ μ = dualRnNorm γ
  have h𝒢 : ∀ N μ, 𝒢 N μ → IsRnNorm μ ∧ IsMonotoneNorm μ := by
    rintro N _ ⟨γ, hγ, rfl⟩; rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact dualRnNorm_zero_dim γ hγ.1
    · have : NeZero N := ⟨Nat.ne_of_gt hN⟩; have : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩
      exact ⟨dualRnNorm_isRnNorm, dualRnNorm_isMonotoneNorm⟩
  tfae_have 1 → 3 := fun hsm V hVw hVc hVne ↦
    isApproxTauCompact_and_isChebyshev_of_isFrechetSmooth hsm hrefl hVw hVc hVne
  tfae_have 1 → 2 := fun hsm V hVw hVc hVne ↦ by
    have hT2 := hasTauFSACP_gammaFamily_iff (X := StrongDual ℝ X) (V := V) .norm 𝒢 h𝒢
    refine ⟨hT2.1.mpr ?_, ?_⟩
    · rintro N μ _ hN ⟨γ, hγ, rfl⟩
      have : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩; have : NeZero N := ⟨Nat.ne_of_gt hN⟩
      exact (diagSet_approxTauCompact_and_chebyshev hsm hrefl hVw hVc hVne N γ hγ.2.2).1
    · intro F hF N γ e hN hγ
      have : IsMonotoneRnNorm γ := ⟨hγ.1, hγ.2.1⟩; have : NeZero N := ⟨Nat.ne_of_gt hN⟩
      exact (hT2.2 F hF N (dualRnNorm γ) e hN ⟨γ, hγ, rfl⟩).mpr
        ((diagSet_approxTauCompact_and_chebyshev hsm hrefl hVw hVc hVne N γ hγ.2.2).2 _)
  tfae_have 2 → 3 := fun h2 V hVw hVc hVne ↦ let ⟨hsacp, hcent⟩ := h2 V hVw hVc hVne
    isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_dual hVne hsacp hcent
  tfae_have 3 → 1 := isFrechetSmooth_of_wstar_chebyshev; tfae_finish
end Theorem3_3
end Papers.arxiv_2501_03347
