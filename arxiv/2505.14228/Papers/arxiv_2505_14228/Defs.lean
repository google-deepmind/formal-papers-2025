module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TuringRH

/-!
# Core Definitions for Exponential Sums over Zeta-Zero Ordinates

This module defines the exponential sums, main integral and closed-form main terms, the Lindelöf
Hypothesis $\mathrm{LH}(\gamma)$ for zeta-zero ordinates, the shifted zeta-zero sum
$\mathcal{I}(x, y, \tau)$ and its stationary-phase prime-power main term and error scale, and
Delsarte's secondary Dirichlet series $G(s)$ with its meromorphic continuation to
$\mathrm{Re} s > 0$ (`arXiv:2505.14228v1`, Sections 1–6).

## Main declarations

* `Papers.arxiv_2505_14228.zetaZeroOrdExpSum`,
  `Papers.arxiv_2505_14228.zetaZeroOrdDyadicSum`,
  `Papers.arxiv_2505_14228.shiftedZetaZeroSum`:
  exponential sums $\sum_{0 < \gamma < x} \gamma^{-i\tau}$,
  $\sum_{x \le \gamma < y} \gamma^{-i\tau}$, and
  $\mathcal{I}(x, y, \tau) = \sum_{x \le \gamma < y} (i(1/2 - \rho))^{-i\tau}$ counted with
  multiplicity, together with the conditional bridge
  `Papers.arxiv_2505_14228.shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh`.
* `Papers.arxiv_2505_14228.zetaZeroOrdMainIntegral`,
  `Papers.arxiv_2505_14228.zetaZeroOrdIntervalIntegral`,
  `Papers.arxiv_2505_14228.zetaZeroOrdMainTerm`,
  `Papers.arxiv_2505_14228.zetaZeroOrdError`,
  `Papers.arxiv_2505_14228.ZetaZeroOrdinateLindelofHypothesis`:
  the main integrals, closed-form antiderivative, error term $\mathcal{E}(x, \tau)$, and the
  Lindelöf Hypothesis $\mathrm{LH}(\gamma)$, with exact calculus evaluation
  `Papers.arxiv_2505_14228.zetaZeroOrdMainIntegral_eq_sub_at_two` and uniform $O(1)$ comparison
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdMainIntegral_sub_mainTerm_le`.
* `Papers.arxiv_2505_14228.stdExp`,
  `Papers.arxiv_2505_14228.stationaryPhaseError`,
  `Papers.arxiv_2505_14228.shiftedZetaZeroPrimeMainTerm`,
  `Papers.arxiv_2505_14228.shiftedZetaZeroErrorBound`:
  the additive character $\mathrm{e}(t) = e^{2\pi i t}$, the stationary-phase remainder scale $E$,
  and the main term and error bound $\mathcal{F}$ of the contour-integration asymptotic.
* `Papers.arxiv_2505_14228.rvmRemainder`,
  `Papers.arxiv_2505_14228.secondaryZetaSeries`,
  `Papers.arxiv_2505_14228.secondaryZeta`,
  `Papers.arxiv_2505_14228.secondaryZetaCutoffSum`,
  `Papers.arxiv_2505_14228.secondaryZetaCutoffRem`:
  the Riemann–von Mangoldt remainder $S(u) + f(u)$, Delsarte's Dirichlet series
  $\sum_{\gamma > 0} \gamma^{-s}$, its meromorphic continuation $G(s)$ on $\mathrm{Re} s > 0$,
  and the truncated Stieltjes decomposition $\sum_{0 < \gamma < X} \gamma^{-s} + R_X(s)$.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Equations (1) and (2) (lines 72–80): `zetaZeroOrdExpSum`,
    `zetaZeroOrdMainIntegral`, `zetaZeroOrdError`, `ZetaZeroOrdinateLindelofHypothesis`.
  - Lines 99–104 and Section 2 (Eqs. (6), (7), lines 193–203):
    `zetaZeroOrdMainTerm`, `zetaZeroOrdMainIntegral_eq_sub_at_two`,
    `exists_norm_zetaZeroOrdMainIntegral_sub_mainTerm_le`.
  - Lines 131–149 and lines 233–253 (Lemma 1):
    `zetaZeroOrdDyadicSum`, `shiftedZetaZeroSum`, `zetaZeroOrdIntervalIntegral`, `stdExp`,
    `stationaryPhaseError`, `shiftedZetaZeroPrimeMainTerm`, `shiftedZetaZeroErrorBound`.
  - Lines 166–168 and Section 4 (Eq. (18), lines 410–431): `rvmRemainder`,
    `secondaryZetaConst`, `secondaryZetaSeries`, `secondaryZeta`, `secondaryZetaCutoffSum`,
    `secondaryZetaCutoffRem`.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Zeta-Zero Ordinate Sums and Shifted Sums -/

/-- Only finitely many nontrivial zeros of `riemannZeta` have imaginary part in `[a, b)`. -/
theorem finite_zetaZeroIdx_im_mem_Ico (a b : ℝ) :
    {i : ZetaZeroIdx | (zetaZeroVal i).im ∈ Set.Ico a b}.Finite :=
  (finite_zetaZeroIdx_im_mem_Icc a b).subset fun _ hi ↦ ⟨hi.1, hi.2.le⟩

private lemma cpow_neg_ofReal_mul_I_conj {γ : ℝ} (hγ : 0 < γ) (τ : ℝ) :
    (γ : ℂ) ^ (-((-τ : ℝ) : ℂ) * I) = starRingEnd ℂ ((γ : ℂ) ^ (-(τ : ℂ) * I)) := by
  have hne : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ.ne'
  rw [cpow_def_of_ne_zero hne, cpow_def_of_ne_zero hne, ← exp_conj, ← ofReal_log hγ.le]
  congr 1; simp

private lemma norm_cpow_neg_ofReal_mul_I {u : ℝ} (hu : 0 < u) (τ : ℝ) :
    ‖(u : ℂ) ^ (-(τ : ℂ) * I)‖ = 1 := by
  rw [norm_cpow_eq_rpow_re_of_pos hu]; simp

/-- Because every nontrivial zero of `riemannZeta` satisfies `14 < |Im ρ|`, `zetaZeroCount T = 0`
whenever `T ≤ 14`. -/
theorem zetaZeroCount_eq_zero_of_le_fourteen {T : ℝ} (hT : T ≤ 14) :
    zetaZeroCount T = 0 := by
  rw [zetaZeroCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo] at hi
  have h14 := fourteen_lt_abs_im_zetaZeroVal i
  rw [abs_of_pos hi.1] at h14
  linarith [hi.2]

/-- Exponential sum $\sum_{0 < \gamma < x} \gamma^{-i\tau}$ over positive ordinates of nontrivial
zeros of `riemannZeta`, counted with multiplicity. -/
noncomputable def zetaZeroOrdExpSum (x τ : ℝ) : ℂ :=
  ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset,
    (((zetaZeroVal i).im : ℂ)) ^ (-(τ : ℂ) * I)

/-- Defining formula for `zetaZeroOrdExpSum`. -/
theorem zetaZeroOrdExpSum_def (x τ : ℝ) :
    zetaZeroOrdExpSum x τ =
      ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset,
        (((zetaZeroVal i).im : ℂ)) ^ (-(τ : ℂ) * I) := by rfl

/-- The `k`-th positive ordinate `zetaZeroPosOrd k` is strictly less than `x` if and only if
`k < zetaZeroCount x`. -/
theorem zetaZeroPosOrd_lt_iff_lt_zetaZeroCount {k : ℕ} {x : ℝ} :
    zetaZeroPosOrd k < x ↔ k < zetaZeroCount x := by
  constructor
  · intro hlt
    have hle := le_zetaZeroCount_zetaZeroPosOrd_add k (sub_pos.mpr hlt)
    rw [add_sub_cancel] at hle; omega
  · intro hk
    by_contra hge; push Not at hge
    have := zetaZeroCount_mono hge
    have := zetaZeroCount_zetaZeroPosOrd_le k
    omega

/-- Reindexing formula expressing `zetaZeroOrdExpSum x τ` over the ordered positive ordinates
`zetaZeroPosOrd k < x` via `upperHalfZetaZeroEquivNat`. -/
theorem zetaZeroOrdExpSum_eq_sum_posOrd (x τ : ℝ) :
    zetaZeroOrdExpSum x τ =
      ∑ k ∈ Finset.range (zetaZeroCount x), (zetaZeroPosOrd k : ℂ) ^ (-(τ : ℂ) * I) := by
  classical
  rw [zetaZeroOrdExpSum_def]
  have hbij :
      (Finset.range (zetaZeroCount x)).image (fun k : ℕ ↦ (upperHalfZetaZeroEquivNat k).1) =
        (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range, Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(upperHalfZetaZeroEquivNat k).2,
        by rw [← zetaZeroPosOrd_def]; exact zetaZeroPosOrd_lt_iff_lt_zetaZeroCount.mpr hk⟩
    · rintro ⟨hi0, hix⟩
      refine ⟨upperHalfZetaZeroEquivNat.symm ⟨i, hi0⟩, ?_,
        congrArg Subtype.val (upperHalfZetaZeroEquivNat.apply_symm_apply ⟨i, hi0⟩)⟩
      rw [← zetaZeroPosOrd_lt_iff_lt_zetaZeroCount, zetaZeroPosOrd_def,
        upperHalfZetaZeroEquivNat.apply_symm_apply]
      exact hix
  have hinj : Function.Injective (fun k : ℕ ↦ (upperHalfZetaZeroEquivNat k).1) :=
    fun _ _ h ↦ upperHalfZetaZeroEquivNat.injective (Subtype.ext h)
  rw [← hbij, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [zetaZeroPosOrd_def]

@[simp, grind =]
theorem zetaZeroOrdExpSum_zero_right (x : ℝ) :
    zetaZeroOrdExpSum x 0 = (zetaZeroCount x : ℂ) := by
  rw [zetaZeroOrdExpSum_def, zetaZeroCount_eq_card]; simp

/-- Negating the frequency `τ` conjugates `zetaZeroOrdExpSum x τ`. -/
theorem zetaZeroOrdExpSum_neg_right (x τ : ℝ) :
    zetaZeroOrdExpSum x (-τ) = starRingEnd ℂ (zetaZeroOrdExpSum x τ) := by
  rw [zetaZeroOrdExpSum_def, zetaZeroOrdExpSum_def, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    cpow_neg_ofReal_mul_I_conj ((finite_zetaZeroIdx_im_mem_Ioo 0 x).mem_toFinset.mp hi).1 τ

/-- Because every nontrivial zero satisfies `14 < |Im ρ|`, `zetaZeroOrdExpSum x τ` vanishes
whenever `x ≤ 14`. -/
theorem zetaZeroOrdExpSum_eq_zero_of_le_fourteen {x : ℝ} (hx : x ≤ 14) (τ : ℝ) :
    zetaZeroOrdExpSum x τ = 0 := by
  rw [zetaZeroOrdExpSum_eq_sum_posOrd, zetaZeroCount_eq_zero_of_le_fourteen hx,
    Finset.range_zero, Finset.sum_empty]

@[simp]
theorem zetaZeroOrdExpSum_of_nonpos {x : ℝ} (hx : x ≤ 0) (τ : ℝ) :
    zetaZeroOrdExpSum x τ = 0 :=
  zetaZeroOrdExpSum_eq_zero_of_le_fourteen (by linarith) τ

/-- Trivial triangle-inequality bound `‖zetaZeroOrdExpSum x τ‖ ≤ zetaZeroCount x`. -/
theorem norm_zetaZeroOrdExpSum_le_zetaZeroCount (x τ : ℝ) :
    ‖zetaZeroOrdExpSum x τ‖ ≤ zetaZeroCount x := by
  rw [zetaZeroOrdExpSum_def, zetaZeroCount_eq_card]
  refine (norm_sum_le _ _).trans_eq ?_
  calc ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset,
          ‖(((zetaZeroVal i).im : ℂ)) ^ (-(τ : ℂ) * I)‖
      = ∑ _i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦
          norm_cpow_neg_ofReal_mul_I ((finite_zetaZeroIdx_im_mem_Ioo 0 x).mem_toFinset.mp hi).1 τ
    _ = ((finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset.card : ℝ) := by simp

/-- Exponential sum $\sum_{x \le \gamma < y} \gamma^{-i\tau}$ over ordinates of nontrivial zeros of
`riemannZeta` in `[x, y)`, counted with multiplicity. -/
noncomputable def zetaZeroOrdDyadicSum (x y τ : ℝ) : ℂ :=
  ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ico x y).toFinset,
    (((zetaZeroVal i).im : ℂ)) ^ (-(τ : ℂ) * I)

/-- Defining formula for `zetaZeroOrdDyadicSum`. -/
theorem zetaZeroOrdDyadicSum_def (x y τ : ℝ) :
    zetaZeroOrdDyadicSum x y τ =
      ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ico x y).toFinset,
        (((zetaZeroVal i).im : ℂ)) ^ (-(τ : ℂ) * I) := by rfl

/-- When `y ≤ x`, the interval `[x, y)` is empty and `zetaZeroOrdDyadicSum x y τ = 0`. -/
theorem zetaZeroOrdDyadicSum_eq_zero_of_ge {x y : ℝ} (hyx : y ≤ x) (τ : ℝ) :
    zetaZeroOrdDyadicSum x y τ = 0 := by
  rw [zetaZeroOrdDyadicSum_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ico] at hi
  linarith [hi.1, hi.2]

@[simp, grind =]
theorem zetaZeroOrdDyadicSum_self (x τ : ℝ) : zetaZeroOrdDyadicSum x x τ = 0 :=
  zetaZeroOrdDyadicSum_eq_zero_of_ge le_rfl τ

/-- When `y ≤ 14` and `0 < x`, `[x, y)` contains no zeta-zero ordinates. -/
theorem zetaZeroOrdDyadicSum_eq_zero_of_le_fourteen {x y : ℝ} (hx : 0 < x) (hy : y ≤ 14)
    (τ : ℝ) : zetaZeroOrdDyadicSum x y τ = 0 := by
  rw [zetaZeroOrdDyadicSum_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ico] at hi
  have h14 := fourteen_lt_abs_im_zetaZeroVal i
  rw [abs_of_pos (hx.trans_le hi.1)] at h14
  linarith [hi.2, hy]

/-- For `0 < x ≤ y`, `zetaZeroOrdDyadicSum x y τ` is the difference of cumulative ordinate sums
`zetaZeroOrdExpSum y τ - zetaZeroOrdExpSum x τ`. -/
theorem zetaZeroOrdDyadicSum_eq_sub {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (τ : ℝ) :
    zetaZeroOrdDyadicSum x y τ = zetaZeroOrdExpSum y τ - zetaZeroOrdExpSum x τ := by
  classical
  rw [zetaZeroOrdDyadicSum_def, zetaZeroOrdExpSum_def, zetaZeroOrdExpSum_def]
  let F_x := (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset
  let F_xy := (finite_zetaZeroIdx_im_mem_Ico x y).toFinset
  let F_y := (finite_zetaZeroIdx_im_mem_Ioo 0 y).toFinset
  have hdisj : Disjoint F_x F_xy := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [F_x, F_xy, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo,
      Set.mem_Ico] at hi1 hi2
    linarith [hi1.2, hi2.1]
  have hunion : F_y = F_x ∪ F_xy := by
    ext i
    simp only [F_x, F_xy, F_y, Finset.mem_union, Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_Ioo, Set.mem_Ico]
    exact ⟨fun hi ↦ (lt_or_ge (zetaZeroVal i).im x).imp (⟨hi.1, ·⟩) (⟨·, hi.2⟩),
      fun h ↦ h.elim (fun hi ↦ ⟨hi.1, hi.2.trans_le hxy⟩) (fun hi ↦ ⟨hx.trans_le hi.1, hi.2⟩)⟩
  change ∑ i ∈ F_xy, _ = ∑ i ∈ F_y, _ - ∑ i ∈ F_x, _
  rw [hunion, Finset.sum_union hdisj]; ring

/-- For `0 < x`, negating `τ` conjugates `zetaZeroOrdDyadicSum x y τ`. -/
theorem zetaZeroOrdDyadicSum_neg_right {x y : ℝ} (hx : 0 < x) (τ : ℝ) :
    zetaZeroOrdDyadicSum x y (-τ) = starRingEnd ℂ (zetaZeroOrdDyadicSum x y τ) := by
  rw [zetaZeroOrdDyadicSum_def, zetaZeroOrdDyadicSum_def, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    cpow_neg_ofReal_mul_I_conj
      (hx.trans_le ((finite_zetaZeroIdx_im_mem_Ico x y).mem_toFinset.mp hi).1) τ

/-- Shifted nontrivial zeta-zero sum
$\mathcal{I}(x, y, \tau) = \sum_{x \le \gamma < y} (i(1/2 - \rho))^{-i\tau}$, counted with
multiplicity. -/
noncomputable def shiftedZetaZeroSum (x y τ : ℝ) : ℂ :=
  ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ico x y).toFinset,
    (I * ((1 / 2 : ℂ) - zetaZeroVal i)) ^ (-(τ : ℂ) * I)

/-- Defining formula for `shiftedZetaZeroSum`. -/
theorem shiftedZetaZeroSum_def (x y τ : ℝ) :
    shiftedZetaZeroSum x y τ =
      ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ico x y).toFinset,
        (I * ((1 / 2 : ℂ) - zetaZeroVal i)) ^ (-(τ : ℂ) * I) := by rfl

/-- When `y ≤ x`, the interval `[x, y)` is empty and `shiftedZetaZeroSum x y τ = 0`. -/
theorem shiftedZetaZeroSum_eq_zero_of_ge {x y : ℝ} (hyx : y ≤ x) (τ : ℝ) :
    shiftedZetaZeroSum x y τ = 0 := by
  rw [shiftedZetaZeroSum_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ico] at hi
  linarith [hi.1, hi.2]

@[simp, grind =]
theorem shiftedZetaZeroSum_self (x τ : ℝ) : shiftedZetaZeroSum x x τ = 0 :=
  shiftedZetaZeroSum_eq_zero_of_ge le_rfl τ

/-- Splitting identity
`shiftedZetaZeroSum x z τ = shiftedZetaZeroSum x y τ + shiftedZetaZeroSum y z τ` for
`x ≤ y ≤ z`. -/
theorem shiftedZetaZeroSum_add_adjacent {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (τ : ℝ) :
    shiftedZetaZeroSum x y τ + shiftedZetaZeroSum y z τ = shiftedZetaZeroSum x z τ := by
  classical
  rw [shiftedZetaZeroSum_def, shiftedZetaZeroSum_def, shiftedZetaZeroSum_def]
  let F₁ := (finite_zetaZeroIdx_im_mem_Ico x y).toFinset
  let F₂ := (finite_zetaZeroIdx_im_mem_Ico y z).toFinset
  let F₃ := (finite_zetaZeroIdx_im_mem_Ico x z).toFinset
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [F₁, F₂, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ico] at hi1 hi2
    linarith [hi1.2, hi2.1]
  have hunion : F₃ = F₁ ∪ F₂ := by
    ext i
    simp only [F₁, F₂, F₃, Finset.mem_union, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ico]
    exact ⟨fun hi ↦ (lt_or_ge (zetaZeroVal i).im y).imp (⟨hi.1, ·⟩) (⟨·, hi.2⟩),
      fun h ↦ h.elim (fun hi ↦ ⟨hi.1, hi.2.trans_le hyz⟩) (fun hi ↦ ⟨hxy.trans hi.1, hi.2⟩)⟩
  change (∑ i ∈ F₁, _) + (∑ i ∈ F₂, _) = ∑ i ∈ F₃, _
  rw [hunion, Finset.sum_union hdisj]

/-- Under `RiemannHypothesis`, every nontrivial zero satisfies `Re ρ = 1/2`, so
`i (1/2 - ρ) = Im ρ` and `shiftedZetaZeroSum x y τ` coincides with `zetaZeroOrdDyadicSum x y τ`. -/
theorem shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh (hRH : RiemannHypothesis)
    (x y τ : ℝ) :
    shiftedZetaZeroSum x y τ = zetaZeroOrdDyadicSum x y τ := by
  rw [shiftedZetaZeroSum_def, zetaZeroOrdDyadicSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : (zetaZeroVal i).re = 1 / 2 := zetaZeroVal_re_eq_half_of_rh hRH i
  have hval : I * ((1 / 2 : ℂ) - zetaZeroVal i) = ((zetaZeroVal i).im : ℂ) :=
    Complex.ext (by simp) (by simp [hre])
  rw [hval]

/-! ### 2. Main Integrals, Closed-Form Antiderivative, and $\mathrm{LH}(\gamma)$ -/

/-- Main integral term $\int_2^x \frac{u^{-i\tau}}{2\pi} \log\frac{u}{2\pi}\,du$ in the asymptotic
formula for `zetaZeroOrdExpSum`. -/
noncomputable def zetaZeroOrdMainIntegral (x τ : ℝ) : ℂ :=
  ∫ u in (2 : ℝ)..x,
    ((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) * (Real.log (u / (2 * Real.pi)) : ℂ)

/-- Defining formula for `zetaZeroOrdMainIntegral`. -/
theorem zetaZeroOrdMainIntegral_def (x τ : ℝ) :
    zetaZeroOrdMainIntegral x τ =
      ∫ u in (2 : ℝ)..x,
        ((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
          (Real.log (u / (2 * Real.pi)) : ℂ) := by rfl

@[simp, grind =]
theorem zetaZeroOrdMainIntegral_two_left (τ : ℝ) :
    zetaZeroOrdMainIntegral 2 τ = 0 := by
  simp [zetaZeroOrdMainIntegral_def]

/-- Interval main integral $\int_x^y \frac{t^{-i\tau}}{2\pi} \log\frac{t}{2\pi}\,dt$ approximating
`shiftedZetaZeroSum x y τ` for `0 ≤ τ ≤ c x log 2`. -/
noncomputable def zetaZeroOrdIntervalIntegral (x y τ : ℝ) : ℂ :=
  ∫ t in x..y,
    ((t : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) * (Real.log (t / (2 * Real.pi)) : ℂ)

/-- Defining formula for `zetaZeroOrdIntervalIntegral`. -/
theorem zetaZeroOrdIntervalIntegral_def (x y τ : ℝ) :
    zetaZeroOrdIntervalIntegral x y τ =
      ∫ t in x..y,
        ((t : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
          (Real.log (t / (2 * Real.pi)) : ℂ) := by rfl

@[simp, grind =]
theorem zetaZeroOrdIntervalIntegral_self (x τ : ℝ) :
    zetaZeroOrdIntervalIntegral x x τ = 0 := by
  simp [zetaZeroOrdIntervalIntegral_def]

/-- Closed-form main term
$\frac{x^{1 - i\tau}}{2\pi(1 - i\tau)} \left(\log\frac{x}{2\pi} - \frac{1}{1 - i\tau}\right)$
approximating `zetaZeroOrdExpSum x τ`. -/
noncomputable def zetaZeroOrdMainTerm (x τ : ℝ) : ℂ :=
  ((x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I) / (2 * (Real.pi : ℂ) * ((1 : ℂ) - (τ : ℂ) * I))) *
    ((Real.log (x / (2 * Real.pi)) : ℂ) - 1 / ((1 : ℂ) - (τ : ℂ) * I))

/-- Defining formula for `zetaZeroOrdMainTerm`. -/
theorem zetaZeroOrdMainTerm_def (x τ : ℝ) :
    zetaZeroOrdMainTerm x τ =
      ((x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I) / (2 * (Real.pi : ℂ) * ((1 : ℂ) - (τ : ℂ) * I))) *
        ((Real.log (x / (2 * Real.pi)) : ℂ) - 1 / ((1 : ℂ) - (τ : ℂ) * I)) := by rfl

private lemma one_sub_ofReal_mul_I_ne_zero (τ : ℝ) : (1 : ℂ) - (τ : ℂ) * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

private lemma one_le_norm_one_sub_ofReal_mul_I (τ : ℝ) :
    1 ≤ ‖(1 : ℂ) - (τ : ℂ) * I‖ := by
  simpa using Complex.abs_re_le_norm ((1 : ℂ) - (τ : ℂ) * I)

@[simp, grind =]
theorem zetaZeroOrdMainTerm_zero_left (τ : ℝ) :
    zetaZeroOrdMainTerm 0 τ = 0 := by
  rw [zetaZeroOrdMainTerm_def, ofReal_zero, zero_cpow (one_sub_ofReal_mul_I_ne_zero τ),
    zero_div, zero_mul]

private lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hp : Real.pi < 3.15 := by linarith [Real.pi_lt_d20]
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he.le 2, he2]

private lemma hasDerivAt_ofReal_cpow_of_pos {u : ℝ} (hu : 0 < u) (c : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ c) (c * (u : ℂ) ^ (c - 1)) u := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ c) (c * (u : ℂ) ^ (c - 1) * 1) (u : ℂ) :=
    (hasDerivAt_id (u : ℂ)).cpow_const (by simp [hu])
  rw [mul_one] at h1
  exact h1.comp_ofReal

private lemma hasDerivAt_log_div_two_pi {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ ↦ Real.log (y / (2 * Real.pi))) u⁻¹ u := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ y / (2 * Real.pi)) (1 / (2 * Real.pi)) u := by
    simpa using (hasDerivAt_id u).div_const (2 * Real.pi)
  refine ((Real.hasDerivAt_log (div_pos hu h2pi).ne').comp u h1).congr_deriv ?_
  field_simp [hu.ne', h2pi.ne']

private lemma hasDerivAt_zetaZeroOrdMainTerm {u : ℝ} (hu : 0 < u) (τ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ zetaZeroOrdMainTerm y τ)
      (((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
        (Real.log (u / (2 * Real.pi)) : ℂ)) u := by
  set s : ℂ := (1 : ℂ) - (τ : ℂ) * I
  have hs0 : s ≠ 0 := one_sub_ofReal_mul_I_ne_zero τ
  have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hf : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ s / (2 * (Real.pi : ℂ) * s))
      ((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) u := by
    refine ((hasDerivAt_ofReal_cpow_of_pos hu s).div_const
      (2 * (Real.pi : ℂ) * s)).congr_deriv ?_
    rw [show s - 1 = -(τ : ℂ) * I by dsimp [s]; ring]
    field_simp [hs0, hpi0]
  have hg : HasDerivAt (fun y : ℝ ↦ (Real.log (y / (2 * Real.pi)) : ℂ) - 1 / s)
      ((u⁻¹ : ℝ) : ℂ) u := by
    simpa using (hasDerivAt_log_div_two_pi hu).ofReal_comp.sub_const (1 / s)
  have hpow_inv : (u : ℂ) ^ s * ((u⁻¹ : ℝ) : ℂ) = (u : ℂ) ^ (-(τ : ℂ) * I) := by
    rw [ofReal_inv, ← cpow_neg_one, ← cpow_add _ _ hu0]
    congr 1; dsimp [s]; ring
  refine ((hf.mul hg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  calc ((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
          ((Real.log (u / (2 * Real.pi)) : ℂ) - 1 / s) +
        ((u : ℂ) ^ s / (2 * (Real.pi : ℂ) * s)) * ((u⁻¹ : ℝ) : ℂ)
      = ((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
          ((Real.log (u / (2 * Real.pi)) : ℂ) - 1 / s) +
        (((u : ℂ) ^ s * ((u⁻¹ : ℝ) : ℂ)) / (2 * (Real.pi : ℂ) * s)) := by ring
    _ = ((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
          (Real.log (u / (2 * Real.pi)) : ℂ) := by
        rw [hpow_inv]; field_simp [hs0, hpi0]; ring

private lemma continuousOn_mainIntegral_integrand (τ : ℝ) :
    ContinuousOn
      (fun u : ℝ ↦ ((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
        (Real.log (u / (2 * Real.pi)) : ℂ))
      (Set.Ioi 0) := fun _ hu ↦
  (((hasDerivAt_ofReal_cpow_of_pos hu (-(τ : ℂ) * I)).continuousAt.div_const _).mul
    (hasDerivAt_log_div_two_pi hu).ofReal_comp.continuousAt).continuousWithinAt

/-- Exact fundamental-theorem-of-calculus evaluation of `zetaZeroOrdIntervalIntegral x y τ` for
`0 < x` and `0 < y`. -/
theorem zetaZeroOrdIntervalIntegral_eq_sub_mainTerm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (τ : ℝ) :
    zetaZeroOrdIntervalIntegral x y τ = zetaZeroOrdMainTerm y τ - zetaZeroOrdMainTerm x τ := by
  rw [zetaZeroOrdIntervalIntegral_def]
  have hsub : Set.uIcc x y ⊆ Set.Ioi 0 := fun u hu ↦ lt_of_lt_of_le (lt_min hx hy) hu.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_zetaZeroOrdMainTerm (hsub hu) τ)
    ((continuousOn_mainIntegral_integrand τ).mono hsub).intervalIntegrable

/-- Exact fundamental-theorem-of-calculus evaluation of `zetaZeroOrdMainIntegral x τ` for `x > 0`:
`zetaZeroOrdMainIntegral x τ = zetaZeroOrdMainTerm x τ - zetaZeroOrdMainTerm 2 τ`. -/
theorem zetaZeroOrdMainIntegral_eq_sub_at_two {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    zetaZeroOrdMainIntegral x τ = zetaZeroOrdMainTerm x τ - zetaZeroOrdMainTerm 2 τ :=
  zetaZeroOrdIntervalIntegral_eq_sub_mainTerm two_pos hx τ

/-- For `0 < x` and `0 < y`, `zetaZeroOrdIntervalIntegral x y τ` equals
`zetaZeroOrdMainIntegral y τ - zetaZeroOrdMainIntegral x τ`. -/
theorem zetaZeroOrdIntervalIntegral_eq_sub_mainIntegral {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (τ : ℝ) :
    zetaZeroOrdIntervalIntegral x y τ =
      zetaZeroOrdMainIntegral y τ - zetaZeroOrdMainIntegral x τ := by
  rw [zetaZeroOrdIntervalIntegral_eq_sub_mainTerm hx hy τ,
    zetaZeroOrdMainIntegral_eq_sub_at_two hy τ,
    zetaZeroOrdMainIntegral_eq_sub_at_two hx τ]
  ring

/-- Pointwise upper bound on `‖zetaZeroOrdMainTerm x τ‖` for `x > 0`. -/
theorem norm_zetaZeroOrdMainTerm_le {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    ‖zetaZeroOrdMainTerm x τ‖ ≤
      (x / (2 * Real.pi)) * (|Real.log (x / (2 * Real.pi))| + 1) := by
  rw [zetaZeroOrdMainTerm_def, norm_mul, norm_div]
  have hpow : ‖(x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)‖ = x := by
    rw [norm_cpow_eq_rpow_re_of_pos hx]; simp
  have hden : 2 * Real.pi ≤ ‖2 * (Real.pi : ℂ) * ((1 : ℂ) - (τ : ℂ) * I)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_right (by positivity) (one_le_norm_one_sub_ofReal_mul_I τ)
  have hf1 :
      ‖(x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)‖ /
        ‖2 * (Real.pi : ℂ) * ((1 : ℂ) - (τ : ℂ) * I)‖ ≤ x / (2 * Real.pi) := by
    rw [hpow]; exact div_le_div_of_nonneg_left hx.le (by positivity) hden
  have hinv : ‖(1 : ℂ) / ((1 : ℂ) - (τ : ℂ) * I)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact div_le_one_of_le₀ (one_le_norm_one_sub_ofReal_mul_I τ) (norm_nonneg _)
  have hf2 :
      ‖(Real.log (x / (2 * Real.pi)) : ℂ) - 1 / ((1 : ℂ) - (τ : ℂ) * I)‖ ≤
        |Real.log (x / (2 * Real.pi))| + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  exact mul_le_mul hf1 hf2 (norm_nonneg _) (by positivity)

/-- Stronger frequency-decaying upper bound on `‖zetaZeroOrdMainTerm x τ‖` for `x > 0` and
`τ ≠ 0`. -/
theorem norm_zetaZeroOrdMainTerm_le_div_abs_tau {x τ : ℝ} (hx : 0 < x) (hτ : τ ≠ 0) :
    ‖zetaZeroOrdMainTerm x τ‖ ≤
      (x / (2 * Real.pi * |τ|)) * (|Real.log (x / (2 * Real.pi))| + 1) := by
  rw [zetaZeroOrdMainTerm_def, norm_mul, norm_div]
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  have hpow : ‖(x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)‖ = x := by
    rw [norm_cpow_eq_rpow_re_of_pos hx]; simp
  have htau_le : |τ| ≤ ‖(1 : ℂ) - (τ : ℂ) * I‖ := by
    simpa using Complex.abs_im_le_norm ((1 : ℂ) - (τ : ℂ) * I)
  have hden : 2 * Real.pi * |τ| ≤ ‖2 * (Real.pi : ℂ) * ((1 : ℂ) - (τ : ℂ) * I)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left htau_le (by positivity)
  have hf1 :
      ‖(x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)‖ /
        ‖2 * (Real.pi : ℂ) * ((1 : ℂ) - (τ : ℂ) * I)‖ ≤ x / (2 * Real.pi * |τ|) := by
    rw [hpow]; exact div_le_div_of_nonneg_left hx.le (by positivity) hden
  have hinv : ‖(1 : ℂ) / ((1 : ℂ) - (τ : ℂ) * I)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact div_le_one_of_le₀ (one_le_norm_one_sub_ofReal_mul_I τ) (norm_nonneg _)
  have hf2 :
      ‖(Real.log (x / (2 * Real.pi)) : ℂ) - 1 / ((1 : ℂ) - (τ : ℂ) * I)‖ ≤
        |Real.log (x / (2 * Real.pi))| + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  exact mul_le_mul hf1 hf2 (norm_nonneg _) (by positivity)

/-- Uniform upper bound `‖zetaZeroOrdMainTerm 2 τ‖ ≤ (log (2 π) + 1) / π` for all `τ ∈ ℝ`. -/
theorem norm_zetaZeroOrdMainTerm_two_le (τ : ℝ) :
    ‖zetaZeroOrdMainTerm 2 τ‖ ≤ (Real.log (2 * Real.pi) + 1) / Real.pi := by
  have hlog : |Real.log (2 / (2 * Real.pi))| ≤ Real.log (2 * Real.pi) := by
    have hdiv : 2 / (2 * Real.pi) = Real.pi⁻¹ := by field_simp [Real.pi_pos.ne']
    rw [hdiv, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by linarith [Real.pi_gt_three]))]
    exact Real.log_le_log Real.pi_pos (by linarith [Real.pi_pos])
  calc ‖zetaZeroOrdMainTerm 2 τ‖
      ≤ (2 / (2 * Real.pi)) * (|Real.log (2 / (2 * Real.pi))| + 1) :=
        norm_zetaZeroOrdMainTerm_le two_pos τ
    _ ≤ (2 / (2 * Real.pi)) * (Real.log (2 * Real.pi) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (Real.log (2 * Real.pi) + 1) / Real.pi := by field_simp [Real.pi_pos.ne']

/-- Uniform `≤ 1` bound on `‖zetaZeroOrdMainTerm 2 τ‖` for all `τ ∈ ℝ`. -/
theorem norm_zetaZeroOrdMainTerm_two_le_one (τ : ℝ) : ‖zetaZeroOrdMainTerm 2 τ‖ ≤ 1 :=
  (norm_zetaZeroOrdMainTerm_two_le τ).trans <|
    (div_le_one Real.pi_pos).mpr (by linarith [log_two_pi_le_two, Real.pi_gt_three])

/-- Uniform `O(1)` comparison between `zetaZeroOrdMainIntegral x τ` and `zetaZeroOrdMainTerm x τ`
across all `x > 0` and `τ ∈ ℝ`. -/
theorem exists_norm_zetaZeroOrdMainIntegral_sub_mainTerm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ, 0 < x →
      ‖zetaZeroOrdMainIntegral x τ - zetaZeroOrdMainTerm x τ‖ ≤ C := by
  have h2pi1 : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨(Real.log (2 * Real.pi) + 1) / Real.pi,
    div_pos (add_pos (Real.log_pos h2pi1) zero_lt_one) Real.pi_pos, fun x τ hx ↦ ?_⟩
  rw [zetaZeroOrdMainIntegral_eq_sub_at_two hx τ, sub_sub_cancel_left, norm_neg]
  exact norm_zetaZeroOrdMainTerm_two_le τ

/-- Error term $\mathcal{E}(x, \tau) = \sum_{0 < \gamma < x} \gamma^{-i\tau} -
\int_2^x \frac{u^{-i\tau}}{2\pi} \log\frac{u}{2\pi}\,du$. -/
noncomputable def zetaZeroOrdError (x τ : ℝ) : ℂ :=
  zetaZeroOrdExpSum x τ - zetaZeroOrdMainIntegral x τ

/-- Defining formula for `zetaZeroOrdError`. -/
theorem zetaZeroOrdError_def (x τ : ℝ) :
    zetaZeroOrdError x τ = zetaZeroOrdExpSum x τ - zetaZeroOrdMainIntegral x τ := by rfl

@[simp, grind =]
theorem zetaZeroOrdError_two_left (τ : ℝ) :
    zetaZeroOrdError 2 τ = 0 := by
  rw [zetaZeroOrdError_def, zetaZeroOrdExpSum_eq_zero_of_le_fourteen (by norm_num) τ,
    zetaZeroOrdMainIntegral_two_left, sub_self]

/-- The Lindelöf Hypothesis $\mathrm{LH}(\gamma)$ for the positive ordinates of nontrivial zeros of
`riemannZeta`: for every $\varepsilon > 0$, there exists $C > 0$ (depending only on $\varepsilon$)
such that for every $B > 0$ and all $x, \tau \in \mathbb{R}$ with $2 \le x \le |\tau|^B$,
`‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2)`. -/
def ZetaZeroOrdinateLindelofHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∀ x τ : ℝ,
    2 ≤ x → x ≤ |τ| ^ B → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2 : ℝ)

/-- Defining formula for `ZetaZeroOrdinateLindelofHypothesis`. -/
theorem zetaZeroOrdinateLindelofHypothesis_def :
    ZetaZeroOrdinateLindelofHypothesis =
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∀ x τ : ℝ,
        2 ≤ x → x ≤ |τ| ^ B → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by rfl

/-- Characterization of `ZetaZeroOrdinateLindelofHypothesis` in terms of its explicit bound. -/
theorem zetaZeroOrdinateLindelofHypothesis_iff :
    ZetaZeroOrdinateLindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∀ x τ : ℝ,
        2 ≤ x → x ≤ |τ| ^ B → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by
  rfl

/-! ### 3. Stationary-Phase and Contour-Integration Carriers -/

/-- Standard additive character $\mathrm{e}(t) = \exp(2\pi i t)$ for real $t$. -/
noncomputable def stdExp (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * (t : ℂ))

/-- Defining formula for `stdExp`. -/
theorem stdExp_def (t : ℝ) :
    stdExp t = Complex.exp (2 * (Real.pi : ℂ) * I * (t : ℂ)) := by rfl

@[simp, grind =]
theorem stdExp_zero : stdExp 0 = 1 := by simp [stdExp_def]

/-- Multiplicativity `stdExp (a + b) = stdExp a * stdExp b`. -/
theorem stdExp_add (a b : ℝ) : stdExp (a + b) = stdExp a * stdExp b := by
  rw [stdExp_def, stdExp_def, stdExp_def, ofReal_add, mul_add, Complex.exp_add]

/-- Negation conjugates `stdExp`. -/
theorem stdExp_neg (t : ℝ) : stdExp (-t) = starRingEnd ℂ (stdExp t) := by
  rw [stdExp_def, stdExp_def, ← exp_conj]
  congr 1
  simp [map_ofNat]

@[simp, grind =]
theorem norm_stdExp (t : ℝ) : ‖stdExp t‖ = 1 := by
  rw [stdExp_def]
  have h : 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Stationary-phase error scale
$E = A U^{-1} + \min(A^{1/2}, |f'(x)|^{-1}) + \min(A^{1/2}, |f'(y)|^{-1})$, written as
`A / U + (max (A ^ (-1/2)) |fx|)⁻¹ + (max (A ^ (-1/2)) |fy|)⁻¹` so that `fx = 0` or `fy = 0`
evaluates cleanly to `A ^ (1/2)` rather than hitting `0⁻¹ = 0`. -/
noncomputable def stationaryPhaseError (A U fx fy : ℝ) : ℝ :=
  A / U + (max (A ^ (-(1 / 2 : ℝ))) |fx|)⁻¹ + (max (A ^ (-(1 / 2 : ℝ))) |fy|)⁻¹

/-- Defining formula for `stationaryPhaseError`. -/
theorem stationaryPhaseError_def (A U fx fy : ℝ) :
    stationaryPhaseError A U fx fy =
      A / U + (max (A ^ (-(1 / 2 : ℝ))) |fx|)⁻¹ + (max (A ^ (-(1 / 2 : ℝ))) |fy|)⁻¹ := by rfl

/-- When `0 < A`, `fx ≠ 0`, and `fy ≠ 0`, `stationaryPhaseError A U fx fy` coincides with
`A * U⁻¹ + min (A ^ (1 / 2)) |fx|⁻¹ + min (A ^ (1 / 2)) |fy|⁻¹`. -/
theorem stationaryPhaseError_eq_add_min_of_ne_zero {A U fx fy : ℝ} (hA : 0 < A)
    (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    stationaryPhaseError A U fx fy =
      A * U⁻¹ + min (A ^ (1 / 2 : ℝ)) |fx|⁻¹ + min (A ^ (1 / 2 : ℝ)) |fy|⁻¹ := by
  rw [stationaryPhaseError_def, div_eq_mul_inv]
  have h1 : (max (A ^ (-(1 / 2 : ℝ))) |fx|)⁻¹ = min (A ^ (1 / 2 : ℝ)) |fx|⁻¹ := by
    rcases le_total (A ^ (-(1 / 2 : ℝ))) |fx| with h | h
    · rw [max_eq_right h, min_eq_right]
      rw [Real.rpow_neg hA.le] at h
      exact inv_anti₀ (by positivity) h |>.trans_eq (inv_inv _)
    · rw [max_eq_left h, Real.rpow_neg hA.le, inv_inv, min_eq_left]
      rw [Real.rpow_neg hA.le] at h
      exact (inv_inv (A ^ (1 / 2 : ℝ))) ▸ inv_anti₀ (abs_pos.mpr hfx) h
  have h2 : (max (A ^ (-(1 / 2 : ℝ))) |fy|)⁻¹ = min (A ^ (1 / 2 : ℝ)) |fy|⁻¹ := by
    rcases le_total (A ^ (-(1 / 2 : ℝ))) |fy| with h | h
    · rw [max_eq_right h, min_eq_right]
      rw [Real.rpow_neg hA.le] at h
      exact inv_anti₀ (by positivity) h |>.trans_eq (inv_inv _)
    · rw [max_eq_left h, Real.rpow_neg hA.le, inv_inv, min_eq_left]
      rw [Real.rpow_neg hA.le] at h
      exact (inv_inv (A ^ (1 / 2 : ℝ))) ▸ inv_anti₀ (abs_pos.mpr hfy) h
  rw [h1, h2]

/-- Prime-power stationary-phase main term
$$\frac{e^{i(\tau + \pi/4)} \tau^{1/2 - i\tau}}{(2\pi)^{1/2}}
  \sum_{e^{\tau/y} \le n \le e^{\tau/x}}
    \frac{\Lambda(n) (\log n)^{i\tau}}{n^{1/2} \log n}$$
approximating `shiftedZetaZeroSum x y τ` for `c x log 2 ≤ τ ≪ x log x`. -/
noncomputable def shiftedZetaZeroPrimeMainTerm (x y τ : ℝ) : ℂ :=
  ((Complex.exp (I * ((τ : ℂ) + (Real.pi : ℂ) / 4)) *
      (τ : ℂ) ^ ((1 / 2 : ℂ) - (τ : ℂ) * I)) /
    (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
    ∑ n ∈ Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊,
      (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I)) /
        ((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ))

/-- Defining formula for `shiftedZetaZeroPrimeMainTerm`. -/
theorem shiftedZetaZeroPrimeMainTerm_def (x y τ : ℝ) :
    shiftedZetaZeroPrimeMainTerm x y τ =
      ((Complex.exp (I * ((τ : ℂ) + (Real.pi : ℂ) / 4)) *
          (τ : ℂ) ^ ((1 / 2 : ℂ) - (τ : ℂ) * I)) /
        (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊,
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I)) /
            ((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) := by rfl

/-- Remainder bound scale
$\mathcal{F}(x, y, \tau) = e^{\tau/(2x)}((\log x)^2 + (\tau/x)^2 \log x) +
\tau^{1/2} e^{\tau/(2x) - \tau/y} (\tau / x)$ bounding the difference between
`shiftedZetaZeroSum x y τ` and `shiftedZetaZeroPrimeMainTerm x y τ`. -/
noncomputable def shiftedZetaZeroErrorBound (x y τ : ℝ) : ℝ :=
  Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x) +
    τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x)

/-- Defining formula for `shiftedZetaZeroErrorBound`. -/
theorem shiftedZetaZeroErrorBound_def (x y τ : ℝ) :
    shiftedZetaZeroErrorBound x y τ =
      Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x) +
        τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x) := by rfl

/-! ### 4. Delsarte's Secondary Zeta Function $G(s)$ -/

/-- Remainder $S(u) + f(u) = N(u) - \left(\frac{u}{2\pi}\log\frac{u}{2\pi e} + \frac{7}{8}\right)$
in the Riemann–von Mangoldt formula. -/
noncomputable def rvmRemainder (u : ℝ) : ℝ :=
  (zetaZeroCount u : ℝ) - riemannVonMangoldtMain u

/-- Defining formula for `rvmRemainder`. -/
theorem rvmRemainder_def (u : ℝ) :
    rvmRemainder u = (zetaZeroCount u : ℝ) - riemannVonMangoldtMain u := by rfl

/-- Constant term $C_1 = \frac{7}{8} - \frac{\log(2\pi) + 1}{2\pi}$ in the Laurent representation
of $G(s)$ at $s = 1$. -/
noncomputable def secondaryZetaConst : ℂ :=
  ((7 / 8 - (Real.log (2 * Real.pi) + 1) / (2 * Real.pi) : ℝ) : ℂ)

/-- Defining formula for `secondaryZetaConst`. -/
theorem secondaryZetaConst_def :
    secondaryZetaConst =
      ((7 / 8 - (Real.log (2 * Real.pi) + 1) / (2 * Real.pi) : ℝ) : ℂ) := by rfl

/-- Unconditional Dirichlet series $\sum_{k=0}^\infty \gamma_k^{-s}$ over the positive ordinates of
nontrivial zeros of `riemannZeta` counted with multiplicity (absolutely convergent on
$\mathrm{Re} s > 1$). -/
noncomputable def secondaryZetaSeries (s : ℂ) : ℂ :=
  ∑' k : ℕ, (zetaZeroPosOrd k : ℂ) ^ (-s)

/-- Defining formula for `secondaryZetaSeries`. -/
theorem secondaryZetaSeries_def (s : ℂ) :
    secondaryZetaSeries s = ∑' k : ℕ, (zetaZeroPosOrd k : ℂ) ^ (-s) := by rfl

/-- Delsarte's secondary zeta function $G(s)$, meromorphically continued to
$\mathrm{Re} s > 0$ with double pole at $s = 1$ via Chakravarty's Stieltjes-integral
representation
$$G(s) = \frac{1}{2\pi(s - 1)^2} - \frac{\log(2\pi)}{2\pi(s - 1)} + C_1
  + s \int_1^\infty (S(u) + f(u))\, u^{-s - 1}\,du,$$
which coincides with `secondaryZetaSeries s = ∑_{γ > 0} γ^{-s}` for every `s` with `1 < s.re`. -/
noncomputable def secondaryZeta (s : ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
    (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
    secondaryZetaConst +
    s * ∫ u in Set.Ioi (1 : ℝ), (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)

/-- Defining formula for `secondaryZeta`. -/
theorem secondaryZeta_def (s : ℂ) :
    secondaryZeta s =
      1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
        (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
        secondaryZetaConst +
        s * ∫ u in Set.Ioi (1 : ℝ), (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1) := by rfl

/-- Partial Dirichlet sum $\sum_{0 < \gamma < X} \gamma^{-s}$ over positive zeta-zero ordinates
below $X$, counted with multiplicity. -/
noncomputable def secondaryZetaCutoffSum (X : ℝ) (s : ℂ) : ℂ :=
  ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 X).toFinset,
    (((zetaZeroVal i).im : ℂ)) ^ (-s)

/-- Defining formula for `secondaryZetaCutoffSum`. -/
theorem secondaryZetaCutoffSum_def (X : ℝ) (s : ℂ) :
    secondaryZetaCutoffSum X s =
      ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 X).toFinset,
        (((zetaZeroVal i).im : ℂ)) ^ (-s) := by rfl

@[simp, grind =]
theorem secondaryZetaCutoffSum_mul_I (X τ : ℝ) :
    secondaryZetaCutoffSum X ((τ : ℂ) * I) = zetaZeroOrdExpSum X τ := by
  rw [secondaryZetaCutoffSum_def, zetaZeroOrdExpSum_def]
  simp only [neg_mul]

/-- Remainder term $R_X(s)$ in the truncated representation
$G(s) = \sum_{0 < \gamma < X} \gamma^{-s} + R_X(s)$ for $X \ge 1$ and $\mathrm{Re} s > 0$:
$$R_X(s) = \frac{X^{1 - s}}{2\pi(s - 1)} \log\frac{X}{2\pi}
  + \frac{X^{1 - s}}{2\pi(s - 1)^2}
  - X^{-s} (S(X) + f(X))
  + s \int_X^\infty u^{-s - 1} (S(u) + f(u))\,du.$$ -/
noncomputable def secondaryZetaCutoffRem (X : ℝ) (s : ℂ) : ℂ :=
  (((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1))) *
      (Real.log (X / (2 * Real.pi)) : ℂ) +
    ((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
    (X : ℂ) ^ (-s) * (rvmRemainder X : ℂ) +
    s * ∫ u in Set.Ioi X, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1)

/-- Defining formula for `secondaryZetaCutoffRem`. -/
theorem secondaryZetaCutoffRem_def (X : ℝ) (s : ℂ) :
    secondaryZetaCutoffRem X s =
      (((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1))) *
          (Real.log (X / (2 * Real.pi)) : ℂ) +
        ((X : ℂ) ^ (1 - s)) / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
        (X : ℂ) ^ (-s) * (rvmRemainder X : ℂ) +
        s * ∫ u in Set.Ioi X, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-s - 1) := by rfl

end Papers.arxiv_2505_14228
