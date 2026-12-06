module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Blom, Samuel A. Hokamp, Alejandro
   Jimenez, Jacob Laubacher, "Properties of reproducing kernel Hilbert spaces of a group
   action", arXiv:2504.10701, https://arxiv.org/abs/2504.10701. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10701.Preliminaries

/-!
# Properties of Reproducing Kernels of a Group Action

This module formalizes Section 3 (through the kernel equivalence relation and its characterization)
of Blom, Hokamp, Jimenez, and Laubacher, *Properties of reproducing kernel Hilbert spaces of a
group action* (`arXiv:2504.10701`):

- `kernelConst` ($c = K_x(x) > 0$) and Lemma 3.1 (`kernelConst_eq_norm_sq`,
  `norm_kernelAt_apply_le`).
- Lemma 3.2 (`inner_kernelAt_eq_zero_iff`, `sub_proj_kernelAt_orthogonal`,
  `kernelAt_orthogonal_iff`): orthogonality with `K_x` and projection onto `ℂ ∙ K_x`.
- Proposition 3.3 (`linearIndependent_kernelAt_of_pairwise_orthogonal`): linear independence of
  pairwise orthogonal families of kernels.
- Proposition 3.4 (`eq_smul_kernelAt_iff_norm_sq_eq`): equality characterization
  `f = (f(x) / c) • K_x ↔ ‖f‖² = |f(x)|² / c`.
- Proposition 3.5 (`eq_sum_kernelAt_of_orthogonal_basis`) and Corollary 3.6
  (`sum_norm_sq_kernelAt_apply_eq`): expansion in an orthogonal kernel basis.
- Definition 3.7 (`kernelRel`), Lemma 3.8 (`equivalence_kernelRel`), Theorem 3.9
  (`kernelRel_tfae`), Remark 3.10 (`kernelRel_scalar_eq_and_norm`), and Corollary 3.11
  (`kernelAt_apply_eq_const_iff`).

## Main declarations

- `Papers.arxiv_2504_10701.kernelConst`, `Papers.arxiv_2504_10701.kernelConst_pos`,
  `Papers.arxiv_2504_10701.kernelAt_diag_eq_ofReal`: constant positive kernel diagonal `c`.
- `Papers.arxiv_2504_10701.kernelConst_eq_norm_sq`,
  `Papers.arxiv_2504_10701.norm_kernelAt_apply_le`: Section 3 Lemma 3.1.
- `Papers.arxiv_2504_10701.inner_kernelAt_eq_zero_iff`,
  `Papers.arxiv_2504_10701.sub_proj_kernelAt_orthogonal`,
  `Papers.arxiv_2504_10701.kernelAt_orthogonal_iff`: Section 3 Lemma 3.2.
- `Papers.arxiv_2504_10701.linearIndependent_kernelAt_of_pairwise_orthogonal`: Section 3
  Proposition 3.3.
- `Papers.arxiv_2504_10701.eq_smul_kernelAt_iff_norm_sq_eq`: Section 3 Proposition 3.4.
- `Papers.arxiv_2504_10701.eq_sum_kernelAt_of_orthogonal_basis`,
  `sum_norm_sq_kernelAt_apply_eq`: Section 3 Proposition 3.5 and Corollary 3.6.
- `Papers.arxiv_2504_10701.kernelRel`, `Papers.arxiv_2504_10701.equivalence_kernelRel`,
  `Papers.arxiv_2504_10701.kernelRel_tfae`,
  `Papers.arxiv_2504_10701.kernelRel_scalar_eq_and_norm`,
  `kernelAt_apply_eq_const_iff`: Section 3 Definition 3.7, Lemma 3.8, Theorem 3.9, Remark 3.10, and
  Corollary 3.11.

## Source correspondence

`main.tex` (`arXiv:2504.10701`):
- Section 3 constant `c` (`main.tex:170`): `kernelConst`, `kernelConst_pos`,
  `kernelAt_diag_eq_ofReal`.
- Lemma 3.1 (`main.tex:172-191`): `kernelConst_eq_norm_sq`,
  `norm_kernelAt_apply_le`.
- Lemma 3.2 (`main.tex:195-220`): `inner_kernelAt_eq_zero_iff`,
  `sub_proj_kernelAt_orthogonal`, `kernelAt_orthogonal_iff`.
- Proposition 3.3 (`main.tex:222-239`): `linearIndependent_kernelAt_of_pairwise_orthogonal`.
- Proposition 3.4 (`main.tex:241-259`): `eq_smul_kernelAt_iff_norm_sq_eq`.
- Proposition 3.5 (`main.tex:261-275`): `eq_sum_kernelAt_of_orthogonal_basis`.
- Corollary 3.6 (`main.tex:277-293`): `sum_norm_sq_kernelAt_apply_eq`.
- Definition 3.7 (`main.tex:297-299`): `kernelRel`.
- Lemma 3.8 (`main.tex:301-316`): `equivalence_kernelRel`.
- Theorem 3.9 (`main.tex:318-348`): `kernelRel_tfae`,
  `kernelRel_iff_forall_smul`, `kernelRel_iff_forall_norm_apply_eq`,
  `kernelRel_iff_norm_apply_eq_const`.
- Remark 3.10 (`main.tex:350-352`): `kernelRel_scalar_eq_and_norm`.
- Corollary 3.11 (`main.tex:354-365`): `kernelAt_apply_eq_const_iff`.

## Formalization Notes

None in this section; the finite-set linear independence (Proposition 3.3), orthogonal basis
expansion (Proposition 3.5), and Parseval kernel sum (Corollary 3.6) are proved for all finite
families `Fin n` (and arbitrary index types `ι` for Proposition 3.3) rather than only the `n = 2`
illustrative case written in `main.tex`.
-/

public section

open scoped InnerProductSpace BigOperators
open MeasureTheory

namespace Papers.arxiv_2504_10701

open PaperLib.Analysis.ReproducingKernel

section KernelProperties

variable (G : Type*) (X : Type*)
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [TopologicalSpace X] [CompactSpace X] [Nonempty X]
variable [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The positive real kernel diagonal constant `c = K_x(x) > 0` (`main.tex:170`). -/
@[nolint defsWithUnderscore]
noncomputable def kernelConst (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))] :
    ℝ :=
  ((kernelAt G X H (Classical.arbitrary X) : X → ℂ) (Classical.arbitrary X)).re

/-- Strict positivity `0 < c` when `H` is nontrivial (`main.tex:170`). -/
theorem kernelConst_pos (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) :
    0 < kernelConst G X H :=
  kerAt_diag_re_pos H hH (Classical.arbitrary X)

/-- At every `x : X`, the diagonal kernel value `K_x(x)` equals `(c : ℂ)` (`main.tex:170`). -/
theorem kernelAt_diag_eq_ofReal (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) :
    (kernelAt G X H x : X → ℂ) x = (kernelConst G X H : ℂ) := by
  have hdiag : (kernelAt G X H x : X → ℂ) x =
      (kernelAt G X H (Classical.arbitrary X) : X → ℂ) (Classical.arbitrary X) :=
    kerAt_diag_eq H hH x (Classical.arbitrary X)
  rw [hdiag]
  exact kerAt_diag_eq_ofReal H (Classical.arbitrary X)

/-- Section 3 Lemma 3.1(i) (`main.tex:175`):
`c = ‖K_x‖₂²`. -/
theorem kernelConst_eq_norm_sq (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) :
    kernelConst G X H = ‖kernelAt G X H x‖ ^ 2 := by
  have h1 : ((kernelAt G X H x : X → ℂ) x).re = ‖kernelAt G X H x‖ ^ 2 := by
    rw [← reproducing_kernelAt G X H (kernelAt G X H x) x, rkhsInner_def]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h1, kernelAt_diag_eq_ofReal G X H hH x, Complex.ofReal_re]

/-- Section 3 Lemma 3.1(ii) (`main.tex:176`):
`|K_x(y)| ≤ c` for all `x, y ∈ X`. -/
theorem norm_kernelAt_apply_le (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    ‖(kernelAt G X H x : X → ℂ) y‖ ≤ kernelConst G X H := by
  have h1 : (kernelAt G X H x : X → ℂ) y = rkhsInner G X (kernelAt G X H x) (kernelAt G X H y) :=
    (reproducing_kernelAt G X H (kernelAt G X H x) y).symm
  rw [h1, rkhsInner_def]
  calc
    ‖⟪kernelAt G X H y, kernelAt G X H x⟫_ℂ‖
        ≤ ‖kernelAt G X H x‖ * ‖kernelAt G X H y‖ :=
          cauchy_schwarz_inequality (kernelAt G X H x) (kernelAt G X H y)
    _ = Real.sqrt (kernelConst G X H) * Real.sqrt (kernelConst G X H) := by
          nth_rw 1 [kernelConst_eq_norm_sq G X H hH x]
          nth_rw 1 [kernelConst_eq_norm_sq G X H hH y]
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = kernelConst G X H := by
          rw [kernelConst_eq_norm_sq G X H hH x, Real.sqrt_sq (norm_nonneg _), ← sq]

/-- Section 3 Lemma 3.2(i) (`main.tex:198`):
`f ⊥ K_x` if and only if `f(x) = 0`. -/
theorem inner_kernelAt_eq_zero_iff (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (u : HSpace G X H) (x : X) :
    ⟪u, kernelAt G X H x⟫_ℂ = 0 ↔ (u : X → ℂ) x = 0 := by
  rw [← reproducing_kernelAt G X H u x, rkhsInner_def, ← inner_conj_symm, starRingEnd_apply,
    star_eq_zero]

/-- Section 3 Lemma 3.2(ii) (`main.tex:199`):
`(f - (f(x) / c) K_x) ⊥ K_x`. -/
theorem sub_proj_kernelAt_orthogonal (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (u : HSpace G X H) (x : X) :
    ⟪u - ((u : X → ℂ) x / (kernelConst G X H : ℂ)) • kernelAt G X H x,
      kernelAt G X H x⟫_ℂ = 0 := by
  rw [inner_kernelAt_eq_zero_iff]
  have hc0 : (kernelConst G X H : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kernelConst_pos G X H hH).ne'
  rw [RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    kernelAt_diag_eq_ofReal G X H hH x, div_mul_cancel₀ _ hc0, sub_self]

/-- Section 3 observation (`main.tex:220`): `K_x ⊥ K_y` if and only if `K_x(y) = 0`. -/
theorem kernelAt_orthogonal_iff (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (x y : X) :
    ⟪kernelAt G X H x, kernelAt G X H y⟫_ℂ = 0 ↔ (kernelAt G X H x : X → ℂ) y = 0 :=
  inner_kernelAt_eq_zero_iff G X H (kernelAt G X H x) y

/-- Section 3 Proposition 3.3 (`main.tex:222-239`): any pairwise orthogonal family of kernels
`{K_{x_i}}_{i ∈ ι}` is linearly independent. -/
theorem linearIndependent_kernelAt_of_pairwise_orthogonal (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) {ι : Type*} (pts : ι → X)
    (horth : Pairwise (fun i j ↦ ⟪kernelAt G X H (pts i), kernelAt G X H (pts j)⟫_ℂ = 0)) :
    LinearIndependent ℂ (fun i ↦ kernelAt G X H (pts i)) := by
  rw [linearIndependent_iff']
  intro s c hsum j hj
  have h0 : ⟪kernelAt G X H (pts j), ∑ i ∈ s, c i • kernelAt G X H (pts i)⟫_ℂ = 0 := by
    rw [hsum, inner_zero_right]
  rw [inner_sum] at h0
  have hsingle : ∑ i ∈ s, ⟪kernelAt G X H (pts j), c i • kernelAt G X H (pts i)⟫_ℂ =
      c j * (kernelConst G X H : ℂ) := by
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_right, ← rkhsInner_def, reproducing_kernelAt,
        kernelAt_diag_eq_ofReal G X H hH (pts j)]
    · intro i _ hij
      rw [inner_smul_right, horth hij.symm, mul_zero]
    · intro hnot
      exact absurd hj hnot
  rw [hsingle] at h0
  have hc0 : (kernelConst G X H : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kernelConst_pos G X H hH).ne'
  exact (mul_eq_zero.mp h0).resolve_right hc0

/-- Section 3 Proposition 3.4 (`main.tex:241-259`):
`f = (f(x) / c) K_x` if and only if `‖f‖₂² = |f(x)|² / c`. -/
theorem eq_smul_kernelAt_iff_norm_sq_eq (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (u : HSpace G X H) (x : X) :
    u = ((u : X → ℂ) x / (kernelConst G X H : ℂ)) • kernelAt G X H x ↔
      ‖u‖ ^ 2 = ‖(u : X → ℂ) x‖ ^ 2 / kernelConst G X H := by
  have hc_pos : 0 < kernelConst G X H := kernelConst_pos G X H hH
  have hc_ne : kernelConst G X H ≠ 0 := hc_pos.ne'
  let proj : HSpace G X H := ((u : X → ℂ) x / (kernelConst G X H : ℂ)) • kernelAt G X H x
  let perp : HSpace G X H := u - proj
  have hproj_norm : ‖proj‖ ^ 2 = ‖(u : X → ℂ) x‖ ^ 2 / kernelConst G X H := by
    rw [norm_smul, mul_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      ← kernelConst_eq_norm_sq G X H hH x]
    field_simp [hc_ne]
  have hperp : ⟪perp, kernelAt G X H x⟫_ℂ = 0 :=
    sub_proj_kernelAt_orthogonal G X H hH u x
  have horth : ⟪proj, perp⟫_ℂ = 0 := by
    rw [show proj = ((u : X → ℂ) x / (kernelConst G X H : ℂ)) • kernelAt G X H x from rfl,
      inner_smul_left, ← inner_conj_symm (x := kernelAt G X H x) (y := perp), hperp]
    simp
  have hpyth : ‖u‖ ^ 2 = ‖proj‖ ^ 2 + ‖perp‖ ^ 2 := by
    have hu : u = proj + perp := by simp [perp]
    calc
      ‖u‖ ^ 2 = ‖proj + perp‖ ^ 2 := by rw [← hu]
      _ = ‖proj‖ ^ 2 + 2 * (⟪proj, perp⟫_ℂ).re + ‖perp‖ ^ 2 := norm_add_sq (𝕜 := ℂ) proj perp
      _ = ‖proj‖ ^ 2 + ‖perp‖ ^ 2 := by rw [horth]; simp
  rw [hpyth, hproj_norm]
  constructor
  · intro h
    have hp0 : perp = 0 := sub_eq_zero.mpr h
    simp [hp0]
  · intro h
    have hp0 : ‖perp‖ ^ 2 = 0 := by linarith
    have hp : perp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)
    exact sub_eq_zero.mp hp

/-- Section 3 Proposition 3.5 (`main.tex:261-275`):
if `{K_{x_i}}_{i=1}^n` is an orthogonal basis of `HSpace G X H`, then
`f = ∑ i, (f(x_i) / c) • K_{x_i}` for all `f ∈ HSpace G X H`. -/
theorem eq_sum_kernelAt_of_orthogonal_basis (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) {n : ℕ} (pts : Fin n → X)
    (b : Module.Basis (Fin n) ℂ (HSpace G X H))
    (hb : ∀ i : Fin n, b i = kernelAt G X H (pts i))
    (horth : Pairwise (fun i j ↦ ⟪kernelAt G X H (pts i), kernelAt G X H (pts j)⟫_ℂ = 0))
    (u : HSpace G X H) :
    u = ∑ i : Fin n, ((u : X → ℂ) (pts i) / (kernelConst G X H : ℂ)) • kernelAt G X H (pts i) := by
  have hsum : u = ∑ i : Fin n, b.repr u i • b i := (b.sum_repr u).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb i]
  congr 1
  have hinner : ⟪kernelAt G X H (pts i), u⟫_ℂ = b.repr u i * (kernelConst G X H : ℂ) := by
    conv_lhs => rw [hsum]
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [hb i, inner_smul_right, ← rkhsInner_def, reproducing_kernelAt,
        kernelAt_diag_eq_ofReal G X H hH (pts i)]
    · intro j _ hji
      rw [hb j, inner_smul_right, horth hji.symm, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← rkhsInner_def, reproducing_kernelAt] at hinner
  have hc0 : (kernelConst G X H : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kernelConst_pos G X H hH).ne'
  rw [← hsum]
  exact (eq_div_iff hc0).mpr hinner.symm

/-- Section 3 Corollary 3.6 (`main.tex:277-293`):
if `{K_{x_i}}_{i=1}^n` is an orthogonal basis of `HSpace G X H`, then
`∑ i, |K_{x_i}(x)|² = c²` for all `x ∈ X`. -/
theorem sum_norm_sq_kernelAt_apply_eq (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) {n : ℕ} (pts : Fin n → X)
    (b : Module.Basis (Fin n) ℂ (HSpace G X H))
    (hb : ∀ i : Fin n, b i = kernelAt G X H (pts i))
    (horth : Pairwise (fun i j ↦ ⟪kernelAt G X H (pts i), kernelAt G X H (pts j)⟫_ℂ = 0))
    (x : X) :
    ∑ i : Fin n, ‖(kernelAt G X H (pts i) : X → ℂ) x‖ ^ 2 = (kernelConst G X H) ^ 2 := by
  have hexp := eq_sum_kernelAt_of_orthogonal_basis G X H hH pts b hb horth (kernelAt G X H x)
  have heval : (kernelAt G X H x : X → ℂ) x =
      ∑ i : Fin n, ((kernelAt G X H x : X → ℂ) (pts i) / (kernelConst G X H : ℂ)) *
        (kernelAt G X H (pts i) : X → ℂ) x := by
    have h1 := congr_arg (fun v : HSpace G X H ↦ (v : X → ℂ) x) hexp
    simpa [RKHS.coe_add, RKHS.coe_smul] using h1
  rw [kernelAt_diag_eq_ofReal G X H hH x] at heval
  have hc_pos : 0 < kernelConst G X H := kernelConst_pos G X H hH
  have hc0 : (kernelConst G X H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hmul : (kernelConst G X H : ℂ) ^ 2 =
      ∑ i : Fin n, (kernelAt G X H x : X → ℂ) (pts i) * (kernelAt G X H (pts i) : X → ℂ) x := by
    calc
      (kernelConst G X H : ℂ) ^ 2 = (kernelConst G X H : ℂ) * (kernelConst G X H : ℂ) := sq _
      _ = (kernelConst G X H : ℂ) *
            ∑ i : Fin n, ((kernelAt G X H x : X → ℂ) (pts i) / (kernelConst G X H : ℂ)) *
              (kernelAt G X H (pts i) : X → ℂ) x := by rw [← heval]
      _ = ∑ i : Fin n, (kernelConst G X H : ℂ) *
            (((kernelAt G X H x : X → ℂ) (pts i) / (kernelConst G X H : ℂ)) *
              (kernelAt G X H (pts i) : X → ℂ) x) := Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, (kernelAt G X H x : X → ℂ) (pts i) *
            (kernelAt G X H (pts i) : X → ℂ) x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hc0]
  have hre := congr_arg Complex.re hmul
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kerAt_apply_symm (groupMeasure G X) H x (pts i),
    show kerAt (groupMeasure G X) H = kernelAt G X H from rfl,
    Complex.conj_mul']
  norm_cast

/-- Section 3 Definition (`main.tex:297-299`): `x ~ y` if and only if `K_y = λ K_x` for some
nonzero scalar `λ : ℂ`. -/
@[nolint defsWithUnderscore]
def kernelRel (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (x y : X) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ kernelAt G X H y = c • kernelAt G X H x

theorem kernelRel_iff (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (x y : X) :
    kernelRel G X H x y ↔ ∃ c : ℂ, c ≠ 0 ∧ kernelAt G X H y = c • kernelAt G X H x :=
  Iff.rfl

/-- Section 3 Lemma 3.8 (`main.tex:301-316`): `kernelRel` is an equivalence
relation on `X`. -/
theorem equivalence_kernelRel (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))] :
    Equivalence (kernelRel G X H) where
  refl x := ⟨1, one_ne_zero, by simp⟩
  symm := by
    rintro x y ⟨c, hc, hcy⟩
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [hcy, inv_smul_smul₀ hc]⟩
  trans := by
    rintro x y z ⟨c₁, hc₁, hcy⟩ ⟨c₂, hc₂, hcz⟩
    exact ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, by rw [hcz, hcy, mul_smul]⟩

/-- Section 3 Remark 3.10 (`main.tex:350-352`): whenever `K_y = λ K_x`,
we have `λ = K_y(x) / c` and `‖λ‖ = 1`. -/
theorem kernelRel_scalar_eq_and_norm (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) {x y : X} {c : ℂ}
    (hcy : kernelAt G X H y = c • kernelAt G X H x) :
    c = (kernelAt G X H y : X → ℂ) x / (kernelConst G X H : ℂ) ∧ ‖c‖ = 1 := by
  have hc0 : (kernelConst G X H : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kernelConst_pos G X H hH).ne'
  have hyx : (kernelAt G X H y : X → ℂ) x = c * (kernelConst G X H : ℂ) := by
    have h1 := congr_arg (fun v : HSpace G X H ↦ (v : X → ℂ) x) hcy
    simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      kernelAt_diag_eq_ofReal G X H hH x] at h1
    exact h1
  have hc_eq : c = (kernelAt G X H y : X → ℂ) x / (kernelConst G X H : ℂ) :=
    (eq_div_iff hc0).mpr hyx.symm
  have hnorm : ‖c‖ = 1 := by
    have hn : ‖kernelAt G X H y‖ = ‖c‖ * ‖kernelAt G X H x‖ := by
      rw [hcy, norm_smul]
    have hnx : ‖kernelAt G X H x‖ ≠ 0 := by
      intro h0
      have hsq := kernelConst_eq_norm_sq G X H hH x
      rw [h0, sq, zero_mul] at hsq
      exact (kernelConst_pos G X H hH).ne hsq.symm
    have hny_eq_nx : ‖kernelAt G X H y‖ = ‖kernelAt G X H x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← kernelConst_eq_norm_sq G X H hH y, ← kernelConst_eq_norm_sq G X H hH x]
    rw [hny_eq_nx] at hn
    exact mul_right_cancel₀ hnx ((one_mul _).trans hn).symm
  exact ⟨hc_eq, hnorm⟩

/-- Section 3 Theorem 3.9 (`main.tex:318-348`):
four equivalent characterizations of `x ~ y`. -/
theorem kernelRel_tfae (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    List.TFAE [
      kernelRel G X H x y,
      ∀ β : G, kernelRel G X H (β • x) (β • y),
      ∀ z : X, ‖(kernelAt G X H z : X → ℂ) x‖ = ‖(kernelAt G X H z : X → ℂ) y‖,
      ‖(kernelAt G X H x : X → ℂ) y‖ = kernelConst G X H
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨c, hc, hcy⟩ β
    refine ⟨c, hc, ?_⟩
    apply RKHS.ext
    intro z
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      kerAt_smul_apply H hH β y z,
      kerAt_smul_apply H hH β x z]
    have h1 := congr_arg (fun v : HSpace G X H ↦ (v : X → ℂ) (β⁻¹ • z)) hcy
    simpa [RKHS.coe_smul] using h1
  tfae_have 2 → 3 := by
    intro hβ z
    obtain ⟨c, _, hcy⟩ := hβ 1
    rw [one_smul, one_smul] at hcy
    obtain ⟨_, hnorm_c⟩ := kernelRel_scalar_eq_and_norm G X H hH hcy
    have hzy : (kernelAt G X H z : X → ℂ) y =
        starRingEnd ℂ c * (kernelAt G X H z : X → ℂ) x := by
      rw [← reproducing_kernelAt G X H (kernelAt G X H z) y, hcy, rkhsInner_def, inner_smul_left,
        ← rkhsInner_def, reproducing_kernelAt]
    rw [hzy, norm_mul, starRingEnd_apply, norm_star, hnorm_c, one_mul]
  tfae_have 3 → 4 := by
    intro hz
    have hxx := hz x
    rw [kernelAt_diag_eq_ofReal G X H hH x, Complex.norm_real,
      Real.norm_of_nonneg (kernelConst_pos G X H hH).le] at hxx
    exact hxx.symm
  tfae_have 4 → 1 := by
    intro hxy
    have hkx_ne : kernelAt G X H x ≠ 0 := by
      intro h0
      have hsq := kernelConst_eq_norm_sq G X H hH x
      rw [h0, norm_zero, sq, zero_mul] at hsq
      exact (kernelConst_pos G X H hH).ne hsq.symm
    have hcs : ‖⟪kernelAt G X H x, kernelAt G X H y⟫_ℂ‖ =
        ‖kernelAt G X H y‖ * ‖kernelAt G X H x‖ := by
      have hinner : ⟪kernelAt G X H x, kernelAt G X H y⟫_ℂ = (kernelAt G X H y : X → ℂ) x := by
        rw [← rkhsInner_def, reproducing_kernelAt]
      rw [hinner, kerAt_apply_symm (groupMeasure G X) H y x, starRingEnd_apply,
        norm_star, hxy, ← Real.sqrt_mul_self (kernelConst_pos G X H hH).le]
      nth_rw 1 [kernelConst_eq_norm_sq G X H hH y]
      nth_rw 1 [kernelConst_eq_norm_sq G X H hH x]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    obtain ⟨c, hcy⟩ := (cauchy_schwarz_eq_iff_of_ne_zero hkx_ne).mp hcs
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hcy
      have hsq := kernelConst_eq_norm_sq G X H hH y
      rw [hcy, norm_zero, sq, zero_mul] at hsq
      exact (kernelConst_pos G X H hH).ne hsq.symm
    exact ⟨c, hc, hcy⟩
  tfae_finish

theorem kernelRel_iff_forall_smul (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    kernelRel G X H x y ↔ ∀ β : G, kernelRel G X H (β • x) (β • y) :=
  (kernelRel_tfae G X H hH x y).out 1 2

theorem kernelRel_iff_forall_norm_apply_eq (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    kernelRel G X H x y ↔
      ∀ z : X, ‖(kernelAt G X H z : X → ℂ) x‖ = ‖(kernelAt G X H z : X → ℂ) y‖ :=
  (kernelRel_tfae G X H hH x y).out 1 3

theorem kernelRel_iff_norm_apply_eq_const (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    kernelRel G X H x y ↔ ‖(kernelAt G X H x : X → ℂ) y‖ = kernelConst G X H :=
  (kernelRel_tfae G X H hH x y).out 1 4

/-- Section 3 Corollary 3.11 (`main.tex:354-365`):
for all `x, y ∈ X`, `K_x(y) = c` if and only if `K_y = K_x`. -/
theorem kernelAt_apply_eq_const_iff (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    (kernelAt G X H x : X → ℂ) y = (kernelConst G X H : ℂ) ↔
      kernelAt G X H y = kernelAt G X H x := by
  constructor
  · intro hxy
    have hnorm : ‖(kernelAt G X H x : X → ℂ) y‖ = kernelConst G X H := by
      rw [hxy, Complex.norm_real, Real.norm_of_nonneg (kernelConst_pos G X H hH).le]
    obtain ⟨c, _, hcy⟩ := (kernelRel_iff_norm_apply_eq_const G X H hH x y).mpr hnorm
    obtain ⟨hc_eq, _⟩ := kernelRel_scalar_eq_and_norm G X H hH hcy
    have hc0 : (kernelConst G X H : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (kernelConst_pos G X H hH).ne'
    have hc1 : c = 1 := by
      rw [hc_eq, kerAt_apply_symm (groupMeasure G X) H y x, hxy, starRingEnd_apply,
        Complex.star_def, Complex.conj_ofReal, div_self hc0]
    rw [hcy, hc1, one_smul]
  · intro hky
    rw [← kernelAt_diag_eq_ofReal G X H hH x]
    have h1 := congr_arg (fun v : HSpace G X H ↦ (v : X → ℂ) x) hky
    rw [kerAt_apply_symm (groupMeasure G X) H x y, h1, starRingEnd_apply,
      Complex.star_def, kernelAt_diag_eq_ofReal G X H hH x, Complex.conj_ofReal]

end KernelProperties

end Papers.arxiv_2504_10701
