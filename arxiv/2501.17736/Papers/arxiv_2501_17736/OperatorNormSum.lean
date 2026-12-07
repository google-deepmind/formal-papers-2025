module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17736.SubspacePermutations
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operator Norm Bounds for Orthogonal Blocks, Projections, and Mutually Orthogonal Permutations

This module formalizes the Hilbert-space operator norm inequalities used in Section 2 and
Section 4 of Schleppy and Soljanin (`arXiv:2501.17736v2`):

1. **Finite supremum of norms**: `finSupNorm` over a finite index type $\alpha$ (defaulting to
   $0$ when $\alpha$ is empty), together with `finSupNorm_def`, `finSupNorm_nonneg`,
   `norm_le_finSupNorm`, `finSupNorm_le`, `finSupNorm_mono`, `finSupNorm_eq_sup'`,
   `finSupNorm_of_isEmpty`, `finSupNorm_zero`, `finSupNorm_const`, `finSupNorm_smul`, and
   `finSupNorm_add_le`.
2. **Orthogonal-block operator norm bounds**:
   `norm_sum_le_of_pairwise_orthogonal_range_domain` for operator families $\{T_a\}_{a \in \alpha}$
   with pairwise orthogonal ranges and domains ($T_a^\dagger T_b = 0$ and $T_a T_b^\dagger = 0$ for
   $a \ne b$), and `norm_sum_le_of_orthogonal_blocks` for families compressed by mutually orthogonal
   projections $E_a$ ($E_a T_a E_a = T_a$).
3. **Positive-projection product monotonicity**: `norm_comp_le_of_isStarProjection_le`, showing
   $\|P_1 P_2\| \le \|Q_1 Q_2\|$ for orthogonal projections satisfying $P_1 \le Q_1$ and
   $P_2 \le Q_2$.
4. **Tomamichel–Fehr norm-of-sum inequality**: `norm_sum_le_of_mutuallyOrthogonalPerms` for
   positive operators $\{P_i\}_{i \in \iota}$ and mutually orthogonal permutations
   $\{\pi_j\}_{j \in \iota}$,
   $$\|\sum_{i \in \iota} P_i\| \le \sum_{j \in \iota} \max_{i \in \iota}
     \|\sqrt{P_i}\sqrt{P_{\pi_j(i)}}\|,$$
   and its specialization `norm_sum_le_of_isStarProjection_of_mutuallyOrthogonalPerms` when each
   $P_i$ is an orthogonal projection.

## Main declarations

- `Papers.arxiv_2501_17736.finSupNorm`, `Papers.arxiv_2501_17736.finSupNorm_def`,
  `Papers.arxiv_2501_17736.finSupNorm_nonneg`, `Papers.arxiv_2501_17736.norm_le_finSupNorm`,
  `Papers.arxiv_2501_17736.finSupNorm_le`, `Papers.arxiv_2501_17736.finSupNorm_mono`:
  finite supremum of norms and its order/bound API.
- `Papers.arxiv_2501_17736.norm_sum_le_of_pairwise_orthogonal_range_domain`,
  `Papers.arxiv_2501_17736.norm_sum_le_of_orthogonal_blocks`: operator norm bound for sums of
  orthogonal block operators.
- `Papers.arxiv_2501_17736.norm_apply_le_of_isStarProjection_le`,
  `Papers.arxiv_2501_17736.norm_comp_le_of_isStarProjection_le`: monotonicity of vector and
  product norms under the Loewner order on orthogonal projections.
- `Papers.arxiv_2501_17736.norm_sum_le_of_mutuallyOrthogonalPerms`,
  `Papers.arxiv_2501_17736.norm_sum_le_of_isStarProjection_of_mutuallyOrthogonalPerms`:
  Tomamichel–Fehr norm-of-sum inequalities for positive operators and orthogonal projections.

## Source correspondence

- `Allerton2025.tex`:
  - `\label{lem:NormOfSum}` & Eq. (4): `norm_sum_le_of_mutuallyOrthogonalPerms`
  - `\label{eq:PQbound}` (Eq. (8)): `norm_comp_le_of_isStarProjection_le`
  - Section 4 orthogonal-block norm identity: `norm_sum_le_of_pairwise_orthogonal_range_domain`,
    `norm_sum_le_of_orthogonal_blocks`
  - `\label{eq:SumOfPi}` (Eq. (9)): `norm_sum_le_of_isStarProjection_of_mutuallyOrthogonalPerms`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2501_17736

section FinSupNorm

/-- The finite supremum $\max_{a \in \alpha} \|f(a)\|$ of norms over a finite index type $\alpha$,
defaulting to $0$ when $\alpha$ is empty. -/
noncomputable def finSupNorm {α E : Type*} [Fintype α] [SeminormedAddCommGroup E]
    (f : α → E) : ℝ := by
  classical
  exact if h : Nonempty α then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) (fun a ↦ ‖f a‖)
  else 0

/-- Unfolding identity for `finSupNorm`. -/
theorem finSupNorm_def {α E : Type*} [Fintype α] [SeminormedAddCommGroup E] (f : α → E) :
    finSupNorm f = by
      classical
      exact if h : Nonempty α then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) (fun a ↦ ‖f a‖)
      else 0 :=
  rfl

/-- `finSupNorm f` is nonnegative for every `f`. -/
theorem finSupNorm_nonneg {α E : Type*} [Fintype α] [SeminormedAddCommGroup E] (f : α → E) :
    0 ≤ finSupNorm f := by
  classical
  rw [finSupNorm_def]
  split_ifs with h
  · obtain ⟨a⟩ := h
    exact (norm_nonneg (f a)).trans (Finset.le_sup' (fun x ↦ ‖f x‖) (Finset.mem_univ a))
  · exact le_rfl

/-- For every `a : α`, `‖f a‖ ≤ finSupNorm f`. -/
theorem norm_le_finSupNorm {α E : Type*} [Fintype α] [SeminormedAddCommGroup E]
    (f : α → E) (a : α) : ‖f a‖ ≤ finSupNorm f := by
  classical
  rw [finSupNorm_def]
  split_ifs with h
  · exact Finset.le_sup' (fun x ↦ ‖f x‖) (Finset.mem_univ a)
  · exact absurd ⟨a⟩ h

/-- If `0 ≤ C` and `‖f a‖ ≤ C` for all `a : α`, then `finSupNorm f ≤ C`. -/
theorem finSupNorm_le {α E : Type*} [Fintype α] [SeminormedAddCommGroup E]
    {f : α → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a : α, ‖f a‖ ≤ C) :
    finSupNorm f ≤ C := by
  classical
  rw [finSupNorm_def]
  split_ifs with h
  · exact Finset.sup'_le (Finset.univ_nonempty_iff.mpr h) (fun a ↦ ‖f a‖) fun a _ ↦ hf a
  · exact hC

/-- Pointwise norm bounds imply `finSupNorm` monotonicity. -/
theorem finSupNorm_mono {α E F : Type*} [Fintype α]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : α → E} {g : α → F} (h : ∀ a : α, ‖f a‖ ≤ ‖g a‖) :
    finSupNorm f ≤ finSupNorm g :=
  finSupNorm_le (finSupNorm_nonneg g) fun a ↦ (h a).trans (norm_le_finSupNorm g a)

/-- When the index type `α` is nonempty, `finSupNorm f` equals `Finset.univ.sup'`. -/
@[simp]
theorem finSupNorm_eq_sup' {α E : Type*} [Fintype α] [Nonempty α]
    [SeminormedAddCommGroup E] (f : α → E) :
    finSupNorm f = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ‖f a‖) := by
  classical
  rw [finSupNorm_def]
  split_ifs
  rfl

/-- When the index type `α` is empty, `finSupNorm f = 0`. -/
@[simp]
theorem finSupNorm_of_isEmpty {α E : Type*} [Fintype α] [IsEmpty α]
    [SeminormedAddCommGroup E] (f : α → E) :
    finSupNorm f = 0 := by
  classical
  rw [finSupNorm_def]
  split_ifs with h
  · exact absurd h (not_nonempty_iff_imp_false.mpr isEmptyElim)
  · rfl

/-- The finite supremum of the zero function is `0`. -/
@[simp]
theorem finSupNorm_zero {α E : Type*} [Fintype α] [SeminormedAddCommGroup E] :
    finSupNorm (fun _ : α ↦ (0 : E)) = 0 :=
  le_antisymm (finSupNorm_le le_rfl fun _ ↦ by simp) (finSupNorm_nonneg _)

/-- On a nonempty index type, `finSupNorm` of a constant function equals `‖x‖`. -/
theorem finSupNorm_const {α E : Type*} [Fintype α] [Nonempty α]
    [SeminormedAddCommGroup E] (x : E) :
    finSupNorm (fun _ : α ↦ x) = ‖x‖ := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact le_antisymm (finSupNorm_le (norm_nonneg x) fun _ ↦ le_rfl)
    (norm_le_finSupNorm (fun _ : α ↦ x) a)

/-- Scalar multiplication scales `finSupNorm` by `‖c‖`. -/
theorem finSupNorm_smul {α 𝕜 E : Type*} [Fintype α] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : α → E) :
    finSupNorm (fun a ↦ c • f a) = ‖c‖ * finSupNorm f := by
  by_cases hc : c = 0
  · subst hc
    simp
  · refine le_antisymm ?_ ?_
    · refine finSupNorm_le (mul_nonneg (norm_nonneg c) (finSupNorm_nonneg f)) fun a ↦ ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_le_finSupNorm f a) (norm_nonneg c)
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hpos]
      refine finSupNorm_le (div_nonneg (finSupNorm_nonneg _) (norm_nonneg c)) fun a ↦ ?_
      rw [le_div_iff₀' hpos, ← norm_smul]
      exact norm_le_finSupNorm (fun x ↦ c • f x) a

/-- Subadditivity of `finSupNorm`. -/
theorem finSupNorm_add_le {α E : Type*} [Fintype α] [SeminormedAddCommGroup E]
    (f g : α → E) :
    finSupNorm (fun a ↦ f a + g a) ≤ finSupNorm f + finSupNorm g :=
  finSupNorm_le (add_nonneg (finSupNorm_nonneg f) (finSupNorm_nonneg g)) fun a ↦
    (norm_add_le (f a) (g a)).trans
      (add_le_add (norm_le_finSupNorm f a) (norm_le_finSupNorm g a))

end FinSupNorm

section OrthogonalBlocks

private lemma norm_sum_sq_of_pairwise_inner_eq_zero {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype α]
    {v : α → H} (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) :
    ‖∑ a : α, v a‖ ^ 2 = ∑ a : α, ‖v a‖ ^ 2 := by
  classical
  have hinner : ⟪∑ a : α, v a, ∑ b : α, v b⟫_ℂ = ∑ a : α, ⟪v a, v a⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_eq_single a (fun b _ hba ↦ hv a b hba.symm)
      (fun h ↦ False.elim (h (Finset.mem_univ a)))
  have hre := congrArg RCLike.re hinner
  simpa only [map_sum, inner_self_eq_norm_sq] using hre

private lemma sum_norm_sq_starProjection_le {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype α]
    (Q : α → (H →L[ℂ] H)) (hQ : ∀ a, IsStarProjection (Q a))
    (hQ_orth : ∀ a b, a ≠ b → Q a ∘L Q b = 0) (x : H) :
    ∑ a : α, ‖Q a x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have horth : ∀ a b, a ≠ b → ⟪Q a x, Q b x⟫_ℂ = 0 := by
    intro a b hab
    rw [← ContinuousLinearMap.adjoint_inner_right, (hQ a).isSelfAdjoint.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, hQ_orth a b hab, zero_apply, inner_zero_right]
  rw [← norm_sum_sq_of_pairwise_inner_eq_zero horth]
  set s : H := ∑ a : α, Q a x
  have hs_inner : ⟪s, x⟫_ℂ = ⟪s, s⟫_ℂ := by
    simp only [s, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdiag : ⟪Q a x, x⟫_ℂ = ⟪Q a x, Q a x⟫_ℂ := by
      have hidem : Q a (Q a x) = Q a x :=
        ContinuousLinearMap.ext_iff.mp (hQ a).isIdempotentElem.eq x
      calc ⟪Q a x, x⟫_ℂ
          = ⟪Q a (Q a x), x⟫_ℂ := by rw [hidem]
        _ = ⟪(Q a).adjoint (Q a x), x⟫_ℂ := by rw [(hQ a).isSelfAdjoint.adjoint_eq]
        _ = ⟪Q a x, Q a x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left (Q a) x (Q a x)
    rw [hdiag]
    symm
    exact Finset.sum_eq_single a (fun b _ hba ↦ horth b a hba)
      (fun h ↦ False.elim (h (Finset.mem_univ a)))
  have hperp : ⟪s, x - s⟫_ℂ = 0 := by
    rw [inner_sub_right, hs_inner, sub_self]
  have hpyth : ‖x‖ ^ 2 = ‖s‖ ^ 2 + ‖x - s‖ ^ 2 := by
    have hadd : s + (x - s) = x := add_sub_cancel s x
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero s (x - s) hperp
    simp only [← sq] at h
    rwa [hadd] at h
  linarith [sq_nonneg ‖x - s‖]

/-- If a finite family of bounded operators `{T a}` on a Hilbert space has pairwise orthogonal
ranges and domains (`(T a).adjoint ∘L T b = 0` and `T a ∘L (T b).adjoint = 0` for `a ≠ b`), then
`‖∑ a, T a‖ ≤ finSupNorm T`. -/
theorem norm_sum_le_of_pairwise_orthogonal_range_domain {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype α]
    {T : α → (H →L[ℂ] H)}
    (hdom : ∀ a b, a ≠ b → (T a).adjoint ∘L T b = 0)
    (hran : ∀ a b, a ≠ b → T a ∘L (T b).adjoint = 0) :
    ‖∑ a : α, T a‖ ≤ finSupNorm T := by
  classical
  have hker_proj : ∀ a : α, (T a).ker.HasOrthogonalProjection := fun a ↦ by
    have hclosed : IsClosed ((T a).ker : Set H) := isClosed_singleton.preimage (T a).continuous
    have hcomp : CompleteSpace (T a).ker := hclosed.completeSpace_coe
    exact Submodule.HasOrthogonalProjection.ofCompleteSpace (T a).ker
  let Q : α → (H →L[ℂ] H) := fun a ↦
    have := hker_proj a
    (T a).kerᗮ.starProjection
  have hQ_proj : ∀ a, IsStarProjection (Q a) := fun a ↦ by
    have := hker_proj a
    exact isStarProjection_starProjection
  have hQ_orth : ∀ a b, a ≠ b → Q a ∘L Q b = 0 := by
    intro a b hab
    have hka := hker_proj a
    have hkb := hker_proj b
    have hker_orth : ∀ u ∈ (T a).kerᗮ, ∀ v ∈ (T b).kerᗮ, ⟪u, v⟫_ℂ = 0 := by
      have hsub1 : ∀ z : H, (T a).kerᗮ ≤ (ℂ ∙ (T b).adjoint z)ᗮ := by
        intro z
        rw [ContinuousLinearMap.orthogonal_ker]
        apply Submodule.topologicalClosure_minimal
        · rintro _ ⟨y, rfl⟩
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          change ⟪(T a).adjoint y, (T b).adjoint z⟫_ℂ = 0
          rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
            hran a b hab, zero_apply, inner_zero_right]
        · exact Submodule.isClosed_orthogonal _
      intro u hu v hv
      have hsub2 : (T b).kerᗮ ≤ (ℂ ∙ u)ᗮ := by
        rw [ContinuousLinearMap.orthogonal_ker]
        apply Submodule.topologicalClosure_minimal
        · rintro _ ⟨z, rfl⟩
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_eq_zero_symm]
          have hzu := hsub1 z hu
          rwa [Submodule.mem_orthogonal_singleton_iff_inner_left] at hzu
        · exact Submodule.isClosed_orthogonal _
      have hvu := hsub2 hv
      rwa [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_eq_zero_symm] at hvu
    ext x
    rw [ContinuousLinearMap.comp_apply, zero_apply]
    have ha_mem : Q a (Q b x) ∈ (T a).kerᗮ := Submodule.starProjection_apply_mem _ _
    have hb_mem : Q b x ∈ (T b).kerᗮ := Submodule.starProjection_apply_mem _ _
    have h1 : ⟪Q a (Q b x), Q b x⟫_ℂ = 0 := hker_orth _ ha_mem _ hb_mem
    have h2 : ⟪Q a (Q b x), Q a (Q b x)⟫_ℂ = 0 := by
      have hidem : Q a (Q a (Q b x)) = Q a (Q b x) :=
        ContinuousLinearMap.ext_iff.mp (hQ_proj a).isIdempotentElem.eq (Q b x)
      calc ⟪Q a (Q b x), Q a (Q b x)⟫_ℂ
          = ⟪Q a (Q b x), (Q a).adjoint (Q b x)⟫_ℂ := by
            rw [(hQ_proj a).isSelfAdjoint.adjoint_eq]
        _ = ⟪Q a (Q a (Q b x)), Q b x⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right (Q a) (Q a (Q b x)) (Q b x)
        _ = ⟪Q a (Q b x), Q b x⟫_ℂ := by rw [hidem]
        _ = 0 := h1
    exact inner_self_eq_zero.mp h2
  have hTQ : ∀ a : α, ∀ x : H, T a (Q a x) = T a x := by
    intro a x
    have hk := hker_proj a
    have hsplit : Q a x + (T a).kerᗮᗮ.starProjection x = x :=
      Submodule.starProjection_add_starProjection_orthogonal (K := (T a).kerᗮ) x
    set y : H := (T a).kerᗮᗮ.starProjection x
    have hy : y ∈ (T a).kerᗮᗮ := Submodule.starProjection_apply_mem (T a).kerᗮᗮ x
    rw [Submodule.orthogonal_orthogonal (K := (T a).ker)] at hy
    have hzero : T a y = 0 := hy
    have happ := congrArg (T a) hsplit
    rw [map_add, hzero, add_zero] at happ
    exact happ
  refine ContinuousLinearMap.opNorm_le_bound _ (finSupNorm_nonneg T) fun x ↦ ?_
  have hT_orth : ∀ a b, a ≠ b → ⟪T a x, T b x⟫_ℂ = 0 := by
    intro a b hab
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      hdom a b hab, zero_apply, inner_zero_right]
  have hsq : ‖(∑ a : α, T a) x‖ ^ 2 ≤ (finSupNorm T * ‖x‖) ^ 2 := by
    rw [sum_apply, norm_sum_sq_of_pairwise_inner_eq_zero hT_orth]
    calc ∑ a : α, ‖T a x‖ ^ 2
        = ∑ a : α, ‖T a (Q a x)‖ ^ 2 := by simp_rw [hTQ]
      _ ≤ ∑ a : α, (finSupNorm T * ‖Q a x‖) ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hle : ‖T a (Q a x)‖ ≤ finSupNorm T * ‖Q a x‖ :=
            ((T a).le_opNorm (Q a x)).trans
              (mul_le_mul_of_nonneg_right (norm_le_finSupNorm T a) (norm_nonneg _))
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = finSupNorm T ^ 2 * ∑ a : α, ‖Q a x‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ ≤ finSupNorm T ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_starProjection_le Q hQ_proj hQ_orth x)
            (sq_nonneg _)
      _ = (finSupNorm T * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (finSupNorm_nonneg T) (norm_nonneg x))).mp hsq

/-- If `{E a}` is a family of mutually orthogonal projections (`E a * E b = 0` for `a ≠ b`) and
each `T a` is supported on the block `E a` (`E a ∘L T a ∘L E a = T a`), then
`‖∑ a, T a‖ ≤ finSupNorm T`. -/
theorem norm_sum_le_of_orthogonal_blocks {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype α]
    {E T : α → (H →L[ℂ] H)}
    (hE : ∀ a, IsStarProjection (E a))
    (hE_orth : ∀ a b, a ≠ b → E a * E b = 0)
    (hT : ∀ a, E a ∘L T a ∘L E a = T a) :
    ‖∑ a : α, T a‖ ≤ finSupNorm T := by
  have hE_comp : ∀ a b, a ≠ b → E a ∘L E b = 0 := fun a b hab ↦ by
    rw [← ContinuousLinearMap.mul_def]
    exact hE_orth a b hab
  have hadj_block : ∀ a, (T a).adjoint = E a ∘L (T a).adjoint ∘L E a := fun a ↦ by
    conv_lhs => rw [← hT a]
    simp only [ContinuousLinearMap.adjoint_comp, (hE a).isSelfAdjoint.adjoint_eq,
      ContinuousLinearMap.comp_assoc]
  have hdom : ∀ a b, a ≠ b → (T a).adjoint ∘L T b = 0 := fun a b hab ↦ by
    rw [hadj_block a, ← hT b]
    calc (E a ∘L (T a).adjoint ∘L E a) ∘L (E b ∘L T b ∘L E b)
        = E a ∘L (T a).adjoint ∘L (E a ∘L E b) ∘L T b ∘L E b := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by
          rw [hE_comp a b hab]
          simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have hran : ∀ a b, a ≠ b → T a ∘L (T b).adjoint = 0 := fun a b hab ↦ by
    rw [← hT a, hadj_block b]
    calc (E a ∘L T a ∘L E a) ∘L (E b ∘L (T b).adjoint ∘L E b)
        = E a ∘L T a ∘L (E a ∘L E b) ∘L (T b).adjoint ∘L E b := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by
          rw [hE_comp a b hab]
          simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  exact norm_sum_le_of_pairwise_orthogonal_range_domain hdom hran

end OrthogonalBlocks

section ProjectionMonotonicity

/-- If `P` and `Q` are orthogonal projections with `P ≤ Q`, then `‖P x‖ ≤ ‖Q x‖` for all `x`. -/
theorem norm_apply_le_of_isStarProjection_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q : H →L[ℂ] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P ≤ Q) (x : H) : ‖P x‖ ≤ ‖Q x‖ := by
  have hnorm_sq : ∀ R : H →L[ℂ] H, IsStarProjection R → ‖R x‖ ^ 2 = (⟪R x, x⟫_ℂ).re := by
    intro R hR
    have hidem : R (R x) = R x := ContinuousLinearMap.ext_iff.mp hR.isIdempotentElem.eq x
    have hinner : ⟪R x, x⟫_ℂ = ⟪R x, R x⟫_ℂ := by
      calc ⟪R x, x⟫_ℂ
          = ⟪R (R x), x⟫_ℂ := by rw [hidem]
        _ = ⟪R.adjoint (R x), x⟫_ℂ := by rw [hR.isSelfAdjoint.adjoint_eq]
        _ = ⟪R x, R x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left R x (R x)
    rw [hinner]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (R x)).symm
  have hpos : 0 ≤ (⟪(Q - P) x, x⟫_ℂ).re :=
    (ContinuousLinearMap.le_def.mp hPQ).re_inner_nonneg_left x
  simp only [sub_apply, inner_sub_left, Complex.sub_re, sub_nonneg] at hpos
  rw [← hnorm_sq P hP, ← hnorm_sq Q hQ] at hpos
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hpos

/-- Product norm monotonicity for orthogonal projections: if `P₁ ≤ Q₁` and `P₂ ≤ Q₂` are
orthogonal projections, then `‖P₁ ∘L P₂‖ ≤ ‖Q₁ ∘L Q₂‖`. -/
theorem norm_comp_le_of_isStarProjection_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P₁ Q₁ P₂ Q₂ : H →L[ℂ] H}
    (hP₁ : IsStarProjection P₁) (hQ₁ : IsStarProjection Q₁)
    (hP₂ : IsStarProjection P₂) (hQ₂ : IsStarProjection Q₂)
    (h₁ : P₁ ≤ Q₁) (h₂ : P₂ ≤ Q₂) :
    ‖P₁ ∘L P₂‖ ≤ ‖Q₁ ∘L Q₂‖ := by
  have hleft : ∀ A B R : H →L[ℂ] H, IsStarProjection A → IsStarProjection B → A ≤ B →
      ‖A ∘L R‖ ≤ ‖B ∘L R‖ := by
    intro A B R hA hB hAB
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (B ∘L R)) fun x ↦ ?_
    calc ‖(A ∘L R) x‖ = ‖A (R x)‖ := rfl
      _ ≤ ‖B (R x)‖ := norm_apply_le_of_isStarProjection_le hA hB hAB (R x)
      _ = ‖(B ∘L R) x‖ := rfl
      _ ≤ ‖B ∘L R‖ * ‖x‖ := (B ∘L R).le_opNorm x
  have hadj_eq : ∀ A B : H →L[ℂ] H, IsStarProjection A → IsStarProjection B →
      ‖A ∘L B‖ = ‖B ∘L A‖ := by
    intro A B hA hB
    calc ‖A ∘L B‖ = ‖(A ∘L B).adjoint‖ := (ContinuousLinearMap.adjoint.norm_map _).symm
      _ = ‖B.adjoint ∘L A.adjoint‖ := by rw [ContinuousLinearMap.adjoint_comp]
      _ = ‖B ∘L A‖ := by rw [hA.isSelfAdjoint.adjoint_eq, hB.isSelfAdjoint.adjoint_eq]
  calc ‖P₁ ∘L P₂‖
      ≤ ‖Q₁ ∘L P₂‖ := hleft P₁ Q₁ P₂ hP₁ hQ₁ h₁
    _ = ‖P₂ ∘L Q₁‖ := hadj_eq Q₁ P₂ hQ₁ hP₂
    _ ≤ ‖Q₂ ∘L Q₁‖ := hleft P₂ Q₂ Q₁ hP₂ hQ₂ h₂
    _ = ‖Q₁ ∘L Q₂‖ := hadj_eq Q₂ Q₁ hQ₂ hQ₁

end ProjectionMonotonicity

section TomamichelFehr

/-- **Tomamichel–Fehr norm-of-sum inequality** for positive operators: if `{P i}` is a finite
family of positive operators on a Hilbert space and `{π j}` is a family of mutually orthogonal
permutations on `ι`, then
`‖∑ i, P i‖ ≤ ∑ j, finSupNorm (fun i ↦ (P i).posSqrt ∘L (P (π j i)).posSqrt)`. -/
theorem norm_sum_le_of_mutuallyOrthogonalPerms {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
    {P : ι → (H →L[ℂ] H)} (hP : ∀ i, 0 ≤ P i)
    {π : ι → Equiv.Perm ι} (hπ : MutuallyOrthogonalPerms π) :
    ‖∑ i : ι, P i‖ ≤ ∑ j : ι, finSupNorm (fun i ↦ (P i).posSqrt ∘L (P (π j i)).posSqrt) := by
  classical
  let S : ι → (H →L[ℂ] H) := fun i ↦ (P i).posSqrt
  have hS_adj : ∀ i, (S i).adjoint = S i := fun i ↦ ContinuousLinearMap.adjoint_posSqrt (P i)
  have hS_sq : ∀ i, S i ∘L S i = P i := fun i ↦ ContinuousLinearMap.posSqrt_comp_posSqrt (hP i)
  let Mlin : H →ₗ[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ S i v)
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp }
  let M : H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
    ⟨Mlin, (PiLp.continuous_toLp 2 (fun _ : ι ↦ H)).comp (continuous_pi fun i ↦ (S i).continuous)⟩
  have hMadj : ∀ w : PiLp 2 (fun _ : ι ↦ H), M.adjoint w = ∑ i : ι, S i (w i) := by
    intro w
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪w i, S i v⟫_ℂ = ⟪S i (w i), v⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, hS_adj i]
  have hMM : M.adjoint ∘L M = ∑ i : ι, P i := by
    ext v
    rw [ContinuousLinearMap.comp_apply, hMadj (M v), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change S i (S i v) = P i v
    rw [← ContinuousLinearMap.comp_apply, hS_sq i]
  have hnorm_eq : ‖∑ i : ι, P i‖ = ‖M ∘L M.adjoint‖ := by
    have h1 : ‖M ∘L M.adjoint‖ = ‖M.adjoint‖ * ‖M.adjoint‖ := by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using
        ContinuousLinearMap.norm_adjoint_comp_self M.adjoint
    rw [← hMM, ContinuousLinearMap.norm_adjoint_comp_self, h1,
      ContinuousLinearMap.adjoint.norm_map]
  have hcol_bij : ∀ i : ι, Function.Bijective (fun j : ι ↦ π j i) := fun i ↦
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h ↦ by
      by_contra hne
      exact hπ hne i h, rfl⟩
  let σ : ι → Equiv.Perm ι := fun i ↦ Equiv.ofBijective (fun j ↦ π j i) (hcol_bij i)
  let T : ι → (PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) := fun j ↦
    ⟨{ toFun := fun w ↦ WithLp.toLp 2 (fun i ↦ (S i ∘L S (π j i)) (w (π j i)))
       map_add' := fun u v ↦ by ext i; simp
       map_smul' := fun c v ↦ by ext i; simp },
     (PiLp.continuous_toLp 2 (fun _ : ι ↦ H)).comp
       (continuous_pi fun i ↦
         (S i ∘L S (π j i)).continuous.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ H) (π j i)))⟩
  have hdecomp : M ∘L M.adjoint = ∑ j : ι, T j := by
    ext w i
    rw [ContinuousLinearMap.comp_apply, sum_apply]
    change S i (M.adjoint w) = (WithLp.ofLp (∑ j : ι, T j w)) i
    rw [WithLp.ofLp_sum, Finset.sum_apply, hMadj w, map_sum]
    symm
    exact Fintype.sum_equiv (σ i)
      (fun j ↦ (WithLp.ofLp (T j w)) i)
      (fun k ↦ S i (S k (w k)))
      fun j ↦ rfl
  have hT_bound : ∀ j : ι, ‖T j‖ ≤ finSupNorm (fun i ↦ S i ∘L S (π j i)) := fun j ↦ by
    let C := finSupNorm (fun i ↦ S i ∘L S (π j i))
    refine ContinuousLinearMap.opNorm_le_bound _ (finSupNorm_nonneg _) fun w ↦ ?_
    have hsq : ‖T j w‖ ^ 2 ≤ (C * ‖w‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ (T j w)]
      calc ∑ i : ι, ‖(T j w) i‖ ^ 2
          = ∑ i : ι, ‖(S i ∘L S (π j i)) (w (π j i))‖ ^ 2 := rfl
        _ ≤ ∑ i : ι, (C * ‖w (π j i)‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : ‖(S i ∘L S (π j i)) (w (π j i))‖ ≤ C * ‖w (π j i)‖ :=
              ((S i ∘L S (π j i)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right
                  (norm_le_finSupNorm (fun k ↦ S k ∘L S (π j k)) i) (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = C ^ 2 * ∑ i : ι, ‖w (π j i)‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ = C ^ 2 * ∑ k : ι, ‖w k‖ ^ 2 := by
            congr 1
            exact Equiv.sum_comp (π j) (fun k ↦ ‖w k‖ ^ 2)
        _ = (C * ‖w‖) ^ 2 := by
            rw [mul_pow, ← PiLp.norm_sq_eq_of_L2 _ w]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (finSupNorm_nonneg _) (norm_nonneg _))).mp hsq
  calc ‖∑ i : ι, P i‖
      = ‖M ∘L M.adjoint‖ := hnorm_eq
    _ = ‖∑ j : ι, T j‖ := by rw [hdecomp]
    _ ≤ ∑ j : ι, ‖T j‖ := norm_sum_le _ _
    _ ≤ ∑ j : ι, finSupNorm (fun i ↦ S i ∘L S (π j i)) :=
        Finset.sum_le_sum fun j _ ↦ hT_bound j

/-- Specialization of the Tomamichel–Fehr norm-of-sum inequality to orthogonal projections: if
`{P i}` is a finite family of orthogonal projections and `{π j}` is a family of mutually
orthogonal permutations on `ι`, then
`‖∑ i, P i‖ ≤ ∑ j, finSupNorm (fun i ↦ P i ∘L P (π j i))`. -/
theorem norm_sum_le_of_isStarProjection_of_mutuallyOrthogonalPerms {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
    {P : ι → (H →L[ℂ] H)} (hP : ∀ i, IsStarProjection (P i))
    {π : ι → Equiv.Perm ι} (hπ : MutuallyOrthogonalPerms π) :
    ‖∑ i : ι, P i‖ ≤ ∑ j : ι, finSupNorm (fun i ↦ P i ∘L P (π j i)) := by
  have hpos : ∀ i, 0 ≤ P i := fun i ↦
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection (hP i))
  have h := norm_sum_le_of_mutuallyOrthogonalPerms hpos hπ
  have hsqrt : ∀ i, (P i).posSqrt = P i := fun i ↦
    ContinuousLinearMap.posSqrt_of_isStarProjection (hP i)
  simpa only [hsqrt] using h

end TomamichelFehr

end Papers.arxiv_2501_17736
