module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "Parametric General
   Fractional Calculus: Nonlocal Operators Acting on Function with Respect to Another Function",
   arXiv:2509.12218 (v1), https://arxiv.org/abs/2509.12218, DOI:
   https://doi.org/10.1007/s40314-024-02725-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12218.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import PaperLib.Analysis.SpecialFunctions.CaputoLimit

/-!
# Conjugation, Semigroup, RL–Caputo Relations, and Order Limits for Parametric GF Operators

Formalizes Sections 3.2 (Example B order limits), 3.3, 3.4, and 3.5 (Propositions 2–7) of Vasily
E. Tarasov, *Parametric General Fractional Calculus: Nonlocal Operators Acting on Function with
Respect to Another Function* (`arXiv:2509.12218v1`, Computational and Applied Mathematics 43
(2024) 183):

- Section 3.3, Proposition 2: representation of finite-interval GFIs $I_{a+}^{(M)}$ and
  $I_{b-}^{(M)}$ via the $[0, b - a]$-GFI $I_{0+}^{(M)}$ and affine shift/reflection operators.
- Section 3.4, Proposition 3: conjugation of parametric GFIs with
  finite-interval GFIs via $Q_g$ and $Q_g^{-1}$:
  $I_{a+, g}^{(M)} = Q_g I_{g(a)+}^{(M)} Q_g^{-1}$ and
  $I_{b-, g}^{(M)} = Q_g I_{g(b)-}^{(M)} Q_g^{-1}$.
- Section 3.4, Proposition 4: semigroup property of left- and right-sided parametric GFIs under
  Laplace convolution $M_1 * M_2$.
- Section 3.5, Propositions 5–6: conjugation of
  parametric Riemann–Liouville and Caputo GFDs with finite-interval GFDs via $Q_g$ and $Q_g^{-1}$.
- Section 3.5, Proposition 7: sharp repaired RL–Caputo relation with
  boundary terms $K(g(x) - g(a)) f(a)$ and $K(g(b) - g(x)) f(b)$, together with genuine-carrier
  counterexamples refuting the literal printed boundary evaluations $f(g(a))$ and $f(g(b))$.
- Section 3.2, Example B: order-$1^-$ limits $\lim_{\alpha \to 1^-} (D_{a+,g}^{(h_{1-\alpha})} f)(x)
  = f'(x)/g'(x)$ and $\lim_{\alpha \to 1^-} (D_{b-,g}^{(h_{1-\alpha})} f)(x) = -f'(x)/g'(x)$.

## Main declarations

- `Papers.arxiv_2509_12218.leftGFI_eq_substOp_leftGFI_zero`,
  `Papers.arxiv_2509_12218.rightGFI_eq_substOp_leftGFI_zero`
- `Papers.arxiv_2509_12218.paramLeftGFI_eq_substOp_leftGFI`,
  `Papers.arxiv_2509_12218.paramRightGFI_eq_substOp_rightGFI`
- `Papers.arxiv_2509_12218.paramLeftGFI_paramLeftGFI`,
  `Papers.arxiv_2509_12218.paramRightGFI_paramRightGFI`
- `Papers.arxiv_2509_12218.paramLeftGFDRL_eq_substOp_leftGFDRL`,
  `Papers.arxiv_2509_12218.paramRightGFDRL_eq_substOp_rightGFDRL`
- `Papers.arxiv_2509_12218.paramLeftGFDCaputo_eq_substOp_leftGFDCaputo`,
  `Papers.arxiv_2509_12218.paramRightGFDCaputo_eq_substOp_rightGFDCaputo`
- `Papers.arxiv_2509_12218.paramLeftGFDRL_eq_paramLeftGFDCaputo_add`,
  `Papers.arxiv_2509_12218.paramRightGFDRL_eq_paramRightGFDCaputo_add`
- `Papers.arxiv_2509_12218.rl_caputo_left_literal_counterexample`,
  `Papers.arxiv_2509_12218.rl_caputo_right_literal_counterexample`
- `Papers.arxiv_2509_12218.tendsto_paramLeftGFDRL_powerKernel_nhdsLT_one`,
  `Papers.arxiv_2509_12218.tendsto_paramRightGFDRL_powerKernel_nhdsLT_one`

## Source correspondence

* `+Parametric_GFC_ARXIV.tex` (`arXiv:2509.12218v1`):
  - Section 3.2, Example B (L704–714): `tendsto_paramLeftGFDRL_powerKernel_nhdsLT_one`,
    `tendsto_paramRightGFDRL_powerKernel_nhdsLT_one`.
  - Section 3.3, Proposition 2 (L778–800): `leftGFI_eq_substOp_leftGFI_zero`,
    `rightGFI_eq_substOp_leftGFI_zero`.
  - Section 3.4, Proposition 3 (L858–878):
    `paramLeftGFI_eq_substOp_leftGFI`, `paramRightGFI_eq_substOp_rightGFI`.
  - Section 3.4, Proposition 4 (L946–964): `paramLeftGFI_paramLeftGFI`,
    `paramRightGFI_paramRightGFI`, `paramLeftGFI_paramLeftGFI_of_isLuchkoPair`,
    `paramRightGFI_paramRightGFI_of_isLuchkoPair`.
  - Section 3.5, Proposition 5 (L1011–1030):
    `paramLeftGFDRL_eq_substOp_leftGFDRL`, `paramRightGFDRL_eq_substOp_rightGFDRL`.
  - Section 3.5, Proposition 6 (L1064–1083):
    `paramLeftGFDCaputo_eq_substOp_leftGFDCaputo`,
    `paramRightGFDCaputo_eq_substOp_rightGFDCaputo`.
  - Section 3.5, Proposition 7 (L1128–1151):
    `paramLeftGFDRL_eq_paramLeftGFDCaputo_add`, `paramRightGFDRL_eq_paramRightGFDCaputo_add`,
    `rl_caputo_left_literal_counterexample`, `rl_caputo_right_literal_counterexample`.

## Formalization Notes

Proposition 7 (L1138–1151) prints boundary values $f(g(a))$ and $f(g(b))$
instead of $f(a) = (Q_g^{-1} f)(g(a))$ and $f(b) = (Q_g^{-1} f)(g(b))$. Both literal statements
are refuted under all standing hypotheses in `rl_caputo_left_literal_counterexample` and
`rl_caputo_right_literal_counterexample`, and the sharp repaired identities are proved in
`paramLeftGFDRL_eq_paramLeftGFDCaputo_add` and `paramRightGFDRL_eq_paramRightGFDCaputo_add`.
See `README.md#formalization-notes`.
-/

public section

open Filter Set MeasureTheory PaperLib.MeasureTheory
open scoped Topology

namespace Papers.arxiv_2509_12218

/-! ### Private Geometry Helpers -/

private lemma image_Ioo_right {g : ℝ → ℝ} {a b x : ℝ} (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    g '' Ioo x b = Ioo (g x) (g b) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu_cc : u ∈ Icc a b := ⟨hx.1.trans hu.1.le, hu.2.le⟩
    exact ⟨hg.strictMonoOn hx hu_cc hu.1,
      hg.strictMonoOn hu_cc ⟨hg.lt.le, le_rfl⟩ hu.2⟩
  · intro hy
    have hy_cc : y ∈ Icc (g a) (g b) :=
      ⟨(hg.strictMonoOn.monotoneOn ⟨le_rfl, hg.lt.le⟩ hx hx.1).trans hy.1.le, hy.2.le⟩
    refine ⟨IsPsiScale.invFun g a b y, ⟨?_, ?_⟩, hg.apply_invFun hy_cc⟩
    · have h1 := hg.strictMonoOn_invFun
        ⟨hg.strictMonoOn.monotoneOn ⟨le_rfl, hg.lt.le⟩ hx hx.1,
          hg.strictMonoOn.monotoneOn hx ⟨hg.lt.le, le_rfl⟩ hx.2⟩ hy_cc hy.1
      rwa [hg.invFun_apply hx] at h1
    · have h2 := hg.strictMonoOn_invFun hy_cc ⟨hg.map_lt.le, le_rfl⟩ hy.2
      rwa [hg.invFun_right] at h2

private lemma rightGFI_congr {M : ℝ → ℝ} {b x : ℝ} {f₁ f₂ : ℝ → ℝ} (hxb : x ≤ b)
    (h : EqOn f₁ f₂ (Ioo x b)) : rightGFI M b f₁ x = rightGFI M b f₂ x := by
  rw [rightGFI_apply, rightGFI_apply, intervalIntegral.integral_of_le hxb,
    intervalIntegral.integral_of_le hxb, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [h hu]

private lemma differentiableAt_rightGFI {K f : ℝ → ℝ} {c d y : ℝ}
    (hK : MemLuchkoLeft 0 (d - c) K) (hf : MemLuchkoC1Right c d f) (hy : y ∈ Ioo c d) :
    DifferentiableAt ℝ (rightGFI K d f) y := by
  have hrev : MemLuchkoC1Left c d (fun t ↦ f (c + d - t)) :=
    (memLuchkoC1Right_iff_rev).mp hf
  have hC1 : MemLuchkoC1Left c d (leftGFI K c (fun t ↦ f (c + d - t))) :=
    memLuchkoC1Left_leftGFI hK hrev
  have hmem : c + d - y ∈ Ioo c d := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hdiff_left : DifferentiableAt ℝ (leftGFI K c (fun t ↦ f (c + d - t))) (c + d - y) :=
    ((memLuchkoC1Left_iff).mp hC1).2.1 _ hmem
  have hcomp : DifferentiableAt ℝ
      (fun t ↦ leftGFI K c (fun s ↦ f (c + d - s)) (c + d - t)) y :=
    hdiff_left.comp y ((differentiableAt_const (c + d)).sub differentiableAt_id)
  have heq : rightGFI K d f = fun t ↦ leftGFI K c (fun s ↦ f (c + d - s)) (c + d - t) := by
    ext t; exact rightGFI_eq_leftGFI_rev K c d f t
  rwa [heq]

/-! ### Section 3.3: Proposition 2 (GF Operators on $(a, b)$ and $[0, b - a]$) -/

section Prop2

/-- **Proposition 2** (left-sided, Section 3.3, L778–788):
$(I_{a+}^{(M)} f)(x) = (Q_g (I_{0+}^{(M)} Q_g^{-1} f))(x)$ with $g(t) = t - a$ and
$(Q_g^{-1} f)(\xi) = f(\xi + a)$. -/
theorem leftGFI_eq_substOp_leftGFI_zero (M f : ℝ → ℝ) (a x : ℝ) :
    leftGFI M a f x = substOp (fun t ↦ t - a) (leftGFI M 0 (fun ξ ↦ f (ξ + a))) x := by
  rw [leftGFI_apply, substOp_apply, leftGFI_apply]
  simp_rw [smul_eq_mul]
  have hsub := intervalIntegral.integral_comp_add_right
    (fun u ↦ M (x - u) * f u) a (a := 0) (b := x - a)
  simp only [zero_add, sub_add_cancel] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  congr 2
  ring

/-- **Proposition 2** (right-sided, Section 3.3, L790–799):
$(I_{b-}^{(M)} f)(x) = (Q_g (I_{0+}^{(M)} Q_g^{-1} f))(x)$ with $g(t) = b - t$ and
$(Q_g^{-1} f)(\xi) = f(b - \xi)$. -/
theorem rightGFI_eq_substOp_leftGFI_zero (M f : ℝ → ℝ) (b x : ℝ) :
    rightGFI M b f x = substOp (fun t ↦ b - t) (leftGFI M 0 (fun ξ ↦ f (b - ξ))) x := by
  rw [rightGFI_apply, substOp_apply, leftGFI_apply]
  simp_rw [smul_eq_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u ↦ M (u - x) * f u) b (a := 0) (b := b - x)
  simp only [sub_zero, sub_sub_cancel] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  congr 2
  ring

end Prop2

/-! ### Section 3.4: Propositions 3 and 4 (Conjugation and Semigroup of Parametric GFIs) -/

section Prop3And4

/-- **Proposition 3** (left-sided, L858–870):
$(I_{a+, g}^{(M)} f)(x) = (Q_g (I_{g(a)+}^{(M)} Q_g^{-1} f))(x)$ for $x \in [a, b]$. -/
theorem paramLeftGFI_eq_substOp_leftGFI {M g f : ℝ → ℝ} {a b x : ℝ}
    (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    paramLeftGFI M a g f x = substOp g (leftGFI M (g a) (substInvOp g a b f)) x := by
  have hga_le : g a ≤ g x := hg.strictMonoOn.monotoneOn ⟨le_rfl, hg.lt.le⟩ hx hx.1
  rw [paramLeftGFI_apply, substOp_apply, leftGFI_apply,
    intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hga_le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← hg.image_Ioo hx]
  have hderiv : ∀ u ∈ Ioo a x, HasDerivWithinAt g (deriv g u) (Ioo a x) u := fun u hu ↦
    (hg.hasDerivAt_of_mem_Ioo ⟨hu.1, hu.2.trans_le hx.2⟩).hasDerivWithinAt
  have hinj : InjOn g (Ioo a x) :=
    hg.injOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu_cc : u ∈ Icc a b := ⟨hu.1.le, hu.2.le.trans hx.2⟩
  rw [abs_of_pos (hg.deriv_pos u hu_cc), substInvOp_apply, hg.invFun_apply hu_cc,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Proposition 3** (right-sided, L858–878):
$(I_{b-, g}^{(M)} f)(x) = (Q_g (I_{g(b)-}^{(M)} Q_g^{-1} f))(x)$ for $x \in [a, b]$. -/
theorem paramRightGFI_eq_substOp_rightGFI {M g f : ℝ → ℝ} {a b x : ℝ}
    (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    paramRightGFI M b g f x = substOp g (rightGFI M (g b) (substInvOp g a b f)) x := by
  have hgx_le : g x ≤ g b := hg.strictMonoOn.monotoneOn hx ⟨hg.lt.le, le_rfl⟩ hx.2
  rw [paramRightGFI_apply, substOp_apply, rightGFI_apply,
    intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hgx_le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← image_Ioo_right hg hx]
  have hderiv : ∀ u ∈ Ioo x b, HasDerivWithinAt g (deriv g u) (Ioo x b) u := fun u hu ↦
    (hg.hasDerivAt_of_mem_Ioo ⟨hx.1.trans_lt hu.1, hu.2⟩).hasDerivWithinAt
  have hinj : InjOn g (Ioo x b) :=
    hg.injOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hx.1))
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu_cc : u ∈ Icc a b := ⟨hx.1.trans hu.1.le, hu.2.le⟩
  rw [abs_of_pos (hg.deriv_pos u hu_cc), substInvOp_apply, hg.invFun_apply hu_cc,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Proposition 4** (left-sided semigroup property, Section 3.4, L946–958):
$(I_{a+, g}^{(M_1)} I_{a+, g}^{(M_2)} f)(x) = (I_{a+, g}^{(M_1 * M_2)} f)(x)$ for
$M_1, M_2 \in C_{-1}(0, g(b) - g(a)]$ and $f \in C_{-1, g}(a, b]$. -/
theorem paramLeftGFI_paramLeftGFI {M₁ M₂ g f : ℝ → ℝ} {a b x : ℝ}
    (hM₁ : MemLuchkoLeft 0 (g b - g a) M₁) (hM₂ : MemLuchkoLeft 0 (g b - g a) M₂)
    (hg : IsPsiScale g a b) (hf : MemParamLuchkoLeft g a b f) (hx : x ∈ Icc a b) :
    paramLeftGFI M₁ a g (paramLeftGFI M₂ a g f) x =
      paramLeftGFI (laplaceConv M₁ M₂) a g f x := by
  have hgx_cc : g x ∈ Icc (g a) (g b) := hg.image_Icc ▸ mem_image_of_mem g hx
  rw [paramLeftGFI_eq_substOp_leftGFI hg hx, paramLeftGFI_eq_substOp_leftGFI hg hx,
    substOp_apply, substOp_apply]
  have hcongr : leftGFI M₁ (g a) (substInvOp g a b (paramLeftGFI M₂ a g f)) (g x) =
      leftGFI M₁ (g a) (leftGFI M₂ (g a) (substInvOp g a b f)) (g x) := by
    refine leftGFI_congr hgx_cc.1 fun y hy ↦ ?_
    have hy_cc : y ∈ Icc (g a) (g b) := ⟨hy.1.le, hy.2.le.trans hgx_cc.2⟩
    rw [substInvOp_apply, paramLeftGFI_eq_substOp_leftGFI hg (hg.invFun_mem_Icc hy_cc),
      substOp_apply, hg.apply_invFun hy_cc]
  rw [hcongr]
  exact leftGFI_leftGFI hM₁ hM₂ ((memParamLuchkoLeft_iff_substInvOp hg).mp hf) hgx_cc

/-- **Proposition 4** (right-sided semigroup property, Section 3.4, L946–964):
$(I_{b-, g}^{(M_1)} I_{b-, g}^{(M_2)} f)(x) = (I_{b-, g}^{(M_1 * M_2)} f)(x)$ for
$M_1, M_2 \in C_{-1}(0, g(b) - g(a)]$ and $f \in C_{-1, g}[a, b)$. -/
theorem paramRightGFI_paramRightGFI {M₁ M₂ g f : ℝ → ℝ} {a b x : ℝ}
    (hM₁ : MemLuchkoLeft 0 (g b - g a) M₁) (hM₂ : MemLuchkoLeft 0 (g b - g a) M₂)
    (hg : IsPsiScale g a b) (hf : MemParamLuchkoRight g a b f) (hx : x ∈ Icc a b) :
    paramRightGFI M₁ b g (paramRightGFI M₂ b g f) x =
      paramRightGFI (laplaceConv M₁ M₂) b g f x := by
  have hgx_cc : g x ∈ Icc (g a) (g b) := hg.image_Icc ▸ mem_image_of_mem g hx
  rw [paramRightGFI_eq_substOp_rightGFI hg hx, paramRightGFI_eq_substOp_rightGFI hg hx,
    substOp_apply, substOp_apply]
  have hcongr : rightGFI M₁ (g b) (substInvOp g a b (paramRightGFI M₂ b g f)) (g x) =
      rightGFI M₁ (g b) (rightGFI M₂ (g b) (substInvOp g a b f)) (g x) := by
    refine rightGFI_congr hgx_cc.2 fun y hy ↦ ?_
    have hy_cc : y ∈ Icc (g a) (g b) := ⟨hgx_cc.1.trans hy.1.le, hy.2.le⟩
    rw [substInvOp_apply, paramRightGFI_eq_substOp_rightGFI hg (hg.invFun_mem_Icc hy_cc),
      substOp_apply, hg.apply_invFun hy_cc]
  rw [hcongr]
  exact rightGFI_rightGFI hM₁ hM₂ ((memParamLuchkoRight_iff_substInvOp hg).mp hf) hgx_cc

/-- **Proposition 4** (left-sided, Luchko-pair form as stated in L948–958). -/
theorem paramLeftGFI_paramLeftGFI_of_isLuchkoPair {M₁ K₁ M₂ K₂ g f : ℝ → ℝ} {a b x : ℝ}
    (h1 : IsLuchkoPair M₁ K₁) (h2 : IsLuchkoPair M₂ K₂)
    (hg : IsParametricScale g a b) (hf : MemParamLuchkoLeft g a b f) (hx : x ∈ Icc a b) :
    paramLeftGFI M₁ a g (paramLeftGFI M₂ a g f) x =
      paramLeftGFI (laplaceConv M₁ M₂) a g f x :=
  paramLeftGFI_paramLeftGFI (isLuchkoPairOn_iff.mp (h1.on (g b - g a))).1
    (isLuchkoPairOn_iff.mp (h2.on (g b - g a))).1 hg.isPsiScale hf hx

/-- **Proposition 4** (right-sided, Luchko-pair form as stated in L948–964). -/
theorem paramRightGFI_paramRightGFI_of_isLuchkoPair {M₁ K₁ M₂ K₂ g f : ℝ → ℝ} {a b x : ℝ}
    (h1 : IsLuchkoPair M₁ K₁) (h2 : IsLuchkoPair M₂ K₂)
    (hg : IsParametricScale g a b) (hf : MemParamLuchkoRight g a b f) (hx : x ∈ Icc a b) :
    paramRightGFI M₁ b g (paramRightGFI M₂ b g f) x =
      paramRightGFI (laplaceConv M₁ M₂) b g f x :=
  paramRightGFI_paramRightGFI (isLuchkoPairOn_iff.mp (h1.on (g b - g a))).1
    (isLuchkoPairOn_iff.mp (h2.on (g b - g a))).1 hg.isPsiScale hf hx

end Prop3And4

/-! ### Section 3.5: Propositions 5, 6, and 7 (Conjugation and RL–Caputo Relations) -/

section Prop5To7

/-- **Proposition 5** (left-sided, L1011–1023):
$(D_{a+, g}^{(K)} f)(x) = (Q_g (D_{g(a)+}^{(K)} Q_g^{-1} f))(x)$ for $f \in C^1_{-1, g}(a, b]$
and $x \in (a, b)$. -/
theorem paramLeftGFDRL_eq_substOp_leftGFDRL {K g f : ℝ → ℝ} {a b x : ℝ}
    (hK : MemLuchkoLeft 0 (g b - g a) K) (hg : IsPsiScale g a b)
    (hf : MemParamLuchkoC1Left g a b f) (hx : x ∈ Ioo a b) :
    paramLeftGFDRL K a g f x = substOp g (leftGFDRL K (g a) (substInvOp g a b f)) x := by
  have hf_inv : MemLuchkoC1Left (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Left_iff_substInvOp hg).mp hf
  have hI_C1 : MemLuchkoC1Left (g a) (g b) (leftGFI K (g a) (substInvOp g a b f)) :=
    memLuchkoC1Left_leftGFI hK hf_inv
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  have hdiff : DifferentiableAt ℝ (leftGFI K (g a) (substInvOp g a b f)) (g x) :=
    ((memLuchkoC1Left_iff).mp hI_C1).2.1 (g x) hgx_oo
  have heq : paramLeftGFI K a g f =ᶠ[𝓝 x]
      substOp g (leftGFI K (g a) (substInvOp g a b f)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact paramLeftGFI_eq_substOp_leftGFI hg (Ioo_subset_Icc_self hu)
  rw [paramLeftGFDRL_apply, heq.deriv_eq, paramDeriv_substOp_eq_substOp_deriv hg hx hdiff,
    substOp_apply, substOp_apply, leftGFDRL_apply]

/-- **Proposition 5** (right-sided, L1011–1030):
$(D_{b-, g}^{(K)} f)(x) = (Q_g (D_{g(b)-}^{(K)} Q_g^{-1} f))(x)$ for $f \in C^1_{-1, g}[a, b)$
and $x \in (a, b)$. -/
theorem paramRightGFDRL_eq_substOp_rightGFDRL {K g f : ℝ → ℝ} {a b x : ℝ}
    (hK : MemLuchkoLeft 0 (g b - g a) K) (hg : IsPsiScale g a b)
    (hf : MemParamLuchkoC1Right g a b f) (hx : x ∈ Ioo a b) :
    paramRightGFDRL K b g f x = substOp g (rightGFDRL K (g b) (substInvOp g a b f)) x := by
  have hf_inv : MemLuchkoC1Right (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Right_iff_substInvOp hg).mp hf
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  have hdiff : DifferentiableAt ℝ (rightGFI K (g b) (substInvOp g a b f)) (g x) :=
    differentiableAt_rightGFI hK hf_inv hgx_oo
  have heq : paramRightGFI K b g f =ᶠ[𝓝 x]
      substOp g (rightGFI K (g b) (substInvOp g a b f)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact paramRightGFI_eq_substOp_rightGFI hg (Ioo_subset_Icc_self hu)
  rw [paramRightGFDRL_apply, heq.deriv_eq, neg_mul,
    paramDeriv_substOp_eq_substOp_deriv hg hx hdiff, substOp_apply, substOp_apply,
    rightGFDRL_apply]

/-- **Proposition 6** (left-sided, L1064–1076):
$(D_{a+, g}^{(K),*} f)(x) = (Q_g (D_{g(a)+}^{(K),*} Q_g^{-1} f))(x)$ for $f \in C^1_{-1, g}(a, b]$
and $x \in [a, b]$. -/
theorem paramLeftGFDCaputo_eq_substOp_leftGFDCaputo {K g f : ℝ → ℝ} {a b x : ℝ}
    (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Left g a b f) (hx : x ∈ Icc a b) :
    paramLeftGFDCaputo K a g f x =
      substOp g (leftGFDCaputo K (g a) (substInvOp g a b f)) x := by
  have hf_inv : MemLuchkoC1Left (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Left_iff_substInvOp hg).mp hf
  have hga_le : g a ≤ g x := hg.strictMonoOn.monotoneOn ⟨le_rfl, hg.lt.le⟩ hx hx.1
  rw [paramLeftGFDCaputo_eq_paramLeftGFI hg hx, paramLeftGFI_eq_substOp_leftGFI hg hx,
    substOp_apply, substOp_apply, leftGFDCaputo_apply, leftGFI_apply,
    intervalIntegral.integral_of_le hga_le, intervalIntegral.integral_of_le hga_le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hy_oo : y ∈ Ioo (g a) (g b) :=
    ⟨hy.1, hy.2.trans_le (hg.strictMonoOn.monotoneOn hx ⟨hg.lt.le, le_rfl⟩ hx.2)⟩
  have hu_oo : IsPsiScale.invFun g a b y ∈ Ioo a b := hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy_oo
  have hdiff_inv : DifferentiableAt ℝ (substInvOp g a b f) y :=
    ((memLuchkoC1Left_iff).mp hf_inv).2.1 y hy_oo
  have heq_f : f =ᶠ[𝓝 (IsPsiScale.invFun g a b y)] substOp g (substInvOp g a b f) := by
    filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with u hu
    exact (substOp_substInvOp hg (Ioo_subset_Icc_self hu) f).symm
  have hchain := paramDeriv_substOp_eq_substOp_deriv hg hu_oo
    (by rwa [hg.apply_invFun (Ioo_subset_Icc_self hy_oo)])
  rw [substInvOp_apply, heq_f.deriv_eq, hchain, substOp_apply,
    hg.apply_invFun (Ioo_subset_Icc_self hy_oo)]

/-- **Proposition 6** (right-sided, L1064–1083):
$(D_{b-, g}^{(K),*} f)(x) = (Q_g (D_{g(b)-}^{(K),*} Q_g^{-1} f))(x)$ for $f \in C^1_{-1, g}[a, b)$
and $x \in [a, b]$. -/
theorem paramRightGFDCaputo_eq_substOp_rightGFDCaputo {K g f : ℝ → ℝ} {a b x : ℝ}
    (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Right g a b f) (hx : x ∈ Icc a b) :
    paramRightGFDCaputo K b g f x =
      substOp g (rightGFDCaputo K (g b) (substInvOp g a b f)) x := by
  have hf_inv : MemLuchkoC1Right (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Right_iff_substInvOp hg).mp hf
  have hgx_le : g x ≤ g b := hg.strictMonoOn.monotoneOn hx ⟨hg.lt.le, le_rfl⟩ hx.2
  rw [paramRightGFDCaputo_eq_paramRightGFI hg hx, paramRightGFI_eq_substOp_rightGFI hg hx,
    substOp_apply, substOp_apply, rightGFDCaputo_apply, rightGFI_apply,
    intervalIntegral.integral_of_le hgx_le, intervalIntegral.integral_of_le hgx_le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hy_oo : y ∈ Ioo (g a) (g b) :=
    ⟨(hg.strictMonoOn.monotoneOn ⟨le_rfl, hg.lt.le⟩ hx hx.1).trans_lt hy.1, hy.2⟩
  have hu_oo : IsPsiScale.invFun g a b y ∈ Ioo a b := hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy_oo
  have hdiff_inv : DifferentiableAt ℝ (substInvOp g a b f) y :=
    ((memLuchkoC1Right_iff).mp hf_inv).2.1 y hy_oo
  have heq_f : f =ᶠ[𝓝 (IsPsiScale.invFun g a b y)] substOp g (substInvOp g a b f) := by
    filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with u hu
    exact (substOp_substInvOp hg (Ioo_subset_Icc_self hu) f).symm
  have hchain := paramDeriv_substOp_eq_substOp_deriv hg hu_oo
    (by rwa [hg.apply_invFun (Ioo_subset_Icc_self hy_oo)])
  rw [substInvOp_apply, heq_f.deriv_eq, hchain, substOp_apply,
    hg.apply_invFun (Ioo_subset_Icc_self hy_oo)]

/-- **Proposition 7** (left-sided, sharp repair, L1138–1143):
$(D_{a+, g}^{(K)} f)(x) = (D_{a+, g}^{(K),*} f)(x) + K(g(x) - g(a)) f(a)$ for
$f \in C^1_{-1, g}(a, b]$ and $x \in (a, b)$. Note the boundary evaluation is $f(a) =
(Q_g^{-1} f)(g(a))$, repairing the printed $f(g(a))$. -/
theorem paramLeftGFDRL_eq_paramLeftGFDCaputo_add {K g f : ℝ → ℝ} {a b x : ℝ}
    (hK : MemLuchkoLeft 0 (g b - g a) K) (hg : IsPsiScale g a b)
    (hf : MemParamLuchkoC1Left g a b f) (hx : x ∈ Ioo a b) :
    paramLeftGFDRL K a g f x = paramLeftGFDCaputo K a g f x + K (g x - g a) * f a := by
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  rw [paramLeftGFDRL_eq_substOp_leftGFDRL hK hg hf hx,
    paramLeftGFDCaputo_eq_substOp_leftGFDCaputo hg hf (Ioo_subset_Icc_self hx),
    substOp_apply, substOp_apply,
    leftGFDRL_eq_leftGFDCaputo_add hK ((memParamLuchkoC1Left_iff_substInvOp hg).mp hf) hgx_oo,
    substInvOp_apply, hg.invFun_left, smul_eq_mul]

/-- **Proposition 7** (right-sided, sharp repair, L1144–1151):
$(D_{b-, g}^{(K)} f)(x) = (D_{b-, g}^{(K),*} f)(x) + K(g(b) - g(x)) f(b)$ for
$f \in C^1_{-1, g}[a, b)$ and $x \in (a, b)$. Note the boundary evaluation is $f(b) =
(Q_g^{-1} f)(g(b))$, repairing the printed $f(g(b))$. -/
theorem paramRightGFDRL_eq_paramRightGFDCaputo_add {K g f : ℝ → ℝ} {a b x : ℝ}
    (hK : MemLuchkoLeft 0 (g b - g a) K) (hg : IsPsiScale g a b)
    (hf : MemParamLuchkoC1Right g a b f) (hx : x ∈ Ioo a b) :
    paramRightGFDRL K b g f x = paramRightGFDCaputo K b g f x + K (g b - g x) * f b := by
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  rw [paramRightGFDRL_eq_substOp_rightGFDRL hK hg hf hx,
    paramRightGFDCaputo_eq_substOp_rightGFDCaputo hg hf (Ioo_subset_Icc_self hx),
    substOp_apply, substOp_apply,
    rightGFDRL_eq_rightGFDCaputo_add hK ((memParamLuchkoC1Right_iff_substInvOp hg).mp hf) hgx_oo,
    substInvOp_apply, hg.invFun_right, smul_eq_mul]

private lemma isParametricScale_shift_one : IsParametricScale (fun x : ℝ ↦ x + 1) 0 1 := by
  rw [isParametricScale_iff]
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := fun t ↦ by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  refine ⟨IsPsiScale.of_hasDerivAt (by norm_num)
    (fun t _ ↦ (hd t).differentiableAt) ?_ ?_,
    fun x hx ↦ by linarith [hx.1]⟩
  · have hEq : deriv (fun x : ℝ ↦ x + 1) = fun _ ↦ 1 := by
      ext t; exact (hd t).deriv
    rw [hEq]
    exact continuousOn_const
  · intro t _
    rw [(hd t).deriv]
    norm_num

private lemma memParamLuchkoC1Left_id_shift_one :
    MemParamLuchkoC1Left (fun x : ℝ ↦ x + 1) 0 1 id := by
  rw [memParamLuchkoC1Left_iff]
  exact ⟨continuousOn_id, fun _ _ ↦ differentiableAt_id, 0, by norm_num, fun _ ↦ 1,
    continuousOn_const, fun _ _ ↦ by simp [deriv_id]⟩

private lemma memParamLuchkoC1Right_id_shift_one :
    MemParamLuchkoC1Right (fun x : ℝ ↦ x + 1) 0 1 id := by
  rw [memParamLuchkoC1Right_iff]
  exact ⟨continuousOn_id, fun _ _ ↦ differentiableAt_id, 0, by norm_num, fun _ ↦ 1,
    continuousOn_const, fun _ _ ↦ by simp [deriv_id]⟩

/-- Genuine-carrier counterexample refuting the literal left-sided boundary term $f(g(a))$ in
Proposition 7 (Section 3.5, L1138–1140) under all standing hypotheses:
$M = K = h_{1/2}$, $g(x) = x + 1$, $f(x) = x$ on $[0, 1]$ at $x = 1/2$. -/
theorem rl_caputo_left_literal_counterexample :
    ∃ (M K g f : ℝ → ℝ) (a b x : ℝ),
      IsLuchkoPair M K ∧ IsParametricScale g a b ∧ MemParamLuchkoC1Left g a b f ∧
      x ∈ Ioo a b ∧
      paramLeftGFDRL K a g f x ≠ paramLeftGFDCaputo K a g f x + K (g x - g a) * f (g a) := by
  have hMK : IsLuchkoPair (soninPowerKernel (1 / 2) 1) (soninPowerKernel (1 / 2) 1) := by
    have h := isLuchkoPair_soninPowerKernel (α := 1 / 2) (lam := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hK : (fun x : ℝ ↦ (1 : ℝ) * soninPowerKernel (1 - 1 / 2) 1 x) =
        soninPowerKernel (1 / 2) 1 := by
      ext y; norm_num
    rwa [hK] at h
  refine ⟨soninPowerKernel (1 / 2) 1, soninPowerKernel (1 / 2) 1, fun x ↦ x + 1, id,
    0, 1, 1 / 2, hMK, isParametricScale_shift_one, memParamLuchkoC1Left_id_shift_one,
    by norm_num, ?_⟩
  have hrep := paramLeftGFDRL_eq_paramLeftGFDCaputo_add
    (isLuchkoPairOn_iff.mp (hMK.on ((1 + 1) - (0 + 1)))).2.1 isParametricScale_shift_one.isPsiScale
    memParamLuchkoC1Left_id_shift_one (x := 1 / 2) (by norm_num)
  rw [hrep]
  intro heq
  have hKpos : 0 < soninPowerKernel (1 / 2) 1 ((1 / 2 + 1) - (0 + 1)) := by
    rw [soninPowerKernel_apply]
    refine div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  simp only [id_eq] at heq
  linarith

/-- Genuine-carrier counterexample refuting the literal right-sided boundary term $f(g(b))$ in
Proposition 7 (Section 3.5, L1145–1147) under all standing hypotheses:
$M = K = h_{1/2}$, $g(x) = x + 1$, $f(x) = x$ on $[0, 1]$ at $x = 1/2$. -/
theorem rl_caputo_right_literal_counterexample :
    ∃ (M K g f : ℝ → ℝ) (a b x : ℝ),
      IsLuchkoPair M K ∧ IsParametricScale g a b ∧ MemParamLuchkoC1Right g a b f ∧
      x ∈ Ioo a b ∧
      paramRightGFDRL K b g f x ≠ paramRightGFDCaputo K b g f x + K (g b - g x) * f (g b) := by
  have hMK : IsLuchkoPair (soninPowerKernel (1 / 2) 1) (soninPowerKernel (1 / 2) 1) := by
    have h := isLuchkoPair_soninPowerKernel (α := 1 / 2) (lam := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hK : (fun x : ℝ ↦ (1 : ℝ) * soninPowerKernel (1 - 1 / 2) 1 x) =
        soninPowerKernel (1 / 2) 1 := by
      ext y; norm_num
    rwa [hK] at h
  refine ⟨soninPowerKernel (1 / 2) 1, soninPowerKernel (1 / 2) 1, fun x ↦ x + 1, id,
    0, 1, 1 / 2, hMK, isParametricScale_shift_one, memParamLuchkoC1Right_id_shift_one,
    by norm_num, ?_⟩
  have hrep := paramRightGFDRL_eq_paramRightGFDCaputo_add
    (isLuchkoPairOn_iff.mp (hMK.on ((1 + 1) - (0 + 1)))).2.1 isParametricScale_shift_one.isPsiScale
    memParamLuchkoC1Right_id_shift_one (x := 1 / 2) (by norm_num)
  rw [hrep]
  intro heq
  have hKpos : 0 < soninPowerKernel (1 / 2) 1 ((1 + 1) - (1 / 2 + 1)) := by
    rw [soninPowerKernel_apply]
    refine div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  simp only [id_eq] at heq
  linarith

end Prop5To7

/-! ### Section 3.2, Example B: Order-$1^-$ Limits -/

section ExampleBLimits

private lemma tendsto_inv_gamma_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ (Real.Gamma ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m h ↦
      by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hadd : Tendsto (fun ε : ℝ ↦ Real.Gamma (ε + 1)) (𝓝 0) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε + 1) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [Real.Gamma_one, Function.comp_def] using hcont.tendsto.comp h1
  have hdiv : Tendsto (fun ε : ℝ ↦ ε / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 (0 / 1)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div (hadd.mono_left nhdsWithin_le_nhds) one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.Gamma_add_one hε.ne', div_mul_eq_div_div, div_self hε.ne', one_div]

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h0 : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with α (hα : α < 1)
    exact sub_pos.mpr hα

private lemma tendsto_rpow_sub_one_div_gamma_nhdsGT_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ ↦ d ^ (ε - 1) / Real.Gamma ε) (𝓝[>] 0) (𝓝 0) := by
  have hrpow : Tendsto (fun ε : ℝ ↦ d ^ (ε - 1)) (𝓝[>] 0) (𝓝 (d ^ (-1 : ℝ))) := by
    have hsub : Tendsto (fun ε : ℝ ↦ ε - 1) (𝓝 0) (𝓝 (-1 : ℝ)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hcomp : Tendsto (fun ε : ℝ ↦ d ^ (ε - 1)) (𝓝 0) (𝓝 (d ^ (-1 : ℝ))) := by
      simpa only [Function.comp_def] using
        (Real.continuousAt_const_rpow (a := d) (b := (-1 : ℝ)) hd.ne').tendsto.comp hsub
    exact hcomp.mono_left nhdsWithin_le_nhds
  simpa [div_eq_mul_inv, mul_zero] using hrpow.mul tendsto_inv_gamma_nhdsGT_zero

private lemma tendsto_soninPowerKernel_nhdsGT_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ ↦ soninPowerKernel ε 1 d) (𝓝[>] 0) (𝓝 0) := by
  simpa [soninPowerKernel_apply, one_mul] using tendsto_rpow_sub_one_div_gamma_nhdsGT_zero hd

private lemma tendsto_left_split_nhdsGT_zero {a c y : ℝ} {φ : ℝ → ℝ}
    (hac : a < c) (hcy : c < y) (hφ_mem : MemLuchkoLeft a y φ)
    (hφ_cont : ContinuousOn φ (Icc c y)) :
    Tendsto (fun ε : ℝ ↦ ∫ z in a..y, ((y - z) ^ (ε - 1) / Real.Gamma ε) * φ z)
      (𝓝[>] 0) (𝓝 (φ y)) := by
  have hint_φ : IntegrableOn φ (Ioo a c) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).mp
      (hφ_mem.intervalIntegrable ⟨hac.le, hcy.le⟩)
  let C : ℝ := ∫ z in Ioo a c, ‖φ z‖
  have hfar : Tendsto (fun ε : ℝ ↦ ∫ z in Ioo a c, ((y - z) ^ (ε - 1) / Real.Gamma ε) * φ z)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using
        (tendsto_rpow_sub_one_div_gamma_nhdsGT_zero (sub_pos.mpr hcy)).mul_const C)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have hG : 0 < Real.Gamma ε := Real.Gamma_pos_of_pos hε0
    have hdom : IntegrableOn (fun z ↦ ((y - c) ^ (ε - 1) / Real.Gamma ε) * ‖φ z‖)
        (Ioo a c) := hint_φ.norm.const_mul _
    calc ‖∫ z in Ioo a c, ((y - z) ^ (ε - 1) / Real.Gamma ε) * φ z‖
        ≤ ∫ z in Ioo a c, ((y - c) ^ (ε - 1) / Real.Gamma ε) * ‖φ z‖ := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
          have hyz : y - c < y - z := by linarith [hz.2]
          have hrpow : (y - z) ^ (ε - 1) ≤ (y - c) ^ (ε - 1) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hcy) hyz.le (by linarith)
          have hpow_pos : 0 < (y - z) ^ (ε - 1) := Real.rpow_pos_of_pos (by linarith) _
          rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos, abs_of_pos hG]
          gcongr
      _ = ((y - c) ^ (ε - 1) / Real.Gamma ε) * C := integral_const_mul _ _
  have hnear : Tendsto (fun ε : ℝ ↦ riemannLiouvilleIntegral ε c φ y) (𝓝[>] 0) (𝓝 (φ y)) :=
    tendsto_riemannLiouvilleIntegral_nhdsGT_zero hcy hφ_cont
  have hsum : Tendsto (fun ε : ℝ ↦
      (∫ z in Ioo a c, ((y - z) ^ (ε - 1) / Real.Gamma ε) * φ z) +
        riemannLiouvilleIntegral ε c φ y) (𝓝[>] 0) (𝓝 (0 + φ y)) := hfar.add hnear
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1
  have hKε : MemLuchkoLeft 0 (y - a) (soninPowerKernel ε 1) :=
    memLuchkoLeft_iff.mpr ⟨ε - 1, by linarith, fun _ ↦ (Real.Gamma ε)⁻¹, continuousOn_const,
      fun z _ ↦ by
        simp [soninPowerKernel_apply, div_eq_mul_inv, smul_eq_mul]⟩
  have hint_full : IntegrableOn (fun z ↦ ((y - z) ^ (ε - 1) / Real.Gamma ε) * φ z)
      (Ioo a y) := by
    have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le (hac.trans hcy).le).mp
      (intervalIntegrable_leftGFI hKε hφ_mem ⟨(hac.trans hcy).le, le_rfl⟩)
    simpa [soninPowerKernel_apply, one_mul, smul_eq_mul] using hI
  have hunion : Ioo a y = Ioo a c ∪ Ico c y := (Ioo_union_Ico_eq_Ioo hac hcy.le).symm
  have hdisj : Disjoint (Ioo a c) (Ico c y) :=
    disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht2.1 ht1.2
  rw [intervalIntegral.integral_of_le (hac.trans hcy).le, integral_Ioc_eq_integral_Ioo, hunion,
    setIntegral_union hdisj measurableSet_Ico (hint_full.mono_set (Ioo_subset_Ioo_right hcy.le))
      (hint_full.mono_set (Ico_subset_Ioo_left hac)),
    integral_Ico_eq_integral_Ioo, riemannLiouvilleIntegral_def]
  simp only [smul_eq_mul]

/-- **Section 3.2, Example B** (left-sided order-$1^-$ limit, L704–709):
for $g \in \mathrm{IsPsiScale}(a, b)$, $f \in C^1_{-1, g}(a, b]$, and $x \in (a, b)$,
$\lim_{\alpha \to 1^-} (D_{a+, g}^{(h_{1-\alpha})} f)(x) = f'(x) / g'(x)$. -/
theorem tendsto_paramLeftGFDRL_powerKernel_nhdsLT_one {a b x : ℝ} {g f : ℝ → ℝ}
    (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Left g a b f) (hx : x ∈ Ioo a b) :
    Tendsto (fun α ↦ paramLeftGFDRL (soninPowerKernel (1 - α) 1) a g f x)
      (𝓝[<] (1 : ℝ)) (𝓝 (deriv f x / deriv g x)) := by
  have hf_inv : MemLuchkoC1Left (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Left_iff_substInvOp hg).mp hf
  rcases (memLuchkoC1Left_iff).mp hf_inv with ⟨_, hdiff_inv, p, hp, v, hv, hφv⟩
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  let φ : ℝ → ℝ := deriv (substInvOp g a b f)
  have heq_f : f =ᶠ[𝓝 x] substOp g (substInvOp g a b f) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact (substOp_substInvOp hg (Ioo_subset_Icc_self hu) f).symm
  have hchain := paramDeriv_substOp_eq_substOp_deriv hg hx (hdiff_inv (g x) hgx_oo)
  have hφ_at : φ (g x) = deriv f x / deriv g x := by
    rw [← substOp_apply g φ x, ← hchain, heq_f.deriv_eq, div_eq_inv_mul]
  let c : ℝ := (g a + g x) / 2
  have hac : g a < c := by dsimp [c]; linarith [hgx_oo.1]
  have hcx : c < g x := by dsimp [c]; linarith [hgx_oo.1]
  let w : ℝ → ℝ := fun z ↦ (z - g a) ^ p * v z
  have hw_mem : MemLuchkoLeft (g a) (g x) w :=
    memLuchkoLeft_iff.mpr
      ⟨p, hp, v, hv.mono (Icc_subset_Icc_right hgx_oo.2.le), fun _ _ ↦ by simp [w, smul_eq_mul]⟩
  have hφ_eqOn : EqOn φ w (Ioo (g a) (g x)) := fun z hz ↦ by
    simpa [φ, w, smul_eq_mul] using hφv z ⟨hz.1, hz.2.trans hgx_oo.2⟩
  have hw_cont : ContinuousOn w (Icc c (g x)) := by
    refine ((continuousOn_id.sub continuousOn_const).rpow_const fun z hz ↦ Or.inl ?_).mul
      (hv.mono fun z hz ↦ ⟨hac.le.trans hz.1, hz.2.trans hgx_oo.2.le⟩)
    dsimp; linarith [hz.1]
  have hmain : Tendsto (fun ε : ℝ ↦
      ∫ z in (g a)..(g x), ((g x - z) ^ (ε - 1) / Real.Gamma ε) * w z)
      (𝓝[>] 0) (𝓝 (w (g x))) :=
    tendsto_left_split_nhdsGT_zero hac hcx hw_mem hw_cont
  have hmain_α : Tendsto (fun α : ℝ ↦
      ∫ z in (g a)..(g x), ((g x - z) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * w z)
      (𝓝[<] (1 : ℝ)) (𝓝 (deriv f x / deriv g x)) := by
    have hw_at : w (g x) = deriv f x / deriv g x := by
      have h := hφv (g x) hgx_oo
      simpa [φ, w, hφ_at, smul_eq_mul] using h.symm
    rw [← hw_at]
    exact hmain.comp tendsto_one_sub_nhdsLT_one
  have hbd_α : Tendsto (fun α : ℝ ↦ soninPowerKernel (1 - α) 1 (g x - g a) * f a)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h0 := (tendsto_soninPowerKernel_nhdsGT_zero (sub_pos.mpr hgx_oo.1)).comp
      tendsto_one_sub_nhdsLT_one
    simpa using h0.mul_const (f a)
  have htot := hmain_α.add hbd_α
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  have hε0 : 0 < 1 - α := sub_pos.mpr hα.2
  have hK : MemLuchkoLeft 0 (g b - g a) (soninPowerKernel (1 - α) 1) :=
    memLuchkoLeft_iff.mpr
      ⟨(1 - α) - 1, by linarith, fun _ ↦ (Real.Gamma (1 - α))⁻¹, continuousOn_const,
        fun z _ ↦ by simp [soninPowerKernel_apply, div_eq_mul_inv, smul_eq_mul]⟩
  rw [paramLeftGFDRL_eq_paramLeftGFDCaputo_add hK hg hf hx,
    paramLeftGFDCaputo_eq_substOp_leftGFDCaputo hg hf (Ioo_subset_Icc_self hx),
    substOp_apply, leftGFDCaputo_apply]
  congr 1
  rw [intervalIntegral.integral_of_le hgx_oo.1.le, intervalIntegral.integral_of_le hgx_oo.1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  simp only [soninPowerKernel_apply, one_mul, smul_eq_mul]
  have hhz := hφ_eqOn hz; dsimp only [φ] at hhz; rw [hhz]

/-- **Section 3.2, Example B** (right-sided order-$1^-$ limit, L710–715):
for $g \in \mathrm{IsPsiScale}(a, b)$, $f \in C^1_{-1, g}[a, b)$, and $x \in (a, b)$,
$\lim_{\alpha \to 1^-} (D_{b-, g}^{(h_{1-\alpha})} f)(x) = -f'(x) / g'(x)$. -/
theorem tendsto_paramRightGFDRL_powerKernel_nhdsLT_one {a b x : ℝ} {g f : ℝ → ℝ}
    (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Right g a b f) (hx : x ∈ Ioo a b) :
    Tendsto (fun α ↦ paramRightGFDRL (soninPowerKernel (1 - α) 1) b g f x)
      (𝓝[<] (1 : ℝ)) (𝓝 (-(deriv f x / deriv g x))) := by
  have hf_inv : MemLuchkoC1Right (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Right_iff_substInvOp hg).mp hf
  rcases (memLuchkoC1Right_iff).mp hf_inv with ⟨_, hdiff_inv, q, hq, v, hv, hφv⟩
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  let φ : ℝ → ℝ := deriv (substInvOp g a b f)
  have heq_f : f =ᶠ[𝓝 x] substOp g (substInvOp g a b f) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact (substOp_substInvOp hg (Ioo_subset_Icc_self hu) f).symm
  have hchain := paramDeriv_substOp_eq_substOp_deriv hg hx (hdiff_inv (g x) hgx_oo)
  have hφ_at : φ (g x) = deriv f x / deriv g x := by
    rw [← substOp_apply g φ x, ← hchain, heq_f.deriv_eq, div_eq_inv_mul]
  let c : ℝ := (-g b + -g x) / 2
  have hbc : -g b < c := by dsimp [c]; linarith [hgx_oo.2]
  have hcx : c < -g x := by dsimp [c]; linarith [hgx_oo.2]
  let w : ℝ → ℝ := fun z ↦ (z - (-g b)) ^ q * v (-z)
  have hw_mem : MemLuchkoLeft (-g b) (-g x) w := by
    refine memLuchkoLeft_iff.mpr ⟨q, hq, fun z ↦ v (-z), ?_, fun _ _ ↦ by simp [w, smul_eq_mul]⟩
    exact hv.comp continuousOn_neg fun z hz ↦
      ⟨by linarith [hgx_oo.1, hz.2], by linarith [hz.1]⟩
  have hφ_eqOn : EqOn (fun z ↦ φ (-z)) w (Ioo (-g b) (-g x)) := fun z hz ↦ by
    have hz' : -z ∈ Ioo (g a) (g b) := ⟨by linarith [hgx_oo.1, hz.2], by linarith [hz.1]⟩
    simpa [φ, w, smul_eq_mul, sub_neg_eq_add, add_comm] using hφv (-z) hz'
  have hw_cont : ContinuousOn w (Icc c (-g x)) := by
    refine ((continuousOn_id.sub continuousOn_const).rpow_const fun z hz ↦ Or.inl ?_).mul ?_
    · dsimp; linarith [hz.1]
    · exact hv.comp continuousOn_neg fun z hz ↦
        ⟨by linarith [hgx_oo.1, hz.2], by linarith [hbc, hz.1]⟩
  have hmain : Tendsto (fun ε : ℝ ↦
      ∫ z in (-g b)..(-g x), ((-g x - z) ^ (ε - 1) / Real.Gamma ε) * w z)
      (𝓝[>] 0) (𝓝 (w (-g x))) :=
    tendsto_left_split_nhdsGT_zero hbc hcx hw_mem hw_cont
  have hmain_α : Tendsto (fun α : ℝ ↦
      -(∫ z in (-g b)..(-g x),
        ((-g x - z) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * w z))
      (𝓝[<] (1 : ℝ)) (𝓝 (-(deriv f x / deriv g x))) := by
    have hw_at : w (-g x) = deriv f x / deriv g x := by
      dsimp only [w]
      rw [neg_neg, show -g x - -g b = g b - g x by ring, ← smul_eq_mul,
        ← hφv (g x) hgx_oo, ← hφ_at]
    rw [← hw_at]
    exact (hmain.comp tendsto_one_sub_nhdsLT_one).neg
  have hbd_α : Tendsto (fun α : ℝ ↦ soninPowerKernel (1 - α) 1 (g b - g x) * f b)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h0 := (tendsto_soninPowerKernel_nhdsGT_zero (sub_pos.mpr hgx_oo.2)).comp
      tendsto_one_sub_nhdsLT_one
    simpa using h0.mul_const (f b)
  have htot := hmain_α.add hbd_α
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  have hε0 : 0 < 1 - α := sub_pos.mpr hα.2
  have hK : MemLuchkoLeft 0 (g b - g a) (soninPowerKernel (1 - α) 1) :=
    memLuchkoLeft_iff.mpr
      ⟨(1 - α) - 1, by linarith, fun _ ↦ (Real.Gamma (1 - α))⁻¹, continuousOn_const,
        fun z _ ↦ by simp [soninPowerKernel_apply, div_eq_mul_inv, smul_eq_mul]⟩
  rw [paramRightGFDRL_eq_paramRightGFDCaputo_add hK hg hf hx,
    paramRightGFDCaputo_eq_substOp_rightGFDCaputo hg hf (Ioo_subset_Icc_self hx),
    substOp_apply, rightGFDCaputo_apply]
  congr 1
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg (a := -g b) (b := -g x)
    (fun y ↦ soninPowerKernel (1 - α) 1 (y - g x) * φ y)
  simp only [neg_neg, smul_eq_mul] at hcomp ⊢
  rw [← hcomp, intervalIntegral.integral_of_le (by linarith [hgx_oo.2] : -g b ≤ -g x),
    intervalIntegral.integral_of_le (by linarith [hgx_oo.2] : -g b ≤ -g x),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  simp only [soninPowerKernel_apply, one_mul]
  have hhz := hφ_eqOn hz; dsimp only at hhz; rw [show -z - g x = -g x - z by ring, hhz]

end ExampleBLimits

end Papers.arxiv_2509_12218
