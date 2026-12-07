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

public import Papers.arxiv_2509_12218.Operators

/-!
# Fundamental Theorems of Parametric General Fractional Calculus

Formalizes Section 4 (Theorems 1–4) of Vasily E. Tarasov, *Parametric General Fractional
Calculus: Nonlocal Operators Acting on Function with Respect to Another Function*
(`arXiv:2509.12218v1`, Computational and Applied Mathematics 43 (2024) 183):

- Section 4.1, Theorem 1: First fundamental theorem for left- and
  right-sided parametric Riemann–Liouville GFDs,
  $(D_{a+, g}^{(K)} I_{a+, g}^{(M)} f)(x) = f(x)$ and
  $(D_{b-, g}^{(K)} I_{b-, g}^{(M)} f)(x) = f(x)$.
- Section 4.1, Theorem 2: First fundamental theorem for left- and
  right-sided parametric Caputo GFDs,
  $(D_{a+, g}^{(K),*} I_{a+, g}^{(M)} f)(x) = f(x)$ and
  $(D_{b-, g}^{(K),*} I_{b-, g}^{(M)} f)(x) = f(x)$.
- Section 4.2, Theorem 3: Second fundamental theorem for left- and
  right-sided parametric Riemann–Liouville GFDs,
  $(I_{a+, g}^{(M)} D_{a+, g}^{(K)} f)(x) = f(x)$ and
  $(I_{b-, g}^{(M)} D_{b-, g}^{(K)} f)(x) = f(x)$.
- Section 4.2, Theorem 4: Second fundamental theorem for left- and
  right-sided parametric Caputo GFDs,
  $(I_{a+, g}^{(M)} D_{a+, g}^{(K),*} f)(x) = f(x) - f(a)$ and the sharp repaired right-sided
  identity $(I_{b-, g}^{(M)} D_{b-, g}^{(K),*} f)(x) = f(x) - f(b)$, together with a
  genuine-carrier counterexample refuting the literal printed sign $f(b) - f(x)$.
- Joint non-vacuity witness `parametric_gfc_joint_witness` verifying all standing hypotheses and
  all four fundamental theorems simultaneously on a non-degenerate nonlinear scale $g(x) = x^2 + 1$
  and cubic function $f(x) = x^3$.

## Main declarations

- `Papers.arxiv_2509_12218.first_fundamental_theorem_rl_left`,
  `Papers.arxiv_2509_12218.first_fundamental_theorem_rl_right`
- `Papers.arxiv_2509_12218.first_fundamental_theorem_caputo_left`,
  `Papers.arxiv_2509_12218.first_fundamental_theorem_caputo_right`
- `Papers.arxiv_2509_12218.second_fundamental_theorem_rl_left`,
  `Papers.arxiv_2509_12218.second_fundamental_theorem_rl_right`
- `Papers.arxiv_2509_12218.second_fundamental_theorem_caputo_left`,
  `Papers.arxiv_2509_12218.second_fundamental_theorem_caputo_right`,
  `Papers.arxiv_2509_12218.second_ft_caputo_right_literal_counterexample`
- `Papers.arxiv_2509_12218.parametric_gfc_joint_witness`

## Source correspondence

* `+Parametric_GFC_ARXIV.tex` (`arXiv:2509.12218v1`):
  - Section 4.1, Theorem 1 (L1267–1284):
    `first_fundamental_theorem_rl_left`, `first_fundamental_theorem_rl_right`.
  - Section 4.1, Theorem 2 (L1332–1349):
    `first_fundamental_theorem_caputo_left`, `first_fundamental_theorem_caputo_right`.
  - Section 4.2, Theorem 3 (L1397–1414):
    `second_fundamental_theorem_rl_left`, `second_fundamental_theorem_rl_right`.
  - Section 4.2, Theorem 4 (L1455–1474):
    `second_fundamental_theorem_caputo_left`, `second_fundamental_theorem_caputo_right`,
    `second_ft_caputo_right_literal_counterexample`.

## Formalization Notes

Theorem 4 (L1469–1470) prints
$(I_{b-, g}^{(M)} D_{b-, g}^{(K),*} f)(x) = f(b) - f(x)$ with reversed sign, contradicting
Definition 7 (L646–647), Proposition 7, and Theorem 3. The literal printed formula is refuted
under all standing hypotheses in `second_ft_caputo_right_literal_counterexample`, and the sharp
repaired identity $f(x) - f(b)$ is proved in `second_fundamental_theorem_caputo_right`. See
`README.md#formalization-notes`.
-/

public section

open Filter Set MeasureTheory PaperLib.MeasureTheory
open scoped Topology

namespace Papers.arxiv_2509_12218

/-! ### Private Helpers -/

private lemma rightGFI_congr' {M : ℝ → ℝ} {b x : ℝ} {f₁ f₂ : ℝ → ℝ} (hxb : x ≤ b)
    (h : EqOn f₁ f₂ (Ioo x b)) : rightGFI M b f₁ x = rightGFI M b f₂ x := by
  rw [rightGFI_apply, rightGFI_apply, intervalIntegral.integral_of_le hxb,
    intervalIntegral.integral_of_le hxb, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [h hu]

private lemma memLuchkoC1Left_congr {c d : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : MemLuchkoC1Left c d f₁) (heq : EqOn f₁ f₂ (Icc c d)) :
    MemLuchkoC1Left c d f₂ := by
  rw [memLuchkoC1Left_iff] at hf ⊢
  rcases hf with ⟨hcont, hdiff, p, hp, v, hv, hfv⟩
  have hev : ∀ y ∈ Ioo c d, f₁ =ᶠ[𝓝 y] f₂ := fun y hy ↦ by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with u hu
    exact heq (Ioo_subset_Icc_self hu)
  refine ⟨hcont.congr fun y hy ↦ (heq hy).symm,
    fun y hy ↦ (hdiff y hy).congr_of_eventuallyEq (hev y hy).symm,
    p, hp, v, hv, fun y hy ↦ ?_⟩
  rw [← (hev y hy).deriv_eq, hfv y hy]

private lemma memLuchkoC1Right_congr {c d : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : MemLuchkoC1Right c d f₁) (heq : EqOn f₁ f₂ (Icc c d)) :
    MemLuchkoC1Right c d f₂ := by
  rw [memLuchkoC1Right_iff] at hf ⊢
  rcases hf with ⟨hcont, hdiff, q, hq, v, hv, hfv⟩
  have hev : ∀ y ∈ Ioo c d, f₁ =ᶠ[𝓝 y] f₂ := fun y hy ↦ by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with u hu
    exact heq (Ioo_subset_Icc_self hu)
  refine ⟨hcont.congr fun y hy ↦ (heq hy).symm,
    fun y hy ↦ (hdiff y hy).congr_of_eventuallyEq (hev y hy).symm,
    q, hq, v, hv, fun y hy ↦ ?_⟩
  rw [← (hev y hy).deriv_eq, hfv y hy]

private lemma memLuchkoC1Right_rightGFI {M f : ℝ → ℝ} {c d : ℝ}
    (hM : MemLuchkoLeft 0 (d - c) M) (hf : MemLuchkoC1Right c d f) :
    MemLuchkoC1Right c d (rightGFI M d f) := by
  rw [memLuchkoC1Right_iff_rev]
  have hrev : MemLuchkoC1Left c d (fun t ↦ f (c + d - t)) :=
    (memLuchkoC1Right_iff_rev).mp hf
  have hL := memLuchkoC1Left_leftGFI hM hrev
  refine memLuchkoC1Left_congr hL fun t _ ↦ ?_
  rw [rightGFI_eq_leftGFI_rev M c d f (c + d - t)]
  have harg : c + d - (c + d - t) = t := by ring
  rw [harg]

/-! ### Section 4.1: First Fundamental Theorems of Parametric GFC (Theorems 1 and 2) -/

section FirstFundamentalTheorems

/-- **Theorem 1** (left-sided, L1267–1278):
for $(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$, $g \in \mathrm{IsPsiScale}(a, b)$,
$f \in C_{-1, g}(a, b]$ (in particular $f \in C^1_{-1, g}(a, b]$), and $x \in (a, b)$,
$(D_{a+, g}^{(K)} I_{a+, g}^{(M)} f)(x) = f(x)$. -/
theorem first_fundamental_theorem_rl_left {M K g f : ℝ → ℝ} {a b x : ℝ}
    (hMK : IsLuchkoPair M K) (hg : IsPsiScale g a b) (hf : MemParamLuchkoLeft g a b f)
    (hx : x ∈ Ioo a b) :
    paramLeftGFDRL K a g (paramLeftGFI M a g f) x = f x := by
  have hMK_on := hMK.on (g b - g a)
  have hMK_fields := isLuchkoPairOn_iff.mp hMK_on
  have hf_inv : MemLuchkoLeft (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoLeft_iff_substInvOp hg).mp hf
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  have hInt : ∀ y ∈ Icc (g a) (g b),
      leftGFI K (g a) (leftGFI M (g a) (substInvOp g a b f)) y =
        ∫ u in g a..y, substInvOp g a b f u := fun y hy ↦ by
    rw [leftGFI_leftGFI hMK_fields.2.1 hMK_fields.1 hf_inv hy, ← leftGFI_one]
    rw [leftGFI_apply, leftGFI_apply, intervalIntegral.integral_of_le hy.1,
      intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hpos : 0 < y - u := sub_pos.mpr hu.2
    have hle : y - u ≤ g b - g a := by linarith [hy.2, hu.1]
    rw [laplaceConv_comm, (isSoninPairOn_iff.mp hMK_fields.2.2) (y - u) ⟨hpos, hle⟩]
  have hFTC : HasDerivAt (fun y ↦ ∫ u in g a..y, substInvOp g a b f u)
      (substInvOp g a b f (g x)) (g x) := by
    have hint : IntervalIntegrable (substInvOp g a b f) volume (g a) (g x) :=
      hf_inv.intervalIntegrable (Ioo_subset_Icc_self hgx_oo)
    have hcont : ContinuousAt (substInvOp g a b f) (g x) :=
      hf_inv.continuousOn_Ioc.continuousAt (Ioc_mem_nhds hgx_oo.1 hgx_oo.2)
    have hmeas : StronglyMeasurableAtFilter (substInvOp g a b f) (𝓝 (g x)) volume :=
      (hf_inv.continuousOn_Ioc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter
        isOpen_Ioo (g x) hgx_oo
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have heq_inner : leftGFI K (g a) (leftGFI M (g a) (substInvOp g a b f)) =ᶠ[𝓝 (g x)]
      fun y ↦ ∫ u in g a..y, substInvOp g a b f u := by
    filter_upwards [Ioo_mem_nhds hgx_oo.1 hgx_oo.2] with y hy
    exact hInt y (Ioo_subset_Icc_self hy)
  have hdiff_inner : DifferentiableAt ℝ
      (leftGFI K (g a) (leftGFI M (g a) (substInvOp g a b f))) (g x) :=
    hFTC.differentiableAt.congr_of_eventuallyEq heq_inner
  have heq_outer : paramLeftGFI K a g (paramLeftGFI M a g f) =ᶠ[𝓝 x]
      substOp g (leftGFI K (g a) (leftGFI M (g a) (substInvOp g a b f))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    have hu_cc : u ∈ Icc a b := Ioo_subset_Icc_self hu
    have hgu_cc : g u ∈ Icc (g a) (g b) := hg.image_Icc ▸ mem_image_of_mem g hu_cc
    rw [paramLeftGFI_eq_substOp_leftGFI hg hu_cc, substOp_apply, substOp_apply]
    refine leftGFI_congr hgu_cc.1 fun y hy ↦ ?_
    have hy_cc : y ∈ Icc (g a) (g b) := ⟨hy.1.le, hy.2.le.trans hgu_cc.2⟩
    rw [substInvOp_apply, paramLeftGFI_eq_substOp_leftGFI hg (hg.invFun_mem_Icc hy_cc),
      substOp_apply, hg.apply_invFun hy_cc]
  rw [paramLeftGFDRL_apply, heq_outer.deriv_eq,
    paramDeriv_substOp_eq_substOp_deriv hg hx hdiff_inner, substOp_apply,
    ← leftGFDRL_apply, leftGFDRL_leftGFI hMK_on hf_inv hgx_oo,
    substInvOp_apply, hg.invFun_apply (Ioo_subset_Icc_self hx)]

/-- **Theorem 1** (right-sided, L1267–1284):
for $(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$, $g \in \mathrm{IsPsiScale}(a, b)$,
$f \in C_{-1, g}[a, b)$ (in particular $f \in C^1_{-1, g}[a, b)$), and $x \in (a, b)$,
$(D_{b-, g}^{(K)} I_{b-, g}^{(M)} f)(x) = f(x)$. -/
theorem first_fundamental_theorem_rl_right {M K g f : ℝ → ℝ} {a b x : ℝ}
    (hMK : IsLuchkoPair M K) (hg : IsPsiScale g a b) (hf : MemParamLuchkoRight g a b f)
    (hx : x ∈ Ioo a b) :
    paramRightGFDRL K b g (paramRightGFI M b g f) x = f x := by
  have hMK_on := hMK.on (g b - g a)
  have hMK_fields := isLuchkoPairOn_iff.mp hMK_on
  have hf_inv : MemLuchkoRight (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoRight_iff_substInvOp hg).mp hf
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  have hrev_mem : MemLuchkoLeft (g a) (g b) (fun t ↦ substInvOp g a b f (g a + g b - t)) :=
    (memLuchkoRight_iff_rev).mp hf_inv
  have hInt : ∀ y ∈ Icc (g a) (g b),
      rightGFI K (g b) (rightGFI M (g b) (substInvOp g a b f)) y =
        ∫ u in y..g b, substInvOp g a b f u := fun y hy ↦ by
    rw [rightGFI_rightGFI hMK_fields.2.1 hMK_fields.1 hf_inv hy, rightGFI_apply,
      intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_of_le hy.2,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hpos : 0 < u - y := sub_pos.mpr hu.1
    have hle : u - y ≤ g b - g a := by linarith [hy.1, hu.2]
    rw [laplaceConv_comm, (isSoninPairOn_iff.mp hMK_fields.2.2) (u - y) ⟨hpos, hle⟩, one_smul]
  have hgx_rev : g a + g b - g x ∈ Ioo (g a) (g b) :=
    ⟨by linarith [hgx_oo.2], by linarith [hgx_oo.1]⟩
  have hcont_inv : ContinuousOn (substInvOp g a b f) (Ico (g a) (g b)) := by
    have h1 := hrev_mem.continuousOn_Ioc
    have h2 : ContinuousOn (fun y ↦ substInvOp g a b f (g a + g b - (g a + g b - y)))
        (Ico (g a) (g b)) :=
      h1.comp (continuousOn_const.sub continuousOn_id) fun y hy ↦
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact h2.congr fun y _ ↦ by ring_nf
  have hFTC : HasDerivAt (fun y ↦ ∫ u in y..g b, substInvOp g a b f u)
      (-substInvOp g a b f (g x)) (g x) := by
    have hint : IntervalIntegrable (substInvOp g a b f) volume (g x) (g b) := by
      have h := hrev_mem.intervalIntegrable (x := g a + g b - g x)
        (Ioo_subset_Icc_self hgx_rev)
      have hcomp := h.comp_sub_left (g a + g b)
      have h1 : g a + g b - (g a + g b - g x) = g x := by ring
      have h2 : g a + g b - g a = g b := by ring
      rw [h1, h2] at hcomp
      have heq_fn : (fun y ↦ substInvOp g a b f (g a + g b - (g a + g b - y))) =
          substInvOp g a b f := by
        ext y; ring_nf
      rw [heq_fn] at hcomp
      exact hcomp.symm
    have hcont : ContinuousAt (substInvOp g a b f) (g x) :=
      hcont_inv.continuousAt (Ico_mem_nhds hgx_oo.1 hgx_oo.2)
    have hmeas : StronglyMeasurableAtFilter (substInvOp g a b f) (𝓝 (g x)) volume :=
      (hcont_inv.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo (g x) hgx_oo
    exact intervalIntegral.integral_hasDerivAt_left hint hmeas hcont
  have heq_inner : rightGFI K (g b) (rightGFI M (g b) (substInvOp g a b f)) =ᶠ[𝓝 (g x)]
      fun y ↦ ∫ u in y..g b, substInvOp g a b f u := by
    filter_upwards [Ioo_mem_nhds hgx_oo.1 hgx_oo.2] with y hy
    exact hInt y (Ioo_subset_Icc_self hy)
  have hdiff_inner : DifferentiableAt ℝ
      (rightGFI K (g b) (rightGFI M (g b) (substInvOp g a b f))) (g x) :=
    hFTC.differentiableAt.congr_of_eventuallyEq heq_inner
  have heq_outer : paramRightGFI K b g (paramRightGFI M b g f) =ᶠ[𝓝 x]
      substOp g (rightGFI K (g b) (rightGFI M (g b) (substInvOp g a b f))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    have hu_cc : u ∈ Icc a b := Ioo_subset_Icc_self hu
    have hgu_cc : g u ∈ Icc (g a) (g b) := hg.image_Icc ▸ mem_image_of_mem g hu_cc
    rw [paramRightGFI_eq_substOp_rightGFI hg hu_cc, substOp_apply, substOp_apply]
    refine rightGFI_congr' hgu_cc.2 fun y hy ↦ ?_
    have hy_cc : y ∈ Icc (g a) (g b) := ⟨hgu_cc.1.trans hy.1.le, hy.2.le⟩
    rw [substInvOp_apply, paramRightGFI_eq_substOp_rightGFI hg (hg.invFun_mem_Icc hy_cc),
      substOp_apply, hg.apply_invFun hy_cc]
  rw [paramRightGFDRL_apply, heq_outer.deriv_eq, neg_mul,
    paramDeriv_substOp_eq_substOp_deriv hg hx hdiff_inner, substOp_apply,
    ← rightGFDRL_apply, rightGFDRL_rightGFI hMK_on hf_inv hgx_oo,
    substInvOp_apply, hg.invFun_apply (Ioo_subset_Icc_self hx)]

/-- **Theorem 2** (left-sided, L1332–1343):
for $(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$, $g \in \mathrm{IsPsiScale}(a, b)$,
$f \in C^1_{-1, g}(a, b]$, and $x \in (a, b)$,
$(D_{a+, g}^{(K),*} I_{a+, g}^{(M)} f)(x) = f(x)$. -/
theorem first_fundamental_theorem_caputo_left {M K g f : ℝ → ℝ} {a b x : ℝ}
    (hMK : IsLuchkoPair M K) (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Left g a b f)
    (hx : x ∈ Ioo a b) :
    paramLeftGFDCaputo K a g (paramLeftGFI M a g f) x = f x := by
  have hMK_on := hMK.on (g b - g a)
  have hMK_fields := isLuchkoPairOn_iff.mp hMK_on
  have hf_inv : MemLuchkoC1Left (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Left_iff_substInvOp hg).mp hf
  have heq_Icc : EqOn (leftGFI M (g a) (substInvOp g a b f))
      (substInvOp g a b (paramLeftGFI M a g f)) (Icc (g a) (g b)) := fun y hy ↦ by
    rw [substInvOp_apply, paramLeftGFI_eq_substOp_leftGFI hg (hg.invFun_mem_Icc hy),
      substOp_apply, hg.apply_invFun hy]
  have hIf_C1 : MemParamLuchkoC1Left g a b (paramLeftGFI M a g f) :=
    (memParamLuchkoC1Left_iff_substInvOp hg).mpr
      (memLuchkoC1Left_congr (memLuchkoC1Left_leftGFI hMK_fields.1 hf_inv) heq_Icc)
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  rw [paramLeftGFDCaputo_eq_substOp_leftGFDCaputo hg hIf_C1 (Ioo_subset_Icc_self hx),
    substOp_apply, leftGFDCaputo_apply, intervalIntegral.integral_of_le hgx_oo.1.le,
    integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ u in Ioo (g a) (g x),
      K (g x - u) • deriv (substInvOp g a b (paramLeftGFI M a g f)) u =
      ∫ u in Ioo (g a) (g x),
        K (g x - u) • deriv (leftGFI M (g a) (substInvOp g a b f)) u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_oo : u ∈ Ioo (g a) (g b) := ⟨hu.1, hu.2.trans hgx_oo.2⟩
    have hev : leftGFI M (g a) (substInvOp g a b f) =ᶠ[𝓝 u]
        substInvOp g a b (paramLeftGFI M a g f) := by
      filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with y hy
      exact heq_Icc (Ioo_subset_Icc_self hy)
    rw [hev.deriv_eq]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hgx_oo.1.le,
    ← leftGFDCaputo_apply, leftGFDCaputo_leftGFI hMK_on hf_inv hgx_oo,
    substInvOp_apply, hg.invFun_apply (Ioo_subset_Icc_self hx)]

/-- **Theorem 2** (right-sided, L1332–1349):
for $(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$, $g \in \mathrm{IsPsiScale}(a, b)$,
$f \in C^1_{-1, g}[a, b)$, and $x \in (a, b)$,
$(D_{b-, g}^{(K),*} I_{b-, g}^{(M)} f)(x) = f(x)$. -/
theorem first_fundamental_theorem_caputo_right {M K g f : ℝ → ℝ} {a b x : ℝ}
    (hMK : IsLuchkoPair M K) (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Right g a b f)
    (hx : x ∈ Ioo a b) :
    paramRightGFDCaputo K b g (paramRightGFI M b g f) x = f x := by
  have hMK_on := hMK.on (g b - g a)
  have hMK_fields := isLuchkoPairOn_iff.mp hMK_on
  have hf_inv : MemLuchkoC1Right (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Right_iff_substInvOp hg).mp hf
  have heq_Icc : EqOn (rightGFI M (g b) (substInvOp g a b f))
      (substInvOp g a b (paramRightGFI M b g f)) (Icc (g a) (g b)) := fun y hy ↦ by
    rw [substInvOp_apply, paramRightGFI_eq_substOp_rightGFI hg (hg.invFun_mem_Icc hy),
      substOp_apply, hg.apply_invFun hy]
  have hIf_C1 : MemParamLuchkoC1Right g a b (paramRightGFI M b g f) :=
    (memParamLuchkoC1Right_iff_substInvOp hg).mpr
      (memLuchkoC1Right_congr (memLuchkoC1Right_rightGFI hMK_fields.1 hf_inv) heq_Icc)
  have hgx_oo : g x ∈ Ioo (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  rw [paramRightGFDCaputo_eq_substOp_rightGFDCaputo hg hIf_C1 (Ioo_subset_Icc_self hx),
    substOp_apply, rightGFDCaputo_apply, intervalIntegral.integral_of_le hgx_oo.2.le,
    integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ u in Ioo (g x) (g b),
      K (u - g x) • deriv (substInvOp g a b (paramRightGFI M b g f)) u =
      ∫ u in Ioo (g x) (g b),
        K (u - g x) • deriv (rightGFI M (g b) (substInvOp g a b f)) u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_oo : u ∈ Ioo (g a) (g b) := ⟨hgx_oo.1.trans hu.1, hu.2⟩
    have hev : rightGFI M (g b) (substInvOp g a b f) =ᶠ[𝓝 u]
        substInvOp g a b (paramRightGFI M b g f) := by
      filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with y hy
      exact heq_Icc (Ioo_subset_Icc_self hy)
    rw [hev.deriv_eq]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hgx_oo.2.le,
    ← rightGFDCaputo_apply, rightGFDCaputo_rightGFI hMK_on hf_inv hgx_oo,
    substInvOp_apply, hg.invFun_apply (Ioo_subset_Icc_self hx)]

end FirstFundamentalTheorems

/-! ### Section 4.2: Second Fundamental Theorems of Parametric GFC (Theorems 3 and 4) -/

section SecondFundamentalTheorems

/-- **Theorem 3** (left-sided, L1397–1408):
for $(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$, $g \in \mathrm{IsPsiScale}(a, b)$,
$f \in C^1_{-1, g}(a, b]$, and $x \in (a, b]$,
$(I_{a+, g}^{(M)} D_{a+, g}^{(K)} f)(x) = f(x)$. -/
theorem second_fundamental_theorem_rl_left {M K g f : ℝ → ℝ} {a b x : ℝ}
    (hMK : IsLuchkoPair M K) (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Left g a b f)
    (hx : x ∈ Ioc a b) :
    paramLeftGFI M a g (paramLeftGFDRL K a g f) x = f x := by
  have hMK_on := hMK.on (g b - g a)
  have hMK_fields := isLuchkoPairOn_iff.mp hMK_on
  have hf_inv : MemLuchkoC1Left (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Left_iff_substInvOp hg).mp hf
  have hgx_oc : g x ∈ Ioc (g a) (g b) :=
    ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioc_subset_Icc_self hx) hx.1,
      hg.strictMonoOn.monotoneOn (Ioc_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  rw [paramLeftGFI_eq_substOp_leftGFI hg (Ioc_subset_Icc_self hx), substOp_apply]
  have hcongr : leftGFI M (g a) (substInvOp g a b (paramLeftGFDRL K a g f)) (g x) =
      leftGFI M (g a) (leftGFDRL K (g a) (substInvOp g a b f)) (g x) := by
    refine leftGFI_congr hgx_oc.1.le fun y hy ↦ ?_
    have hy_oo : y ∈ Ioo (g a) (g b) := ⟨hy.1, hy.2.trans_le hgx_oc.2⟩
    have hu_oo : IsPsiScale.invFun g a b y ∈ Ioo a b := hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy_oo
    rw [substInvOp_apply, paramLeftGFDRL_eq_substOp_leftGFDRL hMK_fields.2.1 hg hf hu_oo,
      substOp_apply, hg.apply_invFun (Ioo_subset_Icc_self hy_oo)]
  rw [hcongr, leftGFI_leftGFDRL hMK_on hf_inv hgx_oc,
    substInvOp_apply, hg.invFun_apply (Ioc_subset_Icc_self hx)]

/-- **Theorem 3** (right-sided, L1397–1414):
for $(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$, $g \in \mathrm{IsPsiScale}(a, b)$,
$f \in C^1_{-1, g}[a, b)$, and $x \in [a, b)$,
$(I_{b-, g}^{(M)} D_{b-, g}^{(K)} f)(x) = f(x)$. -/
theorem second_fundamental_theorem_rl_right {M K g f : ℝ → ℝ} {a b x : ℝ}
    (hMK : IsLuchkoPair M K) (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Right g a b f)
    (hx : x ∈ Ico a b) :
    paramRightGFI M b g (paramRightGFDRL K b g f) x = f x := by
  have hMK_on := hMK.on (g b - g a)
  have hMK_fields := isLuchkoPairOn_iff.mp hMK_on
  have hf_inv : MemLuchkoC1Right (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Right_iff_substInvOp hg).mp hf
  have hgx_co : g x ∈ Ico (g a) (g b) :=
    ⟨hg.strictMonoOn.monotoneOn ⟨le_rfl, hg.lt.le⟩ (Ico_subset_Icc_self hx) hx.1,
      hg.strictMonoOn (Ico_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  rw [paramRightGFI_eq_substOp_rightGFI hg (Ico_subset_Icc_self hx), substOp_apply]
  have hcongr : rightGFI M (g b) (substInvOp g a b (paramRightGFDRL K b g f)) (g x) =
      rightGFI M (g b) (rightGFDRL K (g b) (substInvOp g a b f)) (g x) := by
    refine rightGFI_congr' hgx_co.2.le fun y hy ↦ ?_
    have hy_oo : y ∈ Ioo (g a) (g b) := ⟨hgx_co.1.trans_lt hy.1, hy.2⟩
    have hu_oo : IsPsiScale.invFun g a b y ∈ Ioo a b := hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy_oo
    rw [substInvOp_apply, paramRightGFDRL_eq_substOp_rightGFDRL hMK_fields.2.1 hg hf hu_oo,
      substOp_apply, hg.apply_invFun (Ioo_subset_Icc_self hy_oo)]
  rw [hcongr, rightGFI_rightGFDRL hMK_on hf_inv hgx_co,
    substInvOp_apply, hg.invFun_apply (Ico_subset_Icc_self hx)]

/-- **Theorem 4** (left-sided, L1455–1467):
for $(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$, $g \in \mathrm{IsPsiScale}(a, b)$,
$f \in C^1_{-1, g}(a, b]$, and $x \in [a, b]$,
$(I_{a+, g}^{(M)} D_{a+, g}^{(K),*} f)(x) = f(x) - f(a)$. -/
theorem second_fundamental_theorem_caputo_left {M K g f : ℝ → ℝ} {a b x : ℝ}
    (hMK : IsLuchkoPair M K) (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Left g a b f)
    (hx : x ∈ Icc a b) :
    paramLeftGFI M a g (paramLeftGFDCaputo K a g f) x = f x - f a := by
  have hMK_on := hMK.on (g b - g a)
  have hf_inv : MemLuchkoC1Left (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Left_iff_substInvOp hg).mp hf
  have hgx_cc : g x ∈ Icc (g a) (g b) := hg.image_Icc ▸ mem_image_of_mem g hx
  rw [paramLeftGFI_eq_substOp_leftGFI hg hx, substOp_apply]
  have hcongr : leftGFI M (g a) (substInvOp g a b (paramLeftGFDCaputo K a g f)) (g x) =
      leftGFI M (g a) (leftGFDCaputo K (g a) (substInvOp g a b f)) (g x) := by
    refine leftGFI_congr hgx_cc.1 fun y hy ↦ ?_
    have hy_cc : y ∈ Icc (g a) (g b) := ⟨hy.1.le, hy.2.le.trans hgx_cc.2⟩
    rw [substInvOp_apply,
      paramLeftGFDCaputo_eq_substOp_leftGFDCaputo hg hf (hg.invFun_mem_Icc hy_cc),
      substOp_apply, hg.apply_invFun hy_cc]
  rw [hcongr, leftGFI_leftGFDCaputo hMK_on hf_inv hgx_cc,
    substInvOp_apply, substInvOp_apply, hg.invFun_apply hx, hg.invFun_left]

/-- **Theorem 4** (right-sided, sharp repair, L1468–1474):
for $(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$, $g \in \mathrm{IsPsiScale}(a, b)$,
$f \in C^1_{-1, g}[a, b)$, and $x \in [a, b]$,
$(I_{b-, g}^{(M)} D_{b-, g}^{(K),*} f)(x) = f(x) - f(b)$
(repairing the printed sign $f(b) - f(x)$). -/
theorem second_fundamental_theorem_caputo_right {M K g f : ℝ → ℝ} {a b x : ℝ}
    (hMK : IsLuchkoPair M K) (hg : IsPsiScale g a b) (hf : MemParamLuchkoC1Right g a b f)
    (hx : x ∈ Icc a b) :
    paramRightGFI M b g (paramRightGFDCaputo K b g f) x = f x - f b := by
  have hMK_on := hMK.on (g b - g a)
  have hf_inv : MemLuchkoC1Right (g a) (g b) (substInvOp g a b f) :=
    (memParamLuchkoC1Right_iff_substInvOp hg).mp hf
  have hgx_cc : g x ∈ Icc (g a) (g b) := hg.image_Icc ▸ mem_image_of_mem g hx
  rw [paramRightGFI_eq_substOp_rightGFI hg hx, substOp_apply]
  have hcongr : rightGFI M (g b) (substInvOp g a b (paramRightGFDCaputo K b g f)) (g x) =
      rightGFI M (g b) (rightGFDCaputo K (g b) (substInvOp g a b f)) (g x) := by
    refine rightGFI_congr' hgx_cc.2 fun y hy ↦ ?_
    have hy_cc : y ∈ Icc (g a) (g b) := ⟨hgx_cc.1.trans hy.1.le, hy.2.le⟩
    rw [substInvOp_apply,
      paramRightGFDCaputo_eq_substOp_rightGFDCaputo hg hf (hg.invFun_mem_Icc hy_cc),
      substOp_apply, hg.apply_invFun hy_cc]
  rw [hcongr, rightGFI_rightGFDCaputo hMK_on hf_inv hgx_cc,
    substInvOp_apply, substInvOp_apply, hg.invFun_apply hx, hg.invFun_right]

/-- Genuine-carrier counterexample refuting the literal printed right-sided formula
$(I_{b-, g}^{(M)} D_{b-, g}^{(K),*} f)(x) = f(b) - f(x)$ in Theorem 4 (Section 4.2,
L1469–1470) under all standing hypotheses: $M = K = h_{1/2}$, $g(x) = x + 1$, $f(x) = x$ on
$[0, 1]$ at interior point $x = 1/2$, where the LHS equals $-1/2$ and the printed RHS is $+1/2$. -/
theorem second_ft_caputo_right_literal_counterexample :
    ∃ (M K g f : ℝ → ℝ) (a b x : ℝ),
      IsLuchkoPair M K ∧ IsParametricScale g a b ∧ MemParamLuchkoC1Right g a b f ∧
      x ∈ Ioo a b ∧
      paramRightGFI M b g (paramRightGFDCaputo K b g f) x ≠ f b - f x := by
  have hMK : IsLuchkoPair (soninPowerKernel (1 / 2) 1) (soninPowerKernel (1 / 2) 1) := by
    have h := isLuchkoPair_soninPowerKernel (α := 1 / 2) (lam := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hK : (fun x : ℝ ↦ (1 : ℝ) * soninPowerKernel (1 - 1 / 2) 1 x) =
        soninPowerKernel (1 / 2) 1 := by
      ext y; norm_num
    rwa [hK] at h
  have hg : IsParametricScale (fun x : ℝ ↦ x + 1) 0 1 := by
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
  have hf : MemParamLuchkoC1Right (fun x : ℝ ↦ x + 1) 0 1 id := by
    rw [memParamLuchkoC1Right_iff]
    exact ⟨continuousOn_id, fun _ _ ↦ differentiableAt_id, 0, by norm_num, fun _ ↦ 1,
      continuousOn_const, fun _ _ ↦ by simp [deriv_id]⟩
  refine ⟨soninPowerKernel (1 / 2) 1, soninPowerKernel (1 / 2) 1, fun x ↦ x + 1, id,
    0, 1, 1 / 2, hMK, hg, hf, by norm_num, ?_⟩
  rw [second_fundamental_theorem_caputo_right hMK hg.isPsiScale hf (by norm_num)]
  norm_num

end SecondFundamentalTheorems

/-! ### Joint Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness demonstrating that all standing hypotheses of Propositions 1–7 and
Theorems 1–4 are simultaneously satisfied on a genuinely nonlinear scale $g(x) = x^2 + 1$ on
$[1, 2]$, asymmetric Luchko pair $(h_{1/3}, h_{2/3})$, and non-constant cubic $f(x) = x^3$ at
$x = 3/2 \in (1, 2)$, together with all four fundamental theorem identities. -/
theorem parametric_gfc_joint_witness :
    let M : ℝ → ℝ := soninPowerKernel (1 / 3) 1
    let K : ℝ → ℝ := fun t ↦ 1 * soninPowerKernel (1 - 1 / 3) 1 t
    let g : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    let f : ℝ → ℝ := fun x ↦ x ^ 3
    IsLuchkoPair M K ∧ IsParametricScale g 1 2 ∧
      MemParamLuchkoC1Left g 1 2 f ∧ MemParamLuchkoC1Right g 1 2 f ∧
      (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 ∧
      paramLeftGFDRL K 1 g (paramLeftGFI M 1 g f) (3 / 2) = f (3 / 2) ∧
      paramLeftGFDCaputo K 1 g (paramLeftGFI M 1 g f) (3 / 2) = f (3 / 2) ∧
      paramLeftGFI M 1 g (paramLeftGFDRL K 1 g f) (3 / 2) = f (3 / 2) ∧
      paramLeftGFI M 1 g (paramLeftGFDCaputo K 1 g f) (3 / 2) = f (3 / 2) - f 1 ∧
      paramRightGFI M 2 g (paramRightGFDCaputo K 2 g f) (3 / 2) = f (3 / 2) - f 2 := by
  intro M K g f
  have hMK : IsLuchkoPair M K :=
    isLuchkoPair_soninPowerKernel (by norm_num) (by norm_num) (by norm_num)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 * t) t := fun t ↦ by
    simpa [g] using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
  have hg : IsParametricScale g 1 2 := by
    rw [isParametricScale_iff]
    refine ⟨IsPsiScale.of_hasDerivAt (by norm_num)
      (fun t _ ↦ (hg_deriv t).differentiableAt) ?_ ?_,
      fun x hx ↦ by dsimp [g]; nlinarith [hx.1]⟩
    · have hc : ContinuousOn (fun t : ℝ ↦ 2 * t) (Icc 1 2) :=
        continuousOn_const.mul continuousOn_id
      exact hc.congr fun t _ ↦ (hg_deriv t).deriv
    · intro t ht
      rw [(hg_deriv t).deriv]
      linarith [ht.1]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (3 * t ^ 2) t := fun t ↦ by
    simpa [f] using hasDerivAt_pow 3 t
  have hf_cont : ContinuousOn f (Icc 1 2) := (continuous_pow 3).continuousOn
  have hf_vcont : ContinuousOn (fun t : ℝ ↦ 3 * t ^ 2) (Icc 1 2) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  have hfL : MemParamLuchkoC1Left g 1 2 f := by
    rw [memParamLuchkoC1Left_iff]
    exact ⟨hf_cont, fun t _ ↦ (hf_deriv t).differentiableAt, 0, by norm_num,
      fun t ↦ 3 * t ^ 2, hf_vcont, fun t _ ↦ by rw [(hf_deriv t).deriv]; simp⟩
  have hfR : MemParamLuchkoC1Right g 1 2 f := by
    rw [memParamLuchkoC1Right_iff]
    exact ⟨hf_cont, fun t _ ↦ (hf_deriv t).differentiableAt, 0, by norm_num,
      fun t ↦ 3 * t ^ 2, hf_vcont, fun t _ ↦ by rw [(hf_deriv t).deriv]; simp⟩
  have hx : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := by norm_num
  exact ⟨hMK, hg, hfL, hfR, hx,
    first_fundamental_theorem_rl_left hMK hg.isPsiScale hfL.to_memParamLuchkoLeft hx,
    first_fundamental_theorem_caputo_left hMK hg.isPsiScale hfL hx,
    second_fundamental_theorem_rl_left hMK hg.isPsiScale hfL (Ioo_subset_Ioc_self hx),
    second_fundamental_theorem_caputo_left hMK hg.isPsiScale hfL (Ioo_subset_Icc_self hx),
    second_fundamental_theorem_caputo_right hMK hg.isPsiScale hfR (Ioo_subset_Icc_self hx)⟩

end NonVacuity

end Papers.arxiv_2509_12218
