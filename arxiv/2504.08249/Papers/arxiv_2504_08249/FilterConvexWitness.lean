module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08249.FilterSensitivity

/-!
# Non-Affine Convex Safety-Filter Witness

Non-degenerate planar ($n = m = 2, N = L = 1$) benchmark witness satisfying all standing regularity
and constraint-qualification hypotheses (`ControlAffineSystem.IsC1`, `IsNominalStabilizing`,
`SatisfiesAssumption1`, and `SatisfiesAssumption2`) with a strictly nonlinear $C^2$ convex
constraint $\ell_1(\theta, x) = (\theta_1 - 3/4)^2 + \theta_2^2 - \bigl(1/4 + \frac{1}{16}
\frac{x_1^2}{1 + x_1^2}\bigr) \le 0$ that is not affine in $\theta$, demonstrating non-vacuity of
`locallyLipschitzOn_cbfFilter_of_contDiff2`, `locallyLipschitz_filteredField_of_contDiff2`, and
`exists_local_filteredODESol_of_contDiff2`.

## Main declarations

- `Papers.arxiv_2504_08249.exists_planar_nonlinear_convex_locallyLipschitz_cbfFilter_witness`
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2504_08249

private noncomputable def nlSys : ControlAffineSystem 2 2 where
  drift _ := 0
  inputMatrix _ := 1

private noncomputable def nlKappa : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ -x

private noncomputable def nlH : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ 1 - x 0

private noncomputable def nlAlpha : Fin 1 → ℝ → ℝ := fun _ r ↦ r

private noncomputable def nlEll : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
  fun _ θ x ↦ (θ 0 - 3 / 4) ^ 2 + (θ 1) ^ 2 - (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2)))

private lemma nlSys_nominalField (x : Fin 2 → ℝ) : nlSys.nominalField nlKappa x = -x := by
  simp [ControlAffineSystem.nominalField_apply, ControlAffineSystem.field_apply, nlSys, nlKappa]

private lemma nlSys_isNominalStabilizing : IsNominalStabilizing nlSys nlKappa := by
  let V : (Fin 2 → ℝ) → ℝ := fun z ↦ (z 0) ^ 2 + (z 1) ^ 2
  have hnorm_le_V : ∀ z : Fin 2 → ℝ, ‖z‖ ^ 2 ≤ V z := by
    intro z
    have h0 : |z 0| ≤ Real.sqrt (V z) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h1 : |z 1| ≤ Real.sqrt (V z) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hpi : ‖z‖ ≤ Real.sqrt (V z) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i; fin_cases i
      · exact h0
      · exact h1
    calc ‖z‖ ^ 2 ≤ (Real.sqrt (V z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpi 2
      _ = V z := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hV_cont : Continuous V := by
    change Continuous (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2 + (z 1) ^ 2); fun_prop
  refine isNominalStabilizing_of_quadratic_lyapunov LipschitzWith.id.neg.locallyLipschitz
    (fun x ↦ by rw [nlSys_nominalField, neg_eq_zero]) V (c₁ := 1) (c₂ := 2) (c₃ := 2)
    zero_lt_one zero_lt_two zero_lt_two hV_cont (fun z ↦ ?_) (fun x₀ x hx t ht ↦ ?_)
  · have h0 : (z 0) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z 0) 2
    have h1 : (z 1) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z 1) 2
    dsimp only [V]; refine ⟨by simpa only [one_mul] using hnorm_le_V z, by linarith⟩
  · have hd : HasDerivWithinAt x (-(x t)) (Set.Ici t) t := by
      simpa only [nlSys_nominalField] using hx.hasDerivWithinAt_Ici ht
    let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
    let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
    have hd0 : HasDerivWithinAt (fun s ↦ x s 0) (-(x t 0)) (Set.Ici t) t :=
      (p₀.hasFDerivAt (x := x t)).comp_hasDerivWithinAt t hd
    have hd1 : HasDerivWithinAt (fun s ↦ x s 1) (-(x t 1)) (Set.Ici t) t :=
      (p₁.hasFDerivAt (x := x t)).comp_hasDerivWithinAt t hd
    have hsq0 : HasDerivWithinAt (fun s ↦ (x s 0) ^ 2) (-2 * (x t 0) ^ 2) (Set.Ici t) t := by
      convert hd0.pow 2 using 1; ring
    have hsq1 : HasDerivWithinAt (fun s ↦ (x s 1) ^ 2) (-2 * (x t 1) ^ 2) (Set.Ici t) t := by
      convert hd1.pow 2 using 1; ring
    refine ⟨-2 * V (x t), (hsq0.add hsq1).congr_deriv (by dsimp only [V]; ring), ?_⟩
    linarith [hnorm_le_V (x t)]

private lemma fderiv_nlH_zero (x : Fin 2 → ℝ) :
    fderiv ℝ (nlH 0) x = -(ContinuousLinearMap.proj (0 : Fin 2)) := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have heq : nlH 0 = fun z : Fin 2 → ℝ ↦ 1 - p₀ z := by ext z; rfl
  have hd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 1 - p₀ z) (0 - p₀) x :=
    (hasFDerivAt_const (1 : ℝ) x).sub p₀.hasFDerivAt
  rw [heq, hd.fderiv, zero_sub]

private lemma nl_cbf_eval (θ x : Fin 2 → ℝ) :
    fderiv ℝ (nlH 0) x (nlSys.field (nlKappa x + θ) x) + nlAlpha 0 (nlH 0 x) = 1 - θ 0 := by
  rw [fderiv_nlH_zero]
  simp only [neg_apply, ContinuousLinearMap.proj_apply, ControlAffineSystem.field_apply,
    nlSys, nlKappa, nlAlpha, nlH, Matrix.one_mulVec, zero_add, Pi.add_apply, Pi.neg_apply]
  ring

private lemma nl_grad_inr (θ d x : Fin 2 → ℝ) :
    constraintGradTheta nlSys nlKappa nlH nlAlpha nlEll (Sum.inr 0) θ x d = d 0 := by
  rw [constraintGradTheta_inr_apply, fderiv_nlH_zero]; simp [nlSys]

private lemma nl_assumption1 : SatisfiesAssumption1 nlH := by
  rw [satisfiesAssumption1_iff]
  refine ⟨fun i x _ ↦ ?_, ⟨0, ?_⟩, ?_⟩
  · rw [Subsingleton.elim i 0, fderiv_nlH_zero]
    intro h0; have hval := DFunLike.congr_fun h0 (fun _ ↦ 1); simp at hval
  · rw [mem_cbfSafeSet_iff]; intro i; rw [Subsingleton.elim i 0]
    change 0 ≤ 1 - (0 : Fin 2 → ℝ) 0; norm_num
  · have hcont : Continuous (nlH 0) := by
      change Continuous (fun x : Fin 2 → ℝ ↦ 1 - x 0); fun_prop
    have hsub : {x : Fin 2 → ℝ | 0 < nlH 0 x} ⊆ cbfSafeSet nlH := by
      intro x hx; rw [mem_cbfSafeSet_iff]; intro i; rw [Subsingleton.elim i 0]; exact le_of_lt hx
    exact interior_mono hsub (mem_interior_iff_mem_nhds.mpr
      ((isOpen_Ioi.preimage hcont).mem_nhds (by change (0 : ℝ) < 1 - 0; norm_num)))

private lemma nlEll_not_affine : ¬ ∃ a b, IsAffineInTheta nlEll a b := by
  rintro ⟨a, b, haff⟩
  rw [isAffineInTheta_iff] at haff
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hlin : nlEll 0 ((2 : ℝ) • e₀) 0 - 2 * nlEll 0 e₀ 0 + nlEll 0 0 0 = 0 := by
    rw [haff 0 ((2 : ℝ) • e₀) 0, haff 0 e₀ 0, haff 0 0 0, dotProduct_smul, dotProduct_zero,
      smul_eq_mul]
    ring
  have hval : nlEll 0 ((2 : ℝ) • e₀) 0 - 2 * nlEll 0 e₀ 0 + nlEll 0 0 0 = 2 := by
    simp [nlEll, e₀]; norm_num
  linarith

private lemma nlEll_contDiff :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nlEll 0 p.1 p.2) := by
  let q₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let q₁ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let r₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
  exact (((q₀.contDiff.sub contDiff_const).pow 2).add (q₁.contDiff.pow 2)).sub
    (contDiff_const.add (contDiff_const.mul
      ((r₀.contDiff.pow 2).div (contDiff_const.add (r₀.contDiff.pow 2)) fun p ↦ by positivity)))

private lemma nlEll_convexOn (x : Fin 2 → ℝ) : ConvexOn ℝ Set.univ (fun θ ↦ nlEll 0 θ x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  change (a * u 0 + b * v 0 - 3 / 4) ^ 2 + (a * u 1 + b * v 1) ^ 2 -
      (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2))) ≤
    a * ((u 0 - 3 / 4) ^ 2 + (u 1) ^ 2 - (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2)))) +
    b * ((v 0 - 3 / 4) ^ 2 + (v 1) ^ 2 - (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2))))
  have hb_eq : b = 1 - a := by linarith
  have h1 : (a * (u 0 - 3 / 4) + b * (v 0 - 3 / 4)) ^ 2 ≤
      a * (u 0 - 3 / 4) ^ 2 + b * (v 0 - 3 / 4) ^ 2 := by
    rw [hb_eq]; nlinarith [sq_nonneg (u 0 - v 0), mul_nonneg ha (show 0 ≤ 1 - a by linarith)]
  have h2 : (a * u 1 + b * v 1) ^ 2 ≤ a * (u 1) ^ 2 + b * (v 1) ^ 2 := by
    rw [hb_eq]; nlinarith [sq_nonneg (u 1 - v 1), mul_nonneg ha (show 0 ≤ 1 - a by linarith)]
  have h3 : a * u 0 + b * v 0 - 3 / 4 = a * (u 0 - 3 / 4) + b * (v 0 - 3 / 4) := by
    rw [hb_eq]; ring
  have h4 : a * (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2))) +
      b * (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2))) =
      1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2)) := by
    rw [hb_eq]; ring
  rw [h3]; linarith

private lemma nlEll_fderiv (θ d x : Fin 2 → ℝ) :
    fderiv ℝ (fun θ' ↦ nlEll 0 θ' x) θ d = 2 * (θ 0 - 3 / 4) * d 0 + 2 * θ 1 * d 1 := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have hd : fderiv ℝ (fun θ' ↦ nlEll 0 θ' x) θ =
      (2 • (p₀ θ - 3 / 4) ^ (2 - 1)) • p₀ + (2 • p₁ θ ^ (2 - 1)) • p₁ := by
    have h1 := (((p₀.hasFDerivAt (x := θ)).sub_const (3 / 4 : ℝ)).pow 2).add
      ((p₁.hasFDerivAt (x := θ)).pow 2)
    exact (h1.sub_const (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2)))).fderiv
  rw [hd]; simp [p₀, p₁]

private lemma nl_assumption2 : SatisfiesAssumption2 nlSys nlKappa nlH nlAlpha nlEll := by
  rw [satisfiesAssumption2_iff]; intro x
  let θs : Fin 2 → ℝ := fun i ↦ if i = 0 then (3 / 4 : ℝ) else 0
  have hxq : 0 ≤ (x 0) ^ 2 / (1 + (x 0) ^ 2) := by positivity
  refine ⟨fun j ↦ by rw [Subsingleton.elim j 0]; exact ⟨nlEll_convexOn x,
      (nlEll_contDiff.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)⟩,
    ⟨WithLp.toLp 2 θs, (mem_cbfFeasibleSet_iff).mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩,
    fun θ _ ↦ ⟨satisfiesMFCQAt_iff.mpr ?_, satisfiesCRCQAt_iff.mpr ?_⟩⟩
  · rw [Subsingleton.elim j 0]; change nlEll 0 θs x ≤ 0
    simp only [nlEll, θs]; norm_num; linarith
  · rw [Subsingleton.elim i 0, nl_cbf_eval]; simp [θs]; norm_num
  · refine ⟨θs - θ, fun k hk ↦ ?_⟩
    rcases k with j | i
    · rw [Subsingleton.elim j 0, mem_activeConstraintSet_inl_iff] at hk
      change (θ 0 - 3 / 4) ^ 2 + (θ 1) ^ 2 -
        (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2))) = 0 at hk
      rw [Subsingleton.elim j 0, constraintGradTheta_inl, nlEll_fderiv]
      simp only [Pi.sub_apply, θs, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      nlinarith
    · rw [Subsingleton.elim i 0, mem_activeConstraintSet_inr_iff, nl_cbf_eval] at hk
      rw [Subsingleton.elim i 0, nl_grad_inr]; simp [θs]; linarith
  · classical
    let act := activeConstraintSet nlSys nlKappa nlH nlAlpha nlEll θ x
    let S₁ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {p | 0 < (p.1 0 - 3 / 4) ^ 2 + (p.1 1) ^ 2}
    let S₂ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {p | p.1 1 ≠ 0}
    let U₁ := if Sum.inl 0 ∈ act then S₁ else Set.univ
    let U₂ := if Sum.inl 0 ∈ act ∧ Sum.inr 0 ∈ act then S₂ else Set.univ
    have hU₁ : U₁ ∈ 𝓝 (θ, x) := by
      dsimp only [U₁]; split_ifs with hinl
      · refine (isOpen_lt continuous_const (((((continuous_apply 0).comp continuous_fst).sub
            continuous_const).pow 2).add
          (((continuous_apply 1).comp continuous_fst).pow 2))).mem_nhds ?_
        have hact : nlEll 0 θ x = 0 := mem_activeConstraintSet_inl_iff.mp hinl
        change (θ 0 - 3 / 4) ^ 2 + (θ 1) ^ 2 -
          (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2))) = 0 at hact
        change 0 < (θ 0 - 3 / 4) ^ 2 + (θ 1) ^ 2; linarith
      · exact Filter.univ_mem
    have hU₂ : U₂ ∈ 𝓝 (θ, x) := by
      dsimp only [U₂]; split_ifs with hboth
      · refine (isOpen_ne.preimage ((continuous_apply 1).comp continuous_fst)).mem_nhds ?_
        have h1 : nlEll 0 θ x = 0 := mem_activeConstraintSet_inl_iff.mp hboth.1
        have h2 : fderiv ℝ (nlH 0) x (nlSys.field (nlKappa x + θ) x) +
            nlAlpha 0 (nlH 0 x) = 0 := mem_activeConstraintSet_inr_iff.mp hboth.2
        rw [nl_cbf_eval] at h2
        change (θ 0 - 3 / 4) ^ 2 + (θ 1) ^ 2 -
          (1 / 4 + (1 / 16) * ((x 0) ^ 2 / (1 + (x 0) ^ 2))) = 0 at h1
        intro hzero; change θ 1 = 0 at hzero; nlinarith [hxq]
      · exact Filter.univ_mem
    refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun J hJ p hp ↦ ?_⟩
    have hli_at : ∀ q ∈ U₁ ∩ U₂, LinearIndependent ℝ (fun k : J ↦
        constraintGradTheta nlSys nlKappa nlH nlAlpha nlEll k q.1 q.2) := fun q hq ↦ by
      rw [Fintype.linearIndependent_iff]; intro c hc ⟨k, hk⟩
      let cExt : Fin 1 ⊕ Fin 1 → ℝ := fun m ↦ if hm : m ∈ J then c ⟨m, hm⟩ else 0
      have hcExt_inl : cExt (Sum.inl 0) * (2 * (q.1 0 - 3 / 4)) + cExt (Sum.inr 0) = 0 ∧
          cExt (Sum.inl 0) * (2 * q.1 1) = 0 := by
        have hsum_eq : ∀ f : Fin 1 ⊕ Fin 1 → ℝ, (∑ m : J, c m * f m.1) =
            cExt (Sum.inl 0) * f (Sum.inl 0) + cExt (Sum.inr 0) * f (Sum.inr 0) := fun f ↦ by
          have hsub : (∑ m : J, c m * f m.1) =
              ∑ m ∈ Finset.univ.filter (· ∈ J), cExt m * f m := by
            symm
            refine Finset.sum_bij (fun m hm ↦ ⟨m, (Finset.mem_filter.mp hm).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
              (fun m _ ↦ ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩)
              fun m hm ↦ by simp [cExt, (Finset.mem_filter.mp hm).2]
          rw [hsub, Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            simp [cExt, hm], Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
        have hv0 := DFunLike.congr_fun hc (fun i ↦ if i = 0 then (1 : ℝ) else 0)
        have hv1 := DFunLike.congr_fun hc (fun i ↦ if i = 1 then (1 : ℝ) else 0)
        simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at hv0 hv1
        have ht0 : ∀ m : Fin 1 ⊕ Fin 1, constraintGradTheta nlSys nlKappa nlH nlAlpha nlEll
            m q.1 q.2 (fun i ↦ if i = 0 then (1 : ℝ) else 0) =
            match m with | Sum.inl _ => 2 * (q.1 0 - 3 / 4) | Sum.inr _ => 1 := by
          rintro (j | i)
          · rw [Subsingleton.elim j 0, constraintGradTheta_inl, nlEll_fderiv]; norm_num
          · rw [Subsingleton.elim i 0, nl_grad_inr]; norm_num
        have ht1 : ∀ m : Fin 1 ⊕ Fin 1, constraintGradTheta nlSys nlKappa nlH nlAlpha nlEll
            m q.1 q.2 (fun i ↦ if i = 1 then (1 : ℝ) else 0) =
            match m with | Sum.inl _ => 2 * q.1 1 | Sum.inr _ => 0 := by
          rintro (j | i)
          · rw [Subsingleton.elim j 0, constraintGradTheta_inl, nlEll_fderiv]; norm_num
          · rw [Subsingleton.elim i 0, nl_grad_inr]; norm_num
        simp only [ht0] at hv0; simp only [ht1] at hv1
        rw [hsum_eq (fun m ↦ match m with
          | Sum.inl _ => 2 * (q.1 0 - 3 / 4) | Sum.inr _ => 1)] at hv0
        rw [hsum_eq (fun m ↦ match m with | Sum.inl _ => 2 * q.1 1 | Sum.inr _ => 0)] at hv1
        exact ⟨by simpa using hv0, by simpa using hv1⟩
      have hc0 : cExt (Sum.inl 0) = 0 ∧ cExt (Sum.inr 0) = 0 := by
        by_cases hinl : Sum.inl (0 : Fin 1) ∈ J
        · by_cases hinr : Sum.inr (0 : Fin 1) ∈ J
          · have hq2 : q ∈ S₂ := by
              have hb : Sum.inl (0 : Fin 1) ∈ act ∧ Sum.inr (0 : Fin 1) ∈ act :=
                ⟨hJ hinl, hJ hinr⟩
              have hq2' := hq.2
              dsimp only [U₂] at hq2'; simp only [hb] at hq2'; exact hq2'
            have hci : cExt (Sum.inl 0) = 0 :=
              (mul_eq_zero.mp hcExt_inl.2).resolve_right (mul_ne_zero two_ne_zero hq2)
            have hc1 := hcExt_inl.1
            rw [hci, zero_mul, zero_add] at hc1
            exact ⟨hci, hc1⟩
          · have hcinr : cExt (Sum.inr 0) = 0 := by simp [cExt, hinr]
            have hq1 : q ∈ S₁ := by
              have hmem : Sum.inl (0 : Fin 1) ∈ act := hJ hinl
              have hq1' := hq.1
              dsimp only [U₁] at hq1'; simp only [hmem, ↓reduceIte] at hq1'; exact hq1'
            rw [hcinr, add_zero] at hcExt_inl
            by_contra hnot
            have hci : cExt (Sum.inl 0) ≠ 0 := fun h ↦ hnot ⟨h, hcinr⟩
            have ha0 : q.1 0 - 3 / 4 = 0 := by
              have := (mul_eq_zero.mp hcExt_inl.1).resolve_left hci; linarith
            have ha1 : q.1 1 = 0 := by
              have := (mul_eq_zero.mp hcExt_inl.2).resolve_left hci; linarith
            change 0 < (q.1 0 - 3 / 4) ^ 2 + (q.1 1) ^ 2 at hq1
            rw [ha0, ha1] at hq1; norm_num at hq1
        · have hcinl : cExt (Sum.inl 0) = 0 := by simp [cExt, hinl]
          have hc1 := hcExt_inl.1
          rw [hcinl, zero_mul, zero_add] at hc1
          exact ⟨hcinl, hc1⟩
      rcases k with j | i
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        have : cExt (Sum.inl 0) = c ⟨Sum.inl 0, hk⟩ := by simp [cExt, hk]
        linarith [hc0.1]
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        have : cExt (Sum.inr 0) = c ⟨Sum.inr 0, hk⟩ := by simp [cExt, hk]
        linarith [hc0.2]
    have hp_li := (linearIndependent_iff_card_eq_finrank_span.mp (hli_at p hp)).symm
    have h0_li := (linearIndependent_iff_card_eq_finrank_span.mp
      (hli_at (θ, x) (mem_of_mem_nhds (inter_mem hU₁ hU₂)))).symm
    exact hp_li.trans h0_li.symm

/-- Non-affine convex planar benchmark witness satisfying `SatisfiesAssumption2` with strictly
nonlinear $C^2$ convex constraints `ℓ`, guaranteeing `LocallyLipschitz (cbfFilter ...)`,
`LocallyLipschitz (filteredField ...)`, and local forward ODE existence without `IsAffineInTheta`.
-/
theorem exists_planar_nonlinear_convex_locallyLipschitz_cbfFilter_witness :
    ∃ (sys : ControlAffineSystem 2 2) (κ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : Fin 1 → (Fin 2 → ℝ) → ℝ) (α : Fin 1 → ℝ → ℝ)
      (ℓ : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ),
      sys.IsC1 ∧
      IsNominalStabilizing sys κ ∧
      SatisfiesAssumption1 h ∧
      SatisfiesAssumption2 sys κ h α ℓ ∧
      (¬ ∃ a b, IsAffineInTheta ℓ a b) ∧
      LocallyLipschitz (cbfFilter sys κ h α ℓ) ∧
      LocallyLipschitz (filteredField sys κ h α ℓ) ∧
      ∀ x₀ : Fin 2 → ℝ, ∃ δ > (0 : ℝ), ∃ x : ℝ → (Fin 2 → ℝ),
        ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) Set.univ x₀ δ x := by
  have hsys_c1 : nlSys.IsC1 :=
    ControlAffineSystem.isC1_iff.mpr ⟨contDiff_const, contDiff_const⟩
  have hκ_cd : ContDiff ℝ 1 nlKappa := contDiff_id.neg
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have hh_cd : ∀ i : Fin 1, ContDiff ℝ 2 (nlH i) := fun i ↦ by
    rw [Subsingleton.elim i 0]; exact contDiff_const.sub p₀.contDiff
  have hα_cd : ∀ i : Fin 1, ContDiff ℝ 1 (nlAlpha i) := fun i ↦ by
    rw [Subsingleton.elim i 0]; exact contDiff_id
  have hℓ_cd : ∀ j : Fin 1,
      ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nlEll j p.1 p.2) := fun j ↦ by
    rw [Subsingleton.elim j 0]; exact nlEll_contDiff
  have hloc : LocallyLipschitzOn Set.univ (cbfFilter nlSys nlKappa nlH nlAlpha nlEll) :=
    locallyLipschitzOn_cbfFilter_of_contDiff2 isOpen_univ nl_assumption2
      hsys_c1 hκ_cd hh_cd hα_cd hℓ_cd
  refine ⟨nlSys, nlKappa, nlH, nlAlpha, nlEll,
    hsys_c1, nlSys_isNominalStabilizing, nl_assumption1, nl_assumption2,
    nlEll_not_affine,
    fun x ↦ by
      obtain ⟨K, s, hs, hlip⟩ := hloc (Set.mem_univ x)
      rw [nhdsWithin_univ] at hs; exact ⟨K, s, hs, hlip⟩,
    locallyLipschitz_filteredField_of_contDiff2 nl_assumption2
      hsys_c1 hκ_cd hh_cd hα_cd hℓ_cd,
    fun x₀ ↦ exists_local_filteredODESol_of_contDiff2 isOpen_univ nl_assumption2
      hsys_c1 hκ_cd hh_cd hα_cd hℓ_cd (Set.mem_univ x₀)⟩

end Papers.arxiv_2504_08249
