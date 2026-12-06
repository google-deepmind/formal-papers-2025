module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.FloquetTransform

/-!
# Properties of Floquet-Conjugated Fiberwise Operators

Norm bounds, self-adjointness, algebraic linearity/multiplicativity, and the Hilbert–Schmidt
$\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ estimate for direct-integral fiberwise operators
$\widehat{M} = \mathcal{F}_q^{-1} (\int^\oplus_{[0,1)} M(\theta)\,d\theta) \mathcal{F}_q$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 4: `floquetConjugate_hs_norm_sq_le`.
- Appendix A & Appendix B: `norm_fiberwiseOp_le`,
  `norm_floquetConjugate_le`, `isSelfAdjoint_floquetConjugate`, `floquetConjugate_add`,
  `floquetConjugate_smul`, `floquetConjugate_mul`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-- Integral of the quotient lift of a $1$-periodic real function over `torusHaar` equals its
interval integral over $[0, 1]$. -/
lemma integral_torusHaar_periodic_lift {F : ℝ → ℝ} (hper : Function.Periodic F 1) :
    ∫ t : AddCircle (1 : ℝ), hper.lift t ∂torusHaar = ∫ θ in (0 : ℝ)..1, F θ := by
  have heq : (fun t : AddCircle (1 : ℝ) ↦ hper.lift t) = AddCircle.liftIoc 1 0 F := by
    ext t
    simp only [AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]
    have hcoe : (((AddCircle.equivIoc 1 0 t).1 : ℝ) : AddCircle (1 : ℝ)) = t :=
      AddCircle.coe_equivIoc
    conv_lhs => rw [← hcoe, Function.Periodic.lift_coe]
  rw [heq, AddCircle.integral_haarAddCircle, inv_one, one_smul]
  convert AddCircle.integral_liftIoc_eq_intervalIntegral (f := F) (t := 0) 1 using 2
  norm_num

private lemma lp_norm_sq_eq_integral (f : Lp ℂ 2 torusHaar) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂torusHaar := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

private lemma integrable_norm_sq_of_Lp (f : Lp ℂ 2 torusHaar) :
    Integrable (fun t ↦ ‖f t‖ ^ 2) torusHaar :=
  (Lp.memLp f).norm.integrable_sq

private lemma integrable_finset_sum_torus {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) (f : ι → AddCircle (1 : ℝ) → E)
    (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → AddCircle (1 : ℝ) → E)
    (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    ∫ t, ∑ i ∈ s, f i t ∂torusHaar = ∑ i ∈ s, ∫ t, f i t ∂torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_torus s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma periodic_lift_measurable_local {α : Type*} [MeasurableSpace α]
    {f : ℝ → α} (hmeas : Measurable f) (hper : Function.Periodic f 1) :
    Measurable (hper.lift : AddCircle (1 : ℝ) → α) := by
  have heq : (hper.lift : AddCircle (1 : ℝ) → α) =
      (fun y : Set.Ioc (0 : ℝ) (0 + 1) ↦ f y.1) ∘ (AddCircle.measurableEquivIoc 1 0) := by
    ext t
    simp only [Function.comp_apply]
    have hcoe : (((AddCircle.measurableEquivIoc 1 0 t).1 : ℝ) : AddCircle (1 : ℝ)) = t :=
      AddCircle.coe_equivIoc
    conv_lhs => rw [← hcoe, Function.Periodic.lift_coe]
  rw [heq]
  exact (hmeas.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIoc 1 0).measurable

/-- Almost-everywhere coordinate evaluation of `fiberwiseOp M ... g` on $\mathbb{T}$. -/
lemma fiberwiseOp_apply_ae {q : ℕ} (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C)
    (g : FloquetSpace q) (i : Fin q) :
    ∀ᵐ t ∂torusHaar,
      ((fiberwiseOp M hmeas hper hC hbdd g).ofLp i) t =
        ∑ j : Fin q,
          (by intro θ; exact congrFun (congrFun (hper θ) i) j :
            Function.Periodic (fun θ ↦ M θ i j) 1).lift t * (g.ofLp j) t := by
  let hp_ij (j : Fin q) : Function.Periodic (fun θ ↦ M θ i j) 1 :=
    fun θ ↦ congrFun (congrFun (hper θ) i) j
  let f : Fin q → Lp ℂ 2 torusHaar := fun j ↦
    periodicMulL2 (hmeas i j) (hp_ij j) hC
      (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g.ofLp j)
  have hsum : ((fiberwiseOp M hmeas hper hC hbdd g).ofLp i : AddCircle (1 : ℝ) → ℂ) =ᵐ[torusHaar]
      ∑ j : Fin q, (f j : AddCircle (1 : ℝ) → ℂ) := by
    rw [fiberwiseOp_ofLp_apply]
    change (↑(∑ j : Fin q, f j) : AddCircle (1 : ℝ) → ℂ) =ᵐ[torusHaar] _
    generalize (Finset.univ : Finset (Fin q)) = s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 torusHaar
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with t ht1 ht2
      simp only [Pi.add_apply] at ht1 ⊢
      rw [ht1, ht2]
  have hall : ∀ᵐ t ∂torusHaar, ∀ j : Fin q, (f j) t = (hp_ij j).lift t * (g.ofLp j) t := by
    rw [ae_all_iff]
    intro j
    dsimp only [f]
    rw [periodicMulL2_apply]
    exact MemLp.coeFn_toLp _
  filter_upwards [hsum, hall] with t ht hterm
  rw [ht, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

/-- Sharp operator norm bound: if `‖M θ‖ ≤ C` for all $\theta \in \mathbb{R}$, then
`‖fiberwiseOp M ...‖ ≤ C`. -/
theorem norm_fiberwiseOp_le {q : ℕ} (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C) :
    ‖fiberwiseOp M hmeas hper hC hbdd‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun g ↦ ?_
  have hsq : ‖fiberwiseOp M hmeas hper hC hbdd g‖ ^ 2 ≤ (C * ‖g‖) ^ 2 := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp_rw [lp_norm_sq_eq_integral]
    have hint_i (i : Fin q) :
        Integrable (fun t ↦ ‖(fiberwiseOp M hmeas hper hC hbdd g).ofLp i t‖ ^ 2)
          torusHaar := integrable_norm_sq_of_Lp _
    have hint_j (j : Fin q) : Integrable (fun t ↦ ‖g.ofLp j t‖ ^ 2) torusHaar :=
      integrable_norm_sq_of_Lp _
    rw [← integral_finset_sum_torus Finset.univ _ (fun i _ ↦ hint_i i),
      ← integral_finset_sum_torus Finset.univ _ (fun j _ ↦ hint_j j),
      ← integral_const_mul]
    have hae := ae_all_iff.2 fun i ↦ fiberwiseOp_apply_ae M hmeas hper hC hbdd g i
    refine integral_mono_ae (integrable_finset_sum_torus Finset.univ _ fun i _ ↦ hint_i i)
      ((integrable_finset_sum_torus Finset.univ _ fun j _ ↦ hint_j j).const_mul (C ^ 2)) ?_
    filter_upwards [hae] with t ht
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    let v : EuclideanSpace ℂ (Fin q) :=
      WithLp.toLp 2 fun j : Fin q ↦ (g.ofLp j) (θ : AddCircle (1 : ℝ))
    have hvec : ∑ i : Fin q,
        ‖(fiberwiseOp M hmeas hper hC hbdd g).ofLp i (θ : AddCircle (1 : ℝ))‖ ^ 2 =
        ‖(M θ).toEuclideanLin v‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ht i]
      congr 1
    have hv_norm : ∑ j : Fin q, ‖(g.ofLp j) (θ : AddCircle (1 : ℝ))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hvec, hv_norm]
    have hop : ‖(M θ).toEuclideanLin v‖ ≤ C * ‖v‖ := by
      have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (M θ)) v‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (M θ)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hbdd θ) (norm_nonneg v))
    calc ‖(M θ).toEuclideanLin v‖ ^ 2
        ≤ (C * ‖v‖) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
            exact hop)
      _ = C ^ 2 * ‖v‖ ^ 2 := by ring
  nlinarith [norm_nonneg (fiberwiseOp M hmeas hper hC hbdd g), mul_nonneg hC (norm_nonneg g)]

/-- Sharp operator norm bound on $\ell^2(\mathbb{Z})$: `‖floquetConjugate hq M ...‖ ≤ C`. -/
theorem norm_floquetConjugate_le {q : ℕ} (hq : 0 < q) (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C) :
    ‖floquetConjugate hq M hmeas hper hC hbdd‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ϕ ↦ ?_
  simp only [floquetConjugate_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map]
  simpa [LinearIsometryEquiv.norm_map] using
    (ContinuousLinearMap.le_opNorm (fiberwiseOp M hmeas hper hC hbdd)
      ((floquetTransform hq) ϕ)).trans
      (mul_le_mul_of_nonneg_right (norm_fiberwiseOp_le M hmeas hper hC hbdd)
        (norm_nonneg ((floquetTransform hq) ϕ)))

/-- If $M(\theta)$ is Hermitian for every $\theta \in \mathbb{R}$, then `floquetConjugate` is
self-adjoint on $\ell^2(\mathbb{Z})$. -/
theorem isSelfAdjoint_floquetConjugate {q : ℕ} (hq : 0 < q) (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C)
    (hherm : ∀ θ, (M θ).IsHermitian) :
    IsSelfAdjoint (floquetConjugate hq M hmeas hper hC hbdd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ϕ ψ ↦ ?_).symm
  simp only [floquetConjugate_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  rw [← (floquetTransform hq).inner_map_map ϕ
    ((floquetTransform hq).symm (fiberwiseOp M hmeas hper hC hbdd ((floquetTransform hq) ψ))),
    (floquetTransform hq).apply_symm_apply]
  simp only [PiLp.inner_apply, L2.inner_def, RCLike.inner_apply]
  have hintL (i : Fin q) : Integrable
      (fun t ↦ ((floquetTransform hq ψ).ofLp i) t *
        starRingEnd ℂ (((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)).ofLp i) t))
      torusHaar := by
    have h := L2.integrable_inner (𝕜 := ℂ)
      (((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)).ofLp i) : Lp ℂ 2 torusHaar)
      (((floquetTransform hq ψ).ofLp i) : Lp ℂ 2 torusHaar)
    simpa only [RCLike.inner_apply] using h
  have hintR (i : Fin q) : Integrable
      (fun t ↦ ((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ψ)).ofLp i) t *
        starRingEnd ℂ (((floquetTransform hq ϕ).ofLp i) t))
      torusHaar := by
    have h := L2.integrable_inner (𝕜 := ℂ)
      (((floquetTransform hq ϕ).ofLp i) : Lp ℂ 2 torusHaar)
      (((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ψ)).ofLp i) : Lp ℂ 2 torusHaar)
    simpa only [RCLike.inner_apply] using h
  rw [← integral_finset_sum_torus Finset.univ _ (fun i _ ↦ hintL i),
    ← integral_finset_sum_torus Finset.univ _ (fun i _ ↦ hintR i)]
  have hae1 := ae_all_iff.2 fun i ↦
    fiberwiseOp_apply_ae M hmeas hper hC hbdd (floquetTransform hq ϕ) i
  have hae2 := ae_all_iff.2 fun i ↦
    fiberwiseOp_apply_ae M hmeas hper hC hbdd (floquetTransform hq ψ) i
  refine integral_congr_ae ?_
  filter_upwards [hae1, hae2] with t ht1 ht2
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp_rw [ht1, ht2, Function.Periodic.lift_coe, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : starRingEnd ℂ (M θ i j) = M θ j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hherm θ) j) i
  rw [hij]
  ring

/-- Linearity of `floquetConjugate` with respect to sums of matrix families. -/
lemma floquetConjugate_add {q : ℕ} (hq : 0 < q)
    (M₁ M₂ : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hm1 : ∀ i j, Measurable fun θ ↦ M₁ θ i j) (hm2 : ∀ i j, Measurable fun θ ↦ M₂ θ i j)
    (hp1 : ∀ θ, M₁ (θ + 1) = M₁ θ) (hp2 : ∀ θ, M₂ (θ + 1) = M₂ θ)
    {C₁ C₂ : ℝ} (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hb1 : ∀ θ, ‖M₁ θ‖ ≤ C₁) (hb2 : ∀ θ, ‖M₂ θ‖ ≤ C₂) :
    floquetConjugate hq (fun θ ↦ M₁ θ + M₂ θ)
      (fun i j ↦ (hm1 i j).add (hm2 i j))
      (fun θ ↦ by simp [hp1 θ, hp2 θ])
      (add_nonneg hC1 hC2)
      (fun θ ↦ (norm_add_le _ _).trans (add_le_add (hb1 θ) (hb2 θ))) =
    floquetConjugate hq M₁ hm1 hp1 hC1 hb1 + floquetConjugate hq M₂ hm2 hp2 hC2 hb2 := by
  ext ϕ : 1
  rw [add_apply, floquetConjugate_apply, floquetConjugate_apply,
    ← map_add (floquetTransform hq).symm]
  erw [floquetConjugate_apply]
  let g := floquetTransform hq ϕ
  congr 1
  refine PiLp.ext fun i ↦ ?_
  ext1
  have hae12 := fiberwiseOp_apply_ae (fun θ ↦ M₁ θ + M₂ θ) (fun i j ↦ (hm1 i j).add (hm2 i j))
    (fun θ ↦ by simp [hp1 θ, hp2 θ]) (add_nonneg hC1 hC2)
    (fun θ ↦ (norm_add_le _ _).trans (add_le_add (hb1 θ) (hb2 θ))) g i
  have hae1 := fiberwiseOp_apply_ae M₁ hm1 hp1 hC1 hb1 g i
  have hae2 := fiberwiseOp_apply_ae M₂ hm2 hp2 hC2 hb2 g i
  filter_upwards [hae12, hae1, hae2, Lp.coeFn_add
    ((fiberwiseOp M₁ hm1 hp1 hC1 hb1 g).ofLp i)
    ((fiberwiseOp M₂ hm2 hp2 hC2 hb2 g).ofLp i)] with t h12 h1 h2 hadd
  change (fiberwiseOp _ _ _ _ _ g).ofLp i t =
    ((fiberwiseOp M₁ hm1 hp1 hC1 hb1 g).ofLp i + (fiberwiseOp M₂ hm2 hp2 hC2 hb2 g).ofLp i) t
  rw [h12, hadd, Pi.add_apply, h1, h2, ← Finset.sum_add_distrib]
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Periodic.lift_coe, Matrix.add_apply]
  ring

/-- Scalar linearity of `floquetConjugate`. -/
lemma floquetConjugate_smul {q : ℕ} (hq : 0 < q) (c : ℂ)
    (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hm : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hp : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ θ, ‖M θ‖ ≤ C) :
    floquetConjugate hq (fun θ ↦ c • M θ)
      (fun i j ↦ (hm i j).const_mul c)
      (fun θ ↦ by simp [hp θ])
      (mul_nonneg (norm_nonneg c) hC)
      (fun θ ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb θ) (norm_nonneg c)) =
    c • floquetConjugate hq M hm hp hC hb := by
  ext ϕ : 1
  simp only [floquetConjugate_apply, smul_apply,
    ← map_smul (floquetTransform hq).symm]
  congr 1
  refine PiLp.ext fun i ↦ ?_
  ext1
  have haec := fiberwiseOp_apply_ae (fun θ ↦ c • M θ) (fun i j ↦ (hm i j).const_mul c)
    (fun θ ↦ by simp [hp θ]) (mul_nonneg (norm_nonneg c) hC)
    (fun θ ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb θ) (norm_nonneg c))
    (floquetTransform hq ϕ) i
  have hae := fiberwiseOp_apply_ae M hm hp hC hb (floquetTransform hq ϕ) i
  filter_upwards [haec, hae,
    Lp.coeFn_smul c ((fiberwiseOp M hm hp hC hb (floquetTransform hq ϕ)).ofLp i)] with
    t hc h hsm
  change (fiberwiseOp _ _ _ _ _ (floquetTransform hq ϕ)).ofLp i t =
    (c • (fiberwiseOp M hm hp hC hb (floquetTransform hq ϕ)).ofLp i) t
  rw [hc, hsm, Pi.smul_apply, h, smul_eq_mul, Finset.mul_sum]
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Periodic.lift_coe, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Multiplicativity of `floquetConjugate` with respect to pointwise matrix products. -/
lemma floquetConjugate_mul {q : ℕ} (hq : 0 < q)
    (M₁ M₂ : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hm1 : ∀ i j, Measurable fun θ ↦ M₁ θ i j) (hm2 : ∀ i j, Measurable fun θ ↦ M₂ θ i j)
    (hp1 : ∀ θ, M₁ (θ + 1) = M₁ θ) (hp2 : ∀ θ, M₂ (θ + 1) = M₂ θ)
    {C₁ C₂ : ℝ} (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hb1 : ∀ θ, ‖M₁ θ‖ ≤ C₁) (hb2 : ∀ θ, ‖M₂ θ‖ ≤ C₂) :
    floquetConjugate hq (fun θ ↦ M₁ θ * M₂ θ)
      (fun i j ↦ Finset.measurable_sum Finset.univ fun k _ ↦ (hm1 i k).mul (hm2 k j))
      (fun θ ↦ by simp [hp1 θ, hp2 θ])
      (mul_nonneg hC1 hC2)
      (fun θ ↦ (norm_mul_le _ _).trans (mul_le_mul (hb1 θ) (hb2 θ) (norm_nonneg _) hC1)) =
    floquetConjugate hq M₁ hm1 hp1 hC1 hb1 ∘L floquetConjugate hq M₂ hm2 hp2 hC2 hb2 := by
  ext ϕ : 1
  rw [ContinuousLinearMap.comp_apply, floquetConjugate_apply, floquetConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]
  erw [floquetConjugate_apply]
  let g := floquetTransform hq ϕ
  congr 1
  refine PiLp.ext fun i ↦ ?_
  ext1
  have hae12 := fiberwiseOp_apply_ae (fun θ ↦ M₁ θ * M₂ θ)
    (fun i j ↦ Finset.measurable_sum Finset.univ fun k _ ↦ (hm1 i k).mul (hm2 k j))
    (fun θ ↦ by simp [hp1 θ, hp2 θ]) (mul_nonneg hC1 hC2)
    (fun θ ↦ (norm_mul_le _ _).trans (mul_le_mul (hb1 θ) (hb2 θ) (norm_nonneg _) hC1)) g i
  have hae1 := fiberwiseOp_apply_ae M₁ hm1 hp1 hC1 hb1 (fiberwiseOp M₂ hm2 hp2 hC2 hb2 g) i
  have hae2 := ae_all_iff.2 fun k ↦ fiberwiseOp_apply_ae M₂ hm2 hp2 hC2 hb2 g k
  filter_upwards [hae12, hae1, hae2] with t h12 h1 h2
  rw [h12, h1]
  simp_rw [h2]
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp only [Function.Periodic.lift_coe, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Hilbert–Schmidt $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ Bound -/

/-- For $\phi \in \ell^1(\mathbb{Z}) \cap \ell^2(\mathbb{Z})$, the Floquet transform
$(\mathcal{F}_q \phi)_k$ satisfies $\sum_{k=0}^{q-1} \|(\mathcal{F}_q \phi)_k(t)\|^2 \le
\|\phi\|_{\ell^1}^2$ for a.e. $t$. -/
theorem ae_sum_norm_floquetTransform_sq_le {q : ℕ} (hq : 0 < q) (ϕ : L2Z)
    (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    ∀ᵐ t ∂torusHaar,
      ∑ k : Fin q, ‖((floquetTransform hq ϕ).ofLp k) t‖ ^ 2 ≤
        ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ ^ 2 := by
  let ϕ₁ : L1Z := ⟨(ϕ : ℤ → ℂ), hϕ1⟩
  have hsum1 : Summable (fun n : ℤ ↦ ‖ϕ n‖) := by
    simpa using hϕ1.summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  have hslice_sum (k : Fin q) : Summable (fun m : ℤ ↦ ‖floquetSlice hq ϕ k m‖) := by
    simp only [floquetSlice_apply]
    let emb : ℤ ↪ ℤ :=
      ⟨fun m ↦ (k.1 : ℤ) - m * (q : ℤ), fun m₁ m₂ h ↦ by
        have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
        have hmul : m₁ * (q : ℤ) = m₂ * (q : ℤ) := by linarith
        exact mul_right_cancel₀ hq0 hmul⟩
    exact hsum1.comp_injective emb.injective
  have hcoeff_eq (k : Fin q) (m : ℤ) :
      fourierCoeff ((floquetTransform hq ϕ).ofLp k) m = floquetSlice hq ϕ k m := by
    rw [← fourierBasis_repr]
    rw [floquetTransform_ofLp_apply]
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hae_k (k : Fin q) :
      ∀ᵐ t ∂torusHaar,
        ((floquetTransform hq ϕ).ofLp k) t =
          ∑' m : ℤ, floquetSlice hq ϕ k m • (@fourier 1 m) t := by
    have hsumm : Summable (fun m : ℤ ↦ fourierCoeff ((floquetTransform hq ϕ).ofLp k) m) := by
      refine Summable.of_norm ?_
      simp_rw [hcoeff_eq k]
      exact hslice_sum k
    have hsumm_c : Summable
        (fun m : ℤ ↦ fourierCoeff ((floquetTransform hq ϕ).ofLp k) m • (@fourier 1 m)) :=
      Summable.of_norm_bounded hsumm.norm fun m ↦ by
        have h1 : ‖fourierCoeff ((floquetTransform hq ϕ).ofLp k) m • (@fourier 1 m)‖ ≤
            ‖fourierCoeff ((floquetTransform hq ϕ).ofLp k) m‖ := by
          refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
          simp [Circle.norm_coe]
        exact h1
    have hseries := hsumm_c.hasSum
    have hL2 : HasSum
        (fun m : ℤ ↦ fourierCoeff ((floquetTransform hq ϕ).ofLp k) m •
          (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ m))
        ((floquetTransform hq ϕ).ofLp k) :=
      @hasSum_fourier_series_L2 1 ⟨zero_lt_one⟩ ((floquetTransform hq ϕ).ofLp k)
    have hcont_eq :
        (ContinuousMap.toLp 2 torusHaar ℂ
          (∑' m : ℤ, fourierCoeff ((floquetTransform hq ϕ).ofLp k) m • (@fourier 1 m))) =
        (floquetTransform hq ϕ).ofLp k := by
      have h1 : HasSum
          (fun m : ℤ ↦ fourierCoeff ((floquetTransform hq ϕ).ofLp k) m •
            (@fourierLp 1 ⟨zero_lt_one⟩ 2 _ m))
          ((ContinuousMap.toLp 2 torusHaar ℂ
            (∑' m : ℤ, fourierCoeff ((floquetTransform hq ϕ).ofLp k) m • (@fourier 1 m)) :
              Lp ℂ 2 torusHaar)) := by
        have hclm := (ContinuousMap.toLp 2 torusHaar ℂ :
          C(AddCircle (1 : ℝ), ℂ) →L[ℂ] Lp ℂ 2 torusHaar).hasSum hseries
        have heq_fn :
            (fun m : ℤ ↦ fourierCoeff ((floquetTransform hq ϕ).ofLp k) m •
              (@fourierLp 1 ⟨zero_lt_one⟩ 2 _ m)) =
            (fun m : ℤ ↦ (ContinuousMap.toLp 2 torusHaar ℂ :
              C(AddCircle (1 : ℝ), ℂ) →L[ℂ] Lp ℂ 2 torusHaar)
              (fourierCoeff ((floquetTransform hq ϕ).ofLp k) m • (@fourier 1 m))) := by
          funext m
          exact (map_smul (ContinuousMap.toLp 2 torusHaar ℂ :
            C(AddCircle (1 : ℝ), ℂ) →L[ℂ] Lp ℂ 2 torusHaar) _ _).symm
        rw [heq_fn]
        exact hclm
      exact tendsto_nhds_unique h1 hL2
    have hcoe := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) torusHaar
      (∑' m : ℤ, fourierCoeff ((floquetTransform hq ϕ).ofLp k) m • (@fourier 1 m))
    filter_upwards [hcoe] with t ht
    rw [← hcont_eq, ht]
    refine ((ContinuousMap.evalCLM ℂ t).map_tsum hsumm_c).trans (tsum_congr fun m ↦ ?_)
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply]
    rw [hcoeff_eq k m]
  filter_upwards [ae_all_iff.2 hae_k] with t ht
  have hnorm_k (k : Fin q) :
      ‖((floquetTransform hq ϕ).ofLp k) t‖ ≤ ∑' m : ℤ, ‖floquetSlice hq ϕ k m‖ := by
    rw [ht k]
    have hpt_summ : Summable (fun m : ℤ ↦ ‖floquetSlice hq ϕ k m • (@fourier 1 m) t‖) :=
      (hslice_sum k).congr fun m ↦ by
        simp [Circle.norm_coe]
    calc ‖∑' m : ℤ, floquetSlice hq ϕ k m • (@fourier 1 m) t‖
        ≤ ∑' m : ℤ, ‖floquetSlice hq ϕ k m • (@fourier 1 m) t‖ :=
          norm_tsum_le_tsum_norm hpt_summ
      _ = ∑' m : ℤ, ‖floquetSlice hq ϕ k m‖ := by
          refine tsum_congr fun m ↦ ?_
          simp [Circle.norm_coe]
  have hsum_k_le : ∑ k : Fin q, ∑' m : ℤ, ‖floquetSlice hq ϕ k m‖ ≤ ‖ϕ₁‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    let e_prod : Fin q × ℤ ≃ ℤ :=
      (Equiv.prodCongrRight fun _ ↦ Equiv.neg ℤ).trans (periodModEquiv hq)
    have hprod : Summable (fun kp : Fin q × ℤ ↦ ‖ϕ ((kp.1.1 : ℤ) - kp.2 * (q : ℤ))‖) := by
      have h1 := (e_prod.summable_iff).2 hsum1
      refine h1.congr fun ⟨k, m⟩ ↦ ?_
      simp [e_prod, sub_eq_add_neg]
    simp_rw [floquetSlice_apply]
    rw [← tsum_eq_sum (L := SummationFilter.unconditional _) (s := Finset.univ)
        (fun _ h ↦ (h (Finset.mem_univ _)).elim),
      ← Summable.tsum_prod' hprod (fun b ↦ hprod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
      ← e_prod.tsum_eq (fun n : ℤ ↦ ‖ϕ n‖)]
    refine le_of_eq (tsum_congr fun ⟨k, m⟩ ↦ ?_)
    simp [e_prod, sub_eq_add_neg]
  have hsum_sq : ∑ k : Fin q, ‖((floquetTransform hq ϕ).ofLp k) t‖ ^ 2 ≤
      (∑ k : Fin q, ∑' m : ℤ, ‖floquetSlice hq ϕ k m‖) ^ 2 := by
    calc ∑ k : Fin q, ‖((floquetTransform hq ϕ).ofLp k) t‖ ^ 2
        ≤ ∑ k : Fin q, (∑' m : ℤ, ‖floquetSlice hq ϕ k m‖) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
            exact hnorm_k k)
      _ ≤ (∑ k : Fin q, ∑' m : ℤ, ‖floquetSlice hq ϕ k m‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  exact hsum_sq.trans (sq_le_sq.mpr (by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _),
      abs_of_nonneg (norm_nonneg ϕ₁)]
    exact hsum_k_le))

/-- Hilbert–Schmidt $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ bound:
$\|(\mathcal{F}_q^{-1} (\int^\oplus_{[0,1)} M(\theta)\,d\theta) \mathcal{F}_q) \phi\|_{\ell^2}^2 \le
\|\phi\|_{\ell^1}^2 \int_0^1 \|M(\theta)\|_{HS}^2\,d\theta$. -/
theorem floquetConjugate_hs_norm_sq_le {q : ℕ} (hq : 0 < q) (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C)
    (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    ‖floquetConjugate hq M hmeas hper hC hbdd ϕ‖ ^ 2 ≤
      ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ ^ 2 * ∫ θ in (0 : ℝ)..1, frobeniusNormSq (M θ) := by
  let ϕ₁ : L1Z := ⟨(ϕ : ℤ → ℂ), hϕ1⟩
  have hfrob_nn (θ : ℝ) : 0 ≤ frobeniusNormSq (M θ) := by
    rw [frobeniusNormSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_eq : ‖floquetConjugate hq M hmeas hper hC hbdd ϕ‖ ^ 2 =
      ‖fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)‖ ^ 2 := by
    simp only [floquetConjugate_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map]
  rw [hnorm_eq, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [lp_norm_sq_eq_integral]
  have hint_i (i : Fin q) : Integrable
      (fun t ↦ ‖((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)).ofLp i) t‖ ^ 2)
      torusHaar := integrable_norm_sq_of_Lp _
  rw [← integral_finset_sum_torus Finset.univ _ (fun i _ ↦ hint_i i)]
  have hper_frob : Function.Periodic (fun θ : ℝ ↦ ‖ϕ₁‖ ^ 2 * frobeniusNormSq (M θ)) 1 := by
    intro θ
    simp [frobeniusNormSq_def, hper θ]
  have hint_frob : Integrable (fun t : AddCircle (1 : ℝ) ↦ hper_frob.lift t) torusHaar := by
    have hmeas_frob : Measurable (fun θ : ℝ ↦ ‖ϕ₁‖ ^ 2 * frobeniusNormSq (M θ)) := by
      simp_rw [frobeniusNormSq_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (hmeas i j).norm.pow_const 2).const_mul _
    refine Integrable.of_bound
      (periodic_lift_measurable_local hmeas_frob hper_frob).aestronglyMeasurable
      (‖ϕ₁‖ ^ 2 * ((q : ℝ) * ((q : ℝ) * C ^ 2))) (ae_of_all _ fun t ↦ ?_)
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [Function.Periodic.lift_coe, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (hfrob_nn θ))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [frobeniusNormSq_def]
    calc ∑ i : Fin q, ∑ j : Fin q, ‖M θ i j‖ ^ 2
        ≤ ∑ _ : Fin q, ∑ _ : Fin q, C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC]
              exact (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ))
      _ = (q : ℝ) * ((q : ℝ) * C ^ 2) := by simp
  have hle_torus :
      ∫ t, ∑ i : Fin q,
        ‖((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)).ofLp i) t‖ ^ 2 ∂torusHaar ≤
      ∫ t, hper_frob.lift t ∂torusHaar := by
    refine integral_mono_ae (integrable_finset_sum_torus Finset.univ _ fun i _ ↦ hint_i i)
      hint_frob ?_
    have hae_op := ae_all_iff.2 fun i ↦
      fiberwiseOp_apply_ae M hmeas hper hC hbdd (floquetTransform hq ϕ) i
    filter_upwards [hae_op, ae_sum_norm_floquetTransform_sq_le hq ϕ hϕ1] with t ht hphi
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [Function.Periodic.lift_coe]
    calc ∑ i : Fin q,
          ‖((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)).ofLp i)
            (θ : AddCircle (1 : ℝ))‖ ^ 2
        = ∑ i : Fin q, ‖∑ j : Fin q, M θ i j * ((floquetTransform hq ϕ).ofLp j)
            (θ : AddCircle (1 : ℝ))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ht i]
          congr 1
      _ ≤ ∑ i : Fin q, (∑ j : Fin q, ‖M θ i j‖ ^ 2) *
            (∑ j : Fin q, ‖((floquetTransform hq ϕ).ofLp j) (θ : AddCircle (1 : ℝ))‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc ‖∑ j : Fin q, M θ i j * ((floquetTransform hq ϕ).ofLp j)
                  (θ : AddCircle (1 : ℝ))‖ ^ 2
              ≤ (∑ j : Fin q, ‖M θ i j‖ * ‖((floquetTransform hq ϕ).ofLp j)
                  (θ : AddCircle (1 : ℝ))‖) ^ 2 := by
                refine sq_le_sq.mpr ?_
                rw [abs_of_nonneg (norm_nonneg _),
                  abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
                    mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
            _ ≤ (∑ j : Fin q, ‖M θ i j‖ ^ 2) *
                  (∑ j : Fin q, ‖((floquetTransform hq ϕ).ofLp j) (θ : AddCircle (1 : ℝ))‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = frobeniusNormSq (M θ) *
            ∑ j : Fin q, ‖((floquetTransform hq ϕ).ofLp j) (θ : AddCircle (1 : ℝ))‖ ^ 2 := by
          rw [← Finset.sum_mul, frobeniusNormSq_def]
      _ ≤ frobeniusNormSq (M θ) * ‖ϕ₁‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hphi (hfrob_nn θ)
      _ = ‖ϕ₁‖ ^ 2 * frobeniusNormSq (M θ) := mul_comm _ _
  rw [integral_torusHaar_periodic_lift hper_frob, intervalIntegral.integral_const_mul] at hle_torus
  exact hle_torus

/-- Entrywise measurability of a $q \times q$ complex matrix family implies measurability of its
$\ell^2$ operator norm. -/
lemma measurable_opNorm_of_entry {q : ℕ} {M : ℝ → Matrix (Fin q) (Fin q) ℂ}
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j) :
    Measurable fun θ ↦ ‖M θ‖ := by
  let toMat : (Fin q → Fin q → ℂ) →ₗ[ℂ] Matrix (Fin q) (Fin q) ℂ :=
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : (Fin q → Fin q → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q)).toAlgEquiv.toLinearEquiv.toLinearMap.comp toMat
  have hcont : Continuous fun A : Fin q → Fin q → ℂ ↦ ‖L A‖ :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  have hm_pi : Measurable fun θ : ℝ ↦ (fun i j : Fin q ↦ M θ i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hmeas i j
  have heq : (fun θ : ℝ ↦ ‖M θ‖) = fun θ : ℝ ↦ ‖L (fun i j ↦ M θ i j)‖ := by
    ext θ
    have hL : L (fun i j ↦ M θ i j) = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (M θ) := rfl
    rw [hL, Matrix.l2_opNorm_toEuclideanCLM]
  rw [heq]
  exact hcont.measurable.comp hm_pi

/-- Sharp fiberwise operator-norm $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ bound
(Theorem 4.1, `[Fil2017, Lemma 2.2]`):
$\|(\mathcal{F}_q^{-1} (\int^\oplus_{[0,1)} M(\theta)\,d\theta) \mathcal{F}_q) \phi\|_{\ell^2}^2 \le
\|\phi\|_{\ell^1}^2 \int_0^1 \|M(\theta)\|^2\,d\theta$. -/
theorem floquetConjugate_opNorm_sq_le {q : ℕ} (hq : 0 < q) (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C)
    (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    ‖floquetConjugate hq M hmeas hper hC hbdd ϕ‖ ^ 2 ≤
      ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ ^ 2 * ∫ θ in (0 : ℝ)..1, ‖M θ‖ ^ 2 := by
  let ϕ₁ : L1Z := ⟨(ϕ : ℤ → ℂ), hϕ1⟩
  have hnorm_eq : ‖floquetConjugate hq M hmeas hper hC hbdd ϕ‖ ^ 2 =
      ‖fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)‖ ^ 2 := by
    simp only [floquetConjugate_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map]
  rw [hnorm_eq, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [lp_norm_sq_eq_integral]
  have hint_i (i : Fin q) : Integrable
      (fun t ↦ ‖((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)).ofLp i) t‖ ^ 2)
      torusHaar := integrable_norm_sq_of_Lp _
  rw [← integral_finset_sum_torus Finset.univ _ (fun i _ ↦ hint_i i)]
  have hper_op : Function.Periodic (fun θ : ℝ ↦ ‖ϕ₁‖ ^ 2 * ‖M θ‖ ^ 2) 1 := fun θ ↦ by
    simp [hper θ]
  have hint_op : Integrable (fun t : AddCircle (1 : ℝ) ↦ hper_op.lift t) torusHaar := by
    have hmeas_op : Measurable (fun θ : ℝ ↦ ‖ϕ₁‖ ^ 2 * ‖M θ‖ ^ 2) :=
      ((measurable_opNorm_of_entry hmeas).pow_const 2).const_mul _
    refine Integrable.of_bound
      (periodic_lift_measurable_local hmeas_op hper_op).aestronglyMeasurable
      (‖ϕ₁‖ ^ 2 * C ^ 2) (ae_of_all _ fun t ↦ ?_)
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [Function.Periodic.lift_coe, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC]; exact hbdd θ)
  have hle_torus :
      ∫ t, ∑ i : Fin q,
        ‖((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)).ofLp i) t‖ ^ 2 ∂torusHaar ≤
      ∫ t, hper_op.lift t ∂torusHaar := by
    refine integral_mono_ae (integrable_finset_sum_torus Finset.univ _ fun i _ ↦ hint_i i)
      hint_op ?_
    have hae_op := ae_all_iff.2 fun i ↦
      fiberwiseOp_apply_ae M hmeas hper hC hbdd (floquetTransform hq ϕ) i
    filter_upwards [hae_op, ae_sum_norm_floquetTransform_sq_le hq ϕ hϕ1] with t ht hphi
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [Function.Periodic.lift_coe]
    let v : EuclideanSpace ℂ (Fin q) :=
      WithLp.toLp 2 fun j : Fin q ↦ ((floquetTransform hq ϕ).ofLp j) (θ : AddCircle (1 : ℝ))
    have hvec : ∑ i : Fin q,
        ‖((fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)).ofLp i)
          (θ : AddCircle (1 : ℝ))‖ ^ 2 =
        ‖(M θ).toEuclideanLin v‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ht i]
      congr 1
    have hv_norm : ‖v‖ ^ 2 ≤ ‖ϕ₁‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hphi
    have hop : ‖(M θ).toEuclideanLin v‖ ≤ ‖M θ‖ * ‖v‖ := by
      have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (M θ)) v‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) (M θ)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      rwa [Matrix.l2_opNorm_toEuclideanCLM] at h1
    rw [hvec]
    calc ‖(M θ).toEuclideanLin v‖ ^ 2
        ≤ (‖M θ‖ * ‖v‖) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact hop)
      _ = ‖M θ‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ ‖M θ‖ ^ 2 * ‖ϕ₁‖ ^ 2 := mul_le_mul_of_nonneg_left hv_norm (sq_nonneg _)
      _ = ‖ϕ₁‖ ^ 2 * ‖M θ‖ ^ 2 := mul_comm _ _
  rw [integral_torusHaar_periodic_lift hper_op, intervalIntegral.integral_const_mul] at hle_torus
  exact hle_torus

end Papers.arxiv_2509_16787
