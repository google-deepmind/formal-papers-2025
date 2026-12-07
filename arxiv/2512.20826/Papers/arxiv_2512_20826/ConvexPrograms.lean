module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2512_20826.FixedErrorProg

import Papers.arxiv_2512_20826.MixedSupInf
import Papers.arxiv_2512_20826.SupLinear

/-!
# Optimal Sup-Affine and Mixed Sup-Inf-Affine Convex Programs (`arxiv-2512.20826`)

Formalization of Section 3.1 convex optimization programs for constructing optimal sup-affine
estimators (Proposition 5, Eq. (10)) and optimal mixed sup-inf-affine
estimators (Proposition 6), their Section 2.3 inaccurate-observation `K × B_p^m` and
`K × ε B_p^m` specializations (`isSupLinearProgFeasible_prod_lpBall_iff`,
`isSupLinearProgFeasible_prod_lpBall_radius_iff`, `isMixedSupInfProgFeasible_prod_lpBall_iff`,
`isMixedSupInfProgFeasible_prod_lpBall_radius_iff`), binomial constraint counts
(`card_subsets_eq_choose`, `card_dualSubsets_eq_choose`), and unconditional non-degenerate
joint-hypothesis witnesses (`supLinearProg_nonvacuity_witness`,
`mixedSupInfProg_nonvacuity_witness`) of `arXiv:2512.20826v1`.
(The fixed-estimator worst-case error program (Proposition 4) lives in
`Papers.«arxiv-2512.20826».FixedErrorProg`; line 1105 of the source writes `\cS^{I_{b_\star}}`
for `\tau^{(a_\star, b_\star)}`, meaning `\cS^{J_{b_\star}}` as used in line 1114.)
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2512_20826

private lemma neg_iSup_eq_iInf_neg {I : Type*} (x : I → ℝ) :
    -(⨆ i : I, x i) = ⨅ i : I, (-x i) := by
  rw [iSup, iInf, Real.sInf_def]
  have hset : -(Set.range fun i : I ↦ -x i) = Set.range x := by
    ext r; simp only [Set.mem_neg, Set.mem_range]
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by linarith⟩
  rw [hset]

private lemma esupportFun_prod_lpBall_le_iff {F : Type*} {m : ℕ} {K : Set F}
    (hK_ne : K.Nonempty) {p q : ℝ≥0∞} [p.HolderConjugate q]
    (g : F → ℝ) (c : Fin m → ℝ) (s κ : ℝ) :
    esupportFun (K ×ˢ lpUnitBall m p) (fun r ↦ g r.1 + s * ∑ k : Fin m, c k * r.2 k) ≤
        (κ : EReal) ↔ esupportFun K g ≤ ((κ - ‖WithLp.toLp q (s • c)‖ : ℝ) : EReal) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  have h0_lp : (0 : Fin m → ℝ) ∈ lpUnitBall m p := by simp
  have hE_ne : (lpUnitBall m p).Nonempty := ⟨0, h0_lp⟩
  have hRewrite : (fun r : F × (Fin m → ℝ) ↦ g r.1 + s * ∑ k : Fin m, c k * r.2 k) =
      fun r ↦ g r.1 + ∑ k : Fin m, (s • c) k * r.2 k := by
    ext ⟨f, u⟩; simp [Finset.mul_sum, mul_assoc]
  rw [hRewrite, esupportFun_le_coe_iff, esupportFun_le_coe_iff]
  obtain ⟨hbdd_lp, hsup_lp⟩ := supportFun_lpBall (p := p) (q := q) (s • c)
  refine ⟨fun h f hf ↦ ?_, fun h ⟨f, u⟩ ⟨hf, hu⟩ ↦ ?_⟩
  · have hbdd_g : BddAbove (g '' K) :=
      ⟨κ, by rintro _ ⟨f', hf', rfl⟩; simpa using h (f', 0) ⟨hf', h0_lp⟩⟩
    obtain ⟨_, hsup_prod⟩ := supportFun_prod_add hK_ne hE_ne hbdd_g hbdd_lp
    have hprod_le : supportFun (K ×ˢ lpUnitBall m p)
        (fun r ↦ g r.1 + ∑ k : Fin m, (s • c) k * r.2 k) ≤ κ :=
      ((bddAbove_and_supportFun_le_iff (hK_ne.prod hE_ne)).mpr h).2
    linarith [apply_le_supportFun hbdd_g hf]
  · have hu_le : ∑ k : Fin m, (s • c) k * u k ≤ ‖WithLp.toLp q (s • c)‖ :=
      hsup_lp ▸ apply_le_supportFun hbdd_lp hu
    linarith [h f hf]

private lemma esupportFun_prod_lpBall_obs_le_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {m : ℕ} {K : Set F} (hK_ne : K.Nonempty) (Λ : F →ₗ[ℝ] (Fin m → ℝ))
    {p q : ℝ≥0∞} [p.HolderConjugate q] (φ : F →ₗ[ℝ] ℝ) (c : Fin m → ℝ) (s κ : ℝ) :
    esupportFun (K ×ˢ lpUnitBall m p)
        (fun r ↦ s * (φ.comp (LinearMap.fst ℝ F (Fin m → ℝ))) r -
          s * ∑ k : Fin m, c k * inexactObs Λ r k) ≤ (κ : EReal) ↔
      esupportFun K (fun f ↦ s * φ f - s * ∑ k : Fin m, c k * Λ f k) ≤
        ((κ - ‖WithLp.toLp q (s • c)‖ : ℝ) : EReal) := by
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hfun : (fun r : F × (Fin m → ℝ) ↦
      s * (φ.comp (LinearMap.fst ℝ F (Fin m → ℝ))) r -
        s * ∑ k : Fin m, c k * inexactObs Λ r k) =
      fun r ↦ (s * φ r.1 - s * ∑ k : Fin m, c k * Λ r.1 k) +
        (-s) * ∑ k : Fin m, c k * r.2 k := by
    ext ⟨f, u⟩
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, inexactObs_apply, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]; ring
  have hnorm : ‖WithLp.toLp q ((-s) • c)‖ = ‖WithLp.toLp q (s • c)‖ := by
    rw [neg_smul]; change ‖-WithLp.toLp q (s • c)‖ = ‖WithLp.toLp q (s • c)‖; exact norm_neg _
  rw [hfun, esupportFun_prod_lpBall_le_iff hK_ne (p := p) (q := q)
    (fun f ↦ s * φ f - s * ∑ k : Fin m, c k * Λ f k) c (-s) κ, hnorm]

private lemma esupportFun_prod_lpBall_radius_le_iff {F : Type*} {m : ℕ} {K : Set F}
    (hK_ne : K.Nonempty) {p q : ℝ≥0∞} [p.HolderConjugate q] {ε : ℝ} (hε : 0 ≤ ε)
    (g : F → ℝ) (c : Fin m → ℝ) (s κ : ℝ) :
    esupportFun (K ×ˢ lpBall m p ε) (fun r ↦ g r.1 + s * ∑ k : Fin m, c k * r.2 k) ≤
        (κ : EReal) ↔ esupportFun K g ≤ ((κ - ε * ‖WithLp.toLp q (s • c)‖ : ℝ) : EReal) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  have h0_lp : (0 : Fin m → ℝ) ∈ lpBall m p ε := zero_mem_lpBall hε
  have hE_ne : (lpBall m p ε).Nonempty := ⟨0, h0_lp⟩
  have hRewrite : (fun r : F × (Fin m → ℝ) ↦ g r.1 + s * ∑ k : Fin m, c k * r.2 k) =
      fun r ↦ g r.1 + ∑ k : Fin m, (s • c) k * r.2 k := by
    ext ⟨f, u⟩; simp [Finset.mul_sum, mul_assoc]
  rw [hRewrite, esupportFun_le_coe_iff, esupportFun_le_coe_iff]
  obtain ⟨hbdd_lp, hsup_lp⟩ := supportFun_lpBall_radius (p := p) (q := q) hε (s • c)
  refine ⟨fun h f hf ↦ ?_, fun h ⟨f, u⟩ ⟨hf, hu⟩ ↦ ?_⟩
  · have hbdd_g : BddAbove (g '' K) :=
      ⟨κ, by rintro _ ⟨f', hf', rfl⟩; simpa using h (f', 0) ⟨hf', h0_lp⟩⟩
    obtain ⟨_, hsup_prod⟩ := supportFun_prod_add hK_ne hE_ne hbdd_g hbdd_lp
    have hprod_le : supportFun (K ×ˢ lpBall m p ε)
        (fun r ↦ g r.1 + ∑ k : Fin m, (s • c) k * r.2 k) ≤ κ :=
      ((bddAbove_and_supportFun_le_iff (hK_ne.prod hE_ne)).mpr h).2
    linarith [apply_le_supportFun hbdd_g hf]
  · have hu_le : ∑ k : Fin m, (s • c) k * u k ≤ ε * ‖WithLp.toLp q (s • c)‖ :=
      hsup_lp ▸ apply_le_supportFun hbdd_lp hu
    linarith [h f hf]

private lemma esupportFun_prod_lpBall_radius_obs_le_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {m : ℕ} {K : Set F} (hK_ne : K.Nonempty) (Λ : F →ₗ[ℝ] (Fin m → ℝ))
    {p q : ℝ≥0∞} [p.HolderConjugate q] {ε : ℝ} (hε : 0 ≤ ε)
    (φ : F →ₗ[ℝ] ℝ) (c : Fin m → ℝ) (s κ : ℝ) :
    esupportFun (K ×ˢ lpBall m p ε)
        (fun r ↦ s * (φ.comp (LinearMap.fst ℝ F (Fin m → ℝ))) r -
          s * ∑ k : Fin m, c k * inexactObs Λ r k) ≤ (κ : EReal) ↔
      esupportFun K (fun f ↦ s * φ f - s * ∑ k : Fin m, c k * Λ f k) ≤
        ((κ - ε * ‖WithLp.toLp q (s • c)‖ : ℝ) : EReal) := by
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hfun : (fun r : F × (Fin m → ℝ) ↦
      s * (φ.comp (LinearMap.fst ℝ F (Fin m → ℝ))) r -
        s * ∑ k : Fin m, c k * inexactObs Λ r k) =
      fun r ↦ (s * φ r.1 - s * ∑ k : Fin m, c k * Λ r.1 k) +
        (-s) * ∑ k : Fin m, c k * r.2 k := by
    ext ⟨f, u⟩
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, inexactObs_apply, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]; ring
  have hnorm : ‖WithLp.toLp q ((-s) • c)‖ = ‖WithLp.toLp q (s • c)‖ := by
    rw [neg_smul]; change ‖-WithLp.toLp q (s • c)‖ = ‖WithLp.toLp q (s • c)‖; exact norm_neg _
  rw [hfun, esupportFun_prod_lpBall_radius_le_iff hK_ne (p := p) (q := q) hε
    (fun f ↦ s * φ f - s * ∑ k : Fin m, c k * Λ f k) c (-s) κ, hnorm]

/-! ### 1. Optimal sup-affine construction convex program and `K × B_p^m` specialization -/

section SupLinearProgram

variable {F I : Type*} [AddCommGroup F] [Module ℝ F] [Fintype I] {m : ℕ}

/-- Feasibility predicate for the convex optimization program constructing an optimal sup-affine
estimator for a sup-linear functional `γ = sup_i γᵢ` from linear observations `Λ` over `K`. -/
def IsSupLinearProgFeasible (K : Set F) (Λ : F →ₗ[ℝ] (Fin m → ℝ)) (γᵢ : I → F →ₗ[ℝ] ℝ)
    (e : ℝ) (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I) : Prop :=
  (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
  (∀ iStar, esupportFun K (fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k) ≤
    (e' iStar : EReal)) ∧
  (∀ iStar, esupportFun K
      (fun f ↦ -∑ i : I, (σ iStar).weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) ≤
    (e'' iStar : EReal))

@[simp, grind =]
theorem isSupLinearProgFeasible_iff {K : Set F} {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γᵢ : I → F →ₗ[ℝ] ℝ}
    {e : ℝ} {e' e'' : I → ℝ} {c : I → Fin m → ℝ} {σ : I → Convexity.StdSimplex ℝ I} :
    IsSupLinearProgFeasible K Λ γᵢ e e' e'' c σ ↔
      (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
      (∀ iStar, esupportFun K (fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k) ≤
        (e' iStar : EReal)) ∧
      (∀ iStar, esupportFun K
          (fun f ↦ -∑ i : I, (σ iStar).weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) ≤
        (e'' iStar : EReal)) := Iff.rfl

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsSupLinearProgFeasible`. -/
theorem isSupLinearProgFeasible_def (K : Set F) (Λ : F →ₗ[ℝ] (Fin m → ℝ)) (γᵢ : I → F →ₗ[ℝ] ℝ)
    (e : ℝ) (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I) :
    IsSupLinearProgFeasible K Λ γᵢ e e' e'' c σ =
      ((∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
       (∀ iStar, esupportFun K (fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k) ≤
         (e' iStar : EReal)) ∧
       (∀ iStar, esupportFun K
           (fun f ↦ -∑ i : I, (σ iStar).weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) ≤
         (e'' iStar : EReal))) := propext isSupLinearProgFeasible_iff

/-- Real-valued `supportFun` characterization of `IsSupLinearProgFeasible` on a nonempty model set
`K`, including explicit `BddAbove` guards. -/
theorem isSupLinearProgFeasible_iff_supportFun {K : Set F} (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γᵢ : I → F →ₗ[ℝ] ℝ} {e : ℝ} {e' e'' : I → ℝ}
    {c : I → Fin m → ℝ} {σ : I → Convexity.StdSimplex ℝ I} :
    IsSupLinearProgFeasible K Λ γᵢ e e' e'' c σ ↔
      (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
      (∀ iStar, BddAbove ((fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k) '' K) ∧
        supportFun K (fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k) ≤ e' iStar) ∧
      (∀ iStar, BddAbove ((fun f ↦
          -∑ i : I, (σ iStar).weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) '' K) ∧
        supportFun K (fun f ↦
          -∑ i : I, (σ iStar).weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) ≤
            e'' iStar) := by
  rw [isSupLinearProgFeasible_iff]
  simp_rw [esupportFun_le_coe_iff, ← bddAbove_and_supportFun_le_iff hK_ne]

/-- Every feasible tuple `(e, e', e'', c, σ)` of `IsSupLinearProgFeasible` on a nonempty model `K`
yields a sup-affine estimator `supAffineFun (fun i ↦ e - e'' i) c` with worst-case error at most
`e`, whence `intrinsicError K Λ γ ≤ e`. -/
theorem worstCaseError_le_of_isSupLinearProgFeasible [Nonempty I] {K : Set F} (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : I → F →ₗ[ℝ] ℝ} (hγ : IsSupLinear γ γᵢ)
    {e : ℝ} {e' e'' : I → ℝ} {c : I → Fin m → ℝ} {σ : I → Convexity.StdSimplex ℝ I}
    (hfeas : IsSupLinearProgFeasible K Λ γᵢ e e' e'' c σ) :
    BddAbove ((fun f ↦ dist (γ f) (supAffineFun (fun i ↦ e - e'' i) c (Λ f))) '' K) ∧
      worstCaseError K Λ γ (supAffineFun (fun i ↦ e - e'' i) c) ≤ e ∧
      intrinsicError K Λ γ ≤ e := by
  obtain ⟨hsum, he', he''⟩ := isSupLinearProgFeasible_iff.mp hfeas
  have hpt : ∀ f ∈ K, dist (γ f) (supAffineFun (fun i ↦ e - e'' i) c (Λ f)) ≤ e := fun f hf ↦ by
    have hsup_le : supAffineFun (fun i ↦ e - e'' i) c (Λ f) ≤ e + γ f :=
      supAffineFun_le fun iStar : I ↦ by
        have h₂ := esupportFun_le_coe_iff.mp (he'' iStar) f hf
        have havg := sum_mul_le_iSup_of_stdSimplex (σ iStar) (fun i ↦ γᵢ i f)
        rw [← isSupLinear_iff.mp hγ f] at havg; linarith
    have hbdd_sup : BddAbove (Set.range fun i : I ↦ (e - e'' i) + ∑ k : Fin m, c i k * Λ f k) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have hγ_le : γ f ≤ e + supAffineFun (fun i ↦ e - e'' i) c (Λ f) := by
      rw [isSupLinear_iff.mp hγ f]; refine ciSup_le fun iStar ↦ ?_
      have h₁ := esupportFun_le_coe_iff.mp (he' iStar) f hf
      have h2e := hsum iStar; have hsup_ge := le_supAffineFun hbdd_sup iStar; linarith
    rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  obtain ⟨hbdd_wc, hwc_le⟩ := (bddAbove_and_worstCaseError_le_iff hK_ne).mpr hpt
  exact ⟨hbdd_wc, hwc_le, (intrinsicError_le_worstCaseError _ hbdd_wc).trans hwc_le⟩

/-- Existence of an optimal solution to the sup-linear convex optimization program on any nonempty
convex set `K` in an arbitrary real vector space: `intrinsicError K Λ γ` is the least feasible
objective value `e`. -/
theorem exists_optimal_supLinearProg_linear [Nonempty I] {K : Set F} (hK : Convex ℝ K)
    (hK_ne : K.Nonempty) {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : I → F →ₗ[ℝ] ℝ}
    (hγ : IsSupLinear γ γᵢ)
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    (∃ (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I),
      IsSupLinearProgFeasible K Λ γᵢ (intrinsicError K Λ γ) e' e'' c σ) ∧
    IsLeast {e : ℝ | ∃ e' e'' c σ, IsSupLinearProgFeasible K Λ γᵢ e e' e'' c σ}
      (intrinsicError K Λ γ) ∧
    sInf {e : ℝ | ∃ e' e'' c σ, IsSupLinearProgFeasible K Λ γᵢ e e' e'' c σ} =
      intrinsicError K Λ γ := by
  obtain ⟨f₀, hf₀⟩ := id hK_ne
  choose c hc using fun iStar : I ↦ exists_key_bound_of_supLinear hK hK_ne hγ
    (fun f _ ↦ Set.Finite.bddAbove (Set.finite_range fun i : I ↦ γᵢ i f)) hbdd_eb iStar
  let eFlat : ℝ := intrinsicError K Λ γ
  have hbdd₁ : ∀ iStar : I,
      BddAbove ((fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k) '' K) := fun iStar ↦
    ⟨2 * eFlat + (γ f₀ - ∑ k : Fin m, c iStar k * Λ f₀ k),
      by rintro _ ⟨f', hf', rfl⟩; linarith [hc iStar f' hf' f₀ hf₀]⟩
  let e' : I → ℝ := fun iStar ↦ supportFun K (fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k)
  let e'' : I → ℝ := fun iStar ↦ 2 * eFlat - e' iStar
  have hex_σ : ∀ iStar : I, ∃ σ : Convexity.StdSimplex ℝ I,
      esupportFun K
          (fun f ↦ -∑ i : I, σ.weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) ≤
        (e'' iStar : EReal) := by
    intro iStar
    let η₀ : F →ₗ[ℝ] ℝ := ∑ k : Fin m, c iStar k • (LinearMap.proj k).comp Λ
    have hη₀ : ∀ f : F, η₀ f = ∑ k : Fin m, c iStar k * Λ f k := fun f ↦ by simp [η₀]
    obtain ⟨σ, hsupp⟩ :=
      (forall_mem_add_iInf_le_iff_exists_stdSimplex hK η₀ (fun i ↦ -γᵢ i)
        (fun _ ↦ 0) (e'' iStar)).mp fun f'' hf'' ↦ by
          have hsup_le : e' iStar ≤ 2 * eFlat + (γ f'' - ∑ k : Fin m, c iStar k * Λ f'' k) := by
            dsimp only [e']; rw [supportFun_def]
            exact csSup_le (hK_ne.image _) fun _ ⟨f', hf', hEq⟩ ↦
              hEq ▸ by linarith [hc iStar f' hf' f'' hf'']
          have hneg := neg_iSup_eq_iInf_neg (fun i : I ↦ γᵢ i f'')
          rw [isSupLinear_iff.mp hγ f''] at hsup_le
          rw [hη₀ f'']; simp only [LinearMap.neg_apply, add_zero]; dsimp only [e'']; linarith
    refine ⟨σ, ?_⟩
    have hfun : (fun f ↦ -∑ i : I, σ.weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) =
        fun f ↦ η₀ f + ∑ i : I, σ.weights i * (-γᵢ i) f := by
      ext f; rw [hη₀ f]; simp only [LinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
    have hrhs : ((e'' iStar - ∑ i : I, σ.weights i * (0 : ℝ) : ℝ) : EReal) =
      (e'' iStar : EReal) := by
      simp
    rw [hfun, ← hrhs]; exact hsupp
  choose σ hσ_supp using hex_σ
  have hfeas : IsSupLinearProgFeasible K Λ γᵢ eFlat e' e'' c σ :=
    ⟨fun iStar ↦ by dsimp only [e'']; linarith,
      fun iStar ↦ esupportFun_le_coe_iff.mpr fun f hf ↦ apply_le_supportFun (hbdd₁ iStar) hf,
      hσ_supp⟩
  have hisLeast : IsLeast {e : ℝ | ∃ e' e'' c σ, IsSupLinearProgFeasible K Λ γᵢ e e' e'' c σ}
      eFlat := ⟨⟨e', e'', c, σ, hfeas⟩,
    fun _ ⟨_, _, _, _, hf₁⟩ ↦ (worstCaseError_le_of_isSupLinearProgFeasible hK_ne hγ hf₁).2.2⟩
  exact ⟨⟨e', e'', c, σ, hfeas⟩, hisLeast, hisLeast.csInf_eq⟩

/-- Every minimizer `(ê, ê', ê'', ĉ, σ̂)` of the sup-linear convex optimization program achieves
`ê = intrinsicError K Λ γ`, and setting `ĉ₀ i := ê - ê'' i` produces a genuinely optimal
sup-affine estimator with `worstCaseError K Λ γ (supAffineFun ĉ₀ ĉ) = intrinsicError K Λ γ`. -/
theorem optimal_supAffine_of_isLeast_supLinearProg [Nonempty I] {K : Set F} (hK : Convex ℝ K)
    (hK_ne : K.Nonempty) {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : I → F →ₗ[ℝ] ℝ}
    (hγ : IsSupLinear γ γᵢ)
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ))
    {eHat : ℝ} {eHat' eHat'' : I → ℝ} {cHat : I → Fin m → ℝ}
    {σHat : I → Convexity.StdSimplex ℝ I}
    (hfeas : IsSupLinearProgFeasible K Λ γᵢ eHat eHat' eHat'' cHat σHat)
    (hmin : IsLeast {e : ℝ | ∃ e' e'' c σ, IsSupLinearProgFeasible K Λ γᵢ e e' e'' c σ} eHat) :
    eHat = intrinsicError K Λ γ ∧
      BddAbove ((fun f ↦ dist (γ f)
        (supAffineFun (fun i ↦ eHat - eHat'' i) cHat (Λ f))) '' K) ∧
      worstCaseError K Λ γ (supAffineFun (fun i ↦ eHat - eHat'' i) cHat) =
        intrinsicError K Λ γ := by
  have heq : eHat = intrinsicError K Λ γ :=
    hmin.unique (exists_optimal_supLinearProg_linear hK hK_ne hγ hbdd_eb).2.1
  obtain ⟨hbdd_wc, hwc_le, _⟩ := worstCaseError_le_of_isSupLinearProgFeasible hK_ne hγ hfeas
  exact ⟨heq, hbdd_wc, le_antisymm (heq ▸ hwc_le) (intrinsicError_le_worstCaseError _ hbdd_wc)⟩

/-- Inaccurate-observation `K × B_p^m` equivalence for `IsSupLinearProgFeasible`: under additive
observation errors `u ∈ lpUnitBall m p` with Hölder conjugate exponent `q`, feasibility on
`K ×ˢ lpUnitBall m p` reduces to feasibility on `K` with dual-norm tightenings
`e' iStar - ‖c iStar‖_q` and `e'' iStar - ‖c iStar‖_q`. -/
theorem isSupLinearProgFeasible_prod_lpBall_iff {K : Set F} (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γᵢ : I → F →ₗ[ℝ] ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {e : ℝ} {e' e'' : I → ℝ} {c : I → Fin m → ℝ} {σ : I → Convexity.StdSimplex ℝ I} :
    IsSupLinearProgFeasible (K ×ˢ lpUnitBall m p) (inexactObs Λ)
        (fun i ↦ (γᵢ i).comp (LinearMap.fst ℝ F (Fin m → ℝ))) e e' e'' c σ ↔
      (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
      (∀ iStar, esupportFun K (fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k) ≤
        ((e' iStar - ‖WithLp.toLp q (c iStar)‖ : ℝ) : EReal)) ∧
      (∀ iStar, esupportFun K
          (fun f ↦ -∑ i : I, (σ iStar).weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) ≤
        ((e'' iStar - ‖WithLp.toLp q (c iStar)‖ : ℝ) : EReal)) := by
  rw [isSupLinearProgFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun iStar ↦ ?_)
    (forall_congr' fun iStar ↦ ?_)
  · simpa using esupportFun_prod_lpBall_obs_le_iff hK_ne Λ (γᵢ iStar) (c iStar) 1 (e' iStar)
  · have hlin : (∑ i : I, (σ iStar).weights i • ((γᵢ i).comp (LinearMap.fst ℝ F (Fin m → ℝ)))) =
        (∑ i : I, (σ iStar).weights i • γᵢ i).comp (LinearMap.fst ℝ F (Fin m → ℝ)) :=
      LinearMap.ext fun r ↦ by simp
    have h := esupportFun_prod_lpBall_obs_le_iff (p := p) (q := q) hK_ne Λ
      (∑ i : I, (σ iStar).weights i • γᵢ i) (c iStar) (-1) (e'' iStar)
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hnorm : ‖WithLp.toLp q ((-1 : ℝ) • c iStar)‖ = ‖WithLp.toLp q (c iStar)‖ := by
      rw [neg_one_smul]; change ‖-WithLp.toLp q (c iStar)‖ =
        ‖WithLp.toLp q (c iStar)‖; exact norm_neg _
    simpa [hlin, hnorm] using h

/-- Inaccurate-observation `K × ε B_p^m` equivalence for `IsSupLinearProgFeasible`: under additive
observation errors `u ∈ lpBall m p ε` (`0 ≤ ε`) with Hölder conjugate exponent `q`, feasibility on
`K ×ˢ lpBall m p ε` reduces to feasibility on `K` with dual-norm tightenings
`e' iStar - ε * ‖c iStar‖_q` and `e'' iStar - ε * ‖c iStar‖_q`. -/
theorem isSupLinearProgFeasible_prod_lpBall_radius_iff {K : Set F} (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γᵢ : I → F →ₗ[ℝ] ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 ≤ ε)
    {e : ℝ} {e' e'' : I → ℝ} {c : I → Fin m → ℝ} {σ : I → Convexity.StdSimplex ℝ I} :
    IsSupLinearProgFeasible (K ×ˢ lpBall m p ε) (inexactObs Λ)
        (fun i ↦ (γᵢ i).comp (LinearMap.fst ℝ F (Fin m → ℝ))) e e' e'' c σ ↔
      (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
      (∀ iStar, esupportFun K (fun f ↦ γᵢ iStar f - ∑ k : Fin m, c iStar k * Λ f k) ≤
        ((e' iStar - ε * ‖WithLp.toLp q (c iStar)‖ : ℝ) : EReal)) ∧
      (∀ iStar, esupportFun K
          (fun f ↦ -∑ i : I, (σ iStar).weights i * γᵢ i f + ∑ k : Fin m, c iStar k * Λ f k) ≤
        ((e'' iStar - ε * ‖WithLp.toLp q (c iStar)‖ : ℝ) : EReal)) := by
  rw [isSupLinearProgFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun iStar ↦ ?_)
    (forall_congr' fun iStar ↦ ?_)
  · simpa using esupportFun_prod_lpBall_radius_obs_le_iff hK_ne Λ hε (γᵢ iStar) (c iStar) 1
      (e' iStar)
  · have hlin : (∑ i : I, (σ iStar).weights i • ((γᵢ i).comp (LinearMap.fst ℝ F (Fin m → ℝ)))) =
        (∑ i : I, (σ iStar).weights i • γᵢ i).comp (LinearMap.fst ℝ F (Fin m → ℝ)) :=
      LinearMap.ext fun r ↦ by simp
    have h := esupportFun_prod_lpBall_radius_obs_le_iff (p := p) (q := q) hK_ne Λ hε
      (∑ i : I, (σ iStar).weights i • γᵢ i) (c iStar) (-1) (e'' iStar)
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hnorm : ‖WithLp.toLp q ((-1 : ℝ) • c iStar)‖ = ‖WithLp.toLp q (c iStar)‖ := by
      rw [neg_one_smul]; change ‖-WithLp.toLp q (c iStar)‖ =
        ‖WithLp.toLp q (c iStar)‖; exact norm_neg _
    simpa [hlin, hnorm] using h

end SupLinearProgram

/-- Normed-space specialization of `exists_optimal_supLinearProg_linear` for continuous linear
functionals `γᵢ : I → StrongDual ℝ F` on a convex model `K` containing `0`. -/
theorem exists_optimal_supLinearProg {F I : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype I] [Nonempty I] {m : ℕ} {K : Set F} (hK : Convex ℝ K) (h0 : (0 : F) ∈ K)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {γ : F → ℝ} {γᵢ : I → StrongDual ℝ F}
    (hγ : IsSupLinear γ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    (∃ (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I),
      IsSupLinearProgFeasible K Λ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ))
        (intrinsicError K Λ γ) e' e'' c σ) ∧
    IsLeast {e : ℝ | ∃ e' e'' c σ,
        IsSupLinearProgFeasible K Λ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)) e e' e'' c σ}
      (intrinsicError K Λ γ) ∧
    sInf {e : ℝ | ∃ e' e'' c σ,
        IsSupLinearProgFeasible K Λ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)) e e' e'' c σ} =
      intrinsicError K Λ γ :=
  exists_optimal_supLinearProg_linear hK ⟨0, h0⟩ hγ hbdd_eb

/-! ### 2. Optimal mixed sup-inf-affine construction convex program and constraint counts -/

section MixedSupInfProgram

variable {F ι A B : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}

/-- Feasibility predicate for the convex optimization program constructing an optimal
sup-inf-affine estimator for a mixed sup-inf / inf-sup linear functional over `K`. The second
simplex multiplier `τ a b` ranges over `Convexity.StdSimplex ℝ (J_ b)`, matching the `j ∈ J_ b`
summation in the final support-function constraint. -/
def IsMixedSupInfProgFeasible (K : Set F) (Λ : F →ₗ[ℝ] (Fin m → ℝ)) (I_ : A → Set ι)
    (J_ : B → Set ι) [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] (γᵢ : ι → F →ₗ[ℝ] ℝ)
    (e : ℝ) (e' e'' : A → B → ℝ) (c : A → B → Fin m → ℝ)
    (σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a))
    (τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)) : Prop :=
  (∀ a b, e' a b + e'' a b ≤ 2 * e) ∧
  (∀ a b, esupportFun K
      (fun f ↦ ∑ i : I_ a, (σ a b).weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) ≤
    (e' a b : EReal)) ∧
  (∀ a b, esupportFun K
      (fun f ↦ -∑ j : J_ b, (τ a b).weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) ≤
    (e'' a b : EReal))

@[simp, grind =]
theorem isMixedSupInfProgFeasible_iff {K : Set F} {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {I_ : A → Set ι}
    {J_ : B → Set ι} [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] {γᵢ : ι → F →ₗ[ℝ] ℝ}
    {e : ℝ} {e' e'' : A → B → ℝ} {c : A → B → Fin m → ℝ}
    {σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a)}
    {τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)} :
    IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ e e' e'' c σ τ ↔
      (∀ a b, e' a b + e'' a b ≤ 2 * e) ∧
      (∀ a b, esupportFun K
          (fun f ↦ ∑ i : I_ a, (σ a b).weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) ≤
        (e' a b : EReal)) ∧
      (∀ a b, esupportFun K
          (fun f ↦ -∑ j : J_ b, (τ a b).weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) ≤
        (e'' a b : EReal)) := Iff.rfl

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsMixedSupInfProgFeasible`. -/
theorem isMixedSupInfProgFeasible_def (K : Set F) (Λ : F →ₗ[ℝ] (Fin m → ℝ)) (I_ : A → Set ι)
    (J_ : B → Set ι) [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] (γᵢ : ι → F →ₗ[ℝ] ℝ)
    (e : ℝ) (e' e'' : A → B → ℝ) (c : A → B → Fin m → ℝ)
    (σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a))
    (τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)) :
    IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ e e' e'' c σ τ =
      ((∀ a b, e' a b + e'' a b ≤ 2 * e) ∧
       (∀ a b, esupportFun K
           (fun f ↦ ∑ i : I_ a, (σ a b).weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) ≤
         (e' a b : EReal)) ∧
       (∀ a b, esupportFun K
           (fun f ↦ -∑ j : J_ b, (τ a b).weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) ≤
         (e'' a b : EReal))) := propext isMixedSupInfProgFeasible_iff

/-- Real-valued `supportFun` characterization of `IsMixedSupInfProgFeasible` on a nonempty model
set `K`, including explicit `BddAbove` guards. -/
theorem isMixedSupInfProgFeasible_iff_supportFun {K : Set F} (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {I_ : A → Set ι} {J_ : B → Set ι}
    [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] {γᵢ : ι → F →ₗ[ℝ] ℝ} {e : ℝ}
    {e' e'' : A → B → ℝ} {c : A → B → Fin m → ℝ}
    {σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a)}
    {τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)} :
    IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ e e' e'' c σ τ ↔
      (∀ a b, e' a b + e'' a b ≤ 2 * e) ∧
      (∀ a b, BddAbove ((fun f ↦
          ∑ i : I_ a, (σ a b).weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) '' K) ∧
        supportFun K (fun f ↦
          ∑ i : I_ a, (σ a b).weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) ≤ e' a b) ∧
      (∀ a b, BddAbove ((fun f ↦
          -∑ j : J_ b, (τ a b).weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) '' K) ∧
        supportFun K (fun f ↦
          -∑ j : J_ b, (τ a b).weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) ≤ e'' a b) := by
  rw [isMixedSupInfProgFeasible_iff]
  simp_rw [esupportFun_le_coe_iff, ← bddAbove_and_supportFun_le_iff hK_ne]

/-- Every feasible tuple `(e, e', e'', c, σ, τ)` of `IsMixedSupInfProgFeasible` on a nonempty
model `K` yields bounded inner and outer affine families and a sup-inf-affine estimator
`supInfAffineFun (fun a b ↦ e - e'' a b) c` achieving `worstCaseError ≤ e` and
`intrinsicError K Λ γ ≤ e`. -/
theorem worstCaseError_le_of_isMixedSupInfProgFeasible {K : Set F} (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} [Nonempty A] [Nonempty B] {I_ : A → Set ι} {J_ : B → Set ι}
    [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] {γ : F → ℝ} {γᵢ : ι → F →ₗ[ℝ] ℝ}
    (hsup : ∀ f ∈ K, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f)
    (hinf : ∀ f ∈ K, γ f = ⨅ b : B, ⨆ j : J_ b, γᵢ j.1 f)
    {e : ℝ} {e' e'' : A → B → ℝ} {c : A → B → Fin m → ℝ}
    {σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a)}
    {τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)}
    (hfeas : IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ e e' e'' c σ τ) :
    (∀ f ∈ K,
      (∀ a : A, BddBelow (Set.range fun b : B ↦
        (e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k)) ∧
      BddAbove (Set.range fun a : A ↦
        ⨅ b : B, ((e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k))) ∧
    BddAbove ((fun f ↦ dist (γ f)
      (supInfAffineFun (fun a b ↦ e - e'' a b) c (Λ f))) '' K) ∧
    worstCaseError K Λ γ (supInfAffineFun (fun a b ↦ e - e'' a b) c) ≤ e ∧
    intrinsicError K Λ γ ≤ e := by
  obtain ⟨hsum, he', he''⟩ := isMixedSupInfProgFeasible_iff.mp hfeas
  have hlow_ab : ∀ a : A, ∀ b : B, ∀ f ∈ K,
      (⨅ i : I_ a, γᵢ i.1 f) - e ≤ (e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k := fun a b f hf ↦ by
    have h₁ := esupportFun_le_coe_iff.mp (he' a b) f hf
    have havg := iInf_le_sum_mul_of_stdSimplex (σ a b) (fun i : I_ a ↦ γᵢ i.1 f)
    have h2e := hsum a b; linarith
  have hup_ab : ∀ a : A, ∀ b : B, ∀ f ∈ K,
      (e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k ≤ (⨆ j : J_ b, γᵢ j.1 f) + e := fun a b f hf ↦ by
    have h₂ := esupportFun_le_coe_iff.mp (he'' a b) f hf
    have havg := sum_mul_le_iSup_of_stdSimplex (τ a b) (fun j : J_ b ↦ γᵢ j.1 f); linarith
  have hbdd_B : ∀ a : A, ∀ f ∈ K,
      BddBelow (Set.range fun b : B ↦ (e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k) := fun a f hf ↦
    ⟨(⨅ i : I_ a, γᵢ i.1 f) - e, by rintro _ ⟨b, rfl⟩; exact hlow_ab a b f hf⟩
  have hinner_le : ∀ a : A, ∀ f ∈ K,
      (⨅ b : B, ((e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k)) ≤ γ f + e := fun a f hf ↦ by
    have hle_γ : (⨅ b : B, ((e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k)) - e ≤ γ f := by
      rw [hinf f hf]; refine le_ciInf fun b ↦ ?_
      have hle_b := ciInf_le (hbdd_B a f hf) b; linarith [hup_ab a b f hf]
    linarith
  have hbdd_A : ∀ f ∈ K, BddAbove (Set.range fun a : A ↦
      ⨅ b : B, ((e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k)) := fun f hf ↦
    ⟨γ f + e, by rintro _ ⟨a, rfl⟩; exact hinner_le a f hf⟩
  have hpt : ∀ f ∈ K, dist (γ f) (supInfAffineFun (fun a b ↦ e - e'' a b) c (Λ f)) ≤ e :=
    fun f hf ↦ by
    have hupper : supInfAffineFun (fun a b ↦ e - e'' a b) c (Λ f) ≤ γ f + e := by
      rw [supInfAffineFun_def]; exact ciSup_le fun a ↦ hinner_le a f hf
    have hlower : γ f ≤ e + supInfAffineFun (fun a b ↦ e - e'' a b) c (Λ f) := by
      rw [hsup f hf, supInfAffineFun_def]; refine ciSup_le fun a ↦ ?_
      have hB_le : (⨅ i : I_ a, γᵢ i.1 f) - e ≤
          ⨅ b : B, ((e - e'' a b) + ∑ k : Fin m, c a b k * Λ f k) :=
        le_ciInf fun b ↦ hlow_ab a b f hf
      have hA_le := le_ciSup (hbdd_A f hf) a; linarith
    rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
  obtain ⟨hbdd_wc, hwc_le⟩ := (bddAbove_and_worstCaseError_le_iff hK_ne).mpr hpt
  exact ⟨fun f hf ↦ ⟨fun a ↦ hbdd_B a f hf, hbdd_A f hf⟩, hbdd_wc, hwc_le,
    (intrinsicError_le_worstCaseError _ hbdd_wc).trans hwc_le⟩

/-- Existence of an optimal solution to the mixed sup-inf convex optimization program on any
nonempty convex set `K` in an arbitrary real vector space: `intrinsicError K Λ γ` is the least
feasible objective value `e`. -/
theorem exists_optimal_mixedSupInfProg_linear {K : Set F} (hK : Convex ℝ K) (hK_ne : K.Nonempty)
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) [Nonempty A] [Nonempty B] {I_ : A → Set ι} {J_ : B → Set ι}
    [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] [∀ a, Nonempty (I_ a)] [∀ b, Nonempty (J_ b)]
    {γ : F → ℝ} {γᵢ : ι → F →ₗ[ℝ] ℝ}
    (hsup : ∀ f ∈ K, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f)
    (hinf : ∀ f ∈ K, γ f = ⨅ b : B, ⨆ j : J_ b, γᵢ j.1 f)
    (hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun a : A ↦ ⨅ i : I_ a, γᵢ i.1 f))
    (hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun b : B ↦ ⨆ j : J_ b, γᵢ j.1 f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    (∃ (e' e'' : A → B → ℝ) (c : A → B → Fin m → ℝ)
        (σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a))
        (τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)),
      IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ (intrinsicError K Λ γ) e' e'' c σ τ) ∧
    IsLeast {e : ℝ | ∃ e' e'' c σ τ,
        IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ e e' e'' c σ τ}
      (intrinsicError K Λ γ) ∧
    sInf {e : ℝ | ∃ e' e'' c σ τ,
        IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ e e' e'' c σ τ} =
      intrinsicError K Λ γ := by
  let eFlat : ℝ := intrinsicError K Λ γ
  choose c hc using fun a b ↦ exists_keyInfSup_bound hK hK_ne Λ a b hsup hinf
    (let ⟨i⟩ := ‹∀ a, Nonempty (I_ a)› a; ⟨i.1, i.2⟩)
    (fun f _ ↦ Set.Finite.bddBelow ((Set.toFinite (I_ a)).image _))
    (let ⟨j⟩ := ‹∀ b, Nonempty (J_ b)› b; ⟨j.1, j.2⟩)
    (fun f _ ↦ Set.Finite.bddAbove ((Set.toFinite (J_ b)).image _)) hA_bdd hB_bdd hbdd_eb
  obtain ⟨f₀, hf₀⟩ := id hK_ne
  have hbdd₁ : ∀ a : A, ∀ b : B,
      BddAbove ((fun f ↦ (⨅ i : I_ a, γᵢ i.1 f) - ∑ k : Fin m, c a b k * Λ f k) '' K) :=
    fun a b ↦ ⟨2 * eFlat + ((⨆ j : J_ b, γᵢ j.1 f₀) - ∑ k : Fin m, c a b k * Λ f₀ k),
      by rintro _ ⟨f', hf', rfl⟩; linarith [hc a b f' hf' f₀ hf₀]⟩
  let e' : A → B → ℝ := fun a b ↦
    supportFun K (fun f ↦ (⨅ i : I_ a, γᵢ i.1 f) - ∑ k : Fin m, c a b k * Λ f k)
  let e'' : A → B → ℝ := fun a b ↦ 2 * eFlat - e' a b
  have hex_σ : ∀ a : A, ∀ b : B, ∃ σ : Convexity.StdSimplex ℝ (I_ a),
      esupportFun K
          (fun f ↦ ∑ i : I_ a, σ.weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) ≤
        (e' a b : EReal) := by
    intro a b
    let η₀ : F →ₗ[ℝ] ℝ := -∑ k : Fin m, c a b k • (LinearMap.proj k).comp Λ
    have hη₀ : ∀ f : F, η₀ f = -∑ k : Fin m, c a b k * Λ f k := fun f ↦ by simp [η₀]
    obtain ⟨σ, hsupp⟩ :=
      (forall_mem_add_iInf_le_iff_exists_stdSimplex hK η₀ (fun i : I_ a ↦ γᵢ i.1)
        (fun _ ↦ 0) (e' a b)).mp fun f hf ↦ by
          have hle := apply_le_supportFun (hbdd₁ a b) hf
          rw [hη₀ f]; simp only [add_zero]; linarith
    refine ⟨σ, ?_⟩
    have hfun : (fun f ↦ ∑ i : I_ a, σ.weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) =
        fun f ↦ η₀ f + ∑ i : I_ a, σ.weights i * γᵢ i.1 f := by ext f; rw [hη₀ f]; ring
    have hrhs : ((e' a b - ∑ i : I_ a, σ.weights i * (0 : ℝ) : ℝ) : EReal) = (e' a b : EReal) := by
      simp
    rw [hfun, ← hrhs]; exact hsupp
  have hex_τ : ∀ a : A, ∀ b : B, ∃ τ : Convexity.StdSimplex ℝ (J_ b),
      esupportFun K
          (fun f ↦ -∑ j : J_ b, τ.weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) ≤
        (e'' a b : EReal) := by
    intro a b
    let η₀ : F →ₗ[ℝ] ℝ := ∑ k : Fin m, c a b k • (LinearMap.proj k).comp Λ
    have hη₀ : ∀ f : F, η₀ f = ∑ k : Fin m, c a b k * Λ f k := fun f ↦ by simp [η₀]
    obtain ⟨τ, hsupp⟩ :=
      (forall_mem_add_iInf_le_iff_exists_stdSimplex hK η₀ (fun j : J_ b ↦ -γᵢ j.1)
        (fun _ ↦ 0) (e'' a b)).mp fun f'' hf'' ↦ by
          have hsup_le : e' a b ≤
              2 * eFlat + ((⨆ j : J_ b, γᵢ j.1 f'') - ∑ k : Fin m, c a b k * Λ f'' k) := by
            dsimp only [e']; rw [supportFun_def]
            exact csSup_le (hK_ne.image _) fun _ ⟨f', hf', hEq⟩ ↦
              hEq ▸ by linarith [hc a b f' hf' f'' hf'']
          have hneg := neg_iSup_eq_iInf_neg (fun j : J_ b ↦ γᵢ j.1 f'')
          rw [hη₀ f'']; simp only [LinearMap.neg_apply, add_zero]; dsimp only [e'']; linarith
    refine ⟨τ, ?_⟩
    have hfun : (fun f ↦ -∑ j : J_ b, τ.weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) =
        fun f ↦ η₀ f + ∑ j : J_ b, τ.weights j * (-γᵢ j.1) f := by
      ext f; rw [hη₀ f]; simp only [LinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
    have hrhs : ((e'' a b - ∑ j : J_ b, τ.weights j * (0 : ℝ) : ℝ) : EReal) =
      (e'' a b : EReal) := by
      simp
    rw [hfun, ← hrhs]; exact hsupp
  choose σ hσ_supp using hex_σ; choose τ hτ_supp using hex_τ
  have hfeas : IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ eFlat e' e'' c σ τ :=
    ⟨fun a b ↦ by dsimp only [e'']; linarith, hσ_supp, hτ_supp⟩
  have hisLeast : IsLeast {e : ℝ | ∃ e' e'' c σ τ,
      IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ e e' e'' c σ τ} eFlat :=
    ⟨⟨e', e'', c, σ, τ, hfeas⟩, fun _ ⟨_, _, _, _, _, hf₁⟩ ↦
      (worstCaseError_le_of_isMixedSupInfProgFeasible hK_ne hsup hinf hf₁).2.2.2⟩
  exact ⟨⟨e', e'', c, σ, τ, hfeas⟩, hisLeast, hisLeast.csInf_eq⟩

/-- Every minimizer `(ê, ê', ê'', ĉ, σ̂, τ̂)` of the mixed sup-inf convex optimization program
achieves `ê = intrinsicError K Λ γ`, and setting `ĉ₀ a b := ê - ê'' a b` produces a genuinely
optimal sup-inf-affine estimator with
`worstCaseError K Λ γ (supInfAffineFun ĉ₀ ĉ) = intrinsicError K Λ γ`. -/
theorem optimal_supInfAffine_of_isLeast_mixedSupInfProg {K : Set F} (hK : Convex ℝ K)
    (hK_ne : K.Nonempty) (Λ : F →ₗ[ℝ] (Fin m → ℝ)) [Nonempty A] [Nonempty B]
    {I_ : A → Set ι} {J_ : B → Set ι} [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)]
    [∀ a, Nonempty (I_ a)] [∀ b, Nonempty (J_ b)] {γ : F → ℝ} {γᵢ : ι → F →ₗ[ℝ] ℝ}
    (hsup : ∀ f ∈ K, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f)
    (hinf : ∀ f ∈ K, γ f = ⨅ b : B, ⨆ j : J_ b, γᵢ j.1 f)
    (hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun a : A ↦ ⨅ i : I_ a, γᵢ i.1 f))
    (hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun b : B ↦ ⨆ j : J_ b, γᵢ j.1 f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ))
    {eHat : ℝ} {eHat' eHat'' : A → B → ℝ} {cHat : A → B → Fin m → ℝ}
    {σHat : (a : A) → B → Convexity.StdSimplex ℝ (I_ a)}
    {τHat : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)}
    (hfeas : IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ eHat eHat' eHat'' cHat σHat τHat)
    (hmin : IsLeast {e : ℝ | ∃ e' e'' c σ τ,
      IsMixedSupInfProgFeasible K Λ I_ J_ γᵢ e e' e'' c σ τ} eHat) :
    eHat = intrinsicError K Λ γ ∧
      (∀ f ∈ K,
        (∀ a : A, BddBelow (Set.range fun b : B ↦
          (eHat - eHat'' a b) + ∑ k : Fin m, cHat a b k * Λ f k)) ∧
        BddAbove (Set.range fun a : A ↦
          ⨅ b : B, ((eHat - eHat'' a b) + ∑ k : Fin m, cHat a b k * Λ f k))) ∧
      BddAbove ((fun f ↦ dist (γ f)
        (supInfAffineFun (fun a b ↦ eHat - eHat'' a b) cHat (Λ f))) '' K) ∧
      worstCaseError K Λ γ (supInfAffineFun (fun a b ↦ eHat - eHat'' a b) cHat) =
        intrinsicError K Λ γ := by
  have heq : eHat = intrinsicError K Λ γ := hmin.unique
    (exists_optimal_mixedSupInfProg_linear hK hK_ne Λ hsup hinf hA_bdd hB_bdd hbdd_eb).2.1
  obtain ⟨hbdd_fam, hbdd_wc, hwc_le, _⟩ :=
    worstCaseError_le_of_isMixedSupInfProgFeasible hK_ne hsup hinf hfeas
  exact ⟨heq, hbdd_fam, hbdd_wc,
    le_antisymm (heq ▸ hwc_le) (intrinsicError_le_worstCaseError _ hbdd_wc)⟩

/-- Inaccurate-observation `K × B_p^m` equivalence for `IsMixedSupInfProgFeasible`: under additive
observation errors `u ∈ lpUnitBall m p` with Hölder conjugate exponent `q`, feasibility on
`K ×ˢ lpUnitBall m p` reduces to feasibility on `K` with dual-norm tightenings
`e' a b - ‖c a b‖_q` and `e'' a b - ‖c a b‖_q`. -/
theorem isMixedSupInfProgFeasible_prod_lpBall_iff {K : Set F} (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {I_ : A → Set ι} {J_ : B → Set ι}
    [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] {γᵢ : ι → F →ₗ[ℝ] ℝ}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {e : ℝ} {e' e'' : A → B → ℝ} {c : A → B → Fin m → ℝ}
    {σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a)}
    {τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)} :
    IsMixedSupInfProgFeasible (K ×ˢ lpUnitBall m p) (inexactObs Λ) I_ J_
        (fun i ↦ (γᵢ i).comp (LinearMap.fst ℝ F (Fin m → ℝ))) e e' e'' c σ τ ↔
      (∀ a b, e' a b + e'' a b ≤ 2 * e) ∧
      (∀ a b, esupportFun K
          (fun f ↦ ∑ i : I_ a, (σ a b).weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) ≤
        ((e' a b - ‖WithLp.toLp q (c a b)‖ : ℝ) : EReal)) ∧
      (∀ a b, esupportFun K
          (fun f ↦ -∑ j : J_ b, (τ a b).weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) ≤
        ((e'' a b - ‖WithLp.toLp q (c a b)‖ : ℝ) : EReal)) := by
  rw [isMixedSupInfProgFeasible_iff]
  refine and_congr_right fun _ ↦
    and_congr (forall₂_congr fun a b ↦ ?_) (forall₂_congr fun a b ↦ ?_)
  · have hlin : (∑ i : I_ a, (σ a b).weights i •
        ((γᵢ i.1).comp (LinearMap.fst ℝ F (Fin m → ℝ)))) =
        (∑ i : I_ a, (σ a b).weights i • γᵢ i.1).comp (LinearMap.fst ℝ F (Fin m → ℝ)) :=
      LinearMap.ext fun r ↦ by simp
    simpa [hlin] using esupportFun_prod_lpBall_obs_le_iff hK_ne Λ
      (∑ i : I_ a, (σ a b).weights i • γᵢ i.1) (c a b) 1 (e' a b)
  · have hlin : (∑ j : J_ b, (τ a b).weights j •
        ((γᵢ j.1).comp (LinearMap.fst ℝ F (Fin m → ℝ)))) =
        (∑ j : J_ b, (τ a b).weights j • γᵢ j.1).comp (LinearMap.fst ℝ F (Fin m → ℝ)) :=
      LinearMap.ext fun r ↦ by simp
    have h := esupportFun_prod_lpBall_obs_le_iff (p := p) (q := q) hK_ne Λ
      (∑ j : J_ b, (τ a b).weights j • γᵢ j.1) (c a b) (-1) (e'' a b)
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hnorm : ‖WithLp.toLp q ((-1 : ℝ) • c a b)‖ = ‖WithLp.toLp q (c a b)‖ := by
      rw [neg_one_smul]; change ‖-WithLp.toLp q (c a b)‖ = ‖WithLp.toLp q (c a b)‖; exact norm_neg _
    simpa [hlin, hnorm] using h

/-- Inaccurate-observation `K × ε B_p^m` equivalence for `IsMixedSupInfProgFeasible`: under
additive observation errors `u ∈ lpBall m p ε` (`0 ≤ ε`) with Hölder conjugate exponent `q`,
feasibility on `K ×ˢ lpBall m p ε` reduces to feasibility on `K` with dual-norm tightenings
`e' a b - ε * ‖c a b‖_q` and `e'' a b - ε * ‖c a b‖_q`. -/
theorem isMixedSupInfProgFeasible_prod_lpBall_radius_iff {K : Set F} (hK_ne : K.Nonempty)
    {Λ : F →ₗ[ℝ] (Fin m → ℝ)} {I_ : A → Set ι} {J_ : B → Set ι}
    [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] {γᵢ : ι → F →ₗ[ℝ] ℝ}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {ε : ℝ} (hε : 0 ≤ ε)
    {e : ℝ} {e' e'' : A → B → ℝ} {c : A → B → Fin m → ℝ}
    {σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a)}
    {τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)} :
    IsMixedSupInfProgFeasible (K ×ˢ lpBall m p ε) (inexactObs Λ) I_ J_
        (fun i ↦ (γᵢ i).comp (LinearMap.fst ℝ F (Fin m → ℝ))) e e' e'' c σ τ ↔
      (∀ a b, e' a b + e'' a b ≤ 2 * e) ∧
      (∀ a b, esupportFun K
          (fun f ↦ ∑ i : I_ a, (σ a b).weights i * γᵢ i.1 f - ∑ k : Fin m, c a b k * Λ f k) ≤
        ((e' a b - ε * ‖WithLp.toLp q (c a b)‖ : ℝ) : EReal)) ∧
      (∀ a b, esupportFun K
          (fun f ↦ -∑ j : J_ b, (τ a b).weights j * γᵢ j.1 f + ∑ k : Fin m, c a b k * Λ f k) ≤
        ((e'' a b - ε * ‖WithLp.toLp q (c a b)‖ : ℝ) : EReal)) := by
  rw [isMixedSupInfProgFeasible_iff]
  refine and_congr_right fun _ ↦
    and_congr (forall₂_congr fun a b ↦ ?_) (forall₂_congr fun a b ↦ ?_)
  · have hlin : (∑ i : I_ a, (σ a b).weights i •
        ((γᵢ i.1).comp (LinearMap.fst ℝ F (Fin m → ℝ)))) =
        (∑ i : I_ a, (σ a b).weights i • γᵢ i.1).comp (LinearMap.fst ℝ F (Fin m → ℝ)) :=
      LinearMap.ext fun r ↦ by simp
    simpa [hlin] using esupportFun_prod_lpBall_radius_obs_le_iff hK_ne Λ hε
      (∑ i : I_ a, (σ a b).weights i • γᵢ i.1) (c a b) 1 (e' a b)
  · have hlin : (∑ j : J_ b, (τ a b).weights j •
        ((γᵢ j.1).comp (LinearMap.fst ℝ F (Fin m → ℝ)))) =
        (∑ j : J_ b, (τ a b).weights j • γᵢ j.1).comp (LinearMap.fst ℝ F (Fin m → ℝ)) :=
      LinearMap.ext fun r ↦ by simp
    have h := esupportFun_prod_lpBall_radius_obs_le_iff (p := p) (q := q) hK_ne Λ hε
      (∑ j : J_ b, (τ a b).weights j • γᵢ j.1) (c a b) (-1) (e'' a b)
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hnorm : ‖WithLp.toLp q ((-1 : ℝ) • c a b)‖ = ‖WithLp.toLp q (c a b)‖ := by
      rw [neg_one_smul]; change ‖-WithLp.toLp q (c a b)‖ = ‖WithLp.toLp q (c a b)‖; exact norm_neg _
    simpa [hlin, hnorm] using h

end MixedSupInfProgram

/-- Normed-space specialization of `exists_optimal_mixedSupInfProg_linear` for continuous linear
functionals `γᵢ : ι → StrongDual ℝ F` on a convex model `K` containing `0`. -/
theorem exists_optimal_mixedSupInfProg {F ι A B : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {K : Set F} (hK : Convex ℝ K) (h0 : (0 : F) ∈ K)
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) [Nonempty A] [Nonempty B] {I_ : A → Set ι} {J_ : B → Set ι}
    [∀ a, Fintype (I_ a)] [∀ b, Fintype (J_ b)] [∀ a, Nonempty (I_ a)] [∀ b, Nonempty (J_ b)]
    {γ : F → ℝ} {γᵢ : ι → StrongDual ℝ F}
    (hsup : ∀ f ∈ K, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f)
    (hinf : ∀ f ∈ K, γ f = ⨅ b : B, ⨆ j : J_ b, γᵢ j.1 f)
    (hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun a : A ↦ ⨅ i : I_ a, γᵢ i.1 f))
    (hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun b : B ↦ ⨆ j : J_ b, γᵢ j.1 f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    (∃ (e' e'' : A → B → ℝ) (c : A → B → Fin m → ℝ)
        (σ : (a : A) → B → Convexity.StdSimplex ℝ (I_ a))
        (τ : A → (b : B) → Convexity.StdSimplex ℝ (J_ b)),
      IsMixedSupInfProgFeasible K Λ I_ J_ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ))
        (intrinsicError K Λ γ) e' e'' c σ τ) ∧
    IsLeast {e : ℝ | ∃ e' e'' c σ τ,
        IsMixedSupInfProgFeasible K Λ I_ J_ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)) e e' e'' c σ τ}
      (intrinsicError K Λ γ) ∧
    sInf {e : ℝ | ∃ e' e'' c σ τ,
        IsMixedSupInfProgFeasible K Λ I_ J_ (fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)) e e' e'' c σ τ} =
      intrinsicError K Λ γ :=
  exists_optimal_mixedSupInfProg_linear hK ⟨0, h0⟩ Λ
    (γᵢ := fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)) hsup hinf hA_bdd hB_bdd hbdd_eb

/-- Cardinality of the primal index family `{I : Finset (Fin d) // I.card = ℓ}` for the `ℓ`-th
largest coordinate equals `d.choose ℓ`. -/
theorem card_subsets_eq_choose {d ℓ : ℕ} :
    Fintype.card {I : Finset (Fin d) // I.card = ℓ} = d.choose ℓ := by
  let e : {I : Finset (Fin d) // I.card = ℓ} ≃
      (Finset.powersetCard ℓ (Finset.univ : Finset (Fin d))) :=
    { toFun := fun I ↦ ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
      invFun := fun I ↦ ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Cardinality of the dual index family `{J : Finset (Fin d) // J.card = d + 1 - ℓ}` for the
`ℓ`-th largest coordinate (`1 ≤ ℓ ≤ d`) equals `d.choose (ℓ - 1)`. -/
theorem card_dualSubsets_eq_choose {d ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) :
    Fintype.card {J : Finset (Fin d) // J.card = d + 1 - ℓ} = d.choose (ℓ - 1) := by
  rw [card_subsets_eq_choose]
  have hsub : d + 1 - ℓ = d - (ℓ - 1) := by omega
  rw [hsub, Nat.choose_symm (by omega : ℓ - 1 ≤ d)]

/-! ### 3. Unconditional non-degenerate joint-hypothesis witnesses -/

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 5 on
`EuclideanSpace ℝ (Fin 2)` with `K = Metric.closedBall 0 1`, `I = Fin 2`, `m = 1`, and
`0 < intrinsicError K Λ γ`, instantiating `exists_optimal_supLinearProg` and
`optimal_supAffine_of_isLeast_supLinearProg`. -/
theorem supLinearProg_nonvacuity_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Λ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun f _ ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let γᵢ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
    let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun f ↦ ⨆ i : Fin 2, γᵢ i f
    Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ K ∧
      IsSupLinear γ (fun i ↦ (γᵢ i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) ∧
      BddAbove ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ) ∧
      0 < intrinsicError K Λ γ ∧
      ∃ (eHat : ℝ) (eHat' eHat'' : Fin 2 → ℝ) (cHat : Fin 2 → Fin 1 → ℝ)
        (σHat : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)),
        IsSupLinearProgFeasible K Λ (fun i ↦ (γᵢ i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
          eHat eHat' eHat'' cHat σHat ∧
        IsLeast {e : ℝ | ∃ e' e'' c σ,
          IsSupLinearProgFeasible K Λ (fun i ↦ (γᵢ i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
            e e' e'' c σ} eHat ∧
        eHat = intrinsicError K Λ γ ∧
        BddAbove ((fun f ↦ dist (γ f)
          (supAffineFun (fun i ↦ eHat - eHat'' i) cHat (Λ f))) '' K) ∧
        worstCaseError K Λ γ (supAffineFun (fun i ↦ eHat - eHat'' i) cHat) =
          intrinsicError K Λ γ := by
  intro K Λ γᵢ γ
  have hK : Convex ℝ K := convex_closedBall 0 1
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := Metric.mem_closedBall_self zero_le_one
  have hγ : IsSupLinear γ (fun i ↦ (γᵢ i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) :=
    isSupLinear_iff.mpr fun _ ↦ rfl
  have hbdd_f : ∀ f : EuclideanSpace ℝ (Fin 2), BddAbove (Set.range fun i : Fin 2 ↦ γᵢ i f) :=
    fun _ ↦ Set.Finite.bddAbove (Set.finite_range _)
  have hcoord : ∀ f ∈ K, ∀ i : Fin 2, |f i| ≤ 1 := fun f hf i ↦
    (PiLp.norm_apply_le f i).trans (mem_closedBall_zero_iff.mp hf)
  have hγ_abs : ∀ f ∈ K, |γ f| ≤ 1 := fun f hf ↦ abs_le.mpr
    ⟨(abs_le.mp (hcoord f hf 0)).1.trans (le_ciSup (hbdd_f f) 0),
      ciSup_le fun i ↦ (abs_le.mp (hcoord f hf i)).2⟩
  have hbdd_eb : BddAbove ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ) :=
    ⟨1, by rintro _ ⟨⟨f', f''⟩, hp, rfl⟩; obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
           dsimp only; rw [Real.dist_eq]
           linarith [abs_sub (γ f') (γ f''), hγ_abs f' hf', hγ_abs f'' hf'']⟩
  let fPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  let fNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -1]
  have hfPos : fPos ∈ K := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp [fPos, Fin.sum_univ_two]
  have hfNeg : fNeg ∈ K := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp [fNeg, Fin.sum_univ_two]
  have hγPos : γ fPos = 1 := le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [γᵢ, fPos])
    (by have h1 := le_ciSup (hbdd_f fPos) 1; simpa [γ, γᵢ, fPos] using h1)
  have hγNeg : γ fNeg = 0 := le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [γᵢ, fNeg])
    (by have h0i := le_ciSup (hbdd_f fNeg) 0; simpa [γ, γᵢ, fNeg] using h0i)
  have heb_pos : 0 < intrinsicError K Λ γ := by
    have hle := dist_div_two_le_intrinsicError hbdd_eb hfPos hfNeg rfl
    rw [Real.dist_eq, hγPos, hγNeg] at hle; norm_num at hle; linarith
  obtain ⟨⟨eHat', eHat'', cHat, σHat, hfeas⟩, hmin, _⟩ :=
    exists_optimal_supLinearProg hK h0 hγ hbdd_eb
  obtain ⟨heq, hbdd_wc, hwc_eq⟩ :=
    optimal_supAffine_of_isLeast_supLinearProg hK ⟨0, h0⟩ hγ hbdd_eb hfeas hmin
  exact ⟨hK, h0, hγ, hbdd_eb, heb_pos,
    ⟨intrinsicError K Λ γ, eHat', eHat'', cHat, σHat, hfeas, hmin, heq, hbdd_wc, hwc_eq⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 6 on
`EuclideanSpace ℝ (Fin 3)` for the median (`d = 3`, `ℓ = 2`) on `K = Metric.closedBall 0 1` with
`m = 1` and `0 < intrinsicError K Λ γ`, instantiating `exists_optimal_mixedSupInfProg` and
`optimal_supInfAffine_of_isLeast_mixedSupInfProg`. -/
theorem mixedSupInfProg_nonvacuity_witness :
    let K : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
    let Λ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun f _ ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let γᵢ : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
      fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
    let A2 := {I : Finset (Fin 3) // I.card = 2}
    let B2 := {J : Finset (Fin 3) // J.card = 3 + 1 - 2}
    let I_ : A2 → Set (Fin 3) := fun I ↦ (I.1 : Set (Fin 3))
    let J_ : B2 → Set (Fin 3) := fun J ↦ (J.1 : Set (Fin 3))
    let γ : EuclideanSpace ℝ (Fin 3) → ℝ := fun f ↦ ⨆ a : A2, ⨅ i : I_ a, γᵢ i.1 f
    Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ K ∧
      BddAbove ((fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ) ∧
      0 < intrinsicError K Λ γ ∧
      ∃ (eHat : ℝ) (eHat' eHat'' : A2 → B2 → ℝ) (cHat : A2 → B2 → Fin 1 → ℝ)
        (σHat : (a : A2) → B2 → Convexity.StdSimplex ℝ (I_ a))
        (τHat : A2 → (b : B2) → Convexity.StdSimplex ℝ (J_ b)),
        IsMixedSupInfProgFeasible K Λ I_ J_
          (fun i ↦ (γᵢ i : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) eHat eHat' eHat'' cHat σHat τHat ∧
        IsLeast {e : ℝ | ∃ e' e'' c σ τ,
          IsMixedSupInfProgFeasible K Λ I_ J_
            (fun i ↦ (γᵢ i : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) e e' e'' c σ τ} eHat ∧
        eHat = intrinsicError K Λ γ ∧
        (∀ f ∈ K,
          (∀ a : A2, BddBelow (Set.range fun b : B2 ↦
            (eHat - eHat'' a b) + ∑ k : Fin 1, cHat a b k * Λ f k)) ∧
          BddAbove (Set.range fun a : A2 ↦
            ⨅ b : B2, ((eHat - eHat'' a b) + ∑ k : Fin 1, cHat a b k * Λ f k))) ∧
        BddAbove ((fun f ↦ dist (γ f)
          (supInfAffineFun (fun a b ↦ eHat - eHat'' a b) cHat (Λ f))) '' K) ∧
        worstCaseError K Λ γ (supInfAffineFun (fun a b ↦ eHat - eHat'' a b) cHat) =
          intrinsicError K Λ γ := by
  intro K Λ γᵢ A2 B2 I_ J_ γ
  have hK : Convex ℝ K := convex_closedBall 0 1
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K := Metric.mem_closedBall_self zero_le_one
  let I₀ : A2 := ⟨{1, 2}, by decide⟩; let J₀ : B2 := ⟨{1, 2}, by decide⟩
  have : Nonempty A2 := ⟨I₀⟩; have : Nonempty B2 := ⟨J₀⟩
  have : ∀ a : A2, Nonempty (I_ a) := fun a ↦
    Finset.Nonempty.to_subtype (Finset.card_pos.mp (by rw [a.2]; omega))
  have : ∀ b : B2, Nonempty (J_ b) := fun b ↦
    Finset.Nonempty.to_subtype (Finset.card_pos.mp (by rw [b.2]; omega))
  have hγ_eq : ∀ f : EuclideanSpace ℝ (Fin 3),
      γ f = kthLargest (fun i ↦ γᵢ i f) ⟨2 - 1, by omega⟩ := fun f ↦
    (kthLargest_eq_sup_inf (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) (fun i ↦ γᵢ i f)).symm
  have hsup : ∀ f ∈ K, γ f = ⨆ a : A2, ⨅ i : I_ a, γᵢ i.1 f := fun _ _ ↦ rfl
  have hinf : ∀ f ∈ K, γ f = ⨅ b : B2, ⨆ j : J_ b, γᵢ j.1 f := fun f _ ↦
    (hγ_eq f).trans (kthLargest_eq_inf_sup (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) (fun i ↦ γᵢ i f))
  have hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun a : A2 ↦ ⨅ i : I_ a, γᵢ i.1 f) :=
    fun _ _ ↦ Set.Finite.bddAbove (Set.finite_range _)
  have hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun b : B2 ↦ ⨆ j : J_ b, γᵢ j.1 f) :=
    fun _ _ ↦ Set.Finite.bddBelow (Set.finite_range _)
  have hcoord : ∀ f ∈ K, ∀ i : Fin 3, |f i| ≤ 1 := fun f hf i ↦
    (PiLp.norm_apply_le f i).trans (mem_closedBall_zero_iff.mp hf)
  have hγ_abs : ∀ f ∈ K, |γ f| ≤ 1 := fun f hf ↦ by
    dsimp only [γ]; rw [abs_le]
    refine ⟨(le_ciInf fun ⟨i, _⟩ ↦ (abs_le.mp (hcoord f hf i)).1).trans
        (le_ciSup (hA_bdd f hf) I₀), ciSup_le fun a ↦ ?_⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [a.2]; omega)
    have hle : γᵢ i f ≤ 1 := (abs_le.mp (hcoord f hf i)).2
    exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨i, hi⟩).trans hle
  have hbdd_eb : BddAbove ((fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ) :=
    ⟨1, by rintro _ ⟨⟨f', f''⟩, hp, rfl⟩; obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
           dsimp only; rw [Real.dist_eq]
           linarith [abs_sub (γ f') (γ f''), hγ_abs f' hf', hγ_abs f'' hf'']⟩
  let fPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2]
  let fNeg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(1 / 2)]
  have hnorm_half : ∀ s : ℝ, |s| = 1 / 2 → WithLp.toLp 2 ![(0 : ℝ), s, s] ∈ K := fun s hs ↦ by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖WithLp.toLp 2 ![(0 : ℝ), s, s] i‖ ^ 2 = s ^ 2 + s ^ 2 := by
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hsq : s ^ 2 + s ^ 2 ≤ 1 := by
      have hs2 : s ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs, hs]
      linarith
    rw [hsum]
    exact Real.sqrt_le_one.mpr hsq
  have hfPos : fPos ∈ K := hnorm_half (1 / 2) (by norm_num)
  have hfNeg : fNeg ∈ K := hnorm_half (-(1 / 2)) (by norm_num)
  have hγPos_ge : (1 / 2 : ℝ) ≤ γ fPos := by
    dsimp only [γ]
    refine (le_ciInf fun ⟨i, hi⟩ ↦ ?_).trans (le_ciSup (hA_bdd fPos hfPos) I₀)
    have hi' : i = 1 ∨ i = 2 := by simpa [I_, I₀] using hi
    rcases hi' with rfl | rfl <;> simp [γᵢ, fPos]
  have hγNeg_le : γ fNeg ≤ -(1 / 2 : ℝ) := by
    rw [hinf fNeg hfNeg]
    refine (ciInf_le (hB_bdd fNeg hfNeg) J₀).trans (ciSup_le fun ⟨j, hj⟩ ↦ ?_)
    have hj' : j = 1 ∨ j = 2 := by simpa [J_, J₀] using hj
    rcases hj' with rfl | rfl <;> simp [γᵢ, fNeg]
  have heb_pos : 0 < intrinsicError K Λ γ := by
    have hle := dist_div_two_le_intrinsicError hbdd_eb hfPos hfNeg rfl
    rw [Real.dist_eq] at hle; linarith [le_abs_self (γ fPos - γ fNeg)]
  obtain ⟨⟨eHat', eHat'', cHat, σHat, τHat, hfeas⟩, hmin, _⟩ :=
    exists_optimal_mixedSupInfProg hK h0 Λ hsup hinf hA_bdd hB_bdd hbdd_eb
  obtain ⟨heq, hbdd_fam, hbdd_wc, hwc_eq⟩ :=
    optimal_supInfAffine_of_isLeast_mixedSupInfProg hK ⟨0, h0⟩ Λ
      (γᵢ := fun i ↦ (γᵢ i : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ))
      hsup hinf hA_bdd hB_bdd hbdd_eb hfeas hmin
  exact ⟨hK, h0, hbdd_eb, heb_pos,
    ⟨intrinsicError K Λ γ, eHat', eHat'', cHat, σHat, τHat,
      hfeas, hmin, heq, hbdd_fam, hbdd_wc, hwc_eq⟩⟩

end NonVacuityWitness

end Papers.arxiv_2512_20826

end
