/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.BPointRealizationBase
public import Papers.arxiv_2508_13742.BPointRealizationWeak

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization

/-!
# Connection between `B`-Points for `φ` and Realizations

Re-exports `BPointRealizationBase` and `BPointRealizationWeak`, and formalizes Theorem 4.7 and
Proposition 4.8 from Section 4 of Agler--Evans--Lykova--Young,
*Boundary behavior of functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`),
under standard Lean axioms:

* `\label{theorem5.12cara}` (Theorem 4.7): `mem_ker_one_sub_iff_mem_ker_one_sub_adjoint`,
  `range_one_sub_le_ker_orthogonal`, `exists_unique_radial_limit_of_realization`.
* `\label{prop5.17cara}` (Proposition 4.8): `isBPoint_iff_mem_range_and_ntLimit_nonTorus`,
  `isBPoint_iff_mem_range_torus`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

universe u v

/-! ### Private Algebraic and Convergence Helpers -/

section Helpers
variable {d : ℕ}

private lemma tendsto_finset_sum_bpr {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma star_mul_self_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) : star ω * ω = 1 := by
  have h : star ω * ω = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.star_def, RCLike.conj_mul]
  rw [h, hω, one_pow, Complex.ofReal_one]

private lemma norm_one_sub_star_mul_eq {ω z : ℂ} (hω : ‖ω‖ = 1) :
    ‖1 - star ω * z‖ = ‖z - ω‖ := by
  have h : 1 - star ω * z = star ω * (ω - z) := by
    rw [mul_sub, star_mul_self_eq_one hω]
  rw [h, norm_mul, norm_star, hω, one_mul, norm_sub_rev]

private lemma inner_proj_proj_right {M : Type v} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] (od : OrthogonalDecomp d M) (j : Fin d) (x y : M) :
    ⟪od.P j x, od.P j y⟫_ℂ = ⟪od.P j x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, od.adjoint_eq, ← ContinuousLinearMap.comp_apply,
    od.idem]

private lemma isNTSeq_comp_strictMono {z : ℕ → Fin d → ℂ} {τ : Fin d → ℂ} (hz : IsNTSeq z τ)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : IsNTSeq (z ∘ σ) τ := by
  obtain ⟨hz_pol, hz_lim, c, hc, hbd⟩ := isNTSeq_iff.mp hz
  exact isNTSeq_iff.mpr
    ⟨fun k ↦ hz_pol (σ k), hz_lim.comp hσ.tendsto_atTop, c, hc, fun k ↦ hbd (σ k)⟩

private lemma isNTSeq_smul_of_ball {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) {w : ℕ → ℂ}
    (hw_ball : ∀ n, w n ∈ ball (0 : ℂ) 1) (hw_lim : Tendsto w atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c) (hw_nt : ∀ n, ‖w n - 1‖ ≤ c * (1 - ‖w n‖)) :
    IsNTSeq (fun n ↦ w n • τ) τ := by
  have hτ1 : ‖τ‖ = 1 := norm_eq_one_of_mem_polydiscBoundary hτ
  refine isNTSeq_iff.mpr ⟨fun n ↦ mem_polydisc.mpr fun j ↦ ?_,
    by simpa using hw_lim.smul_const τ, c, hc, fun n ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_polydiscBoundary.mp hτ).1 j)).trans_lt
      (mem_ball_zero_iff.mp (hw_ball n))
  · have h1 : ‖w n • τ‖ = ‖w n‖ := by rw [norm_smul, hτ1, mul_one]
    have h2 : ‖w n • τ - τ‖ = ‖w n - 1‖ := by
      rw [show w n • τ - τ = (w n - 1) • τ by module, norm_smul, hτ1, mul_one]
    rw [h1, h2]; exact hw_nt n

private lemma bdd_juliaQuotient_of_isBPoint_ntApproach {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurAgler.{u} φ) {τ : Fin d → ℂ} (hB : IsBPoint φ τ)
    {S : Set (Fin d → ℂ)} (hS : IsNTApproach S τ) :
    ∃ M : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ M := by
  have h13 : IsBPoint φ τ ↔ ∀ S : Set (Fin d → ℂ), IsNTApproach S τ →
      ∃ M : ℝ, ∀ w ∈ S, juliaQuotient φ w ≤ M :=
    (isBPoint_tfae hφ (isBPoint_iff.mp hB).2.1).out 1 3
  exact h13.mp hB S hS

end Helpers

/-! ### Theorem 4.7: Unique Realization Limit at a `B`-Point -/

section Theorem47
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ}

/-- For any contraction `T` on a complex Hilbert space (`‖T‖ ≤ 1`), `ker (1 - T) = ker (1 - T†)`. -/
theorem mem_ker_one_sub_iff_mem_ker_one_sub_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {x : H} :
    x ∈ LinearMap.ker (((1 : H →L[ℂ] H) - T).toLinearMap) ↔
      x ∈ LinearMap.ker (((1 : H →L[ℂ] H) - T†).toLinearMap) := by
  have fwd : ∀ {S : H →L[ℂ] H}, ‖S‖ ≤ 1 →
      x ∈ LinearMap.ker (((1 : H →L[ℂ] H) - S).toLinearMap) →
      x ∈ LinearMap.ker (((1 : H →L[ℂ] H) - S†).toLinearMap) := fun {S} hS hx ↦ by
    have hSx : S x = x := (sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hx)).symm
    have hSadj : ‖S†‖ ≤ 1 := by
      rwa [show ‖S†‖ = ‖S‖ from ContinuousLinearMap.adjoint.norm_map S]
    have hsq : ‖(S†) x - x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ)]
      have hnorm : ‖(S†) x‖ ≤ ‖x‖ :=
        (le_opNorm (S†) x).trans (mul_le_of_le_one_left (norm_nonneg x) hSadj)
      have hnorm_sq : ‖(S†) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
      have hin : RCLike.re ⟪(S†) x, x⟫_ℂ = ‖x‖ ^ 2 := by
        rw [ContinuousLinearMap.adjoint_inner_left, hSx]
        exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
      linarith
    have heq : (S†) x = x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsq (sq_nonneg _))))
    simp [LinearMap.mem_ker, heq]
  refine ⟨fwd hT, fun h ↦ ?_⟩
  have hTadj : ‖T†‖ ≤ 1 := by
    rwa [show ‖T†‖ = ‖T‖ from ContinuousLinearMap.adjoint.norm_map T]
  simpa [ContinuousLinearMap.adjoint_adjoint] using fwd hTadj h

/-- For any contraction `T` on a complex Hilbert space (`‖T‖ ≤ 1`),
`range (1 - T) ≤ (ker (1 - T))ᗮ`. -/
theorem range_one_sub_le_ker_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    LinearMap.range (((1 : H →L[ℂ] H) - T).toLinearMap) ≤
      (LinearMap.ker (((1 : H →L[ℂ] H) - T).toLinearMap))ᗮ := by
  rintro _ ⟨w, rfl⟩
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hy' := (mem_ker_one_sub_iff_mem_ker_one_sub_adjoint hT).mp hy
  have hTy : (T†) y = y := (sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hy')).symm
  change ⟪y, w - T w⟫_ℂ = 0
  rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hTy, sub_self]

private lemma norm_D_comp_aglerTupleOp_le_one {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] {m : PolydiscAglerDecomp φ M}
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d) :
    ‖r.D ∘L aglerTupleOp m.decomp.P τ‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) r.norm_D_le_one).trans <|
      (m.decomp.norm_aglerTupleOp_le_norm τ).trans_eq (norm_eq_one_of_mem_polydiscBoundary hτ)

private lemma continuous_one_sub_D_aglerTupleOp {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] {m : PolydiscAglerDecomp φ M}
    (r : PolydiscRealization m) :
    Continuous (fun w : Fin d → ℂ ↦ (1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P w) := by
  have hag : Continuous (fun w : Fin d → ℂ ↦ aglerTupleOp m.decomp.P w) := by
    have hfun : (fun w : Fin d → ℂ ↦ aglerTupleOp m.decomp.P w) =
        fun w ↦ ∑ j : Fin d, w j • m.decomp.P j := by
      ext w x; simp [aglerTupleOp_def]
    rw [hfun, continuous_iff_continuousAt]
    intro w
    exact tendsto_finset_sum_bpr Finset.univ fun j _ ↦
      ((continuous_apply j).continuousAt.smul continuousAt_const)
  exact continuous_const.sub ((ContinuousLinearMap.compL ℂ M M M r.D).continuous.comp hag)

private lemma liminf_sq_quotient_eq_juliaLiminf {d : ℕ} {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurOn (polydisc d) φ) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d)
    {α : ℝ} (hα : juliaLiminf φ τ = (α : EReal))
    (hrad_sq : Tendsto (fun t : ℝ ↦ (1 - ‖φ ((t : ℂ) • τ)‖ ^ 2) / (1 - t ^ 2))
      (𝓝[<] 1) (𝓝 α)) :
    Filter.liminf (fun z ↦ (((1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) : ℝ) : EReal))
      (𝓝[polydisc d] τ) = (α : EReal) := by
  let L : EReal :=
    Filter.liminf (fun z ↦ (((1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) : ℝ) : EReal)) (𝓝[polydisc d] τ)
  have hpath : Tendsto (fun t : ℝ ↦ (t : ℂ) • τ) (𝓝[<] (1 : ℝ)) (𝓝[polydisc d] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).smul_const τ
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact smul_mem_polydisc_of_mem_polydiscBoundary hτ ht.1.le ht.2
  have h1 := Filter.liminf_le_liminf_of_le
    (u := fun z ↦ (((1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) : ℝ) : EReal)) hpath
  have hrad_er : Tendsto
      (fun t : ℝ ↦ (((1 - ‖φ ((t : ℂ) • τ)‖ ^ 2) / (1 - ‖(t : ℂ) • τ‖ ^ 2) : ℝ) : EReal))
      (𝓝[<] (1 : ℝ)) (𝓝 (α : EReal)) := by
    refine ((EReal.continuous_coe_iff.mpr continuous_id).tendsto α |>.comp hrad_sq).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    simp [Function.comp_apply, norm_smul, Real.norm_of_nonneg ht.1.le,
      norm_eq_one_of_mem_polydiscBoundary hτ]
  have hL_le : L ≤ (α : EReal) := h1.trans_eq hrad_er.liminf_eq
  have hL_nonneg : (0 : EReal) ≤ L := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hφz : ‖φ z‖ ≤ 1 := hφ.norm_le_one hz
    have hz1 : ‖z‖ < 1 := norm_lt_one_of_mem_polydisc hz
    exact_mod_cast div_nonneg (by nlinarith [norm_nonneg (φ z)]) (by nlinarith [norm_nonneg z])
  have hL_ge : (α : EReal) ≤ L := by
    by_contra hnot
    obtain ⟨b, hb_lo, hb_hi⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
    have hb0 : 0 < b := EReal.coe_lt_coe_iff.mp (hL_nonneg.trans_lt hb_lo)
    have hbα : b < α := EReal.coe_lt_coe_iff.mp hb_hi
    let c₁ : ℝ := (b + α) / 2
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
    have hbc₁ : b < c₁ := by dsimp [c₁]; linarith
    have hc₁α : c₁ < α := by dsimp [c₁]; linarith
    let ε : ℝ := min (1 / 2) ((c₁ - b) / c₁)
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hbc₁) hc₁_pos)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_bound : ε * c₁ ≤ c₁ - b := (le_div_iff₀ hc₁_pos).mp (min_le_right _ _)
    have hc₁_lt : (c₁ : EReal) < juliaLiminf φ τ := by rw [hα]; exact_mod_cast hc₁α
    have hev_J : ∀ᶠ z in 𝓝[polydisc d] τ, c₁ < juliaQuotient φ z :=
      (eventually_lt_of_lt_juliaLiminf hc₁_lt).mono fun z hz ↦ by exact_mod_cast hz
    have hnorm_lim : Tendsto (fun z : Fin d → ℂ ↦ 1 - ‖z‖) (𝓝[polydisc d] τ) (𝓝 0) := by
      have ht : Tendsto (fun z : Fin d → ℂ ↦ ‖z‖) (𝓝[polydisc d] τ) (𝓝 ‖τ‖) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).norm
      rw [norm_eq_one_of_mem_polydiscBoundary hτ] at ht
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    have hδ_pos : 0 < ε / (2 * (b + 1)) := by positivity
    have hev_norm : ∀ᶠ z in 𝓝[polydisc d] τ, 1 - ‖z‖ < ε / (2 * (b + 1)) :=
      hnorm_lim.eventually (Iio_mem_nhds hδ_pos)
    have hb_le_L : (b : EReal) ≤ L := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin, hev_J, hev_norm] with z hz hc₁z h1z_lt
      have hz1 : ‖z‖ < 1 := norm_lt_one_of_mem_polydisc hz
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      have hφ1 : ‖φ z‖ ≤ 1 := hφ.norm_le_one hz
      have hφ0 : 0 ≤ ‖φ z‖ := norm_nonneg (φ z)
      have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
      have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
      refine EReal.coe_le_coe_iff.mpr ((le_div_iff₀ h1z2_pos).mpr ?_)
      by_cases hcase : ‖φ z‖ < 1 - ε
      · have hnum_ge : ε ≤ 1 - ‖φ z‖ ^ 2 := by nlinarith
        have h1z2_le : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith
        have h1z2_lt : 1 - ‖z‖ ^ 2 < ε / (b + 1) := by
          have hb1 : b + 1 ≠ 0 := by linarith
          calc 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := h1z2_le
            _ < 2 * (ε / (2 * (b + 1))) := by linarith
            _ = ε / (b + 1) := by field_simp
        have hmul_lt : (b + 1) * (1 - ‖z‖ ^ 2) < ε := by
          rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h1z2_lt
        linarith
      · have hφ_ge : 1 - ε ≤ ‖φ z‖ := not_lt.mp hcase
        have hJ_mul : c₁ * (1 - ‖z‖) ≤ 1 - ‖φ z‖ := by
          rw [juliaQuotient_apply, lt_div_iff₀ h1z_pos] at hc₁z
          exact hc₁z.le
        have hnum_ge : (1 - ε / 2) * c₁ * (2 * (1 - ‖z‖)) ≤ 1 - ‖φ z‖ ^ 2 := by
          have h1 : (c₁ * (1 - ‖z‖)) * (2 - ε) ≤ (1 - ‖φ z‖) * (1 + ‖φ z‖) :=
            mul_le_mul hJ_mul (by linarith) (by linarith) (by positivity)
          linarith
        have hb_prod : b ≤ (1 - ε / 2) * c₁ := by
          linarith [hε_bound, mul_pos hε_pos hc₁_pos]
        have h1z2_le : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith
        have h2 : b * (1 - ‖z‖ ^ 2) ≤ ((1 - ε / 2) * c₁) * (2 * (1 - ‖z‖)) :=
          mul_le_mul hb_prod h1z2_le h1z2_pos.le (by nlinarith)
        exact h2.trans hnum_ge
    exact not_lt_of_ge hb_le_L hb_lo
  exact le_antisymm hL_le hL_ge

/-- **Theorem 4.7.** For any separable Agler model `m` of `φ`, any
realization `r` of `m`, and any `B`-point `τ ∈ ∂𝔻^d` of `φ`, there exists a unique vector `uτ ∈ M`
satisfying `(1 - D τ_P) uτ = γ` and `uτ ⊥ ker (1 - D τ_P)`. Moreover, `m.v (z • τ) → uτ` along
every 1D non-tangential approach set at `1 ∈ ∂𝔻`, `‖uτ‖^2 = juliaLiminf φ τ`, and `‖uτ‖^2` equals
the squared polydisc `liminf` of `(1 - ‖φ z‖^2) / (1 - ‖z‖^2)` as `z → τ` in `𝔻^d`. -/
theorem exists_unique_radial_limit_of_realization {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hB : IsBPoint φ τ) :
    ∃ uτ : M,
      (((1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P τ) uτ = r.γ ∧
        uτ ∈ (LinearMap.ker (((1 : M →L[ℂ] M) -
          r.D ∘L aglerTupleOp m.decomp.P τ).toLinearMap))ᗮ) ∧
      (∀ v : M,
        ((1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P τ) v = r.γ →
        v ∈ (LinearMap.ker (((1 : M →L[ℂ] M) -
          r.D ∘L aglerTupleOp m.decomp.P τ).toLinearMap))ᗮ →
        v = uτ) ∧
      (∀ S : Set ℂ, S ⊆ ball (0 : ℂ) 1 → (1 : ℂ) ∈ closure S →
        (∃ c > 0, ∀ z ∈ S, ‖z - 1‖ ≤ c * (1 - ‖z‖)) →
        Tendsto (fun z : ℂ ↦ m.v (z • τ)) (𝓝[S] 1) (𝓝 uτ)) ∧
      ((‖uτ‖ ^ 2 : ℝ) : EReal) = juliaLiminf φ τ ∧
      ‖uτ‖ ^ 2 = (juliaLiminf φ τ).toReal ∧
      Tendsto (fun t : ℝ ↦ (1 - ‖φ ((t : ℂ) • τ)‖ ^ 2) / (1 - t ^ 2)) (𝓝[<] 1)
        (𝓝 (‖uτ‖ ^ 2)) ∧
      ((‖uτ‖ ^ 2 : ℝ) : EReal) =
        Filter.liminf (fun z ↦ (((1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) : ℝ) : EReal))
          (𝓝[polydisc d] τ) ∧
      ‖uτ‖ ^ 2 =
        (Filter.liminf (fun z ↦ (((1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) : ℝ) : EReal))
          (𝓝[polydisc d] τ)).toReal := by
  have hτ : τ ∈ polydiscBoundary d := (isBPoint_iff.mp hB).2.1
  let T : M →L[ℂ] M := r.D ∘L aglerTupleOp m.decomp.P τ
  have hT : ‖T‖ ≤ 1 := norm_D_comp_aglerTupleOp_le_one r hτ
  have huniq : ∀ u v : M, ((1 : M →L[ℂ] M) - T) u = r.γ →
      u ∈ (LinearMap.ker (((1 : M →L[ℂ] M) - T).toLinearMap))ᗮ →
      ((1 : M →L[ℂ] M) - T) v = r.γ →
      v ∈ (LinearMap.ker (((1 : M →L[ℂ] M) - T).toLinearMap))ᗮ → u = v := by
    intro u v hu huo hv hvo
    have hker : u - v ∈ LinearMap.ker (((1 : M →L[ℂ] M) - T).toLinearMap) := by
      rw [LinearMap.mem_ker]
      change ((1 : M →L[ℂ] M) - T) (u - v) = 0
      rw [map_sub, hu, hv, sub_self]
    have horth : u - v ∈ (LinearMap.ker (((1 : M →L[ℂ] M) - T).toLinearMap))ᗮ :=
      Submodule.sub_mem _ huo hvo
    have hin : ⟪u - v, u - v⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp horth (u - v) hker
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hin)
  let z₀ : ℕ → Fin d → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) • τ
  have hz₀ : IsNTSeq z₀ τ := isNTSeq_radial hτ
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp <|
    (isBPointOfModel_iff.mp (isBPointOfModel_of_isBPoint m hB)).2 (Set.range z₀)
      hz₀.isNTApproach_range
  obtain ⟨uτ, σ₀, hσ₀, _, hweak₀⟩ :=
    exists_subseq_weaklyConvergent_of_bounded (u := fun n ↦ m.v (z₀ n))
      (fun n ↦ hB₀ _ ⟨z₀ n, ⟨n, rfl⟩, rfl⟩)
  have hnorm₀ : Tendsto (fun k ↦ m.v (z₀ (σ₀ k))) atTop (𝓝 uτ) :=
    tendsto_norm_of_weak_on_ntSeq m hB (isNTSeq_comp_strictMono hz₀ hσ₀) hweak₀
  have hlim_eq : ∀ {w : ℕ → Fin d → ℂ} {v : M}, (∀ n, w n ∈ polydisc d) →
      Tendsto w atTop (𝓝 τ) → Tendsto (fun n ↦ m.v (w n)) atTop (𝓝 v) →
      ((1 : M →L[ℂ] M) - T) v = r.γ := fun {w v} hw_pol hw_lim hv_lim ↦ by
    have hop : Tendsto (fun n ↦ (1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P (w n)) atTop
        (𝓝 ((1 : M →L[ℂ] M) - T)) :=
      ((continuous_one_sub_D_aglerTupleOp r).tendsto τ).comp hw_lim
    have happ : Tendsto (fun n ↦ ((1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P (w n))
        (m.v (w n))) atTop (𝓝 (((1 : M →L[ℂ] M) - T) v)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (show Tendsto (fun n ↦
              ‖((1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P (w n)) - ((1 : M →L[ℂ] M) - T)‖ *
                ‖m.v (w n)‖ +
              ‖(1 : M →L[ℂ] M) - T‖ * ‖m.v (w n) - v‖) atTop (𝓝 0) by
            simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hop).mul hv_lim.norm).add
              ((tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul ‖(1 : M →L[ℂ] M) - T‖))
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      set An := (1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P (w n)
      set A0 := (1 : M →L[ℂ] M) - T
      have hdecomp : An (m.v (w n)) - A0 v = (An - A0) (m.v (w n)) + A0 (m.v (w n) - v) := by
        rw [sub_apply An A0, map_sub]; abel
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (le_opNorm _ _) (le_opNorm _ _))
    have hconst : (fun n ↦ ((1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P (w n)) (m.v (w n))) =
        fun _ ↦ r.γ := by ext n; exact r.one_sub_apply_v (hw_pol n)
    exact tendsto_nhds_unique (hconst ▸ happ) tendsto_const_nhds
  have huτ_eq : ((1 : M →L[ℂ] M) - T) uτ = r.γ :=
    hlim_eq (fun k ↦ (isNTSeq_iff.mp hz₀).1 (σ₀ k))
      ((isNTSeq_iff.mp hz₀).2.1.comp hσ₀.tendsto_atTop) hnorm₀
  have hmem_orth : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 →
      m.v (z • τ) ∈ (LinearMap.ker (((1 : M →L[ℂ] M) - T).toLinearMap))ᗮ := fun z hz ↦ by
    have hz_pol : z • τ ∈ polydisc d := mem_polydisc.mpr fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_polydiscBoundary.mp hτ).1 j)).trans_lt
        (mem_ball_zero_iff.mp hz)
    let A : M →L[ℂ] M := (1 : M →L[ℂ] M) - r.D ∘L aglerTupleOp m.decomp.P (z • τ)
    have hA_eq : A = (1 : M →L[ℂ] M) - z • T := by
      dsimp [A, T]; rw [aglerTupleOp_smul, ContinuousLinearMap.comp_smul]
    have hU : IsUnit A := r.isUnit_one_sub hz_pol
    let B : M →L[ℂ] M := Ring.inverse A
    have hAB : A * B = 1 := Ring.mul_inverse_cancel A hU
    have hBA : B * A = 1 := Ring.inverse_mul_cancel A hU
    have hcommA : A * ((1 : M →L[ℂ] M) - T) = ((1 : M →L[ℂ] M) - T) * A := by
      rw [hA_eq]; ext v
      simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply,
        map_sub, map_smul]; module
    have hcommB : B * ((1 : M →L[ℂ] M) - T) = ((1 : M →L[ℂ] M) - T) * B := by
      calc B * ((1 : M →L[ℂ] M) - T) = B * ((1 : M →L[ℂ] M) - T) * (A * B) := by rw [hAB, mul_one]
        _ = B * (((1 : M →L[ℂ] M) - T) * A) * B := by simp only [mul_assoc]
        _ = B * (A * ((1 : M →L[ℂ] M) - T)) * B := by rw [hcommA]
        _ = (B * A) * ((1 : M →L[ℂ] M) - T) * B := by simp only [mul_assoc]
        _ = ((1 : M →L[ℂ] M) - T) * B := by rw [hBA, one_mul]
    have hv_eq : m.v (z • τ) = ((1 : M →L[ℂ] M) - T) (B uτ) := by
      calc m.v (z • τ) = (B * A) (m.v (z • τ)) := by rw [hBA]; rfl
        _ = B (A (m.v (z • τ))) := rfl
        _ = B r.γ := by rw [r.one_sub_apply_v hz_pol]
        _ = B (((1 : M →L[ℂ] M) - T) uτ) := by rw [huτ_eq]
        _ = (B * ((1 : M →L[ℂ] M) - T)) uτ := rfl
        _ = (((1 : M →L[ℂ] M) - T) * B) uτ := by rw [hcommB]
        _ = ((1 : M →L[ℂ] M) - T) (B uτ) := rfl
    exact range_one_sub_le_ker_orthogonal hT ⟨B uτ, hv_eq.symm⟩
  have huτ_orth : uτ ∈ (LinearMap.ker (((1 : M →L[ℂ] M) - T).toLinearMap))ᗮ := by
    refine (Submodule.isClosed_orthogonal _).mem_of_tendsto hnorm₀ (Eventually.of_forall fun k ↦ ?_)
    refine hmem_orth ((1 - 1 / ((σ₀ k : ℝ) + 2) : ℝ) : ℂ) ?_
    rw [mem_ball_zero_iff, Complex.norm_real]
    have hpos : (0 : ℝ) < (σ₀ k : ℝ) + 2 := by positivity
    have hle : 1 / ((σ₀ k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (σ₀ k)])
    rw [Real.norm_of_nonneg (by linarith)]; linarith [one_div_pos.mpr hpos]
  have hnt1d : ∀ S : Set ℂ, S ⊆ ball (0 : ℂ) 1 → (1 : ℂ) ∈ closure S →
      (∃ c > 0, ∀ z ∈ S, ‖z - 1‖ ≤ c * (1 - ‖z‖)) →
      Tendsto (fun z : ℂ ↦ m.v (z • τ)) (𝓝[S] 1) (𝓝 uτ) := by
    intro S hSsub _ ⟨c, hc, hSbd⟩
    by_contra hnt
    rw [Filter.tendsto_def] at hnt; push Not at hnt
    obtain ⟨U, hU, hnot⟩ := hnt
    obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
    have hpick : ∀ n : ℕ, ∃ w ∈ S, dist w 1 < 1 / ((n : ℝ) + 1) ∧ m.v (w • τ) ∉ U := fun n ↦ by
      by_contra hnone; push Not at hnone
      exact hnot <| Filter.mem_of_superset
        (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 1 (by positivity : (0 : ℝ) < 1 / (n + 1))))
          self_mem_nhdsWithin) fun w ⟨hb, hwS⟩ ↦ hnone w hwS (mem_ball.mp hb)
    choose w hwS hwdist hwU using hpick
    have hw_lim : Tendsto w atTop (𝓝 1) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn ↦ (hwdist n).trans <| (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN⟩
    have hnt_seq : IsNTSeq (fun n ↦ w n • τ) τ :=
      isNTSeq_smul_of_ball hτ (fun n ↦ hSsub (hwS n)) hw_lim hc (fun n ↦ hSbd (w n) (hwS n))
    obtain ⟨Bw, hBw⟩ := isBounded_iff_forall_norm_le.mp <|
      (isBPointOfModel_iff.mp (isBPointOfModel_of_isBPoint m hB)).2
        (Set.range fun n ↦ w n • τ) hnt_seq.isNTApproach_range
    obtain ⟨v, σ, hσ, _, hweak_w⟩ :=
      exists_subseq_weaklyConvergent_of_bounded (u := fun n ↦ m.v (w n • τ))
        (fun n ↦ hBw _ ⟨w n • τ, ⟨n, rfl⟩, rfl⟩)
    have hv_lim : Tendsto (fun k ↦ m.v (w (σ k) • τ)) atTop (𝓝 v) :=
      tendsto_norm_of_weak_on_ntSeq m hB (isNTSeq_comp_strictMono hnt_seq hσ) hweak_w
    have hv_eq : ((1 : M →L[ℂ] M) - T) v = r.γ :=
      hlim_eq (fun k ↦ (isNTSeq_iff.mp hnt_seq).1 (σ k))
        ((isNTSeq_iff.mp hnt_seq).2.1.comp hσ.tendsto_atTop) hv_lim
    have hv_orth : v ∈ (LinearMap.ker (((1 : M →L[ℂ] M) - T).toLinearMap))ᗮ :=
      (Submodule.isClosed_orthogonal _).mem_of_tendsto hv_lim
        (Eventually.of_forall fun k ↦ hmem_orth (w (σ k)) (hSsub (hwS (σ k))))
    have hv_uτ : v = uτ := huniq v uτ hv_eq hv_orth huτ_eq huτ_orth
    subst hv_uτ
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hv_lim ε hε
    exact hwU (σ K) (hballU (hK K le_rfl))
  have hrad_v : Tendsto (fun t : ℝ ↦ m.v ((t : ℂ) • τ)) (𝓝[<] 1) (𝓝 uτ) := by
    let Sr : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Set.Ioo (0 : ℝ) 1
    have hSr_sub : Sr ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
    have hSr_lim : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[Sr] 1) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
          by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; exact ⟨t, ht, rfl⟩⟩
    have hSr_cl : (1 : ℂ) ∈ closure Sr := mem_closure_of_tendsto
      (hSr_lim.mono_right nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; exact ⟨t, ht, rfl⟩)
    have hSr_nt : ∃ c > 0, ∀ z ∈ Sr, ‖z - 1‖ ≤ c * (1 - ‖z‖) :=
      ⟨1, one_pos, by
        rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rw [one_mul, show (t : ℂ) - 1 = -((1 - t : ℝ) : ℂ) by push_cast; ring, norm_neg,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg ht0.le]⟩
    exact (hnt1d Sr hSr_sub hSr_cl hSr_nt).comp hSr_lim
  obtain ⟨α, _, _, hα, _, _, _⟩ :=
    (isCarapoint_iff_isBPoint.mpr hB).exists_seq_tendsto_juliaLiminf
  have hφ : IsSchurAgler.{0} φ := m.isSchurAgler
  have hrad_J : Tendsto (fun t : ℝ ↦ (1 - ‖φ ((t : ℂ) • τ)‖) / (1 - t)) (𝓝[<] 1) (𝓝 α) :=
    tendsto_radial_quotient_eq_juliaLiminf hφ hB hα
  have hrad_φ : Tendsto (fun t : ℝ ↦ ‖φ ((t : ℂ) • τ)‖) (𝓝[<] 1) (𝓝 1) := by
    have h1 := tendsto_norm_phi_one_on_ntApproach hφ hB (isNTApproach_radial hτ)
    refine h1.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).smul_const τ
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; exact ⟨t, ht, rfl⟩
  have hrad_sq : Tendsto (fun t : ℝ ↦ (1 - ‖φ ((t : ℂ) • τ)‖ ^ 2) / (1 - t ^ 2)) (𝓝[<] 1)
      (𝓝 α) := by
    have hratio : Tendsto (fun t : ℝ ↦ (1 + ‖φ ((t : ℂ) • τ)‖) / (1 + t)) (𝓝[<] 1) (𝓝 1) := by
      have hden : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[<] (1 : ℝ)) (𝓝 (1 + 1)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hnum : Tendsto (fun t : ℝ ↦ 1 + ‖φ ((t : ℂ) • τ)‖) (𝓝[<] (1 : ℝ)) (𝓝 (1 + 1)) :=
        tendsto_const_nhds.add hrad_φ
      simpa [Pi.div_def] using hnum.div hden (by norm_num : (1 : ℝ) + 1 ≠ 0)
    refine (by simpa using hrad_J.mul hratio : Tendsto (fun t : ℝ ↦
        (1 - ‖φ ((t : ℂ) • τ)‖) / (1 - t) * ((1 + ‖φ ((t : ℂ) • τ)‖) / (1 + t)))
        (𝓝[<] 1) (𝓝 α)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    have h1t : 1 - t ≠ 0 := by linarith
    have h1tp : 1 + t ≠ 0 := by linarith
    have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hfac]; field_simp [h1t, h1tp]; ring
  have hnorm_le_α : ‖uτ‖ ^ 2 ≤ α := by
    refine le_of_tendsto_of_tendsto (hrad_v.norm.pow 2) hrad_sq ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    have hw_pol : (t : ℂ) • τ ∈ polydisc d :=
      smul_mem_polydisc_of_mem_polydiscBoundary hτ ht0.le ht1
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    rw [le_div_iff₀ h1t2, mul_comm, model_diag_identity m hw_pol,
      m.decomp.norm_sq_eq_sum (m.v ((t : ℂ) • τ)), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hj : ‖((t : ℂ) • τ) j‖ ≤ t := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]
      exact mul_le_of_le_one_right ht0.le ((mem_polydiscBoundary.mp hτ).1 j)
    nlinarith [norm_nonneg (((t : ℂ) • τ) j)]
  have hα_le_norm : α ≤ ‖uτ‖ ^ 2 := by
    obtain ⟨C₀, hC₀⟩ := bdd_juliaQuotient_of_isBPoint_ntApproach hφ hB hz₀.isNTApproach_range
    have huτ_cl : uτ ∈ modelClusterSet m τ :=
      mem_modelClusterSet.mpr ⟨z₀ ∘ σ₀, C₀, fun k ↦ (isNTSeq_iff.mp hz₀).1 (σ₀ k),
        (isNTSeq_iff.mp hz₀).2.1.comp hσ₀.tendsto_atTop, fun k ↦ hC₀ _ ⟨σ₀ k, rfl⟩, hweak₀⟩
    obtain ⟨ω, ⟨hω1, hmod⟩, _⟩ := exists_unique_unimodular_modelClusterSet_eq m hB
    have hinner_lim :
        Tendsto (fun t : ℝ ↦ ‖⟪uτ, m.v ((t : ℂ) • τ)⟫_ℂ‖) (𝓝[<] 1) (𝓝 (‖uτ‖ ^ 2)) := by
      have h1 := ((tendsto_const_nhds (x := uτ)).inner (𝕜 := ℂ) hrad_v).norm
      have hval : ‖⟪uτ, uτ⟫_ℂ‖ = ‖uτ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      rwa [hval] at h1
    refine le_of_tendsto_of_tendsto hrad_J hinner_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    have hw_pol : (t : ℂ) • τ ∈ polydisc d :=
      smul_mem_polydisc_of_mem_polydiscBoundary hτ ht0.le ht1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hid : 1 - star ω * φ ((t : ℂ) • τ) = ((1 - t : ℝ) : ℂ) * ⟪uτ, m.v ((t : ℂ) • τ)⟫_ℂ := by
      rw [hmod uτ huτ_cl _ hw_pol]
      have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
          (1 - star (τ j) * ((t : ℂ) • τ) j) *
            ⟪m.decomp.P j uτ, m.decomp.P j (m.v ((t : ℂ) • τ))⟫_ℂ =
          ((1 - t : ℝ) : ℂ) * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
            ⟪m.decomp.P j uτ, m.decomp.P j (m.v ((t : ℂ) • τ))⟫_ℂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hτj : ‖τ j‖ = 1 := (Finset.mem_filter.mp hj).2
        have hfac : 1 - star (τ j) * ((t : ℂ) • τ) j = ((1 - t : ℝ) : ℂ) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [mul_left_comm, star_mul_self_eq_one hτj, mul_one]; push_cast; rfl
        rw [hfac]
      rw [hsub]; congr 1
      have hfull : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ‖τ j‖ = 1),
          ⟪m.decomp.P j uτ, m.decomp.P j (m.v ((t : ℂ) • τ))⟫_ℂ =
          ∑ j : Fin d, ⟪m.decomp.P j uτ, m.decomp.P j (m.v ((t : ℂ) • τ))⟫_ℂ := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
        have hlt : ‖τ j‖ < 1 :=
          ((mem_polydiscBoundary.mp hτ).1 j).lt_of_ne (by simpa [Finset.mem_filter] using hnot)
        rw [proj_eq_zero_of_mem_modelClusterSet m hτ huτ_cl hlt, inner_zero_left]
      rw [hfull]
      simp_rw [inner_proj_proj_right]
      rw [← sum_inner, ← sum_apply, m.decomp.sum_eq_one, one_apply_eq_self]
    rw [div_le_iff₀ h1t]
    have htri : 1 - ‖φ ((t : ℂ) • τ)‖ ≤ ‖1 - star ω * φ ((t : ℂ) • τ)‖ := by
      rw [norm_one_sub_star_mul_eq hω1, norm_sub_rev]
      have h := norm_sub_norm_le ω (φ ((t : ℂ) • τ)); rwa [hω1] at h
    rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t.le] at htri
    linarith
  have hnorm_eq : ‖uτ‖ ^ 2 = α := le_antisymm hnorm_le_α hα_le_norm
  have hliminf_sq := liminf_sq_quotient_eq_juliaLiminf m.isSchurOn hτ hα hrad_sq
  refine ⟨uτ, ⟨huτ_eq, huτ_orth⟩, fun v hv hvo ↦ huniq v uτ hv hvo huτ_eq huτ_orth, hnt1d,
    by rw [hnorm_eq, hα], by rw [hnorm_eq, hα, EReal.toReal_coe], hnorm_eq ▸ hrad_sq,
    by rw [hnorm_eq, hliminf_sq], by rw [hnorm_eq, hliminf_sq, EReal.toReal_coe]⟩

end Theorem47

/-! ### Proposition 4.8: Range Characterization of `B`-Points -/

section Proposition48
variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {M : Type v}
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

private lemma bdd_radial_model_of_mem_range (m : PolydiscAglerDecomp φ M)
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d)
    (hrange : r.γ ∈ LinearMap.range (((1 : M →L[ℂ] M) -
      r.D ∘L aglerTupleOp m.decomp.P τ).toLinearMap)) :
    let z : ℕ → Fin d → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) • τ
    Bornology.IsBounded (Set.range (m.v ∘ z)) := by
  intro z
  obtain ⟨x, hx⟩ := hrange
  have hz : IsNTSeq z τ := isNTSeq_radial hτ
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * ‖x‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hwn : z n ∈ polydisc d := (isNTSeq_iff.mp hz).1 n
  have h1w : 0 < 1 - ‖z n‖ := sub_pos.mpr (norm_lt_one_of_mem_polydisc hwn)
  let A : M →L[ℂ] M := r.D ∘L aglerTupleOp m.decomp.P (z n)
  let B : M →L[ℂ] M := Ring.inverse ((1 : M →L[ℂ] M) - A)
  have hA_le : ‖A‖ ≤ ‖z n‖ :=
    (opNorm_comp_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) r.norm_D_le_one).trans
        (m.decomp.norm_aglerTupleOp_le_norm (z n))
  have hBA : B * ((1 : M →L[ℂ] M) - A) = 1 := Ring.inverse_mul_cancel _ (r.isUnit_one_sub hwn)
  have hAB : ((1 : M →L[ℂ] M) - A) * B = 1 := Ring.mul_inverse_cancel _ (r.isUnit_one_sub hwn)
  have hB_le : ∀ y : M, ‖B y‖ ≤ ‖y‖ / (1 - ‖z n‖) := fun y ↦ by
    have hid : B y = y + A (B y) := by
      have h := congrArg (· y) hAB
      change B y - A (B y) = y at h
      exact eq_add_of_sub_eq h
    have htri : ‖B y‖ ≤ ‖y‖ + ‖z n‖ * ‖B y‖ := by
      calc ‖B y‖ = ‖y + A (B y)‖ := congrArg norm hid
        _ ≤ ‖y‖ + ‖A (B y)‖ := norm_add_le _ _
        _ ≤ ‖y‖ + ‖A‖ * ‖B y‖ := add_le_add_right (le_opNorm A (B y)) _
        _ ≤ ‖y‖ + ‖z n‖ * ‖B y‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)) _
    rw [le_div_iff₀ h1w]; linarith
  have hdiff_op : aglerTupleOp m.decomp.P (z n - τ) =
      aglerTupleOp m.decomp.P (z n) - aglerTupleOp m.decomp.P τ := by
    ext u; simp [aglerTupleOp_apply, sub_smul, Finset.sum_sub_distrib]
  have hsplit : ((1 : M →L[ℂ] M) - A) (m.v (z n)) =
      ((1 : M →L[ℂ] M) - A) x + (r.D ∘L aglerTupleOp m.decomp.P (z n - τ)) x := by
    rw [r.one_sub_apply_v hwn, ← hx, hdiff_op]
    simp only [A, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hv_eq : m.v (z n) = x + B ((r.D ∘L aglerTupleOp m.decomp.P (z n - τ)) x) := by
    have h := congrArg B hsplit
    rw [map_add] at h
    have h1 : B (((1 : M →L[ℂ] M) - A) (m.v (z n))) = m.v (z n) := congrArg (· (m.v (z n))) hBA
    have h2 : B (((1 : M →L[ℂ] M) - A) x) = x := congrArg (· x) hBA
    rwa [h1, h2] at h
  have hrad_dist : ‖z n - τ‖ = 1 - ‖z n‖ := by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hr0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
    have hτ1 : ‖τ‖ = 1 := norm_eq_one_of_mem_polydiscBoundary hτ
    have hzn : ‖z n‖ = 1 - 1 / ((n : ℝ) + 2) := by
      dsimp [z]; rw [norm_smul, Real.norm_of_nonneg hr0, hτ1, mul_one]
    have hzd : ‖z n - τ‖ = 1 / ((n : ℝ) + 2) := by
      dsimp [z]
      rw [show (1 - 1 / ((n : ℝ) + 2)) • τ - τ = -(1 / ((n : ℝ) + 2)) • τ by module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hτ1, mul_one]
    linarith
  have hnorm_dx : ‖(r.D ∘L aglerTupleOp m.decomp.P (z n - τ)) x‖ ≤ (1 - ‖z n‖) * ‖x‖ := by
    have hop : ‖r.D ∘L aglerTupleOp m.decomp.P (z n - τ)‖ ≤ 1 - ‖z n‖ :=
      (opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) r.norm_D_le_one).trans <|
          (m.decomp.norm_aglerTupleOp_le_norm (z n - τ)).trans_eq hrad_dist
    exact (le_opNorm _ x).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg x))
  calc ‖m.v (z n)‖
      = ‖x + B ((r.D ∘L aglerTupleOp m.decomp.P (z n - τ)) x)‖ := congrArg norm hv_eq
    _ ≤ ‖x‖ + ‖B ((r.D ∘L aglerTupleOp m.decomp.P (z n - τ)) x)‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ‖(r.D ∘L aglerTupleOp m.decomp.P (z n - τ)) x‖ / (1 - ‖z n‖) :=
        add_le_add_right (hB_le _) _
    _ ≤ ‖x‖ + ((1 - ‖z n‖) * ‖x‖) / (1 - ‖z n‖) :=
        add_le_add_right (div_le_div_of_nonneg_right hnorm_dx h1w.le) _
    _ = 2 * ‖x‖ := by rw [mul_div_cancel_left₀ _ h1w.ne']; ring

/-- **Proposition 4.8(i).** For any separable Agler model `m` of `φ`,
any realization `r` of `m`, and `τ ∈ ∂𝔻^d` (in particular `τ ∈ ∂𝔻^d \ 𝕋^d`), `τ` is a `B`-point
for `φ` if and only if `r.γ ∈ range (1 - D τ_P)` and `‖φ‖` has non-tangential limit `1` at `τ`. -/
theorem isBPoint_iff_mem_range_and_ntLimit_nonTorus [SeparableSpace M]
    (m : PolydiscAglerDecomp φ M) (r : PolydiscRealization m) {τ : Fin d → ℂ}
    (hτ : τ ∈ polydiscBoundary d) :
    IsBPoint φ τ ↔
      r.γ ∈ LinearMap.range (((1 : M →L[ℂ] M) -
        r.D ∘L aglerTupleOp m.decomp.P τ).toLinearMap) ∧
        HasNTLimit (fun w ↦ ‖φ w‖) τ 1 := by
  constructor
  · intro hB
    obtain ⟨uτ, ⟨huτ, _⟩, _⟩ := exists_unique_radial_limit_of_realization m r hB
    exact ⟨⟨uτ, huτ⟩, hasNTLimit_iff.mpr fun S hS ↦
      tendsto_norm_phi_one_on_ntApproach m.isSchurAgler.{0} hB hS⟩
  · rintro ⟨hrange, hnt⟩
    have hz : IsNTSeq (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) • τ) τ := isNTSeq_radial hτ
    have h2 : ∃ z : ℕ → Fin d → ℂ, IsNTSeq z τ ∧ Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) ∧
        Bornology.IsBounded (Set.range (m.v ∘ z)) :=
      ⟨_, hz, hnt.tendsto_of_isNTSeq hz, bdd_radial_model_of_mem_range m r hτ hrange⟩
    exact ((coro_model_bpoint_tfae_nonTorus m hτ).out 2 1 (by rfl) (by rfl)).mp h2

/-- **Proposition 4.8(ii).** For any separable Agler model `m` of `φ`,
any realization `r` of `m`, and `τ ∈ ∂𝔻^d ∩ 𝕋^d`, `τ` is a `B`-point for `φ` if and only if
`r.γ ∈ range (1 - D τ_P)`. -/
theorem isBPoint_iff_mem_range_torus [SeparableSpace M] (m : PolydiscAglerDecomp φ M)
    (r : PolydiscRealization m) {τ : Fin d → ℂ} (hτ : τ ∈ polydiscBoundary d)
    (hτT : τ ∈ distinguishedTorus d) :
    IsBPoint φ τ ↔
      r.γ ∈ LinearMap.range (((1 : M →L[ℂ] M) -
        r.D ∘L aglerTupleOp m.decomp.P τ).toLinearMap) := by
  constructor
  · intro hB
    obtain ⟨uτ, ⟨huτ, _⟩, _⟩ := exists_unique_radial_limit_of_realization m r hB
    exact ⟨uτ, huτ⟩
  · intro hrange
    have h2 : ∃ z : ℕ → Fin d → ℂ, IsNTSeq z τ ∧ Bornology.IsBounded (Set.range (m.v ∘ z)) :=
      ⟨_, isNTSeq_radial hτ, bdd_radial_model_of_mem_range m r hτ hrange⟩
    exact ((coro_model_bpoint_tfae_torus m hτ hτT).out 2 1 (by rfl) (by rfl)).mp h2

end Proposition48

end Papers.arxiv_2508_13742
