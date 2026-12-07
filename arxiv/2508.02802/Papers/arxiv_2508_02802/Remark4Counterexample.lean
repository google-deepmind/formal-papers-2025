module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Rescaling of
   unconditional Schauder frames in Hilbert spaces and completely bounded maps",
   arXiv:2508.02802v1, https://arxiv.org/abs/2508.02802. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarModelTheory.LpProduct
public import PaperLib.Analysis.OperatorSpace.CStarAlgebra
public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2508_02802.InfiniteDimRepair
public import Papers.arxiv_2508_02802.RemarksAndClifford
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Remark 4 Counterexample and Infinite-Dimensional Complete Boundedness Witnesses

Formalization of the counterexample to the unrestricted $\ell^\infty$ statement in Section 2.6
Remark 4 and the Abstract of Anton Tselishchev, *Rescaling of unconditional Schauder frames in
Hilbert spaces and completely bounded maps* (`arXiv:2508.02802v1`), together with non-degenerate
infinite-dimensional witnesses for the sharp repairs `thm_main_cb_linfty_weak_series` and
`thm_main_cb_c0` on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

- `Papers.arxiv_2508_02802.remark4_counterexample_l2`: explicit bounded linear map
  $\Phi : \ell^\infty(\mathbb{N}, \mathbb{C}) \to B(\ell^2(\mathbb{N}, \mathbb{C}))$ with
  $\mathrm{rank}\,\Phi(e_k) = 1$ for every $k \in \mathbb{N}$ that is not completely bounded.
- `Papers.arxiv_2508_02802.remark4_counterexample`,
  `Papers.arxiv_2508_02802.abstract_counterexample`,
  `Papers.arxiv_2508_02802.remark4_no_cb_bound`: refutations of the unrestricted $\ell^\infty$
  complete boundedness claim (both with and without the separability and infinite-dimensionality
  hypotheses) and of any universal $\|\Phi\|_{\mathrm{cb}} \le K \|\Phi\|$ bound on separable
  infinite-dimensional complex Hilbert spaces.
- `Papers.arxiv_2508_02802.remark4_standing_hyps_witness`: non-vacuity witness for all standing
  hypotheses of Section 2.6, Remark 4 on $\ell^2(\mathbb{N}, \mathbb{C})$.
- `Papers.arxiv_2508_02802.thm_main_cb_linfty_weak_series_witness`,
  `Papers.arxiv_2508_02802.thm_main_cb_c0_witness`: non-degenerate infinite-dimensional
  witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$.
- `Papers.arxiv_2508_02802.lem_stinespring_witness`,
  `Papers.arxiv_2508_02802.thm_main_2_witness`,
  `Papers.arxiv_2508_02802.thm_main_1_witness`,
  `Papers.arxiv_2508_02802.thm_main_2_zero_counterexample`,
  `Papers.arxiv_2508_02802.thm_main_cb_rank_le_witness`: non-degenerate intended-domain
  witnesses for `lem_stinespring`, `thm_main_2`, `thm_main_1`, and `thm_main_cb_rank_le`, plus a
  $C = 0$ boundary tightness counterexample for `thm_main_2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_02802

open Filter Finset Topology
open scoped BigOperators CStarAlgebra ComplexConjugate ENNReal InnerProductSpace Matrix
  NNReal ZeroAtInfty

private lemma nat_pair_injective {a₁ b₁ a₂ b₂ : ℕ} (h : Nat.pair a₁ b₁ = Nat.pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h' := congrArg Nat.unpair h
  rw [Nat.unpair_pair, Nat.unpair_pair] at h'
  exact Prod.ext_iff.mp h'

section HilbertPrelim

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma not_finiteDimensional_seqHilbert : ¬ FiniteDimensional ℂ SeqHilbert := by
  intro hfin
  let d := Module.finrank ℂ SeqHilbert
  let v : Fin (d + 1) → SeqHilbert := fun k ↦ lp.single 2 k.1 (1 : ℂ)
  have horth : Orthonormal ℂ v := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    dsimp [v]
    rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  have hcard := horth.linearIndependent.fintype_card_le_finrank
  simp [d] at hcard

end HilbertPrelim

section DiagonalPart

private def diagBasis (m : ℕ) : SeqHilbert :=
  lp.single 2 (Nat.pair 0 m) (1 : ℂ)

private lemma diagBasis_inner (m : ℕ) (u : SeqHilbert) :
    ⟪diagBasis m, u⟫_ℂ = u (Nat.pair 0 m) := by
  dsimp [diagBasis]
  rw [lp.inner_single_left]
  simp

private lemma norm_diagBasis (m : ℕ) : ‖diagBasis m‖ = 1 := by
  dsimp [diagBasis]
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private lemma diagBasis_inner_self (m : ℕ) : ⟪diagBasis m, diagBasis m⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_diagBasis]
  norm_num

private lemma diagBasis_orthonormal : Orthonormal ℂ diagBasis := by
  refine orthonormal_iff_ite.mpr fun m₁ m₂ ↦ ?_
  rw [diagBasis_inner]
  dsimp [diagBasis]
  by_cases h : m₁ = m₂
  · subst h; simp
  · have hne : Nat.pair 0 m₁ ≠ Nat.pair 0 m₂ := fun heq ↦ h (nat_pair_injective heq).2
    simp [h, hne]

private def rankOneDiag (m : ℕ) : SeqHilbert →L[ℂ] SeqHilbert :=
  ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℂ SeqHilbert (diagBasis m)) (diagBasis m)

private lemma rankOneDiag_apply (m : ℕ) (u : SeqHilbert) :
    rankOneDiag m u = ⟪diagBasis m, u⟫_ℂ • diagBasis m := by
  simp [rankOneDiag, ContinuousLinearMap.smulRight_apply]

private lemma norm_rankOneDiag_le (m : ℕ) : ‖rankOneDiag m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, rankOneDiag_apply, norm_smul, norm_diagBasis, mul_one]
  calc ‖⟪diagBasis m, u⟫_ℂ‖ ≤ ‖diagBasis m‖ * ‖u‖ := norm_inner_le_norm _ _
    _ = ‖u‖ := by rw [norm_diagBasis, one_mul]

private lemma diagMap_summable (a : LInftySeq) :
    Summable (fun m : ℕ ↦ ((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left ‖a‖)
    fun m ↦ ?_
  rw [norm_smul, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
  calc (2 : ℝ)⁻¹ ^ m * ‖a m‖ * ‖rankOneDiag m‖
      ≤ (2 : ℝ)⁻¹ ^ m * ‖a‖ * 1 := by
        gcongr
        · exact CStarAlgebra.CStarLpProduct.norm_apply_le a m
        · exact norm_rankOneDiag_le m
    _ = ‖a‖ * (2 : ℝ)⁻¹ ^ m := by ring

private def diagMapFun (a : LInftySeq) : SeqHilbert →L[ℂ] SeqHilbert :=
  ∑' m : ℕ, ((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m

private lemma bessel_diagBasis (s : Finset ℕ) (u : SeqHilbert) :
    ∑ m ∈ s, ‖⟪diagBasis m, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h1 : 0 ≤ ‖u - ∑ m ∈ s, ⟪diagBasis m, u⟫_ℂ • diagBasis m‖ ^ 2 := sq_nonneg _
  have h2 : ‖u - ∑ m ∈ s, ⟪diagBasis m, u⟫_ℂ • diagBasis m‖ ^ 2 =
      ‖u‖ ^ 2 - ∑ m ∈ s, ‖⟪diagBasis m, u⟫_ℂ‖ ^ 2 := by
    have hK : ∀ x : SeqHilbert, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x ↦ by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, Complex.ofReal_sum, hK, hK]
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have horth_sum : ∀ m ∈ s,
        ⟪∑ k ∈ s, ⟪diagBasis k, u⟫_ℂ • diagBasis k, ⟪diagBasis m, u⟫_ℂ • diagBasis m⟫_ℂ =
          ((‖⟪diagBasis m, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      rw [sum_inner]
      rw [Finset.sum_eq_single m
        (fun k _ hkm ↦ by
          rw [inner_smul_left, inner_smul_right, diagBasis_orthonormal.inner_eq_zero hkm]
          simp)
        (fun hm' ↦ absurd hm hm')]
      rw [inner_smul_left, inner_smul_right, diagBasis_inner_self m, mul_one,
        starRingEnd_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hcross : ⟪u, ∑ m ∈ s, ⟪diagBasis m, u⟫_ℂ • diagBasis m⟫_ℂ =
        ∑ m ∈ s, ((‖⟪diagBasis m, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_smul_right, ← inner_conj_symm u (diagBasis m), Complex.mul_conj',
        Complex.ofReal_pow]
    have hcross' : ⟪∑ m ∈ s, ⟪diagBasis m, u⟫_ℂ • diagBasis m, u⟫_ℂ =
        ∑ m ∈ s, ((‖⟪diagBasis m, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_pow]
    have hdiag_sum : ⟪∑ k ∈ s, ⟪diagBasis k, u⟫_ℂ • diagBasis k,
          ∑ m ∈ s, ⟪diagBasis m, u⟫_ℂ • diagBasis m⟫_ℂ =
        ∑ m ∈ s, ((‖⟪diagBasis m, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun m hm ↦ horth_sum m hm
    rw [hcross, hcross', hdiag_sum]
    ring
  linarith

private lemma norm_diagMapFun_apply_le (a : LInftySeq) (u : SeqHilbert) :
    ‖diagMapFun a u‖ ≤ ‖a‖ * ‖u‖ := by
  have hhas : HasSum (fun m : ℕ ↦ (((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m) u) (diagMapFun a u) :=
    (ContinuousLinearMap.apply ℂ SeqHilbert u).hasSum (diagMap_summable a).hasSum
  have htend : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N,
      (((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m) u‖) atTop (𝓝 ‖diagMapFun a u‖) :=
    hhas.tendsto_sum_nat.norm
  refine le_of_tendsto' htend fun N ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg u))).mp ?_
  have hsum_eq : ∑ m ∈ Finset.range N, (((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m) u =
      ∑ m ∈ Finset.range N, ((2 : ℂ)⁻¹ ^ m * a m * ⟪diagBasis m, u⟫_ℂ) • diagBasis m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [rankOneDiag_apply, mul_smul]
  rw [hsum_eq]
  have hnorm_sq : ‖∑ m ∈ Finset.range N,
      ((2 : ℂ)⁻¹ ^ m * a m * ⟪diagBasis m, u⟫_ℂ) • diagBasis m‖ ^ 2 =
      ∑ m ∈ Finset.range N, ‖(2 : ℂ)⁻¹ ^ m * a m * ⟪diagBasis m, u⟫_ℂ‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hK : ∀ x : SeqHilbert, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x ↦ by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    rw [hK, Complex.ofReal_sum, sum_inner]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [inner_sum, Finset.sum_eq_single m
      (fun k _ hkm ↦ by
        rw [inner_smul_left, inner_smul_right, diagBasis_orthonormal.inner_eq_zero hkm.symm]
        simp)
      (fun hm' ↦ absurd hm hm')]
    rw [inner_smul_left, inner_smul_right, diagBasis_inner_self m, mul_one,
      starRingEnd_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hnorm_sq, mul_pow]
  calc ∑ m ∈ Finset.range N, ‖(2 : ℂ)⁻¹ ^ m * a m * ⟪diagBasis m, u⟫_ℂ‖ ^ 2
      ≤ ∑ m ∈ Finset.range N, (‖a‖ * ‖⟪diagBasis m, u⟫_ℂ‖) ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hpow_le : ‖(2 : ℂ)⁻¹ ^ m‖ ≤ 1 := by
          rw [norm_pow, norm_inv, Complex.norm_ofNat]
          exact pow_le_one₀ (by positivity) (by norm_num)
        have hle : ‖(2 : ℂ)⁻¹ ^ m * a m * ⟪diagBasis m, u⟫_ℂ‖ ≤
            ‖a‖ * ‖⟪diagBasis m, u⟫_ℂ‖ := by
          rw [norm_mul, norm_mul]
          calc ‖(2 : ℂ)⁻¹ ^ m‖ * ‖a m‖ * ‖⟪diagBasis m, u⟫_ℂ‖
              ≤ 1 * ‖a‖ * ‖⟪diagBasis m, u⟫_ℂ‖ := by
                gcongr
                exact CStarAlgebra.CStarLpProduct.norm_apply_le a m
            _ = ‖a‖ * ‖⟪diagBasis m, u⟫_ℂ‖ := by rw [one_mul]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg _))).mpr hle
    _ = ‖a‖ ^ 2 * ∑ m ∈ Finset.range N, ‖⟪diagBasis m, u⟫_ℂ‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ ≤ ‖a‖ ^ 2 * ‖u‖ ^ 2 := by
        gcongr
        exact bessel_diagBasis (Finset.range N) u

private def diagMapCLM : LInftySeq →L[ℂ] (SeqHilbert →L[ℂ] SeqHilbert) :=
  LinearMap.mkContinuous
    { toFun := diagMapFun
      map_add' := fun a b ↦ by
        change ∑' m : ℕ, ((2 : ℂ)⁻¹ ^ m * (a + b) m) • rankOneDiag m =
          (∑' m : ℕ, ((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m) +
            (∑' m : ℕ, ((2 : ℂ)⁻¹ ^ m * b m) • rankOneDiag m)
        rw [← (diagMap_summable a).tsum_add (diagMap_summable b)]
        refine tsum_congr fun m ↦ ?_
        rw [CStarAlgebra.CStarLpProduct.add_apply, mul_add, add_smul]
      map_smul' := fun c a ↦ by
        change ∑' m : ℕ, ((2 : ℂ)⁻¹ ^ m * (c • a) m) • rankOneDiag m =
          (RingHom.id ℂ) c • ∑' m : ℕ, ((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m
        rw [RingHom.id_apply, ((diagMap_summable a).hasSum.const_smul c).tsum_eq.symm]
        refine tsum_congr fun m ↦ ?_
        rw [CStarAlgebra.CStarLpProduct.smul_apply, smul_eq_mul, smul_smul]
        congr 1; ring }
    1
    (fun a ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (norm_diagMapFun_apply_le a))

private lemma norm_diagMapCLM_le : ‖diagMapCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma diagMapCLM_lInftyUnit (k : ℕ) :
    diagMapCLM (lInftyUnit k) = ((2 : ℂ)⁻¹ ^ k) • rankOneDiag k := by
  change diagMapFun (lInftyUnit k) = _
  dsimp [diagMapFun]
  rw [tsum_eq_single k]
  · simp [lInftyUnit_apply]
  · intro m hm
    simp [lInftyUnit_apply, hm]

private lemma finrank_diagMapCLM_unit (k : ℕ) :
    Module.finrank ℂ (LinearMap.range (diagMapCLM (lInftyUnit k)).toLinearMap) = 1 := by
  rw [diagMapCLM_lInftyUnit k]
  have hrange : LinearMap.range ((((2 : ℂ)⁻¹ ^ k) • rankOneDiag k).toLinearMap) =
      Submodule.span ℂ ({diagBasis k} : Set SeqHilbert) := by
    refine le_antisymm ?_ ?_
    · rintro w ⟨u, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, smul_apply, rankOneDiag_apply, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      have hc : (2 : ℂ)⁻¹ ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      refine ⟨(((2 : ℂ)⁻¹ ^ k)⁻¹) • diagBasis k, ?_⟩
      simp only [ContinuousLinearMap.coe_coe, smul_apply, rankOneDiag_apply,
        inner_smul_right, diagBasis_inner_self k, smul_smul]
      rw [mul_one, mul_inv_cancel₀ hc, one_smul]
  have hne : diagBasis k ≠ 0 := by
    intro h0
    have hn := norm_diagBasis k
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  rw [hrange, finrank_span_singleton hne]

private lemma norm_diagMapCLM_eq_one : ‖diagMapCLM‖ = 1 := by
  refine le_antisymm norm_diagMapCLM_le ?_
  have hu : ‖diagBasis 0‖ = 1 := norm_diagBasis 0
  have ha : ‖lInftyUnit 0‖ ≤ 1 := by
    refine CStarAlgebra.CStarLpProduct.norm_le_of_forall_le zero_le_one fun m ↦ ?_
    rw [lInftyUnit_apply]
    split_ifs <;> simp
  have hval : diagMapCLM (lInftyUnit 0) (diagBasis 0) = diagBasis 0 := by
    rw [diagMapCLM_lInftyUnit 0]
    simp [rankOneDiag_apply, norm_diagBasis]
  calc (1 : ℝ) = ‖diagBasis 0‖ := hu.symm
    _ = ‖diagMapCLM (lInftyUnit 0) (diagBasis 0)‖ := by rw [hval]
    _ ≤ ‖diagMapCLM (lInftyUnit 0)‖ * ‖diagBasis 0‖ := (diagMapCLM (lInftyUnit 0)).le_opNorm _
    _ ≤ (‖diagMapCLM‖ * ‖lInftyUnit 0‖) * ‖diagBasis 0‖ :=
        mul_le_mul_of_nonneg_right (diagMapCLM.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖diagMapCLM‖ * 1) * 1 := by rw [hu]; gcongr
    _ = ‖diagMapCLM‖ := by ring

private lemma diagMapCLM_weak_series (a : LInftySeq) (u v : SeqHilbert) :
    HasSum (fun k : ℕ ↦ a k * ⟪v, diagMapCLM (lInftyUnit k) u⟫_ℂ) ⟪v, diagMapCLM a u⟫_ℂ := by
  let Λ : (SeqHilbert →L[ℂ] SeqHilbert) →L[ℂ] ℂ :=
    (InnerProductSpace.toDual ℂ SeqHilbert v).comp (ContinuousLinearMap.apply ℂ SeqHilbert u)
  have hsum := Λ.hasSum (diagMap_summable a).hasSum
  have hterm : (fun k : ℕ ↦ Λ (((2 : ℂ)⁻¹ ^ k * a k) • rankOneDiag k)) =
      (fun k : ℕ ↦ a k * ⟪v, diagMapCLM (lInftyUnit k) u⟫_ℂ) := by
    funext k
    simp only [Λ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_apply, inner_smul_right,
      diagMapCLM_lInftyUnit k]
    ring
  rw [hterm] at hsum
  exact hsum

/-- Non-degenerate infinite-dimensional witness for `thm_main_cb_linfty_weak_series` on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem thm_main_cb_linfty_weak_series_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ Φ : LInftySeq →L[ℂ] (H →L[ℂ] H),
      ‖Φ‖ = 1 ∧
      (∀ k : ℕ,
        Module.finrank ℂ (LinearMap.range (Φ (lInftyUnit k)).toLinearMap) = 1) ∧
      (∀ (a : LInftySeq) (u v : H),
        HasSum (fun k : ℕ ↦ a k * ⟪v, Φ (lInftyUnit k) u⟫_ℂ) ⟪v, Φ a u⟫_ℂ) ∧
      (Φ.IsCompletelyBounded ℂ ∧
        ∃ Ψ : CompletelyBoundedMap ℂ LInftySeq (H →L[ℂ] H),
          Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ 2 * ‖Φ‖) :=
  ⟨diagMapCLM, norm_diagMapCLM_eq_one, finrank_diagMapCLM_unit, diagMapCLM_weak_series,
    thm_main_cb_linfty_weak_series diagMapCLM finrank_diagMapCLM_unit diagMapCLM_weak_series⟩

private def c0ToLInftyFun (f : C₀(ℕ, ℂ)) : LInftySeq :=
  CStarAlgebra.CStarLpProduct.ofFun f
    ⟨‖f‖, fun k ↦ by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF k⟩

private lemma c0ToLInftyFun_apply (f : C₀(ℕ, ℂ)) (k : ℕ) : c0ToLInftyFun f k = f k :=
  CStarAlgebra.CStarLpProduct.ofFun_apply _ _ k

private def c0ToLInfty : C₀(ℕ, ℂ) →L[ℂ] LInftySeq :=
  LinearMap.mkContinuous
    { toFun := c0ToLInftyFun
      map_add' := fun f g ↦ by
        refine CStarAlgebra.CStarLpProduct.ext fun k ↦ ?_
        simp [c0ToLInftyFun_apply, CStarAlgebra.CStarLpProduct.add_apply]
      map_smul' := fun c f ↦ by
        refine CStarAlgebra.CStarLpProduct.ext fun k ↦ ?_
        simp [c0ToLInftyFun_apply, CStarAlgebra.CStarLpProduct.smul_apply] }
    1
    (fun f ↦ by
      rw [one_mul]
      refine CStarAlgebra.CStarLpProduct.norm_le_of_forall_le (norm_nonneg f) fun k ↦ ?_
      change ‖c0ToLInftyFun f k‖ ≤ ‖f‖
      rw [c0ToLInftyFun_apply, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF k)

private lemma c0ToLInfty_apply (f : C₀(ℕ, ℂ)) (k : ℕ) : c0ToLInfty f k = f k :=
  c0ToLInftyFun_apply f k

private lemma c0ToLInfty_c0Unit (k : ℕ) : c0ToLInfty (c0Unit k) = lInftyUnit k := by
  ext m
  rw [c0ToLInfty_apply, c0Unit_apply, lInftyUnit_apply]

/-- Non-degenerate infinite-dimensional witness for `thm_main_cb_c0` on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem thm_main_cb_c0_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ Φ : C₀(ℕ, ℂ) →L[ℂ] (H →L[ℂ] H),
      ‖Φ‖ = 1 ∧
      (∀ k : ℕ,
        Module.finrank ℂ (LinearMap.range (Φ (c0Unit k)).toLinearMap) = 1) ∧
      (Φ.IsCompletelyBounded ℂ ∧
        ∃ Ψ : CompletelyBoundedMap ℂ C₀(ℕ, ℂ) (H →L[ℂ] H),
          Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ 2 * ‖Φ‖) := by
  let Φ : C₀(ℕ, ℂ) →L[ℂ] (SeqHilbert →L[ℂ] SeqHilbert) := diagMapCLM.comp c0ToLInfty
  have hRank : ∀ k : ℕ, Module.finrank ℂ (LinearMap.range (Φ (c0Unit k)).toLinearMap) = 1 :=
    fun k ↦ by
      have hcomp : Φ (c0Unit k) = diagMapCLM (lInftyUnit k) := by
        change diagMapCLM (c0ToLInfty (c0Unit k)) = _
        rw [c0ToLInfty_c0Unit]
      rw [hcomp]
      exact finrank_diagMapCLM_unit k
  have hNorm : ‖Φ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc ‖Φ‖ ≤ ‖diagMapCLM‖ * ‖c0ToLInfty‖ := diagMapCLM.opNorm_comp_le c0ToLInfty
        _ ≤ 1 * 1 := mul_le_mul norm_diagMapCLM_le
            (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · have hc0 : ‖c0Unit 0‖ = 1 := by
        rw [c0Unit_def, ZeroAtInftyContinuousMap.norm_single, norm_one]
      have hu : ‖diagBasis 0‖ = 1 := norm_diagBasis 0
      have hval : Φ (c0Unit 0) (diagBasis 0) = diagBasis 0 := by
        change diagMapCLM (c0ToLInfty (c0Unit 0)) (diagBasis 0) = diagBasis 0
        rw [c0ToLInfty_c0Unit, diagMapCLM_lInftyUnit 0, smul_apply, pow_zero, one_smul,
          rankOneDiag_apply, diagBasis_inner_self 0, one_smul]
      calc (1 : ℝ) = ‖diagBasis 0‖ := hu.symm
        _ = ‖Φ (c0Unit 0) (diagBasis 0)‖ := by rw [hval]
        _ ≤ ‖Φ (c0Unit 0)‖ * ‖diagBasis 0‖ := (Φ (c0Unit 0)).le_opNorm _
        _ ≤ (‖Φ‖ * ‖c0Unit 0‖) * ‖diagBasis 0‖ :=
            mul_le_mul_of_nonneg_right (Φ.le_opNorm _) (norm_nonneg _)
        _ = ‖Φ‖ := by rw [hc0, hu, mul_one, mul_one]
  exact ⟨Φ, hNorm, hRank, thm_main_cb_c0 Φ hRank⟩

end DiagonalPart

section BanachLimit

private def eventuallyConstSubmodule : Submodule ℂ LInftySeq where
  carrier := {a : LInftySeq | ∃ (c : ℂ) (N : ℕ), ∀ k : ℕ, N ≤ k → a k = c}
  zero_mem' := ⟨0, 0, fun k _ ↦ CStarAlgebra.CStarLpProduct.zero_apply k⟩
  add_mem' := by
    rintro a b ⟨c₁, N₁, h₁⟩ ⟨c₂, N₂, h₂⟩
    refine ⟨c₁ + c₂, max N₁ N₂, fun k hk ↦ ?_⟩
    rw [CStarAlgebra.CStarLpProduct.add_apply, h₁ k ((le_max_left N₁ N₂).trans hk),
      h₂ k ((le_max_right N₁ N₂).trans hk)]
  smul_mem' := by
    rintro r a ⟨c, N, h⟩
    refine ⟨r * c, N, fun k hk ↦ ?_⟩
    rw [CStarAlgebra.CStarLpProduct.smul_apply, smul_eq_mul, h k hk]

private lemma eventuallyConst_unique {a : LInftySeq} {c₁ c₂ : ℂ} {N₁ N₂ : ℕ}
    (h₁ : ∀ k : ℕ, N₁ ≤ k → a k = c₁) (h₂ : ∀ k : ℕ, N₂ ≤ k → a k = c₂) : c₁ = c₂ := by
  have hk₁ := h₁ (max N₁ N₂) (le_max_left _ _)
  have hk₂ := h₂ (max N₁ N₂) (le_max_right _ _)
  exact hk₁.symm.trans hk₂

private def limFun (x : eventuallyConstSubmodule) : ℂ :=
  Classical.choose x.2

private lemma limFun_eq {a : LInftySeq} (ha : a ∈ eventuallyConstSubmodule) {c : ℂ} {N : ℕ}
    (h : ∀ k : ℕ, N ≤ k → a k = c) : limFun ⟨a, ha⟩ = c := by
  obtain ⟨N', hN'⟩ := Classical.choose_spec ha
  exact eventuallyConst_unique hN' h

private def limCLM : eventuallyConstSubmodule →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := limFun
      map_add' := fun x y ↦ by
        obtain ⟨c₁, N₁, h₁⟩ := x.2
        obtain ⟨c₂, N₂, h₂⟩ := y.2
        rw [limFun_eq x.2 h₁, limFun_eq y.2 h₂]
        exact limFun_eq (eventuallyConstSubmodule.add_mem x.2 y.2) fun k hk ↦ by
          change (x.1 + y.1) k = c₁ + c₂
          rw [CStarAlgebra.CStarLpProduct.add_apply, h₁ k ((le_max_left N₁ N₂).trans hk),
            h₂ k ((le_max_right N₁ N₂).trans hk)]
      map_smul' := fun r x ↦ by
        obtain ⟨c, N, h⟩ := x.2
        rw [limFun_eq x.2 h, RingHom.id_apply, smul_eq_mul]
        exact limFun_eq (eventuallyConstSubmodule.smul_mem r x.2) fun k hk ↦ by
          change (r • x.1) k = r * c
          rw [CStarAlgebra.CStarLpProduct.smul_apply, smul_eq_mul, h k hk] }
    1
    (fun x ↦ by
      rw [one_mul]
      obtain ⟨c, N, h⟩ := x.2
      change ‖limFun x‖ ≤ ‖x‖
      rw [show x = ⟨x.1, x.2⟩ from rfl, limFun_eq x.2 h, ← h N le_rfl]
      exact CStarAlgebra.CStarLpProduct.norm_apply_le x.1 N)

private def banachLim : LInftySeq →L[ℂ] ℂ :=
  Classical.choose (exists_extension_norm_eq eventuallyConstSubmodule limCLM)

private lemma norm_banachLim_le : ‖banachLim‖ ≤ 1 := by
  have hspec := Classical.choose_spec (exists_extension_norm_eq eventuallyConstSubmodule limCLM)
  change ‖Classical.choose (exists_extension_norm_eq eventuallyConstSubmodule limCLM)‖ ≤ 1
  rw [hspec.2]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma banachLim_eq_of_mem {a : LInftySeq} {c : ℂ} {N : ℕ}
    (h : ∀ k : ℕ, N ≤ k → a k = c) : banachLim a = c := by
  have ha : a ∈ eventuallyConstSubmodule := ⟨c, N, h⟩
  have hspec := Classical.choose_spec (exists_extension_norm_eq eventuallyConstSubmodule limCLM)
  change (Classical.choose (exists_extension_norm_eq eventuallyConstSubmodule limCLM))
      ((⟨a, ha⟩ : eventuallyConstSubmodule) : LInftySeq) = c
  rw [hspec.1 ⟨a, ha⟩]
  exact limFun_eq ha h

private lemma banachLim_one : banachLim (1 : LInftySeq) = 1 :=
  banachLim_eq_of_mem (N := 0) fun k _ ↦ CStarAlgebra.CStarLpProduct.one_apply k

end BanachLimit

section CliffordCounterexample

private def blockDim (j : ℕ) : ℕ := 16 ^ (j + 1)

private lemma blockDim_pos (j : ℕ) : 0 < blockDim j := by
  dsimp [blockDim]; positivity

private def blockShift (j : ℕ) (k : Fin (blockDim j)) (q : ℕ) : ℕ :=
  Nat.pair (j + 1) (blockDim j * q + k.1)

private lemma blockShift_injective (j : ℕ) (k : Fin (blockDim j)) :
    Function.Injective (blockShift j k) := by
  intro q₁ q₂ h
  have h2 := (nat_pair_injective h).2
  have hd : 0 < blockDim j := blockDim_pos j
  nlinarith

private def shiftFun (j : ℕ) (k : Fin (blockDim j)) (a : LInftySeq) : LInftySeq :=
  CStarAlgebra.CStarLpProduct.ofFun
    (fun q ↦ a (blockShift j k q))
    ⟨‖a‖, fun _ ↦ CStarAlgebra.CStarLpProduct.norm_apply_le a _⟩

private lemma shiftFun_apply (j : ℕ) (k : Fin (blockDim j)) (a : LInftySeq) (q : ℕ) :
    shiftFun j k a q = a (blockShift j k q) :=
  CStarAlgebra.CStarLpProduct.ofFun_apply _ _ q

private def shiftCLM (j : ℕ) (k : Fin (blockDim j)) : LInftySeq →L[ℂ] LInftySeq :=
  LinearMap.mkContinuous
    { toFun := shiftFun j k
      map_add' := fun a b ↦ by
        refine CStarAlgebra.CStarLpProduct.ext fun q ↦ ?_
        simp [shiftFun_apply, CStarAlgebra.CStarLpProduct.add_apply]
      map_smul' := fun c a ↦ by
        refine CStarAlgebra.CStarLpProduct.ext fun q ↦ ?_
        simp [shiftFun_apply, CStarAlgebra.CStarLpProduct.smul_apply] }
    1
    (fun a ↦ by
      rw [one_mul]
      refine CStarAlgebra.CStarLpProduct.norm_le_of_forall_le (norm_nonneg a) fun q ↦ ?_
      change ‖shiftFun j k a q‖ ≤ ‖a‖
      rw [shiftFun_apply]
      exact CStarAlgebra.CStarLpProduct.norm_apply_le a _)

private lemma norm_shiftCLM_le (j : ℕ) (k : Fin (blockDim j)) : ‖shiftCLM j k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma shiftCLM_apply (j : ℕ) (k : Fin (blockDim j)) (a : LInftySeq) (q : ℕ) :
    shiftCLM j k a q = a (blockShift j k q) :=
  shiftFun_apply j k a q

private def projBlockCLM (j : ℕ) : LInftySeq →L[ℂ] (Fin (blockDim j) → ℂ) :=
  ContinuousLinearMap.pi fun k ↦ banachLim.comp (shiftCLM j k)

private lemma norm_projBlockCLM_le (j : ℕ) : ‖projBlockCLM j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun k ↦ ?_
  calc ‖(projBlockCLM j a) k‖
      = ‖banachLim (shiftCLM j k a)‖ := rfl
    _ ≤ ‖banachLim‖ * ‖shiftCLM j k a‖ := banachLim.le_opNorm _
    _ ≤ 1 * (‖shiftCLM j k‖ * ‖a‖) :=
        mul_le_mul norm_banachLim_le ((shiftCLM j k).le_opNorm a) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * ‖a‖) := by gcongr; exact norm_shiftCLM_le j k
    _ = ‖a‖ := by ring

private lemma projBlockCLM_lInftyUnit (j m : ℕ) : projBlockCLM j (lInftyUnit m) = 0 := by
  ext k
  change banachLim (shiftCLM j k (lInftyUnit m)) = 0
  by_cases hex : ∃ q₀ : ℕ, blockShift j k q₀ = m
  · obtain ⟨q₀, hq₀⟩ := hex
    refine banachLim_eq_of_mem (N := q₀ + 1) fun q hq ↦ ?_
    rw [shiftCLM_apply, lInftyUnit_apply]
    have hne : blockShift j k q ≠ m := fun h ↦ by
      have heq := blockShift_injective j k (h.trans hq₀.symm)
      omega
    simp [hne]
  · refine banachLim_eq_of_mem (N := 0) fun q _ ↦ ?_
    rw [shiftCLM_apply, lInftyUnit_apply]
    have hne : blockShift j k q ≠ m := fun h ↦ hex ⟨q, h⟩
    simp [hne]

private def embedBlockFun (j : ℕ) (b : Fin (blockDim j) → ℂ) : LInftySeq :=
  CStarAlgebra.CStarLpProduct.ofFun
    (fun m : ℕ ↦
      if m.unpair.1 = j + 1 then
        b ⟨m.unpair.2 % blockDim j, Nat.mod_lt _ (blockDim_pos j)⟩
      else 0)
    ⟨‖b‖, fun m ↦ by
      split_ifs
      · exact norm_le_pi_norm b _
      · simp⟩

private lemma embedBlockFun_apply (j : ℕ) (b : Fin (blockDim j) → ℂ) (m : ℕ) :
    embedBlockFun j b m =
      if m.unpair.1 = j + 1 then
        b ⟨m.unpair.2 % blockDim j, Nat.mod_lt _ (blockDim_pos j)⟩
      else 0 :=
  CStarAlgebra.CStarLpProduct.ofFun_apply _ _ m

private def embedBlockStarHom (j : ℕ) : (Fin (blockDim j) → ℂ) →⋆ₙₐ[ℂ] LInftySeq where
  toFun := embedBlockFun j
  map_zero' := by
    refine CStarAlgebra.CStarLpProduct.ext fun m ↦ ?_
    rw [embedBlockFun_apply, CStarAlgebra.CStarLpProduct.zero_apply]
    split_ifs <;> simp
  map_add' b₁ b₂ := by
    refine CStarAlgebra.CStarLpProduct.ext fun m ↦ ?_
    simp only [embedBlockFun_apply, CStarAlgebra.CStarLpProduct.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_mul' b₁ b₂ := by
    refine CStarAlgebra.CStarLpProduct.ext fun m ↦ ?_
    simp only [embedBlockFun_apply, CStarAlgebra.CStarLpProduct.mul_apply, Pi.mul_apply]
    split_ifs <;> simp
  map_smul' c b := by
    refine CStarAlgebra.CStarLpProduct.ext fun m ↦ ?_
    simp only [embedBlockFun_apply, CStarAlgebra.CStarLpProduct.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> simp
  map_star' b := by
    refine CStarAlgebra.CStarLpProduct.ext fun m ↦ ?_
    simp only [embedBlockFun_apply, CStarAlgebra.CStarLpProduct.star_apply, Pi.star_apply]
    split_ifs <;> simp

private lemma embedBlockStarHom_apply (j : ℕ) (b : Fin (blockDim j) → ℂ) (m : ℕ) :
    embedBlockStarHom j b m =
      if m.unpair.1 = j + 1 then
        b ⟨m.unpair.2 % blockDim j, Nat.mod_lt _ (blockDim_pos j)⟩
      else 0 :=
  embedBlockFun_apply j b m

private lemma projBlockCLM_embedBlockStarHom (j : ℕ) (b : Fin (blockDim j) → ℂ) :
    projBlockCLM j (embedBlockStarHom j b) = b := by
  ext k
  change banachLim (shiftCLM j k (embedBlockStarHom j b)) = b k
  refine banachLim_eq_of_mem (N := 0) fun q _ ↦ ?_
  rw [shiftCLM_apply]
  change (embedBlockStarHom j b) (blockShift j k q) = b k
  rw [embedBlockStarHom_apply, blockShift, Nat.unpair_pair]
  simp only [↓reduceIte]
  have hmod : (blockDim j * q + k.1) % blockDim j = k.1 := by
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt k.2]
  congr 1
  exact Fin.ext hmod

private def cliffordVec (j : ℕ) (r : Fin (2 ^ blockDim j)) : SeqHilbert :=
  lp.single 2 (Nat.pair (j + 1) r.1) (1 : ℂ)

private lemma norm_cliffordVec (j : ℕ) (r : Fin (2 ^ blockDim j)) : ‖cliffordVec j r‖ = 1 := by
  dsimp [cliffordVec]
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private lemma cliffordVec_inner_self (j : ℕ) (r : Fin (2 ^ blockDim j)) :
    ⟪cliffordVec j r, cliffordVec j r⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_cliffordVec]
  norm_num

private lemma cliffordVec_orthonormal (j : ℕ) : Orthonormal ℂ (cliffordVec j) := by
  refine orthonormal_iff_ite.mpr fun r₁ r₂ ↦ ?_
  dsimp [cliffordVec]
  rw [lp.inner_single_left]
  by_cases h : r₁ = r₂
  · subst h; simp
  · have hne : Nat.pair (j + 1) r₁.1 ≠ Nat.pair (j + 1) r₂.1 := fun heq ↦
      h (Fin.ext (nat_pair_injective heq).2)
    simp [h, hne]

private def embedCliffordLI (j : ℕ) : CliffordSpace (blockDim j) →ₗᵢ[ℂ] SeqHilbert where
  toLinearMap :=
    { toFun := fun f ↦
        ∑ r : Fin (2 ^ blockDim j),
          f.ofLp ((cliffordEquiv (blockDim j)).symm r) • cliffordVec j r
      map_add' := fun f g ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }
  norm_map' := fun f ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let e := cliffordEquiv (blockDim j)
    have h1 : ‖∑ r : Fin (2 ^ blockDim j), f.ofLp (e.symm r) • cliffordVec j r‖ ^ 2 =
        ∑ r : Fin (2 ^ blockDim j), ‖f.ofLp (e.symm r)‖ ^ 2 := by
      apply Complex.ofReal_injective
      have hK : ∀ x : SeqHilbert, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x ↦ by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      rw [hK, Complex.ofReal_sum, sum_inner]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [inner_sum, Finset.sum_eq_single r
        (fun s _ hsr ↦ by
          rw [inner_smul_left, inner_smul_right,
            (cliffordVec_orthonormal j).inner_eq_zero hsr.symm]
          simp)
        (fun hr' ↦ absurd hr hr')]
      rw [inner_smul_left, inner_smul_right, cliffordVec_inner_self j r, mul_one,
        starRingEnd_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    change ‖∑ r : Fin (2 ^ blockDim j), f.ofLp (e.symm r) • cliffordVec j r‖ ^ 2 = ‖f‖ ^ 2
    rw [h1, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma embedCliffordLI_apply (j : ℕ) (f : CliffordSpace (blockDim j)) :
    embedCliffordLI j f =
      ∑ r : Fin (2 ^ blockDim j),
        f.ofLp ((cliffordEquiv (blockDim j)).symm r) • cliffordVec j r := rfl

private def embedClifford (j : ℕ) : CliffordSpace (blockDim j) →L[ℂ] SeqHilbert :=
  (embedCliffordLI j).toContinuousLinearMap

private lemma norm_embedClifford_le (j : ℕ) : ‖embedClifford j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  exact le_of_eq ((embedCliffordLI j).norm_map f)

private lemma norm_embedClifford_adjoint_le (j : ℕ) : ‖(embedClifford j).adjoint‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  by_cases hw : (embedClifford j).adjoint w = 0
  · rw [hw, norm_zero]; exact norm_nonneg w
  · have hpos : 0 < ‖(embedClifford j).adjoint w‖ := norm_pos_iff.mpr hw
    have hsq : ‖(embedClifford j).adjoint w‖ * ‖(embedClifford j).adjoint w‖ ≤
        ‖w‖ * ‖(embedClifford j).adjoint w‖ := by
      have h1 : ((‖(embedClifford j).adjoint w‖ ^ 2 : ℝ) : ℂ) =
          ⟪embedClifford j ((embedClifford j).adjoint w), w⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        norm_cast
      have hnorm : ‖(embedClifford j).adjoint w‖ ^ 2 ≤
          ‖embedClifford j ((embedClifford j).adjoint w)‖ * ‖w‖ := by
        calc ‖(embedClifford j).adjoint w‖ ^ 2
            = ‖((‖(embedClifford j).adjoint w‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          _ = ‖⟪embedClifford j ((embedClifford j).adjoint w), w⟫_ℂ‖ := by rw [h1]
          _ ≤ ‖embedClifford j ((embedClifford j).adjoint w)‖ * ‖w‖ := norm_inner_le_norm _ _
      have heq : ‖embedClifford j ((embedClifford j).adjoint w)‖ =
          ‖(embedClifford j).adjoint w‖ :=
        (embedCliffordLI j).norm_map _
      rw [sq, heq, mul_comm _ ‖w‖] at hnorm
      exact hnorm
    exact le_of_mul_le_mul_right hsq hpos

private lemma embedClifford_adjoint_self (j : ℕ) (f : CliffordSpace (blockDim j)) :
    (embedClifford j).adjoint (embedClifford j f) = f := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (embedCliffordLI j).inner_map_map g f

private lemma embedClifford_adjoint_ne {j j' : ℕ} (hjj' : j' ≠ j)
    (f : CliffordSpace (blockDim j)) :
    (embedClifford j').adjoint (embedClifford j f) = 0 := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  change ⟪embedCliffordLI j' g, embedCliffordLI j f⟫_ℂ = 0
  rw [embedCliffordLI_apply, embedCliffordLI_apply, sum_inner]
  refine Finset.sum_eq_zero fun r' _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [inner_smul_left, inner_smul_right]
  have horth : ⟪cliffordVec j' r', cliffordVec j r⟫_ℂ = 0 := by
    dsimp [cliffordVec]
    rw [lp.inner_single_left, lp.single_apply]
    have hne : Nat.pair (j + 1) r.1 ≠ Nat.pair (j' + 1) r'.1 := fun h ↦
      hjj' (Nat.succ.inj (nat_pair_injective h).1.symm)
    simp [hne]
  rw [horth, mul_zero, mul_zero]

private lemma diagBasis_inner_embedClifford (m j : ℕ) (f : CliffordSpace (blockDim j)) :
    ⟪diagBasis m, embedClifford j f⟫_ℂ = 0 := by
  change ⟪diagBasis m, embedCliffordLI j f⟫_ℂ = 0
  rw [embedCliffordLI_apply, inner_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [inner_smul_right, diagBasis_inner]
  dsimp [cliffordVec]
  have hne : Nat.pair 0 m ≠ Nat.pair (j + 1) r.1 := fun h ↦ by
    have h1 := (nat_pair_injective h).1
    omega
  simp [hne]

private def cliffordBlockFun (j : ℕ) (a : LInftySeq) : SeqHilbert →L[ℂ] SeqHilbert :=
  ((√(2 * (blockDim j : ℝ)) : ℂ)⁻¹) •
    ((embedClifford j).comp
      ((cliffordCLM (blockDim j) (projBlockCLM j a)).comp (embedClifford j).adjoint))

private lemma cliffordBlockFun_norm_le (j : ℕ) (a : LInftySeq) :
    ‖cliffordBlockFun j a‖ ≤ 1 * ‖a‖ := by
  rw [one_mul]
  dsimp [cliffordBlockFun]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hpos : 0 < √(2 * (blockDim j : ℝ)) :=
    Real.sqrt_pos.mpr (by have := blockDim_pos j; positivity)
  have hnorm_adj : ‖(embedClifford j).adjoint‖ ≤ 1 :=
    norm_embedClifford_adjoint_le j
  have h1 : ‖(embedClifford j).comp
        ((cliffordCLM (blockDim j) (projBlockCLM j a)).comp (embedClifford j).adjoint)‖ ≤
      √(2 * (blockDim j : ℝ)) * ‖a‖ := by
    calc ‖(embedClifford j).comp
          ((cliffordCLM (blockDim j) (projBlockCLM j a)).comp (embedClifford j).adjoint)‖
        ≤ ‖embedClifford j‖ *
            ‖(cliffordCLM (blockDim j) (projBlockCLM j a)).comp (embedClifford j).adjoint‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖cliffordCLM (blockDim j) (projBlockCLM j a)‖ * ‖(embedClifford j).adjoint‖) :=
          mul_le_mul (norm_embedClifford_le j) (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((√(2 * (blockDim j : ℝ)) * ‖projBlockCLM j a‖) * 1) := by
          gcongr
          exact norm_cliffordCLM_apply_le (blockDim j) (projBlockCLM j a)
      _ ≤ 1 * ((√(2 * (blockDim j : ℝ)) * (1 * ‖a‖)) * 1) := by
          gcongr
          calc ‖projBlockCLM j a‖ ≤ ‖projBlockCLM j‖ * ‖a‖ := (projBlockCLM j).le_opNorm a
            _ ≤ 1 * ‖a‖ := by gcongr; exact norm_projBlockCLM_le j
      _ = √(2 * (blockDim j : ℝ)) * ‖a‖ := by ring
  calc (√(2 * (blockDim j : ℝ)))⁻¹ * ‖(embedClifford j).comp
          ((cliffordCLM (blockDim j) (projBlockCLM j a)).comp (embedClifford j).adjoint)‖
      ≤ (√(2 * (blockDim j : ℝ)))⁻¹ * (√(2 * (blockDim j : ℝ)) * ‖a‖) := by gcongr
    _ = ‖a‖ := by field_simp [hpos.ne']

private def cliffordBlockCLM (j : ℕ) : LInftySeq →L[ℂ] (SeqHilbert →L[ℂ] SeqHilbert) :=
  LinearMap.mkContinuous
    { toFun := cliffordBlockFun j
      map_add' := fun a b ↦ by
        dsimp [cliffordBlockFun]
        simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, smul_add]
      map_smul' := fun c a ↦ by
        dsimp [cliffordBlockFun]
        simp only [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          smul_comm c] }
    1
    (cliffordBlockFun_norm_le j)

private lemma norm_cliffordBlockCLM_le (j : ℕ) : ‖cliffordBlockCLM j‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma cliffordBlockCLM_apply (j : ℕ) (a : LInftySeq) :
    cliffordBlockCLM j a = ((√(2 * (blockDim j : ℝ)) : ℂ)⁻¹) •
      ((embedClifford j).comp
        ((cliffordCLM (blockDim j) (projBlockCLM j a)).comp (embedClifford j).adjoint)) := rfl

private lemma cliffordBlockCLM_lInftyUnit (j k : ℕ) :
    cliffordBlockCLM j (lInftyUnit k) = 0 := by
  rw [cliffordBlockCLM_apply, projBlockCLM_lInftyUnit j k, map_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, smul_zero]

private lemma counterexample_summable :
    Summable (fun j : ℕ ↦ ((2 : ℂ)⁻¹ ^ j) • cliffordBlockCLM j) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)) fun j ↦ ?_
  rw [norm_smul, norm_pow, norm_inv, Complex.norm_ofNat]
  calc (2 : ℝ)⁻¹ ^ j * ‖cliffordBlockCLM j‖ ≤ (2 : ℝ)⁻¹ ^ j * 1 := by
        gcongr; exact norm_cliffordBlockCLM_le j
    _ = (2 : ℝ)⁻¹ ^ j := mul_one _

private def counterexamplePhi : LInftySeq →L[ℂ] (SeqHilbert →L[ℂ] SeqHilbert) :=
  diagMapCLM + ∑' j : ℕ, ((2 : ℂ)⁻¹ ^ j) • cliffordBlockCLM j

private lemma counterexamplePhi_apply (a : LInftySeq) :
    counterexamplePhi a =
      diagMapCLM a + ∑' j : ℕ, ((2 : ℂ)⁻¹ ^ j) • cliffordBlockCLM j a := by
  change (diagMapCLM + ∑' j : ℕ, ((2 : ℂ)⁻¹ ^ j) • cliffordBlockCLM j) a = _
  rw [add_apply]
  congr 1
  let Λ : (LInftySeq →L[ℂ] (SeqHilbert →L[ℂ] SeqHilbert)) →L[ℂ] (SeqHilbert →L[ℂ] SeqHilbert) :=
    ContinuousLinearMap.apply ℂ (SeqHilbert →L[ℂ] SeqHilbert) a
  exact (Λ.hasSum counterexample_summable.hasSum).tsum_eq.symm

private lemma finrank_counterexamplePhi_unit (k : ℕ) :
    Module.finrank ℂ (LinearMap.range (counterexamplePhi (lInftyUnit k)).toLinearMap) = 1 := by
  have heq : counterexamplePhi (lInftyUnit k) = diagMapCLM (lInftyUnit k) := by
    rw [counterexamplePhi_apply]
    have hzero : ∑' j : ℕ, ((2 : ℂ)⁻¹ ^ j) • cliffordBlockCLM j (lInftyUnit k) = 0 := by
      simp [cliffordBlockCLM_lInftyUnit]
    rw [hzero, add_zero]
  rw [heq]
  exact finrank_diagMapCLM_unit k

private lemma diagMapCLM_on_embedClifford (j : ℕ) (a : LInftySeq)
    (f : CliffordSpace (blockDim j)) :
    diagMapCLM a (embedClifford j f) = 0 := by
  let evalF : (SeqHilbert →L[ℂ] SeqHilbert) →L[ℂ] SeqHilbert :=
    ContinuousLinearMap.apply ℂ SeqHilbert (embedClifford j f)
  have hhas : HasSum (fun m : ℕ ↦ evalF (((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m))
      (diagMapCLM a (embedClifford j f)) :=
    evalF.hasSum (diagMap_summable a).hasSum
  have h0 : ∀ m : ℕ, evalF (((2 : ℂ)⁻¹ ^ m * a m) • rankOneDiag m) = 0 := fun m ↦ by
    simp [evalF, rankOneDiag_apply, diagBasis_inner_embedClifford]
  simp_rw [h0] at hhas
  exact hhas.unique hasSum_zero

private lemma counterexamplePhi_on_embedClifford (j : ℕ) (a : LInftySeq)
    (f : CliffordSpace (blockDim j)) :
    counterexamplePhi a (embedClifford j f) =
      (((2 : ℂ)⁻¹ ^ j) * ((√(2 * (blockDim j : ℝ)) : ℂ)⁻¹)) •
        embedClifford j (cliffordCLM (blockDim j) (projBlockCLM j a) f) := by
  rw [counterexamplePhi_apply, add_apply, diagMapCLM_on_embedClifford, zero_add]
  let evalA : (LInftySeq →L[ℂ] (SeqHilbert →L[ℂ] SeqHilbert)) →L[ℂ]
      (SeqHilbert →L[ℂ] SeqHilbert) :=
    ContinuousLinearMap.apply ℂ (SeqHilbert →L[ℂ] SeqHilbert) a
  have hhasA : HasSum (fun j' : ℕ ↦ ((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a)
      (∑' j' : ℕ, ((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a) := by
    have h1 := evalA.hasSum counterexample_summable.hasSum
    have h2 : (fun j' : ℕ ↦ evalA (((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j')) =
        (fun j' : ℕ ↦ ((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a) := funext fun j' ↦ by
      simp [evalA]
    have h3 : evalA (∑' j' : ℕ, ((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j') =
        ∑' j' : ℕ, ((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a :=
      h1.tsum_eq.symm.trans (tsum_congr fun j' ↦ congrFun h2 j')
    rw [← h3]
    exact (h2 ▸ h1)
  let evalF : (SeqHilbert →L[ℂ] SeqHilbert) →L[ℂ] SeqHilbert :=
    ContinuousLinearMap.apply ℂ SeqHilbert (embedClifford j f)
  have hhasF : HasSum
      (fun j' : ℕ ↦ evalF (((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a))
      (evalF (∑' j' : ℕ, ((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a)) :=
    evalF.hasSum hhasA
  have hterm0 : ∀ j' : ℕ, j' ≠ j →
      evalF (((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a) = 0 := by
    intro j' hj'
    simp only [evalF, ContinuousLinearMap.apply_apply, smul_apply, cliffordBlockCLM_apply,
      ContinuousLinearMap.comp_apply, embedClifford_adjoint_ne hj' f, map_zero, smul_zero]
  have hhas_single : HasSum
      (fun j' : ℕ ↦ evalF (((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a))
      (evalF (((2 : ℂ)⁻¹ ^ j) • cliffordBlockCLM j a)) :=
    hasSum_single j hterm0
  have heq : (∑' j' : ℕ, ((2 : ℂ)⁻¹ ^ j') • cliffordBlockCLM j' a) (embedClifford j f) =
      (((2 : ℂ)⁻¹ ^ j) • cliffordBlockCLM j a) (embedClifford j f) :=
    hhasF.unique hhas_single
  rw [heq, smul_apply, cliffordBlockCLM_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, embedClifford_adjoint_self, smul_smul]

private lemma matrixNorm_counterexamplePhi_ge (j : ℕ) :
    let n := blockDim j
    let A := (cliffordTestMatrix n).map (embedBlockStarHom j).toContinuousLinearMap
    OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) A ≤ 1 ∧
      (2 : ℝ) ^ j ≤ OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) (A.map counterexamplePhi) := by
  intro n A
  have hA_le : OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) A ≤ 1 := by
    have hcc := NonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap
      (embedBlockStarHom j)
    have hle := (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le
      (embedBlockStarHom j).toContinuousLinearMap).mp hcc (2 ^ n) (2 ^ n) (cliffordTestMatrix n)
    exact hle.trans (matrixNorm_cliffordTestMatrix_le n)
  let c : ℝ := (2 : ℝ)⁻¹ ^ j * (1 / √(2 * (n : ℝ)))
  have hc_pos : 0 < c := by have := blockDim_pos j; positivity
  have hdiv_le : OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n)
        ((cliffordTestMatrix n).map (cliffordCLM n)) ≤
      OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) (A.map counterexamplePhi) / c := by
    rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _
      (div_nonneg (norm_nonneg _) hc_pos.le) fun u ↦ ?_
    let Eu : PiLp 2 (fun _ : Fin (2 ^ n) ↦ SeqHilbert) :=
      WithLp.toLp 2 (fun l ↦ embedClifford j (u.ofLp l))
    have hEu_norm : ‖Eu‖ = ‖u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change ‖embedCliffordLI j (u.ofLp l)‖ ^ 2 = ‖u.ofLp l‖ ^ 2
      rw [(embedCliffordLI j).norm_map]
    have hc_cast : (c : ℂ) = ((2 : ℂ)⁻¹ ^ j) * ((√(2 * (n : ℝ)) : ℂ)⁻¹) := by
      dsimp [c]
      push_cast
      rw [one_div]
    have hblock_eq : ∀ i : Fin (2 ^ n),
        (ContinuousLinearMap.blockCLM (A.map counterexamplePhi) Eu).ofLp i =
          (c : ℂ) • embedClifford j
            ((ContinuousLinearMap.blockCLM
              ((cliffordTestMatrix n).map (cliffordCLM n)) u).ofLp i) := by
      intro i
      rw [ContinuousLinearMap.blockCLM_apply, ContinuousLinearMap.blockCLM_apply,
        map_sum (embedClifford j), Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change counterexamplePhi ((embedBlockStarHom j) (cliffordTestMatrix n i l))
          (embedClifford j (u.ofLp l)) =
        (c : ℂ) • embedClifford j (cliffordCLM n (cliffordTestMatrix n i l) (u.ofLp l))
      rw [counterexamplePhi_on_embedClifford, projBlockCLM_embedBlockStarHom, hc_cast]
    have hnorm_eq : ‖ContinuousLinearMap.blockCLM (A.map counterexamplePhi) Eu‖ =
        c * ‖ContinuousLinearMap.blockCLM
          ((cliffordTestMatrix n).map (cliffordCLM n)) u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg hc_pos.le (norm_nonneg _))).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hblock_eq i, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
      congr 1
      change ‖embedCliffordLI j _‖ ^ 2 = _
      rw [(embedCliffordLI j).norm_map]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm, ← hnorm_eq, ← hEu_norm]
    exact (ContinuousLinearMap.blockCLM (A.map counterexamplePhi)).le_opNorm Eu
  have hmat_ge : c * OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n)
        ((cliffordTestMatrix n).map (cliffordCLM n)) ≤
      OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) (A.map counterexamplePhi) := by
    rwa [mul_comm, ← le_div_iff₀ hc_pos]
  have hn_ge : (n : ℝ) ≤ OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n)
      ((cliffordTestMatrix n).map (cliffordCLM n)) :=
    matrixNorm_map_cliffordCLM_ge n
  have hval : (2 : ℝ) ^ j ≤ c * (n : ℝ) := by
    have hsqrt2 : √2 ≤ 2 := by
      calc √2 ≤ √4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h16 : (n : ℝ) = (4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1) := by
      dsimp [n, blockDim]
      push_cast
      rw [← mul_pow]
      norm_num
    have hsqrt_n : √(n : ℝ) = (4 : ℝ) ^ (j + 1) := by
      rw [h16, Real.sqrt_mul_self (by positivity)]
    have hc_eq : c * (n : ℝ) = (2 : ℝ) ^ j * (4 / √2) := by
      dsimp [c]
      rw [Real.sqrt_mul (by norm_num), hsqrt_n, h16]
      have h4j : (4 : ℝ) ^ (j + 1) = 4 * (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
        rw [pow_succ']
        have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
          rw [← mul_pow]; norm_num
        rw [h4]; ring
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
      have h4j_ne : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      have hsq2_ne : √2 ≠ 0 := by positivity
      calc (2 : ℝ)⁻¹ ^ j * (1 / (√2 * (4 : ℝ) ^ (j + 1))) * ((4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1))
          = (2 : ℝ)⁻¹ ^ j * ((4 : ℝ) ^ (j + 1) / √2) := by
              field_simp [h4j_ne, hsq2_ne]
        _ = (2 : ℝ)⁻¹ ^ j * (4 * (2 : ℝ) ^ j * (2 : ℝ) ^ j / √2) := by rw [h4j]
        _ = (2 : ℝ) ^ j * (4 / √2) := by
              rw [inv_pow]
              field_simp [h2j_ne, hsq2_ne]
    rw [hc_eq]
    have h4_div : (1 : ℝ) ≤ 4 / √2 := by
      rw [one_le_div (by positivity)]
      linarith
    exact le_mul_of_one_le_right (by positivity) h4_div
  exact ⟨hA_le, hval.trans ((mul_le_mul_of_nonneg_left hn_ge hc_pos.le).trans hmat_ge)⟩

/-- Explicit counterexample on $H = \ell^2(\mathbb{N}, \mathbb{C})$ to the unrestricted
$\ell^\infty$ statement of Section 2.6, Remark 4 and the Abstract (`arXiv:2508.02802v1`). -/
theorem remark4_counterexample_l2 :
    ∃ Φ : LInftySeq →L[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ k : ℕ,
        Module.finrank ℂ (LinearMap.range (Φ (lInftyUnit k)).toLinearMap) = 1) ∧
      ¬ Φ.IsCompletelyBounded ℂ := by
  refine ⟨counterexamplePhi, finrank_counterexamplePhi_unit, fun hcb ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := (ContinuousLinearMap.isCompletelyBounded_iff_exists_bound
    counterexamplePhi).mp hcb
  obtain ⟨j, hj⟩ := exists_nat_gt C
  have htwo : C < (2 : ℝ) ^ j := by
    have : (j : ℝ) < (2 : ℝ) ^ j := by
      exact_mod_cast Nat.lt_two_pow_self
    linarith
  obtain ⟨hA, hge⟩ := matrixNorm_counterexamplePhi_ge j
  let n := blockDim j
  let A := (cliffordTestMatrix n).map (embedBlockStarHom j).toContinuousLinearMap
  have hle := hC (2 ^ n) A
  have hle' : C * OperatorSpace.matrixNorm ℂ (2 ^ n) (2 ^ n) A ≤ C * 1 :=
    mul_le_mul_of_nonneg_left hA hC0
  linarith

/-- Refutation of the literal unrestricted $\ell^\infty$ claim in Section 2.6, Remark 4 and the
Abstract (`arXiv:2508.02802v1`): there exists a separable infinite-dimensional complex Hilbert space
$H$ and a bounded linear map $\Phi : \ell^\infty(\mathbb{N}, \mathbb{C}) \to B(H)$ with
$\mathrm{rank}\,\Phi(e_k) = 1$ for every $k \in \mathbb{N}$ that is not completely bounded. -/
theorem remark4_counterexample :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
        ∀ (Φ : LInftySeq →L[ℂ] (H →L[ℂ] H)),
          (∀ k : ℕ,
            Module.finrank ℂ (LinearMap.range (Φ (lInftyUnit k)).toLinearMap) = 1) →
          Φ.IsCompletelyBounded ℂ) := by
  intro hall
  have : TopologicalSpace.SeparableSpace SeqHilbert :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨Φ, hRank, hnot⟩ := remark4_counterexample_l2
  exact hnot (hall SeqHilbert not_finiteDimensional_seqHilbert Φ hRank)

/-- Refutation of any universal complete-boundedness constant $K$ for maps
$\Phi : \ell^\infty(\mathbb{N}, \mathbb{C}) \to B(H)$ with $\mathrm{rank}\,\Phi(e_k) = 1$ across
separable infinite-dimensional complex Hilbert spaces $H$. -/
theorem remark4_no_cb_bound :
    ¬ ∃ K : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
        ∀ (Φ : LInftySeq →L[ℂ] (H →L[ℂ] H)),
          (∀ k : ℕ,
            Module.finrank ℂ (LinearMap.range (Φ (lInftyUnit k)).toLinearMap) = 1) →
          ∃ Ψ : CompletelyBoundedMap ℂ LInftySeq (H →L[ℂ] H),
            Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ K * ‖Φ‖ := by
  rintro ⟨K, hK⟩
  have : TopologicalSpace.SeparableSpace SeqHilbert :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨Φ, hRank, hnot⟩ := remark4_counterexample_l2
  obtain ⟨Ψ, hΨeq, _⟩ := hK SeqHilbert not_finiteDimensional_seqHilbert Φ hRank
  exact hnot (hΨeq ▸ Ψ.isCompletelyBounded')

/-- Refutation of the literal unrestricted $\ell^\infty$ claim in the Abstract
(`unc_frames_rescaling_v8.tex:138`, `arXiv:2508.02802v1`), without assuming separability or
infinite dimensionality of $H$. -/
theorem abstract_counterexample :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (Φ : LInftySeq →L[ℂ] (H →L[ℂ] H)),
        (∀ k : ℕ,
          Module.finrank ℂ (LinearMap.range (Φ (lInftyUnit k)).toLinearMap) = 1) →
        Φ.IsCompletelyBounded ℂ) :=
  fun h ↦ remark4_counterexample fun H _ _ _ _ _ Φ hRank ↦ h H Φ hRank

/-- Non-vacuity witness for all standing hypotheses of Section 2.6, Remark 4: on the separable
infinite-dimensional complex Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{C})$, there exists
a bounded linear map $\Phi : \ell^\infty(\mathbb{N}, \mathbb{C}) \to B(H)$ with $\|\Phi\| = 1$
and $\mathrm{rank}\,\Phi(e_k) = 1$ for every $k \in \mathbb{N}$. -/
theorem remark4_standing_hyps_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (Φ : LInftySeq →L[ℂ] (H →L[ℂ] H)),
      ¬ FiniteDimensional ℂ H ∧ ‖Φ‖ = 1 ∧
        ∀ k : ℕ, Module.finrank ℂ (LinearMap.range (Φ (lInftyUnit k)).toLinearMap) = 1 :=
  ⟨SeqHilbert, inferInstance, inferInstance, inferInstance,
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), diagMapCLM,
    not_finiteDimensional_seqHilbert, norm_diagMapCLM_eq_one, finrank_diagMapCLM_unit⟩

end CliffordCounterexample

section AdditionalWitnesses

/-- Non-degenerate intended-domain witness for `lem_stinespring`: on the non-scalar commutative
unital C⋆-algebra $A = \mathbb{C}^2$ (`Fin 2 → ℂ`) and $H = \mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`), the coordinate-multiplier $\star$-homomorphism
$\Psi(a)u = (a_0 u_0, a_1 u_1)$ is completely bounded with $\|\Psi\|_{\mathrm{cb}} = 1$ and
admits a Paulsen--Stinespring dilation $\Psi(a) = V_1^* \pi(a) V_2$ via `lem_stinespring`. -/
theorem lem_stinespring_witness :
    let A := Fin 2 → ℂ
    let H := EuclideanSpace ℂ (Fin 2)
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ∃ Ψ : CompletelyBoundedMap ℂ A (H →L[ℂ] H),
      ‖Ψ‖ = 1 ∧
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V₁ V₂ : H →L[ℂ] K),
        Isometry V₁ ∧ Isometry V₂ ∧
          ∀ a : A, Ψ a = V₁.adjoint.comp ((π a).comp V₂) := by
  intro A H _ _
  let x : Fin 2 → H := fun k ↦ EuclideanSpace.single k (1 : ℂ)
  let Φ : A →L[ℂ] (H →L[ℂ] H) := rankOneSumCLM x x
  have hPhi_apply : ∀ (a : A) (u : H) (j : Fin 2), (Φ a u).ofLp j = a j * u.ofLp j := by
    intro a u j
    rw [rankOneSumCLM_apply, Fin.sum_univ_two]
    dsimp [x]
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    fin_cases j <;> simp
  have hPhi_norm_le : ∀ a : A, ‖Φ a‖ ≤ ‖a‖ := fun a ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun u ↦ ?_
    have hsq : ‖Φ a u‖ ^ 2 ≤ (‖a‖ * ‖u‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq (Φ a u), EuclideanSpace.norm_sq_eq u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hPhi_apply, norm_mul, mul_pow]
      gcongr
      exact norm_le_pi_norm a j
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg u))).mp hsq
  have hPhi_starHom : ∃ π₀ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H), π₀.toContinuousLinearMap = Φ := by
    let π₀ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
      { toFun := Φ
        map_mul' := fun a b ↦ by
          ext u j
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPhi_apply,
            hPhi_apply, hPhi_apply]
          change (a * b) j * u.ofLp j = a j * (b j * u.ofLp j)
          rw [Pi.mul_apply, mul_assoc]
        map_zero' := map_zero Φ
        map_add' := map_add Φ
        map_smul' := map_smul Φ
        map_star' := fun a ↦ by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
          intro u v
          rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [hPhi_apply, RCLike.inner_apply, map_mul, starRingEnd_apply]
          rw [Pi.star_apply a 0, Pi.star_apply a 1, star_star (a 0), star_star (a 1)]
          ring }
    have hcoe : π₀.toContinuousLinearMap = Φ := by
      ext a u
      rfl
    exact ⟨π₀, hcoe⟩
  obtain ⟨π₀, hπ₀⟩ := hPhi_starHom
  have hmat : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) A),
      OperatorSpace.matrixNorm ℂ n n (M.map Φ) ≤ 1 * OperatorSpace.matrixNorm ℂ n n M := by
    intro n M
    rw [one_mul, ← hπ₀]
    have hcc := NonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap π₀
    exact (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le
      π₀.toContinuousLinearMap).mp hcc n n M
  let Ψ : CompletelyBoundedMap ℂ A (H →L[ℂ] H) :=
    CompletelyBoundedMap.mkOfBound Φ 1 zero_le_one hmat
  have hΨ_norm : ‖Ψ‖ = 1 := by
    refine le_antisymm (CompletelyBoundedMap.norm_mkOfBound_le Φ 1 zero_le_one hmat) ?_
    let a : A := fun _ ↦ 1
    let u : H := EuclideanSpace.single 0 (1 : ℂ)
    have ha_norm : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [a]
    have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [PiLp.norm_single, norm_one]
    have hPhi_au : Φ a u = u := by
      ext j
      rw [hPhi_apply]
      simp [a]
    have h1 : (1 : ℝ) ≤ ‖Φ‖ := by
      calc (1 : ℝ) = ‖u‖ := hu_norm.symm
        _ = ‖Φ a u‖ := by rw [hPhi_au]
        _ ≤ ‖Φ a‖ * ‖u‖ := (Φ a).le_opNorm u
        _ ≤ (‖Φ‖ * ‖a‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (Φ.le_opNorm a) (norm_nonneg u)
        _ ≤ (‖Φ‖ * 1) * 1 := by rw [hu_norm]; gcongr
        _ = ‖Φ‖ := by ring
    exact h1.trans (by
      simpa [Ψ, CompletelyBoundedMap.toContinuousLinearMap_mkOfBound] using Ψ.norm_coe_le_norm)
  exact ⟨Ψ, hΨ_norm, lem_stinespring Ψ hΨ_norm⟩

/-- Non-degenerate intended-domain witness for `thm_main_2`: on $H = \mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`) with $n = 2$, $x_0 = 2 e_0$, $y_0 = \tfrac{1}{2} e_0$, $x_1 = 0$,
$y_1 = e_1$ (exercising both nonzero and zero vectors), the bound in `\eqref{eq:2.2}` holds with
$C = 1 > 0$, and `thm_main_2` provides a valid rescaling. -/
theorem thm_main_2_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let x : Fin 2 → H := ![(2 : ℂ) • EuclideanSpace.single 0 (1 : ℂ), 0]
    let y : Fin 2 → H := ![(2⁻¹ : ℂ) • EuclideanSpace.single 0 (1 : ℂ),
      EuclideanSpace.single 1 (1 : ℂ)]
    (∀ (u : H) (ε : Fin 2 → ℂ), (∀ k : Fin 2, ‖ε k‖ ≤ 1) →
      ‖∑ k : Fin 2, ε k • (⟪y k, u⟫_ℂ • x k)‖ ≤ 1 * ‖u‖) ∧
      ∃ K : ℝ, 0 < K ∧ ∃ α : Fin 2 → ℂ, (∀ k : Fin 2, α k ≠ 0) ∧
        InnerProductSpace.IsBesselFamily ℂ (fun k ↦ α k • x k) (1 * K) ∧
        InnerProductSpace.IsBesselFamily ℂ (fun k ↦ (star (α k))⁻¹ • y k) (1 * K) := by
  intro H x y
  have hBound : ∀ (u : H) (ε : Fin 2 → ℂ), (∀ k : Fin 2, ‖ε k‖ ≤ 1) →
      ‖∑ k : Fin 2, ε k • (⟪y k, u⟫_ℂ • x k)‖ ≤ 1 * ‖u‖ := by
    intro u ε hε
    rw [one_mul, Fin.sum_univ_two]
    dsimp [x, y]
    simp only [smul_zero, add_zero]
    rw [inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      smul_smul, smul_smul]
    have hcoeff : ε 0 * ((starRingEnd ℂ) (2⁻¹ : ℂ) * u.ofLp 0) * (2 : ℂ) = ε 0 * u.ofLp 0 := by
      have hconj : (starRingEnd ℂ) (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
        rw [map_inv₀, Complex.conj_ofNat]
      rw [hconj]
      ring
    rw [hcoeff, norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul]
    calc ‖ε 0‖ * ‖u.ofLp 0‖ ≤ 1 * ‖u‖ :=
          mul_le_mul (hε 0) (PiLp.norm_apply_le u 0) (norm_nonneg _) zero_le_one
      _ = ‖u‖ := one_mul _
  obtain ⟨K, hKpos, hMain⟩ := thm_main_2
  obtain ⟨α, hαne, hxB, hyB⟩ := hMain H 2 x y zero_lt_one hBound
  exact ⟨hBound, K, hKpos, α, hαne, hxB, hyB⟩

/-- Non-degenerate infinite-dimensional witness for `thm_main_1`: on
$H = \ell^2(\mathbb{N}, \mathbb{C})$, the biorthogonal system
$x_k = (k+1)e_k$ and $y_k = (k+1)^{-1} e_k$ satisfies unconditional series convergence
$\sum_{k=0}^\infty \langle y_k, u\rangle x_k$ for all $u \in H$ while $\{x_k\}$ is not a Bessel
sequence for any bound $B$, and `thm_main_1` produces nonzero rescaling scalars $\alpha_k$ making
both $\{\alpha_k x_k\}$ and $\{\overline{\alpha}_k^{-1} y_k\}$ Bessel families. -/
theorem thm_main_1_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let x : ℕ → H := fun k ↦ ((k + 1 : ℕ) : ℂ) • lp.single 2 k (1 : ℂ)
    let y : ℕ → H := fun k ↦ (((k + 1 : ℕ) : ℂ)⁻¹) • lp.single 2 k (1 : ℂ)
    (∀ u : H, Summable (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k)) ∧
      (∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily ℂ x B) ∧
      (∃ α : ℕ → ℂ, (∀ k : ℕ, α k ≠ 0) ∧
        ∃ B : ℝ, 0 < B ∧
          InnerProductSpace.IsBesselFamily ℂ (fun k ↦ α k • x k) B ∧
          InnerProductSpace.IsBesselFamily ℂ (fun k ↦ (star (α k))⁻¹ • y k) B) := by
  intro H x y
  have hConv : ∀ u : H, Summable (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k) := by
    intro u
    have hterm : (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k) = (fun k : ℕ ↦ u k • lp.single 2 k (1 : ℂ)) := by
      funext k
      have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hconj : (starRingEnd ℂ) (((k + 1 : ℕ) : ℂ)⁻¹) = (((k + 1 : ℕ) : ℂ)⁻¹) := by
        rw [map_inv₀, Complex.conj_natCast]
      dsimp [x, y]
      rw [inner_smul_left, hconj, lp.inner_single_left, smul_smul]
      simp only [RCLike.inner_apply, map_one, mul_one]
      congr 1
      field_simp [hk_ne]
    rw [hterm]
    let b : HilbertBasis ℕ ℂ H := default
    have hbk : ∀ k : ℕ, b k = lp.single 2 k (1 : ℂ) := fun k ↦ by
      rw [← HilbertBasis.repr_symm_single b k]; rfl
    have hb_repr : ∀ k : ℕ, b.repr u k = u k := fun k ↦ by
      rw [HilbertBasis.repr_apply_apply, hbk k, lp.inner_single_left]; simp
    have hsum : HasSum (fun k : ℕ ↦ u k • lp.single 2 k (1 : ℂ)) u := by
      simpa only [hb_repr, hbk] using b.hasSum_repr u
    exact hsum.summable
  have hNotBessel : ∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily ℂ x B := by
    intro B hB
    obtain ⟨N, hN⟩ := exists_nat_gt B
    let u : H := lp.single 2 N (1 : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    have hle := hB.tsum_le u
    have hsingle : ‖⟪x N, u⟫_ℂ‖ ^ 2 ≤ ∑' k : ℕ, ‖⟪x k, u⟫_ℂ‖ ^ 2 :=
      (hB.summable u).le_tsum N (fun _ _ ↦ sq_nonneg _)
    have hinnerN : ‖⟪x N, u⟫_ℂ‖ ^ 2 = (N + 1 : ℝ) ^ 2 := by
      dsimp [x, u]; rw [inner_smul_left, lp.inner_single_left]; simp; norm_cast
    rw [hu_norm, one_pow, mul_one] at hle
    have hle' : (N + 1 : ℝ) ^ 2 ≤ B := hinnerN ▸ hsingle.trans hle
    nlinarith
  exact ⟨hConv, hNotBessel, thm_main_1 x y hConv⟩

/-- Boundary-tightness counterexample for `thm_main_2`: when $C = 0$ (and $x_0 = 0, y_0 \ne 0$
on $H = \mathbb{C}^1$), the hypothesis `\eqref{eq:2.2}` holds with $C = 0$, yet no nonzero
rescaling scalar $\alpha_0 \in \mathbb{C}$ makes $\{\overline{\alpha}_0^{-1} y_0\}$ a $0$-Bessel
family. This shows why `thm_main_2` requires $0 < C$ (matching Section 1.1) while
`thm_main_2_nonzero` allows $0 \le C$. -/
theorem thm_main_2_zero_counterexample :
    let H := EuclideanSpace ℂ (Fin 1)
    let x : Fin 1 → H := fun _ ↦ 0
    let y : Fin 1 → H := fun _ ↦ EuclideanSpace.single 0 (1 : ℂ)
    (∀ (u : H) (ε : Fin 1 → ℂ), (∀ k : Fin 1, ‖ε k‖ ≤ 1) →
      ‖∑ k : Fin 1, ε k • (⟪y k, u⟫_ℂ • x k)‖ ≤ (0 : ℝ) * ‖u‖) ∧
      ¬ ∃ α : Fin 1 → ℂ, (∀ k : Fin 1, α k ≠ 0) ∧
        InnerProductSpace.IsBesselFamily ℂ (fun k ↦ α k • x k) (2 * (0 : ℝ)) ∧
        InnerProductSpace.IsBesselFamily ℂ (fun k ↦ (star (α k))⁻¹ • y k) (2 * (0 : ℝ)) := by
  intro H x y
  refine ⟨fun u ε _ ↦ by simp [x], ?_⟩
  rintro ⟨α, hαne, _, hyB⟩
  rw [mul_zero, InnerProductSpace.isBesselFamily_iff] at hyB
  have hu := (hyB.2 (EuclideanSpace.single 0 (1 : ℂ))).2
  rw [zero_mul, (hasSum_fintype _).tsum_eq, Fin.sum_univ_one] at hu
  have hne0 : (star (α 0))⁻¹ ≠ 0 := inv_ne_zero (star_ne_zero.mpr (hαne 0))
  have hval : ‖⟪(star (α 0))⁻¹ • y 0, EuclideanSpace.single 0 (1 : ℂ)⟫_ℂ‖ ^ 2 =
      ‖(α 0)⁻¹‖ ^ 2 := by
    dsimp [y]
    rw [inner_smul_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  rw [hval] at hu
  have hpos : 0 < ‖(α 0)⁻¹‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero (hαne 0)))
  linarith

/-- Non-degenerate intended-domain witness for `thm_main_cb_rank_le` (`Remark 2`): on
$H = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) with $n = 1$ and $r = 2$, the unital map
$\Phi(a) = a(0)\,\mathrm{id}_H$ has $\mathrm{rank}\,\Phi(e_0) = 2 > 1$ (genuinely outside the
rank-$1$ theorem `thm_main_cb_two`) and is completely bounded with
$\|\Phi\|_{\mathrm{cb}} \le 2\sqrt{2}\,\|\Phi\|$ via `thm_main_cb_rank_le`. -/
theorem thm_main_cb_rank_le_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let Φ : (Fin 1 → ℂ) →L[ℂ] (H →L[ℂ] H) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.proj 0) (ContinuousLinearMap.id ℂ H)
    ‖Φ‖ = 1 ∧
      Module.rank ℂ (LinearMap.range (Φ (Pi.single 0 1)).toLinearMap) = 2 ∧
      Φ.IsCompletelyBounded ℂ ∧
      ∃ Ψ : CompletelyBoundedMap ℂ (Fin 1 → ℂ) (H →L[ℂ] H),
        Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ (2 * √(2 : ℝ)) * ‖Φ‖ := by
  intro H Φ
  have hSingle : Φ (Pi.single 0 1) = ContinuousLinearMap.id ℂ H := by
    ext u j
    simp [Φ]
  have hRank : Module.rank ℂ (LinearMap.range (Φ (Pi.single 0 1)).toLinearMap) = 2 := by
    rw [hSingle]
    have hrange : LinearMap.range (ContinuousLinearMap.id ℂ H).toLinearMap = ⊤ := by
      refine top_le_iff.mp fun u _ ↦ ⟨u, rfl⟩
    rw [hrange, rank_top, ← Module.finrank_eq_rank ℂ H, finrank_euclideanSpace_fin]
    norm_num
  have hNorm : ‖Φ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun u ↦ ?_
      change ‖a 0 • u‖ ≤ ‖a‖ * ‖u‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a 0) (norm_nonneg u)
    · let u : H := EuclideanSpace.single 0 (1 : ℂ)
      have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [PiLp.norm_single, norm_one]
      have hsingle_norm : ‖(Pi.single 0 1 : Fin 1 → ℂ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
          fin_cases k; simp
      calc (1 : ℝ) = ‖u‖ := hu_norm.symm
        _ = ‖Φ (Pi.single 0 1) u‖ := by rw [hSingle, ContinuousLinearMap.id_apply]
        _ ≤ ‖Φ (Pi.single 0 1)‖ * ‖u‖ := (Φ (Pi.single 0 1)).le_opNorm u
        _ ≤ (‖Φ‖ * ‖(Pi.single 0 1 : Fin 1 → ℂ)‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (Φ.le_opNorm _) (norm_nonneg u)
        _ ≤ (‖Φ‖ * 1) * 1 := by rw [hu_norm]; gcongr
        _ = ‖Φ‖ := by ring
  have hRankLe : ∀ k : Fin 1,
      Module.rank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) ≤ (2 : Cardinal) := by
    intro k
    fin_cases k
    exact le_of_eq hRank
  obtain ⟨hcb, Ψ, hΨeq, hΨnorm⟩ := thm_main_cb_rank_le Φ hRankLe
  exact ⟨hNorm, hRank, hcb, Ψ, hΨeq, hΨnorm⟩

end AdditionalWitnesses

end Papers.arxiv_2508_02802
