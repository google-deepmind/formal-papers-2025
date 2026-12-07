module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.AlphaStableTailBounds
public import Papers.arxiv_2503_02627.IteratedConvExpand
public import Papers.arxiv_2503_02627.VarianceAsymptotics

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Papers.arxiv_2503_02627.GaussianDimThreeHeavyTail
import Papers.arxiv_2503_02627.PartitionCombinatorics

/-!
# Non-Gaussian Bounded-Variance Limit in Dimension $1$ ($\alpha = 1$, Section 4.1)

Formalizes Section 4.1 (lines 585–645 of `main.tex`) of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.sum_factorial_card_finpartition_le`: Fubini / ordered Bell
  factorial upper bound $\sum_Q |Q|! \le m! \, 2^m$ on partitions of `Fin m`.
- `Papers.arxiv_2503_02627.thm_no_clt_alpha_1_part1`,
  `Papers.arxiv_2503_02627.thm_no_clt_alpha_1_dim_one_part1`: weak convergence of
  $T_r^0 - r \int_{\mathbb{R}} f(x)\,\mathrm{d}x$ toward a moment-determinate limit when
  $1 - \varphi(x) \sim c|x|$ ($c > 0$).
- `Papers.arxiv_2503_02627.gaussianSchwartz1D`,
  `Papers.arxiv_2503_02627.thm_no_clt_alpha_1_part2`,
  `Papers.arxiv_2503_02627.thm_no_clt_alpha_1`,
  `Papers.arxiv_2503_02627.thm_no_clt_alpha_1_dim_one`: non-Gaussianity of the limit when
  $f(x) = e^{-x^2}$ via strict positivity of $\kappa_4 = \frac{c}{4\pi}(8\sqrt{3} - 12) > 0$.

## Source correspondence

- `main.tex`:
  - Theorem 4.1, Theorem 4.1(1) (lines 589–593, 597–632):
    `sum_factorial_card_finpartition_le`, `thm_no_clt_alpha_1_part1`,
    `thm_no_clt_alpha_1_dim_one_part1`.
  - Theorem 4.1(2) (lines 594, 633–641): `gaussianSchwartz1D`,
    `thm_no_clt_alpha_1_part2`, `thm_no_clt_alpha_1`, `thm_no_clt_alpha_1_dim_one`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Ordered Bell / Fubini Factorial Partition Bound -/

private lemma sum_factorial_card_finpartition_rec {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) : (∑ Q : Finpartition S, (Q.parts.card.factorial : ℝ)) =
      ∑ B ∈ S.powerset.filter Finset.Nonempty,
        ∑ Q' : Finpartition (S \ B), (Q'.parts.card.factorial : ℝ) := by
  classical
  let T := S.powerset.filter Finset.Nonempty
  have hrow (Q : Finpartition S) : (Q.parts.card.factorial : ℝ) =
      ∑ B ∈ T, if B ∈ Q.parts then ((Q.parts.card - 1).factorial : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fun B hB ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Q.le hB), Q.nonempty_of_mem_parts hB⟩, Finset.sum_const,
      nsmul_eq_mul, ← Nat.cast_mul,
      Nat.mul_factorial_pred (Finset.card_pos.mpr (Q.parts_nonempty hS.ne_empty)).ne']
  rw [Finset.sum_congr rfl fun Q _ ↦ hrow Q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  obtain ⟨hBS, hBne⟩ := Finset.mem_filter.mp hB
  have hnot (Q' : Finpartition (S \ B)) : B ∉ Q'.parts := fun hm ↦
    let ⟨_, hx⟩ := hBne; (Finset.mem_sdiff.mp (Q'.le hm hx)).2 hx
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij' (fun Q' _ ↦ Q'.extend hBne.ne_empty Finset.sdiff_disjoint
      (Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hBS)))
    (fun Q hQ ↦ Q.ofSubset (Finset.erase_subset B Q.parts) (Finset.ext fun x ↦ by
      have hBQ := (Finset.mem_filter.mp hQ).2
      simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨fun ⟨I, ⟨hIB, hIQ⟩, hxI⟩ ↦ ⟨Q.le hIQ hxI, fun hxB ↦
        hIB (Q.eq_of_mem_parts hIQ hBQ hxI hxB)⟩, fun ⟨hxS, hxB⟩ ↦ ⟨Q.part x,
        ⟨fun hEq ↦ hxB (hEq ▸ Q.mem_part_self.mpr hxS), Q.part_mem.mpr hxS⟩,
        Q.mem_part_self.mpr hxS⟩⟩))
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun Q' _ ↦ Finpartition.ext (by simp [hnot Q']))
    (fun Q hQ ↦ Finpartition.ext (by simp [Finset.insert_erase (Finset.mem_filter.mp hQ).2]))
    (fun Q' _ ↦ by rw [Finpartition.extend_parts, Finset.card_insert_of_notMem (hnot Q')]; simp)

private lemma sum_factorial_card_finpartition_set_le {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (S : Finset α), S.card = k →
      (∑ Q : Finpartition S, (Q.parts.card.factorial : ℝ)) ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k := by
  have hgeom (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, (2 : ℝ)⁻¹ ^ j = 1 - (2 : ℝ)⁻¹ ^ n := by
    induction n with
    | zero => simp | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro S hS; rcases eq_or_ne k 0 with rfl | hk0
    · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
      rw [show (Finset.univ : Finset (Finpartition (∅ : Finset α))) = {Finpartition.empty _} by
        ext Q; simp [Finpartition.ext_iff, Finpartition.parts_eq_empty_iff.mpr rfl]]; simp
    · let T := S.powerset.filter Finset.Nonempty
      have hT : T = (Finset.Icc 1 k).biUnion S.powersetCard := Finset.ext fun B ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
          Finset.mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨B.card, ⟨h2.card_pos, (Finset.card_le_card h1).trans hS.le⟩, h1,
          rfl⟩, fun ⟨j, ⟨hj1, _⟩, h1, h2⟩ ↦ ⟨h1, Finset.card_pos.mp (h2 ▸ hj1)⟩⟩
      rw [sum_factorial_card_finpartition_rec (Finset.card_pos.mp (by omega))]
      calc _ ≤ ∑ B ∈ T, ((k - B.card).factorial : ℝ) * (2 : ℝ) ^ (k - B.card) :=
            Finset.sum_le_sum fun B hB ↦ by
              obtain ⟨hBS, hBne⟩ := Finset.mem_filter.mp hB; have := hBne.card_pos
              have hc : (S \ B).card = k - B.card :=
                hS ▸ Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hBS)
              exact hc ▸ ih (S \ B).card (by omega) (S \ B) rfl
        _ = ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * ((k - j).factorial : ℝ) *
              (2 : ℝ) ^ (k - j) := by
            rw [hT, Finset.sum_biUnion fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
              hij ((Finset.mem_powersetCard.mp h1).2.symm.trans
                (Finset.mem_powersetCard.mp h2).2)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_congr rfl fun _ hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2],
              Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hS, mul_assoc]
        _ ≤ ∑ j ∈ Finset.Icc 1 k, (k.factorial : ℝ) * (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ j :=
            Finset.sum_le_sum fun j hj ↦ by
              have hjk := (Finset.mem_Icc.mp hj).2
              have hch : (k.choose j * j.factorial * (k - j).factorial : ℝ) = k.factorial := by
                exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
              rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)]
              exact (le_mul_of_one_le_right (by positivity)
                (mod_cast Nat.factorial_pos j : (1 : ℝ) ≤ j.factorial)).trans_eq
                (by rw [← hch, show (2 : ℝ) ^ k = 2 ^ (k - j) * 2 ^ j by
                  rw [← pow_add, Nat.sub_add_cancel hjk]]; ring)
        _ ≤ _ := by
            rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity)
              ((hgeom k).le.trans (sub_le_self 1 (by positivity)))

/-- Ordered Bell / Fubini factorial partition bound for all $m \in \mathbb{N}$:
$$\sum_{Q \in \mathcal{P}(\{0, \dots, m-1\})} |Q|! \le m! \, 2^m.$$ -/
theorem sum_factorial_card_finpartition_le (m : ℕ) :
    (∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
      (Q.parts.card.factorial : ℝ)) ≤ (m.factorial : ℝ) * (2 : ℝ) ^ m :=
  sum_factorial_card_finpartition_set_le m (Finset.univ : Finset (Fin m)) (by simp)

/-! ### 2. $L^2$ Weighted Fourier Derivative Bound -/

private lemma norm_euclideanOne (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [← euclideanOneEquiv.norm_map y, euclideanOneEquiv_apply, Real.norm_eq_abs]

private lemma integrable_norm_sq_schwartz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : 𝓢(E, F)) : Integrable (fun x : E ↦ ‖S x‖ ^ 2) volume :=
  ((S.integrable (μ := (volume : Measure E))).norm.const_mul (SchwartzMap.seminorm ℝ 0 0 S)).mono'
    (S.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ S x) (norm_nonneg _))

private lemma sq_schwartz_le_seminorm_sq (f : 𝓢(ℝ, ℝ)) (t : ℝ) :
    f t ^ 2 ≤ (SchwartzMap.seminorm ℝ 0 0 f) ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f t) 2

private lemma l2_norm_mul_fourierPaperReal_powSchwartz_sq_le (f : 𝓢(ℝ, ℝ)) (b : ℕ) (hb : 1 ≤ b) :
    ∫ y : EuclideanSpace ℝ (Fin 1),
        (‖y‖ * ‖fourierPaperReal (powSchwartz (schwartzOneEquiv.symm f) b hb) y‖) ^ 2 ≤
      ((2 * Real.pi)⁻¹ * (b : ℝ) * (SchwartzMap.seminorm ℝ 0 0 f) ^ (b - 1)) ^ 2 *
        ∫ t : ℝ, deriv f t ^ 2 := by
  let f₁ := schwartzOneEquiv.symm f; let g := powSchwartz f₁ b hb; let gℂ := toComplexSchwartz g
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let M_f := SchwartzMap.seminorm ℝ 0 0 f
  have hLHS : ∫ y : EuclideanSpace ℝ (Fin 1), ‖(𝓕 (LineDeriv.lineDerivOp e₀ gℂ)) y‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ∫ y, (‖y‖ * ‖fourierPaperReal g y‖) ^ 2 := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have htg : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, e₀⟫) :=
      ((innerSL ℝ).flip e₀).hasTemperateGrowth
    dsimp only; rw [SchwartzMap.fourier_lineDerivOp_eq gℂ e₀, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul, norm_mul, norm_mul,
      norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      norm_smul, Real.norm_eq_abs,
      show ⟪y, e₀⟫ = y 0 by simp [e₀, EuclideanSpace.inner_single_right], ← norm_euclideanOne y,
      SchwartzMap.fourier_coe, norm_fourierPaperReal,
      show (gℂ : _ → ℂ) = fun z ↦ (g z : ℂ) from funext (toComplexSchwartz_apply g)]; ring
  have hRHS : ∫ x : EuclideanSpace ℝ (Fin 1), ‖(LineDeriv.lineDerivOp e₀ gℂ) x‖ ^ 2 ≤
      (b : ℝ) ^ 2 * M_f ^ (2 * (b - 1)) * ∫ t : ℝ, deriv f t ^ 2 := by
    have hmp := euclideanOneEquiv.measurePreserving
    have hint_df : Integrable (fun t : ℝ ↦ deriv f t ^ 2) volume := by
      simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv, Real.norm_eq_abs,
        sq_abs] using integrable_norm_sq_schwartz (LineDeriv.lineDerivOp (1 : ℝ) f)
    refine (integral_mono (integrable_norm_sq_schwartz (LineDeriv.lineDerivOp e₀ gℂ))
      (((hmp.integrable_comp_emb euclideanOneEquiv.toHomeomorph.measurableEmbedding).mpr
        hint_df).const_mul ((b : ℝ) ^ 2 * M_f ^ (2 * (b - 1)))) fun x ↦ ?_).trans_eq (by
      rw [integral_const_mul]; congr 1; exact hmp.integral_comp
        euclideanOneEquiv.toHomeomorph.measurableEmbedding (fun t : ℝ ↦ deriv f t ^ 2))
    have hderiv : (LineDeriv.lineDerivOp e₀ gℂ) x = (((b : ℝ) *
        f (euclideanOneEquiv x) ^ (b - 1) * deriv f (euclideanOneEquiv x) : ℝ) : ℂ) := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, show (gℂ : _ → ℂ) = Complex.ofRealCLM ∘
          ((fun t : ℝ ↦ t ^ b) ∘ f) ∘ (euclideanOneEquiv : _ → ℝ) from by ext u; simp [gℂ, g, f₁],
        (Complex.ofRealCLM.hasFDerivAt.comp x (((hasDerivAt_pow b (f (euclideanOneEquiv x))).comp
          (euclideanOneEquiv x) f.differentiableAt.hasDerivAt).comp_hasFDerivAt x
          euclideanOneEquiv.toContinuousLinearMap.hasFDerivAt)).fderiv]; simp [e₀]
    rw [hderiv, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      pow_right_comm _ (b - 1) 2, pow_mul M_f 2 (b - 1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (sq_schwartz_le_seminorm_sq f _) _) (sq_nonneg _)) (sq_nonneg _)
  exact ((le_div_iff₀' (by positivity : 0 < (2 * Real.pi) ^ 2)).mpr (hLHS ▸
    (SchwartzMap.integral_norm_sq_fourier _).le.trans hRHS)).trans_eq (by rw [pow_mul]; ring)

private lemma norm_integral_mul_fourierPaperReal_powSchwartz_le (f : 𝓢(ℝ, ℝ)) {m b : ℕ}
    (hb : 1 ≤ b) (hmb : 1 ≤ m - b) :
    ‖∫ y : EuclideanSpace ℝ (Fin 1), (‖y‖ : ℂ) *
        starRingEnd ℂ (fourierPaperReal (powSchwartz (schwartzOneEquiv.symm f) b hb) y) *
        fourierPaperReal (powSchwartz (schwartzOneEquiv.symm f) (m - b) hmb) y‖ ≤
      (2 * Real.pi)⁻¹ * (b : ℝ) * (SchwartzMap.seminorm ℝ 0 0 f) ^ (m - 2) *
        (∫ t : ℝ, deriv f t ^ 2) ^ (1 / 2 : ℝ) * (∫ t : ℝ, f t ^ 2) ^ (1 / 2 : ℝ) := by
  let f₁ := schwartzOneEquiv.symm f; let M_f := SchwartzMap.seminorm ℝ 0 0 f
  let gb := powSchwartz f₁ b hb; let gmb := powSchwartz f₁ (m - b) hmb
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ * ‖fourierPaperReal gb y‖
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖fourierPaperReal gmb y‖
  have hu : MemLp u 2 volume := (memLp_two_iff_integrable_sq (continuous_norm.mul
      (continuous_fourierPaperReal_schwartz gb).norm).aestronglyMeasurable).mpr <| by
    rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le gb 0 with ⟨M₀, _, hM₀⟩
    refine ((integrable_pow_mul_norm_fourierPaperReal_schwartz gb 2).const_mul M₀).mono'
      ((continuous_norm.mul (continuous_fourierPaperReal_schwartz gb).norm).pow
        2).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.mul_apply, show (‖y‖ * ‖fourierPaperReal gb y‖) ^ 2
        = ‖fourierPaperReal gb y‖ * (‖y‖ ^ 2 * ‖fourierPaperReal gb y‖) by ring]
    exact mul_le_mul_of_nonneg_right (by simpa using hM₀ y) (by positivity)
  have hv : MemLp v 2 volume := (memLp_two_iff_integrable_sq (continuous_fourierPaperReal_schwartz
    gmb).norm.aestronglyMeasurable).mpr (integrable_norm_sq_fourierPaperReal gmb)
  have hv_sq : ∫ y, v y ^ 2 ≤ (M_f ^ (m - b - 1)) ^ 2 * ∫ t : ℝ, f t ^ 2 := by
    rw [show ∫ y, v y ^ 2 = ∫ t : ℝ, (f t ^ (m - b)) ^ 2 from by
      simpa only [v, integral_norm_sq_fourierPaperReal gmb, gmb, f₁, powSchwartz_apply,
        schwartzOneEquiv_symm_apply, euclideanOneEquiv_apply] using
        euclideanOneEquiv.measurePreserving.integral_comp
        euclideanOneEquiv.toHomeomorph.measurableEmbedding (fun t : ℝ ↦ (f t ^ (m - b)) ^ 2),
      ← integral_const_mul]
    refine integral_mono (by simpa only [Real.norm_eq_abs, sq_abs, powSchwartz_apply] using
        integrable_norm_sq_schwartz (powSchwartz f (m - b) hmb)) (Integrable.const_mul
      (by simpa only [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_schwartz f) _) fun t ↦ ?_
    rw [show (f t ^ (m - b)) ^ 2 = (f t ^ 2) ^ (m - b - 1) * f t ^ 2 by
      rw [← pow_right_comm, ← pow_succ, Nat.sub_add_cancel hmb], pow_right_comm M_f]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
      (sq_schwartz_le_seminorm_sq f t) _) (sq_nonneg _)
  have hrt {A B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (h : A ≤ B ^ 2 * C) :
      A ^ (1 / 2 : ℝ) ≤ B * C ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by rwa [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hC]⟩
  calc _ ≤ ∫ y, u y * v y := (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (Eventually.of_forall fun y ↦ by dsimp only; rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg y), RCLike.norm_conj, mul_assoc]))
    _ ≤ (∫ y, u y ^ 2) ^ (1 / 2 : ℝ) * (∫ y, v y ^ 2) ^ (1 / 2 : ℝ) := by
        simpa only [Real.rpow_two] using integral_mul_le_Lp_mul_Lq_of_nonneg
          Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (by simpa only [ENNReal.ofReal_ofNat]
            using hu) (by simpa only [ENNReal.ofReal_ofNat] using hv)
    _ ≤ ((2 * Real.pi)⁻¹ * (b : ℝ) * M_f ^ (b - 1) * (∫ t : ℝ, deriv f t ^ 2) ^ (1 / 2 : ℝ)) *
          (M_f ^ (m - b - 1) * (∫ t : ℝ, f t ^ 2) ^ (1 / 2 : ℝ)) :=
        mul_le_mul (hrt (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
          (l2_norm_mul_fourierPaperReal_powSchwartz_sq_le f b hb)) (hrt (by positivity)
          (integral_nonneg fun _ ↦ sq_nonneg _) hv_sq) (by positivity) (by positivity)
    _ = _ := by rw [show m - 2 = (b - 1) + (m - b - 1) by omega, pow_add]; ring

/-! ### 3. Non-Gaussian Limit Existence and Moment Determinacy (Part 1) -/

private lemma finpartition_parts_pos {m : ℕ} (hm : 1 ≤ m)
    (Q : Finpartition (Finset.univ : Finset (Fin m))) : 1 ≤ Q.parts.card :=
  Finset.one_le_card.mpr (Q.parts_nonempty (Finset.card_pos.mp (by simpa)).ne_empty)

private lemma lift1D_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℤ → Ω → ℝ}
    (hξ : iIndepFun ξ P) :
    iIndepFun (fun (x : Fin 1 → ℤ) ω ↦ euclideanOneEquiv.symm (ξ (x 0) ω)) P :=
  (hξ.precomp (Equiv.funUnique (Fin 1) ℤ).injective).comp (fun _ ↦ euclideanOneEquiv.symm)
    fun _ ↦ euclideanOneEquiv.symm.continuous.measurable

private lemma lift1D_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℤ → Ω → ℝ}
    (hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) (x : Fin 1 → ℤ) :
    IdentDistrib (fun ω ↦ euclideanOneEquiv.symm (ξ (x 0) ω))
      (fun ω ↦ euclideanOneEquiv.symm (ξ 0 ω)) P P :=
  (hξ (x 0)).comp euclideanOneEquiv.symm.continuous.measurable

private lemma nonStatLinearStat1D_eq_dim_one {Ω : Type*} (f : 𝓢(ℝ, ℝ)) (ξ : ℤ → Ω → ℝ) (r : ℝ) :
    nonStatLinearStat1D f ξ r = nonStatLinearStat (schwartzOneEquiv.symm f)
      (fun x ω ↦ euclideanOneEquiv.symm (ξ (x 0) ω)) r := by
  ext ω; rw [nonStatLinearStat_dim_one_eq, schwartzOneEquiv.apply_symm_apply]; congr 1; ext; simp

private lemma integral_schwartzOneEquiv_symm (f : 𝓢(ℝ, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin 1), schwartzOneEquiv.symm f x = ∫ x : ℝ, f x := by
  simpa [schwartzOneEquiv_symm_apply, euclideanOneEquiv_apply] using
    euclideanOneEquiv.measurePreserving.integral_comp
      euclideanOneEquiv.toHomeomorph.measurableEmbedding f

private noncomputable def partPowSchwartz {d m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (Q : Finpartition (Finset.univ : Finset (Fin m))) (i : Fin Q.parts.card) :
    𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  powSchwartz f (Q.parts.equivFin.symm i).1.card
    (Finset.one_le_card.mpr (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm i).2))

@[simp] private lemma partPowSchwartz_apply {d m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (Q : Finpartition (Finset.univ : Finset (Fin m))) (i : Fin Q.parts.card) (x) :
    partPowSchwartz f Q i x = f x ^ (Q.parts.equivFin.symm i).1.card := by simp [partPowSchwartz]

private lemma sum_card_parts_equiv {m : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin m))) :
    ∑ i : Fin Q.parts.card, (Q.parts.equivFin.symm i).1.card = m := by
  rw [Q.parts.equivFin.symm.sum_comp (fun b : Q.parts ↦ b.1.card),
    Finset.sum_coe_sort Q.parts Finset.card, Q.sum_card_parts, Finset.card_univ, Fintype.card_fin]

private lemma card_sub_part_pos {m : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin m)))
    (hQ : 2 ≤ Q.parts.card) (j : Fin Q.parts.card) :
    1 ≤ m - (Q.parts.equivFin.symm j).1.card := by
  obtain ⟨k, hk⟩ := @exists_ne _ (Fin.nontrivial_iff_two_le.mpr hQ) j
  have hs := (Finset.sum_le_sum_of_subset (Finset.subset_univ {k, j})).trans_eq
    (sum_card_parts_equiv Q); rw [Finset.sum_pair hk] at hs
  have := Finset.one_le_card.mpr (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm k).2); omega

private lemma prod_erase_partPowSchwartz {d m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (Q : Finpartition (Finset.univ : Finset (Fin m))) (hQ : 2 ≤ Q.parts.card)
    (j : Fin Q.parts.card) : (fun u ↦ ∏ i ∈ Finset.univ.erase j, partPowSchwartz f Q i u) =
      powSchwartz f (m - (Q.parts.equivFin.symm j).1.card) (card_sub_part_pos Q hQ j) := by
  ext u; have h := (Finset.add_sum_erase Finset.univ
    (fun i ↦ (Q.parts.equivFin.symm i).1.card) (Finset.mem_univ j)).trans
    (sum_card_parts_equiv Q)
  simp_rw [partPowSchwartz_apply, Finset.prod_pow_eq_pow_sum, powSchwartz_apply,
    show ∑ i ∈ Finset.univ.erase j, (Q.parts.equivFin.symm i).1.card =
      m - (Q.parts.equivFin.symm j).1.card by omega]

private noncomputable def alphaOneLimTerm (f₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) (c : ℝ)
    {m : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin m))) (j : Fin Q.parts.card) : ℂ :=
  (-(c : ℂ)) * ∫ y : EuclideanSpace ℝ (Fin 1), (‖y‖ : ℂ) *
    starRingEnd ℂ (fourierPaperReal (partPowSchwartz f₁ Q j) y) *
    fourierPaperReal (fun u ↦ ∏ i ∈ Finset.univ.erase j, partPowSchwartz f₁ Q i u) y

private noncomputable def alphaOneConvTerm (f₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ))
    (φ₁ : EuclideanSpace ℝ (Fin 1) → ℂ) {m : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin m)))
    (S : Finset (Fin Q.parts.card)) (r : ℝ) : ℂ :=
  (r : ℂ) * iteratedConv Q.parts.card (fun i y ↦ starRingEnd ℂ
    (fourierPaperReal (partPowSchwartz f₁ Q i) y) * if i ∈ S then (φ₁ (r⁻¹ • y) - 1) else 1) 0

private noncomputable def alphaOneLimCumulant (f : 𝓢(ℝ, ℝ)) (c : ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => 0
  | 2 => 2 * c * ∫ x, ‖fourierPaperReal (schwartzOneEquiv.symm f) x‖ ^ 2 * ‖x‖
  | m + 3 => (∑ n ∈ Finset.Icc 2 (m + 3), (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
      ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (m + 3))))).filter
        (fun Q ↦ Q.parts.card = n), ∑ j, alphaOneLimTerm (schwartzOneEquiv.symm f) c Q j).re

private lemma global_linear_bound_charFun1D {φ : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hφ0 : φ 0 = 1) (hφ_le : ∀ k, ‖φ k‖ ≤ 1) (hφ : HasCharFun1DAsymptotic φ 1 c) :
    ∃ C_φ > 0, ∀ k : ℝ, ‖φ k - 1‖ ≤ C_φ * |k| := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_ball_bound_of_hasCharFun1DAsymptotic zero_lt_one hc hφ0 hφ zero_lt_one
  refine ⟨max (2 * c) (2 / δ), by positivity, fun k ↦ ?_⟩
  rcases lt_or_ge |k| δ with hlt | hle
  · have hb := hδ k hlt; rw [Real.rpow_one, one_mul] at hb
    have h1 := (norm_sub_le (φ k - (1 - ((c * |k| : ℝ) : ℂ))) ((c * |k| : ℝ) : ℂ)).trans
      (add_le_add hb (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]))
    rw [show (φ k - (1 - ((c * |k| : ℝ) : ℂ))) - ((c * |k| : ℝ) : ℂ) = φ k - 1 by ring] at h1
    exact h1.trans (by rw [← two_mul, ← mul_assoc]; gcongr; exact le_max_left _ _)
  · have h2 : ‖φ k - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hφ_le k])
    exact h2.trans ((le_of_eq (by field_simp [hδ_pos.ne'] : (2 : ℝ) = (2 / δ) * δ)).trans
      (mul_le_mul (le_max_right _ _) hle hδ_pos.le (by positivity)))

private lemma integrable_conj_fourier_mul_sub_one {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ_cont : Continuous φ) (hφ_2 : ∀ z, ‖φ z - 1‖ ≤ 2) (r : ℝ) (p : Prop) [Decidable p] :
    Integrable (fun y ↦ starRingEnd ℂ (fourierPaperReal h y) *
      if p then (φ (r⁻¹ • y) - 1) else 1) volume :=
  ((integrable_conj_fourierPaperReal_schwartz h).norm.const_mul 2).mono'
    ((continuous_conj_fourierPaperReal_schwartz h).mul (by split_ifs <;>
      [exact (hφ_cont.comp (continuous_const_smul r⁻¹)).sub continuous_const;
       exact continuous_const])).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [norm_mul, RCLike.norm_conj, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by split_ifs <;> [exact hφ_2 _; norm_num]) (norm_nonneg _))

private lemma tendsto_singleton_iteratedConv_alpha_1 {c : ℝ} {φ₁ : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hφ_cont : Continuous φ₁) {C_φ : ℝ} (hC_φ : 0 ≤ C_φ) (hφ_lin : ∀ z, ‖φ₁ z - 1‖ ≤ C_φ * ‖z‖)
    (hφ_2 : ∀ z, ‖φ₁ z - 1‖ ≤ 2) (hφ_lim : ∀ y : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun r : ℝ ↦ (r : ℂ) * (φ₁ (r⁻¹ • y) - 1)) atTop (𝓝 ((-(c * ‖y‖) : ℝ) : ℂ)))
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) {m : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin m))) (hQ : 2 ≤ Q.parts.card)
    (j : Fin Q.parts.card) :
    Tendsto (fun r ↦ alphaOneConvTerm f₁ φ₁ Q {j} r) atTop (𝓝 (alphaOneLimTerm f₁ c Q j)) := by
  let pj := partPowSchwartz f₁ Q j
  let p_not_j := powSchwartz f₁ (m - (Q.parts.equivFin.symm j).1.card) (card_sub_part_pos Q hQ j)
  rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le pj 0 with ⟨M₀, hM₀_0, hM₀⟩
  rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le p_not_j 0 with ⟨M_p, _, hMp⟩
  have htend : Tendsto (fun r : ℝ ↦ ∫ y, starRingEnd ℂ (fourierPaperReal pj y) *
        ((r : ℂ) * (φ₁ (r⁻¹ • y) - 1)) * fourierPaperReal p_not_j y) atTop
      (𝓝 (∫ y, starRingEnd ℂ (fourierPaperReal pj y) * ((-(c * ‖y‖) : ℝ) : ℂ) *
        fourierPaperReal p_not_j y)) := tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ C_φ * M_p * (‖y‖ * ‖fourierPaperReal pj y‖)) (Eventually.of_forall fun r ↦
      (((continuous_conj_fourierPaperReal_schwartz _).mul (continuous_const.mul
        ((hφ_cont.comp (continuous_const_smul r⁻¹)).sub continuous_const))).mul
        (continuous_fourierPaperReal_schwartz p_not_j)).aestronglyMeasurable)
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ Eventually.of_forall fun y ↦ by
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      have hlin : r * ‖φ₁ (r⁻¹ • y) - 1‖ ≤ C_φ * ‖y‖ := (mul_le_mul_of_nonneg_left (hφ_lin _)
        hr.le).trans_eq (by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]; field_simp [hr.ne'])
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hlin (norm_nonneg _)) (by simpa using hMp y)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    (Integrable.const_mul (by simpa only [pow_one] using
      integrable_pow_mul_norm_fourierPaperReal_schwartz pj 1) (C_φ * M_p))
    (Eventually.of_forall fun y ↦ (tendsto_const_nhds.mul (hφ_lim y)).mul tendsto_const_nhds)
  refine (htend.congr fun r ↦ ?_).trans_eq (by
    congr 1; dsimp only [alphaOneLimTerm]; rw [prod_erase_partPowSchwartz f₁ Q hQ j,
      ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Complex.ofReal_neg, Complex.ofReal_mul]; ring))
  dsimp only [alphaOneConvTerm]
  rw [show (fun i y ↦ starRingEnd ℂ (fourierPaperReal (partPowSchwartz f₁ Q i) y) *
        if i ∈ ({j} : Finset _) then (φ₁ (r⁻¹ • y) - 1) else 1) = fun i y ↦ if i = j then
        starRingEnd ℂ (fourierPaperReal pj y) * (φ₁ (r⁻¹ • y) - 1) else
        starRingEnd ℂ (fourierPaperReal (partPowSchwartz f₁ Q i) y) from by
      ext i y; by_cases hij : i = j <;> simp [hij, pj],
    iteratedConv_singleton_schwartz_zero hQ j (partPowSchwartz f₁ Q)
      (by simpa only [ite_true] using integrable_conj_fourier_mul_sub_one pj hφ_cont hφ_2 r True)
      ⟨M₀ * 2, by
        rintro _ ⟨y, rfl⟩; dsimp only; rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (by simpa using hM₀ y) (hφ_2 _) (norm_nonneg _) hM₀_0⟩,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [prod_erase_partPowSchwartz f₁ Q hQ j, fourierPaperReal_neg,
      starRingEnd_self_apply]; ring)

private lemma tendsto_pair_or_more_iteratedConv_alpha_1 {φ₁ : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hφ_cont : Continuous φ₁) {C_φ : ℝ} (hC_φ : 0 ≤ C_φ) (hφ_lin : ∀ z, ‖φ₁ z - 1‖ ≤ C_φ * ‖z‖)
    (hφ_2 : ∀ z, ‖φ₁ z - 1‖ ≤ 2) (f₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) {m : ℕ} (hm : 1 ≤ m)
    (Q : Finpartition (Finset.univ : Finset (Fin m))) {S : Finset (Fin Q.parts.card)}
    (hS : 2 ≤ S.card) : Tendsto (fun r : ℝ ↦ alphaOneConvTerm f₁ φ₁ Q S r) atTop (𝓝 0) := by
  let p := partPowSchwartz f₁ Q
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj₀]; omega)
  rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le (p j₀) 1 with ⟨M₀, _, hM₀⟩
  let K : ℝ := M₀ * C_φ ^ 2 * (∫ y, ‖y‖ * ‖fourierPaperReal (p j₁) y‖) *
    ∏ i ∈ (Finset.univ.erase j₀).erase j₁, (2 * ∫ y, ‖fourierPaperReal (p i) y‖)
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul K)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let F : Fin Q.parts.card → EuclideanSpace ℝ (Fin 1) → ℂ := fun i y ↦
    starRingEnd ℂ (fourierPaperReal (p i) y) * if i ∈ S then (φ₁ (r⁻¹ • y) - 1) else 1
  have hF_int (i) : Integrable (F i) volume :=
    integrable_conj_fourier_mul_sub_one (p i) hφ_cont hφ_2 r (i ∈ S)
  have hφ_r (y) : ‖φ₁ (r⁻¹ • y) - 1‖ ≤ (C_φ * r⁻¹) * ‖y‖ := (hφ_lin _).trans_eq
    (by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]; ring)
  have hF_j₀ (y) : ‖F j₀ y‖ ≤ M₀ * (C_φ * r⁻¹) := by
    dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h, norm_mul, RCLike.norm_conj]
    exact ((mul_le_mul_of_nonneg_left (hφ_r y) (norm_nonneg _)).trans_eq
      (by rw [← pow_one ‖y‖]; ring)).trans (mul_le_mul_of_nonneg_right (hM₀ y) (by positivity))
  have hF_j₁ : ∫ y, ‖F j₁ y‖ ≤ (C_φ * r⁻¹) * ∫ y, ‖y‖ * ‖fourierPaperReal (p j₁) y‖ := by
    rw [← integral_const_mul]; refine integral_mono (hF_int j₁).norm (Integrable.const_mul
      (by simpa only [pow_one] using integrable_pow_mul_norm_fourierPaperReal_schwartz (p j₁) 1)
      _) fun y ↦ ?_
    dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_of_mem_erase hj₁) h,
      norm_mul, RCLike.norm_conj]
    exact (mul_le_mul_of_nonneg_left (hφ_r y) (norm_nonneg _)).trans_eq (by ring)
  have hprod : ∏ i ∈ (Finset.univ.erase j₀).erase j₁, ∫ y, ‖F i y‖ ≤
      ∏ i ∈ (Finset.univ.erase j₀).erase j₁, (2 * ∫ y, ‖fourierPaperReal (p i) y‖) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i _ ↦ by
      rw [← integral_const_mul]; refine integral_mono (hF_int i).norm
        ((integrable_fourierPaperReal_schwartz (p i)).norm.const_mul 2) fun y ↦ ?_
      dsimp only [F]; rw [norm_mul, RCLike.norm_conj, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by split_ifs <;> [exact hφ_2 _; norm_num]) (norm_nonneg _)
  dsimp only [alphaOneConvTerm]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ((mul_le_mul_of_nonneg_left ((norm_iteratedConv_le_sup_mul_prod_integral
    (finpartition_parts_pos hm Q) j₀ hF_int (by positivity) hF_j₀ 0).trans_eq (by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hj₁).1, Finset.mem_univ j₁⟩)])) hr.le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hF_j₁ hprod
      (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by positivity))
      (by positivity)) hr.le)).trans_eq (by dsimp only [K]; have := hr.ne'; field_simp [this])

private lemma tendsto_diagCumulant_alpha_1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) 1 c)
    (f : 𝓢(ℝ, ℝ)) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ ↦ diagCumulant m (fun ω ↦ nonStatLinearStat1D f ξ r ω -
      r * ∫ x : ℝ, f x) P) atTop (𝓝 (alphaOneLimCumulant f c m)) := by
  let f₁ := schwartzOneEquiv.symm f
  let ξ₁ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun x ω ↦ euclideanOneEquiv.symm (ξ (x 0) ω)
  have hξ₁_indep := lift1D_iIndepFun hξ_indep; have hξ₁_id := lift1D_identDistrib hξ_id
  simp_rw [show ∀ r ω, nonStatLinearStat1D f ξ r ω - r * ∫ x : ℝ, f x = nonStatLinearStat f₁ ξ₁
      r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f₁ x from fun r ω ↦ by
    rw [congrFun (nonStatLinearStat1D_eq_dim_one f ξ r) ω, integral_schwartzOneEquiv_symm]]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp_rw [diagCumulant_one, alphaOneLimCumulant]
    obtain ⟨C₁, _, hmean⟩ := cor_expec_var_mean f₁ hξ₁_indep hξ₁_id zero_lt_one
    refine squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
      (by simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul C₁)
    have hint1 : Integrable (nonStatLinearStat f₁ ξ₁ r) P := by
      simpa only [pow_one] using integrable_pow_nonStatLinearStat f₁ hξ₁_indep hξ₁_id hr 1
    rw [integral_sub hint1 (integrable_const _), integral_const, probReal_univ, one_smul,
      Real.norm_eq_abs]; simpa only [pow_one] using hmean hr
  rcases eq_or_ne m 2 with rfl | hm2
  · have hvar := prop_var_of_hasCharFunRadialAsymptotic (d := 1) le_rfl f₁ hξ₁_indep hξ₁_id
      (α := 1) ⟨zero_lt_one, by norm_num⟩ (isSlowlyVaryingAtZero_const hc)
      (hasCharFun1DAsymptotic_iff_radial.mp hφ)
    refine ((hvar.const_mul (2 * c)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
      ).trans_eq (by dsimp [alphaOneLimCumulant, f₁]; simp)
    rw [diagCumulant_sub_const le_rfl (fun k _ ↦ integrable_pow_nonStatLinearStat f₁ hξ₁_indep
      hξ₁_id hr k), diagCumulant_two_nonStatLinearStat f₁ hξ₁_indep hξ₁_id hr, Nat.cast_one,
      sub_self, Real.rpow_zero, one_div]; field_simp [hc.ne']
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := Nat.exists_eq_add_of_le' (by omega)
    let φ₁ := perturbationCharFun (ξ₁ 0) P
    have hφ₁_lift (z) : φ₁ z = perturbationCharFun1D (ξ 0) P (z 0) := by
      dsimp only [φ₁]; rw [perturbationCharFun_def, perturbationCharFun1D_def]; exact
        integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [ξ₁, PiLp.inner_apply, mul_comm])
    have hφ₁_cont : Continuous φ₁ := by
      rw [show φ₁ = fun t ↦ charFun (P.map (ξ₁ 0)) ((2 * Real.pi) • t) from
        funext (perturbationCharFun_eq_charFun (hξ₁_id 0).aemeasurable_snd)]
      exact continuous_charFun.comp (continuous_const_smul (2 * Real.pi))
    obtain ⟨C_φ, hC_φ_pos, hC_φ⟩ := global_linear_bound_charFun1D hc
      (perturbationCharFun1D_zero (ξ 0) P) (norm_perturbationCharFun1D_le (ξ 0) P) hφ
    have hφ₁_lin (z) : ‖φ₁ z - 1‖ ≤ C_φ * ‖z‖ :=
      (hφ₁_lift z).symm ▸ (hC_φ (z 0)).trans_eq (by rw [norm_euclideanOne z])
    have hφ₁_2 (z) : ‖φ₁ z - 1‖ ≤ 2 := (norm_sub_le _ _).trans
      (by rw [norm_one]; linarith [norm_perturbationCharFun_le (ξ₁ 0) P z])
    have hφ₁_lim (y : EuclideanSpace ℝ (Fin 1)) :
        Tendsto (fun r : ℝ ↦ (r : ℂ) * (φ₁ (r⁻¹ • y) - 1)) atTop (𝓝 ((-(c * ‖y‖) : ℝ) : ℂ)) := by
      by_cases hy : y = 0; · subst hy; simp [φ₁, perturbationCharFun_zero]
      have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (euclideanOneEquiv.injective (by simpa using h0))
      have hlim := ((hasCharFun1DAsymptotic_iff.mp hφ).comp (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop tendsto_id, (eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦
          div_ne_zero hy0 hr.ne'⟩)).const_mul (-((c * |y 0| : ℝ) : ℂ))
      rw [mul_one, ← Complex.ofReal_neg, ← norm_euclideanOne y] at hlim
      refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
      simp only [Function.comp_apply, id_eq, hφ₁_lift, PiLp.smul_apply, smul_eq_mul,
        inv_mul_eq_div, Real.rpow_one, abs_div, abs_of_pos hr, norm_euclideanOne y,
        Complex.ofReal_neg]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hc.ne', Complex.ofReal_ne_zero.mpr hr.ne',
        Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hy0)]; ring
    let Un (n : ℕ) := (Finset.univ : Finset (Finpartition
      (Finset.univ : Finset (Fin (k + 3))))).filter (fun Q ↦ Q.parts.card = n)
    let Pne (n : ℕ) := (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty
    let mainC : ℝ → ℂ := fun r ↦ ∑ n ∈ Finset.Icc 2 (k + 3), (-1 : ℂ) ^ (n - 1) *
      ((n - 1).factorial : ℂ) * ∑ Q ∈ Un n, ∑ S ∈ Pne Q.parts.card, alphaOneConvTerm f₁ φ₁ Q S r
    let limC : ℂ := ∑ n ∈ Finset.Icc 2 (k + 3), (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
      ∑ Q ∈ Un n, ∑ j : Fin Q.parts.card, alphaOneLimTerm f₁ c Q j
    have hdiff_zero : Tendsto (fun r : ℝ ↦ (diagCumulant (k + 3) (fun ω ↦
        nonStatLinearStat f₁ ξ₁ r ω - r * ∫ x, f₁ x) P : ℂ) - mainC r) atTop (𝓝 0) := by
      obtain ⟨C_tail, _, htail⟩ := prop_kappa (by omega : 1 ≤ k + 3) f₁ hξ₁_indep hξ₁_id
        (β := 1) zero_lt_one
      refine squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
        (by simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul C_tail)
      rw [diagCumulant_sub_const (by omega : 2 ≤ k + 3) (fun j _ ↦
        integrable_pow_nonStatLinearStat f₁ hξ₁_indep hξ₁_id hr j)]
      let C₀ : ℂ := (r : ℂ) * ((∫ x : EuclideanSpace ℝ (Fin 1), f₁ x ^ (k + 3) : ℝ) : ℂ)
      have hterm_exp (Q : Finpartition (Finset.univ : Finset (Fin (k + 3)))) :
          iteratedConv Q.parts.card (fun i y ↦ starRingEnd ℂ
            (fourierPaperReal (fun z ↦ f₁ (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
            φ₁ y) 0 = C₀ + ∑ S ∈ Pne Q.parts.card, alphaOneConvTerm f₁ φ₁ Q S r := by
        simp_rw [show ∀ i, (fun z ↦ f₁ (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) =
            (dilateSchwartz (partPowSchwartz f₁ Q i) hr.ne' : _ → ℝ) from fun i ↦ by ext; simp]
        rw [iteratedConv_schwartz_mul_sub_one_expand (finpartition_parts_pos (by omega) Q) hr
            (partPowSchwartz f₁ Q) hφ₁_cont.aestronglyMeasurable
            ⟨1, by rintro _ ⟨y, rfl⟩; exact norm_perturbationCharFun_le _ P y⟩,
          show (fun x : EuclideanSpace ℝ (Fin 1) ↦ ∏ i, partPowSchwartz f₁ Q i x) =
            fun x ↦ f₁ x ^ (k + 3) from by ext x; simp [Finset.prod_pow_eq_pow_sum,
              sum_card_parts_equiv], pow_one, mul_add, Finset.mul_sum]; rfl
      have hcmb : (∑ n ∈ Finset.Icc 1 (k + 3), (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
          ∑ _Q ∈ Un n, C₀) = 0 := by
        simpa [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_const, mul_assoc] using
          congrArg (fun x : ℝ ↦ (x : ℂ) * C₀) (lemma_cmb_one (by omega : 3 ≤ k + 3))
      have h1 {n : ℕ} (hn : n = 1) (G : Fin n → EuclideanSpace ℝ (Fin 1) → ℂ)
          (hG : ∀ i, G i 0 = 0) : iteratedConv n G 0 = 0 := by subst hn; rw [iteratedConv_one, hG]
      have hn1 : ∑ Q ∈ Un 1, ∑ S ∈ Pne Q.parts.card, alphaOneConvTerm f₁ φ₁ Q S r = 0 :=
        Finset.sum_eq_zero fun Q hQ ↦ Finset.sum_eq_zero fun S hS ↦ by
          obtain ⟨⟨j, hj_lt⟩, hj⟩ := (Finset.mem_filter.mp hS).2
          have hcard1 : Q.parts.card = 1 := (Finset.mem_filter.mp hQ).2
          dsimp only [alphaOneConvTerm]; rw [h1 hcard1 _ fun i ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ((Fin.ext (by omega) : i = ⟨j, hj_lt⟩) ▸ hj)
              h]; simp [φ₁, perturbationCharFun_zero], mul_zero]
      rw [← show (∑ n ∈ Finset.Icc 1 (k + 3), (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
            ∑ Q ∈ Un n, iteratedConv Q.parts.card (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f₁ (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              φ₁ y) 0) = mainC r from by
        simp_rw [hterm_exp, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        rw [hcmb, zero_add, show Finset.Icc 1 (k + 3) = insert 1 (Finset.Icc 2 (k + 3)) by
          ext; simp; omega, Finset.sum_insert (by simp), hn1, mul_zero, zero_add]]
      exact htail hr
    have hmain_tendsto : Tendsto mainC atTop (𝓝 limC) := by
      refine tendsto_finsetSum _ fun n hn ↦
        Tendsto.const_mul _ (tendsto_finsetSum _ fun Q hQ ↦ ?_)
      have hQcard : 2 ≤ Q.parts.card := (Finset.mem_filter.mp hQ).2 ▸ (Finset.mem_Icc.mp hn).1
      have hU₁ : Finset.univ.image (fun j : Fin Q.parts.card ↦ ({j} : Finset _)) =
          (Pne Q.parts.card).filter (fun S ↦ S.card = 1) := Finset.ext fun S ↦ by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Pne, Finset.mem_filter,
          Finset.mem_powerset, Finset.subset_univ, Finset.card_eq_one]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨_, hj ▸ Finset.mem_singleton_self j⟩, j, hj.symm⟩,
          fun ⟨_, j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
      have ht_sum := (tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_singleton_iteratedConv_alpha_1 hφ₁_cont hC_φ_pos.le hφ₁_lin hφ₁_2 hφ₁_lim f₁ Q
          hQcard j).add (tendsto_finsetSum ((Pne Q.parts.card).filter (fun S ↦ S.card ≠ 1))
        fun S hS ↦ tendsto_pair_or_more_iteratedConv_alpha_1 hφ₁_cont hC_φ_pos.le hφ₁_lin hφ₁_2 f₁
          (by omega) Q (S := S) (by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.card_pos
            have := (Finset.mem_filter.mp hS).2; omega))
      exact (Filter.Tendsto.congr (fun r ↦ by
          rw [← Finset.sum_filter_add_sum_filter_not (Pne Q.parts.card) (fun S ↦ S.card = 1),
            ← hU₁, Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h])
        ht_sum).trans_eq (by rw [Finset.sum_const_zero, add_zero])
    exact (Complex.continuous_re.tendsto limC).comp
      (zero_add limC ▸ (hdiff_zero.add hmain_tendsto).congr fun _ ↦ sub_add_cancel _ _)

private lemma abs_alphaOneLimCumulant_le (f : 𝓢(ℝ, ℝ)) {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ 0, ∃ q > 0, ∀ m ≥ 1, |alphaOneLimCumulant f c m| ≤ C * (m.factorial : ℝ) * q ^ m := by
  let M_f := SchwartzMap.seminorm ℝ 0 0 f; have hM_f : 0 ≤ M_f := apply_nonneg _ f
  let f₁ := schwartzOneEquiv.symm f
  let L2_df := (∫ t : ℝ, deriv f t ^ 2) ^ (1 / 2 : ℝ)
  let L2_f := (∫ t : ℝ, f t ^ 2) ^ (1 / 2 : ℝ)
  let K_f : ℝ := (2 * Real.pi)⁻¹ * L2_df * L2_f + 1
  let C : ℝ := 2 * c * K_f; let q : ℝ := 4 * (1 + M_f)
  have hK : (2 * Real.pi)⁻¹ * L2_df * L2_f ≤ K_f := by dsimp [K_f]; linarith
  refine ⟨C, by positivity, q, by positivity, fun m hm ↦ ?_⟩
  rcases eq_or_ne m 1 with rfl | hm1; · rw [alphaOneLimCumulant, abs_zero]; positivity
  rcases eq_or_ne m 2 with rfl | hm2
  · have hbd :=
      norm_integral_mul_fourierPaperReal_powSchwartz_le f (m := 2) (b := 1) le_rfl le_rfl
    simp only [Nat.reduceSub, Nat.sub_self, powSchwartz_one, Nat.cast_one, mul_one,
      pow_zero] at hbd
    have hint_le : ∫ x : EuclideanSpace ℝ (Fin 1), ‖fourierPaperReal f₁ x‖ ^ 2 * ‖x‖ ≤
        (2 * Real.pi)⁻¹ * L2_df * L2_f := (le_of_eq (by
      rw [show (fun y ↦ (‖y‖ : ℂ) * starRingEnd ℂ (fourierPaperReal f₁ y) *
          fourierPaperReal f₁ y) = fun y ↦ ((‖fourierPaperReal f₁ y‖ ^ 2 * ‖y‖ : ℝ) : ℂ) from
          funext fun y ↦ by rw [mul_assoc, Complex.conj_mul']; norm_cast; ring,
        integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)])).trans hbd
    rw [alphaOneLimCumulant, abs_of_nonneg (by positivity)]
    have h2q : (1 : ℝ) ≤ (Nat.factorial 2 : ℝ) * q ^ 2 := by dsimp [q]; nlinarith
    exact (mul_one _).symm.trans_le ((mul_le_mul (mul_le_mul_of_nonneg_left (hint_le.trans hK)
      (by positivity : 0 ≤ 2 * c)) h2q zero_le_one (by positivity)).trans_eq
      (by dsimp only [C]; ring))
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := Nat.exists_eq_add_of_le' (by omega)
    let Un (n : ℕ) := (Finset.univ : Finset (Finpartition
      (Finset.univ : Finset (Fin (k + 3))))).filter (fun Q ↦ Q.parts.card = n)
    let B : ℝ := c * (k + 3 : ℝ) * (1 + M_f) ^ (k + 3) * K_f
    have hterm_le : ∀ n ∈ Finset.Icc 2 (k + 3), ∀ Q ∈ Un n, ∀ j : Fin Q.parts.card,
        ‖alphaOneLimTerm f₁ c Q j‖ ≤ B := fun n hn Q hQ j ↦ by
      have hQcard : 2 ≤ Q.parts.card := (Finset.mem_filter.mp hQ).2 ▸ (Finset.mem_Icc.mp hn).1
      dsimp only [alphaOneLimTerm, B]; rw [prod_erase_partPowSchwartz f₁ Q hQcard j, norm_mul,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg hc.le]
      have hcd : ((Q.parts.equivFin.symm j).1.card : ℝ) ≤ k + 3 := by
        exact_mod_cast (Finset.card_le_univ (Q.parts.equivFin.symm j).1).trans (by simp)
      have hpw : M_f ^ (k + 3 - 2) ≤ (1 + M_f) ^ (k + 3) :=
        (pow_le_pow_left₀ hM_f (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
      calc c * _ ≤ c * ((Q.parts.equivFin.symm j).1.card : ℝ) * M_f ^ (k + 3 - 2) *
            ((2 * Real.pi)⁻¹ * L2_df * L2_f) := (mul_le_mul_of_nonneg_left
          (norm_integral_mul_fourierPaperReal_powSchwartz_le f (Finset.one_le_card.mpr
            (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm j).2)) (card_sub_part_pos Q hQcard j))
          hc.le).trans_eq (by ring)
        _ ≤ c * (k + 3 : ℝ) * (1 + M_f) ^ (k + 3) * K_f := by gcongr
    have hre_le : |alphaOneLimCumulant f c (k + 3)| ≤ B * ∑ Q : Finpartition
        (Finset.univ : Finset (Fin (k + 3))), (Q.parts.card.factorial : ℝ) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun n ↦ ∑ Q ∈ Un n, B * (Q.parts.card.factorial : ℝ))
          fun n hn ↦ ?_).trans ?_))
      · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
          fun Q hQ ↦ (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
            hterm_le n hn Q hQ j).trans_eq (by rw [Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, (Finset.mem_filter.mp hQ).2, nsmul_eq_mul]))))
          (Nat.cast_nonneg _)).trans_eq ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q hQ ↦ by
          rw [(Finset.mem_filter.mp hQ).2, ← mul_assoc, ← Nat.cast_mul, mul_comm _ n,
            Nat.mul_factorial_pred (by have := (Finset.mem_Icc.mp hn).1; omega)]; ring
      · rw [← Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2),
          ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)
    have hk2 : (k + 3 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by exact_mod_cast Nat.lt_two_pow_self.le
    calc _ ≤ (c * (2 : ℝ) ^ (k + 3) * (1 + M_f) ^ (k + 3) * K_f) *
            (((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 3)) :=
          (hre_le.trans (mul_le_mul_of_nonneg_left (sum_factorial_card_finpartition_le _)
            (by positivity))).trans (mul_le_mul_of_nonneg_right (by dsimp only [B]; gcongr)
            (by positivity))
      _ = (c * K_f) * ((k + 3).factorial : ℝ) * (4 * (1 + M_f)) ^ (k + 3) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]; ring
      _ ≤ _ := by dsimp only [C, q]; gcongr; linarith [mul_nonneg hc.le (by positivity : 0 ≤ K_f)]

private lemma aemeasurable_nonStatLinearStat1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) (f : 𝓢(ℝ, ℝ)) (r : ℝ) :
    AEMeasurable (nonStatLinearStat1D f ξ r) P := by
  let ξ₁ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun x ω ↦ euclideanOneEquiv.symm (ξ (x 0) ω)
  rw [nonStatLinearStat1D_eq_dim_one]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · let f_neg := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ)
      (schwartzOneEquiv.symm f)
    rw [show nonStatLinearStat (schwartzOneEquiv.symm f) ξ₁ r = nonStatLinearStat f_neg ξ₁ (-r)
        from by
      ext ω; simp only [nonStatLinearStat_def]; exact tsum_congr fun x ↦ by
        simp [f_neg, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, add_comm]]
    simpa using (integrable_pow_nonStatLinearStat f_neg (lift1D_iIndepFun hξ_indep)
      (lift1D_identDistrib hξ_id) (neg_pos.mpr hr_neg) 1).aemeasurable
  · rw [show nonStatLinearStat (schwartzOneEquiv.symm f) ξ₁ 0 = 0 from by
      ext ω; simp [nonStatLinearStat_def, tsum_const]]; exact aemeasurable_const
  · simpa using (integrable_pow_nonStatLinearStat (schwartzOneEquiv.symm f)
      (lift1D_iIndepFun hξ_indep) (lift1D_identDistrib hξ_id) hr_pos 1).aemeasurable

private lemma existsUnique_limit_alpha_1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) 1 c) (f : 𝓢(ℝ, ℝ)) :
    ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      (∀ m ≥ 1, diagCumulant m id (μ : Measure ℝ) = alphaOneLimCumulant f c m) ∧
      TendstoInDistribution (fun r ω ↦ nonStatLinearStat1D f ξ r ω - r * ∫ x : ℝ, f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) := by
  obtain ⟨C, hC0, q, hq, hbound⟩ := abs_alphaOneLimCumulant_le f hc
  refine tendstoInDistribution_of_tendsto_diagCumulant_factorial_mul_pow hC0 hq
    (fun r ↦ (aemeasurable_nonStatLinearStat1D hξ_indep hξ_id f r).sub aemeasurable_const)
    (fun k ↦ (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      rw [nonStatLinearStat1D_eq_dim_one, show (fun ω ↦ (nonStatLinearStat
          (schwartzOneEquiv.symm f) _ r ω - r * ∫ x : ℝ, f x) ^ k) = fun ω ↦
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-(r * ∫ x : ℝ, f x)) ^ (k - j) *
            nonStatLinearStat (schwartzOneEquiv.symm f) _ r ω ^ j from by
        ext ω; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      exact integrable_finsetSum _ fun j _ ↦ (integrable_pow_nonStatLinearStat _
        (lift1D_iIndepFun hξ_indep) (lift1D_identDistrib hξ_id) hr j).const_mul _)
    (fun m hm ↦ tendsto_diagCumulant_alpha_1 hξ_indep hξ_id hc hφ f hm) hbound

private lemma proj1D_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)} (hξ : iIndepFun ξ P) :
    iIndepFun (fun z ω ↦ ξ (fun _ ↦ z) ω 0) P :=
  (hξ.precomp fun _ _ (h : (fun _ : Fin 1 ↦ _) = fun _ ↦ _) ↦ congrFun h 0).comp (fun _ v ↦ v 0)
    fun _ ↦ (PiLp.continuous_apply 2 _ 0).measurable

private lemma proj1D_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)}
    (hξ : ∀ x : Fin 1 → ℤ, IdentDistrib (ξ x) (ξ 0) P P) (z : ℤ) :
    IdentDistrib (fun ω ↦ ξ (fun _ ↦ z) ω 0) (fun ω ↦ ξ (fun _ ↦ (0 : ℤ)) ω 0) P P :=
  (hξ (fun _ ↦ z)).comp (PiLp.continuous_apply 2 _ 0).measurable

private lemma proj1D_hasCharFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 1 (fun _ ↦ c)) :
    HasCharFun1DAsymptotic (perturbationCharFun1D (fun ω ↦ ξ (fun _ ↦ (0 : ℤ)) ω 0) P) 1 c := by
  simpa [show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 from by ext; rfl] using
    hasCharFun1DAsymptotic_coord_iff_radial.mpr hφ

private lemma probabilityMeasure_eq_of_tendsto_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμ : TendstoInDistribution X atTop id (fun _ ↦ P) (μ : Measure ℝ))
    (hν : TendstoInDistribution X atTop id (fun _ ↦ P) (ν : Measure ℝ)) : μ = ν :=
  have hid (ρ : ProbabilityMeasure ℝ) : (⟨(ρ : Measure ℝ).map id, inferInstance⟩ :
      ProbabilityMeasure ℝ) = ρ := ProbabilityMeasure.toMeasure_injective Measure.map_id
  tendsto_nhds_unique (hid μ ▸ hμ.tendsto) (hid ν ▸ hν.tendsto)

/-- **Theorem 4.1 Part 1**: when
$d = 1$ and $1 - \varphi(x) \sim c|x|$ as $|x| \to 0$ with $c > 0$, the centered statistic
$T_r^0 - r \int_{\mathbb{R}} f(x)\,\mathrm{d}x$ converges in distribution toward a unique
moment-determinate probability measure $\mu$ on $\mathbb{R}$. -/
theorem thm_no_clt_alpha_1_part1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) 1 c) (f : 𝓢(ℝ, ℝ)) :
    ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      TendstoInDistribution (fun r ω ↦ nonStatLinearStat1D f ξ r ω - r * ∫ x : ℝ, f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) := by
  obtain ⟨μ, ⟨hdet, _, htid⟩, _⟩ := existsUnique_limit_alpha_1 hξ_indep hξ_id hc hφ f
  exact ⟨μ, ⟨hdet, htid⟩, fun ν ⟨_, hν⟩ ↦ (probabilityMeasure_eq_of_tendsto_id htid hν).symm⟩

/-- Euclidean `Fin 1` formulation of Theorem 4.1 Part 1. -/
theorem thm_no_clt_alpha_1_dim_one_part1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : Fin 1 → ℤ, IdentDistrib (ξ x) (ξ 0) P P) {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 1 (fun _ ↦ c))
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) :
    ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      TendstoInDistribution
        (fun r ω ↦ nonStatLinearStat f ξ r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) := by
  simp_rw [show ∀ r ω, nonStatLinearStat f ξ r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x =
      nonStatLinearStat1D (schwartzOneEquiv f) (fun z ω' ↦ ξ (fun _ ↦ z) ω' 0) r ω -
        r * ∫ x : ℝ, schwartzOneEquiv f x from fun r ω ↦ by
    rw [nonStatLinearStat_dim_one_eq, ← integral_schwartzOneEquiv_symm (schwartzOneEquiv f),
      schwartzOneEquiv.symm_apply_apply]]
  exact thm_no_clt_alpha_1_part1 (proj1D_iIndepFun hξ_indep) (proj1D_identDistrib hξ_id) hc
    (proj1D_hasCharFun hφ) (schwartzOneEquiv f)

/-! ### 4. Non-Gaussianity for $f(x) = e^{-x^2}$ (Part 2 and Bundled Theorem 4.1) -/

/-- The Gaussian Schwartz test function $x \mapsto e^{-x^2}$ in $\mathcal{S}(\mathbb{R})$. -/
noncomputable def gaussianSchwartz1D : 𝓢(ℝ, ℝ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM
    (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num))

@[simp]
theorem gaussianSchwartz1D_apply (x : ℝ) : gaussianSchwartz1D x = Real.exp (-x ^ 2) := by
  simp [gaussianSchwartz1D, Real.norm_eq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    Complex.exp_ofReal_re]

private lemma fourierPaperReal_pow_gaussianSchwartz1D {b : ℕ} (hb : 1 ≤ b)
    (y : EuclideanSpace ℝ (Fin 1)) :
    fourierPaperReal (powSchwartz (schwartzOneEquiv.symm gaussianSchwartz1D) b hb) y =
      ((Real.sqrt (Real.pi / b) * Real.exp (-(Real.pi ^ 2 / b) * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcoe : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (powSchwartz
        (schwartzOneEquiv.symm gaussianSchwartz1D) b hb x : ℂ)) =
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (b : ℂ))
        (by simpa using hb_pos) : EuclideanSpace ℝ (Fin 1) → ℂ) := by
    ext x; simp only [powSchwartz_apply, schwartzOneEquiv_symm_apply, gaussianSchwartz1D_apply,
      SchwartzMap.gaussian_apply]
    rw [show x 0 ^ 2 = ‖x‖ ^ 2 from by rw [norm_euclideanOne x, sq_abs], ← Real.exp_nat_mul,
      Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [fourierPaperReal_def, fourierPaper_eq_fourierInv, hcoe, ← SchwartzMap.fourierInv_coe,
    SchwartzMap.fourierInv_gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (b : ℂ))
      (by simpa using hb_pos) y, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one,
    show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow, show -Real.pi ^ 2 * (‖y‖ : ℂ) ^ 2 / (b : ℂ) =
      ((-(Real.pi ^ 2 / b) * ‖y‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul]

private lemma integral_abs_mul_exp_neg_mul_sq {A : ℝ} (hA : 0 < A) :
    ∫ t : ℝ, |t| * Real.exp (-A * t ^ 2) = A⁻¹ := by
  have hIoi : ∫ t : ℝ in Ioi 0, |t| * Real.exp (-A * t ^ 2) = (2 * A)⁻¹ := by
    have hre := congrArg Complex.re <| integral_mul_cexp_neg_mul_sq (b := A) (by simpa using hA)
    rw [show (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-(A : ℂ) * (t : ℂ) ^ 2)) = fun t ↦
        ((t * Real.exp (-A * t ^ 2) : ℝ) : ℂ) from funext fun _ ↦ by push_cast; rfl,
      integral_complex_ofReal, Complex.ofReal_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.inv_re, Complex.normSq_ofReal, Complex.ofReal_re] at hre
    rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ by rw [abs_of_pos ht], hre]
    field_simp [hA.ne']
  have hIic : ∫ t : ℝ in Iic 0, |t| * Real.exp (-A * t ^ 2) = (2 * A)⁻¹ := by
    rw [show (0 : ℝ) = -0 from neg_zero.symm, ← integral_comp_neg_Ioi]
    simpa only [abs_neg, neg_sq] using hIoi
  rw [← integral_add_compl measurableSet_Ioi ((integrable_mul_exp_neg_mul_sq hA).abs.congr
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)])),
    compl_Ioi, hIoi, hIic]; field_simp [hA.ne']; ring

private lemma integral_gaussianSchwartz1D_block {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = 4) :
    ∫ y : EuclideanSpace ℝ (Fin 1), (‖y‖ : ℂ) * starRingEnd ℂ (fourierPaperReal
        (powSchwartz (schwartzOneEquiv.symm gaussianSchwartz1D) a ha) y) *
      fourierPaperReal (powSchwartz (schwartzOneEquiv.symm gaussianSchwartz1D) b hb) y =
      ((Real.sqrt ((a : ℝ) * b) / (4 * Real.pi) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < a ∧ (0 : ℝ) < b := ⟨Nat.cast_pos.mpr ha, Nat.cast_pos.mpr hb⟩
  let A : ℝ := Real.pi ^ 2 * ((a : ℝ)⁻¹ + (b : ℝ)⁻¹)
  have hA_eq : A = 4 * Real.pi ^ 2 / ((a : ℝ) * b) := by
    have : (a : ℝ) + b = 4 := by exact_mod_cast hab
    dsimp only [A]; field_simp [hpos.1.ne', hpos.2.ne']; linarith
  have hpt (y : EuclideanSpace ℝ (Fin 1)) : (‖y‖ : ℂ) * starRingEnd ℂ (fourierPaperReal
        (powSchwartz (schwartzOneEquiv.symm gaussianSchwartz1D) a ha) y) *
      fourierPaperReal (powSchwartz (schwartzOneEquiv.symm gaussianSchwartz1D) b hb) y =
      (((Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / b)) *
        (|y 0| * Real.exp (-A * y 0 ^ 2)) : ℝ) : ℂ) := by
    rw [fourierPaperReal_pow_gaussianSchwartz1D ha y,
      fourierPaperReal_pow_gaussianSchwartz1D hb y, Complex.conj_ofReal, norm_euclideanOne y,
      sq_abs, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj,
      show |y 0| * (Real.sqrt (Real.pi / a) * Real.exp (-(Real.pi ^ 2 / a) * y 0 ^ 2)) *
          (Real.sqrt (Real.pi / b) * Real.exp (-(Real.pi ^ 2 / b) * y 0 ^ 2)) =
        (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / b)) * (|y 0| * (Real.exp
          (-(Real.pi ^ 2 / a) * y 0 ^ 2) * Real.exp (-(Real.pi ^ 2 / b) * y 0 ^ 2))) by ring,
      ← Real.exp_add, show -(Real.pi ^ 2 / a) * y 0 ^ 2 + -(Real.pi ^ 2 / b) * y 0 ^ 2 =
        -A * y 0 ^ 2 by dsimp only [A]; ring]
  simp_rw [hpt, integral_complex_ofReal, Complex.ofReal_inj, integral_const_mul,
    ← euclideanOneEquiv_apply, euclideanOneEquiv.measurePreserving.integral_comp
      euclideanOneEquiv.toHomeomorph.measurableEmbedding (fun t ↦ |t| * Real.exp (-A * t ^ 2)),
    integral_abs_mul_exp_neg_mul_sq (by rw [hA_eq]; positivity : 0 < A), hA_eq]
  rw [← Real.sqrt_mul (by positivity), show (Real.pi / a) * (Real.pi / b) = Real.pi ^ 2 / (a * b)
      by ring, Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le, inv_div,
    show ((a : ℝ) * b) / (4 * Real.pi ^ 2) = Real.sqrt ((a : ℝ) * b) ^ 2 / (4 * Real.pi ^ 2) by
      rw [Real.sq_sqrt (by positivity)]]
  have hsq : Real.sqrt ((a : ℝ) * b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq, Real.pi_ne_zero]

private lemma alphaOneLimCumulant_gaussianSchwartz1D_four (c : ℝ) :
    alphaOneLimCumulant gaussianSchwartz1D c 4 =
      (c / (4 * Real.pi)) * (8 * Real.sqrt 3 - 12) := by
  let P4 := Finpartition (Finset.univ : Finset (Fin 4))
  let Un (n : ℕ) := (Finset.univ : Finset P4).filter (fun Q ↦ Q.parts.card = n)
  let P2 := (Finset.univ : Finset P4).filter (fun Q ↦ ∀ B ∈ Q.parts, B.card = 2)
  let evalQ (φ : ℕ → ℝ) (Q : P4) : ℝ := ∑ B ∈ Q.parts, φ B.card
  have hsum_card (Q : P4) : ∑ B ∈ Q.parts, B.card = 4 := by simpa using Q.sum_card_parts
  have hB_ge1 (Q : P4) {B} (hB : B ∈ Q.parts) : 1 ≤ B.card :=
    Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hB)
  have hsub_one (Q : P4) : ∑ B ∈ Q.parts, (B.card - 1) = 4 - Q.parts.card := by
    have h := Finset.sum_congr rfl fun B hB ↦ Nat.sub_add_cancel (hB_ge1 Q hB)
    rw [hsum_card Q, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h; omega
  have htop4 : (⊤ : P4).parts = {Finset.univ} := (Finset.subset_singleton_iff.mp
    (Finpartition.parts_top_subset _)).resolve_left fun h0 ↦ by
    have := (⊤ : P4).parts_nonempty Finset.univ_nonempty.ne_empty; simp [h0] at this
  have hU1 : Un 1 = {⊤} := Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp [htop4]⟩, fun Q hQ ↦ Finpartition.ext (by
      obtain ⟨B, hB⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hQ).2; have hs := hsum_card Q
      rw [hB, Finset.sum_singleton] at hs
      rw [hB, Finset.eq_univ_of_card B (by simpa using hs), htop4])⟩
  have hU4_all1 : ∀ Q ∈ Un 4, ∀ B ∈ Q.parts, B.card = 1 := fun Q hQ B hB ↦ by
    have hs0 := hsub_one Q; rw [(Finset.mem_filter.mp hQ).2, Nat.sub_self,
      Finset.sum_eq_zero_iff] at hs0; have := hs0 B hB; have := hB_ge1 Q hB; omega
  have hU4_eq : Un 4 = {⊥} := Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [Finpartition.card_bot]; decide⟩, fun Q hQ ↦ Finpartition.ext
    (Finset.eq_of_subset_of_card_le (fun S hS ↦ by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hU4_all1 Q hQ S hS)
      exact Finpartition.mem_bot_iff.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      (by rw [Finpartition.card_bot, (Finset.mem_filter.mp hQ).2]; decide))⟩
  have hP2_sub : P2 ⊆ Un 2 := fun Q hQ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ Q, by
    have hs := hsum_card Q; simp_rw [Finset.sum_congr rfl (Finset.mem_filter.mp hQ).2,
      Finset.sum_const, smul_eq_mul] at hs; omega⟩
  have hP2_card : P2.card = 3 := by
    convert (card_pairPartitions_eq_doubleFactorial 2 (Finset.univ : Finset (Fin 4))
      (by simp)).trans (by decide : Nat.doubleFactorial (2 * 2 - 1) = 3)
  have heval_U4 (φ) : ∑ Q ∈ Un 4, evalQ φ Q = 4 * φ 1 := by
    rw [hU4_eq, Finset.sum_singleton]; simp only [evalQ]
    rw [Finset.sum_congr rfl fun B hB ↦ congrArg φ (hU4_all1 ⊥ (hU4_eq ▸
        Finset.mem_singleton_self _) B hB), Finset.sum_const, Finpartition.card_bot,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num only
  have heval_U3 (φ Q) (hQ : Q ∈ Un 3) : evalQ φ Q = φ 2 + 2 * φ 1 := by
    have h3 : Q.parts.card = 3 := (Finset.mem_filter.mp hQ).2
    have hs1 := hsub_one Q; rw [h3] at hs1
    obtain ⟨B₀, hB₀, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : ∑ B ∈ Q.parts, (B.card - 1) ≠ 0)
    have ha := Finset.add_sum_erase Q.parts (fun B ↦ B.card - 1) hB₀; rw [hs1] at ha
    simp only [evalQ]; rw [← Finset.add_sum_erase Q.parts _ hB₀, show B₀.card = 2 by omega,
      Finset.sum_congr rfl fun C hC ↦ congrArg φ (show C.card = 1 from by
        have := Finset.sum_eq_zero_iff.mp (by omega : ∑ D ∈ Q.parts.erase B₀, (D.card - 1) = 0)
          C hC; have := hB_ge1 Q (Finset.mem_of_mem_erase hC); omega), Finset.sum_const,
      Finset.card_erase_of_mem hB₀, h3, nsmul_eq_mul]; norm_num only
  have heval_U2 (φ) : ∑ Q ∈ Un 2, evalQ φ Q =
      3 * (2 * φ 2) + (((Un 2).card : ℝ) - 3) * (φ 1 + φ 3) := by
    rw [← Finset.sum_sdiff hP2_sub, Finset.sum_congr rfl fun Q hQ ↦ show evalQ φ Q = φ 1 + φ 3
        from by
      obtain ⟨hQU2, hQnP2⟩ := Finset.mem_sdiff.mp hQ
      obtain ⟨B₁, B₂, hne, hpts⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hQU2).2
      have hs := hsum_card Q; rw [hpts, Finset.sum_pair hne] at hs
      have := hB_ge1 Q (hpts ▸ Finset.mem_insert_self _ _)
      have := hB_ge1 Q (hpts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have : B₁.card ≠ 2 := fun h1 ↦ hQnP2 <| Finset.mem_filter.mpr ⟨Finset.mem_univ Q, fun B hB ↦
        by rcases Finset.mem_insert.mp (hpts ▸ hB) with rfl | h <;> simp_all; omega⟩
      rcases (by omega : B₁.card = 1 ∧ B₂.card = 3 ∨ B₁.card = 3 ∧ B₂.card = 1) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [evalQ, hpts, Finset.sum_pair hne, h1, h2, add_comm],
      Finset.sum_congr rfl fun Q hQ ↦ show evalQ φ Q = 2 * φ 2 from by
        simp only [evalQ]; rw [Finset.sum_congr rfl fun B hB ↦ congrArg φ
          ((Finset.mem_filter.mp hQ).2 B hB), Finset.sum_const,
          (Finset.mem_filter.mp (hP2_sub hQ)).2, nsmul_eq_mul]; norm_num only]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hP2_sub, hP2_card]
    rw [Nat.cast_sub (hP2_card ▸ Finset.card_le_card hP2_sub)]; push_cast; ring
  have hsum24 (g : ℕ → ℝ) : (∑ n ∈ Finset.Icc 2 4, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ)
      * g n) = -g 2 + 2 * g 3 - 6 * g 4 := by
    simp [Finset.sum_Icc_succ_top, Nat.factorial]; ring
  have hS24 (φ : ℕ → ℝ) : (∑ n ∈ Finset.Icc 2 4, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      ∑ Q ∈ Un n, evalQ φ Q) = -(3 * (2 * φ 2) + (((Un 2).card : ℝ) - 3) * (φ 1 + φ 3)) +
        2 * (((Un 3).card : ℝ) * (φ 2 + 2 * φ 1)) - 6 * (4 * φ 1) := by
    rw [hsum24, heval_U2 φ, Finset.sum_congr rfl fun Q hQ ↦ heval_U3 φ Q hQ, heval_U4 φ,
      Finset.sum_const, nsmul_eq_mul]
  have hc23 : ((Un 2).card : ℝ) = 7 ∧ ((Un 3).card : ℝ) = 6 := by
    have h1 := sum_Icc_two_finpartition_eq_neg_one (m := 4) (by omega)
    have h2 := lemma_cmb_two (m := 4) (by omega)
    rw [hsum24 (fun n ↦ ((Un n).card : ℝ)), hU4_eq, Finset.card_singleton, Nat.cast_one] at h1
    rw [show Finset.Icc (1 : ℕ) 4 = insert 1 (Finset.Icc 2 4) by decide, Finset.sum_insert
      (by decide), Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
      hS24 (fun n ↦ (n : ℝ) ^ 2), show ∑ Q ∈ Un 1, evalQ (fun n ↦ (n : ℝ) ^ 2) Q = 16 by
        simp [evalQ, hU1, htop4]; norm_num] at h2
    ring_nf at h2; exact ⟨by linarith, by linarith⟩
  let φ_rt : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * (4 - (n : ℝ)))
  let g₁ := schwartzOneEquiv.symm gaussianSchwartz1D
  have hQ_eval : ∀ n ∈ Finset.Icc 2 4, ∀ Q ∈ Un n, (∑ j : Fin Q.parts.card,
      alphaOneLimTerm g₁ c Q j) = ((evalQ φ_rt Q * (-c / (4 * Real.pi)) : ℝ) : ℂ) :=
    fun n hn Q hQ ↦ by
      have hQcard : 2 ≤ Q.parts.card := (Finset.mem_filter.mp hQ).2 ▸ (Finset.mem_Icc.mp hn).1
      rw [Finset.sum_congr rfl fun j _ ↦ show alphaOneLimTerm g₁ c Q j =
          ((φ_rt (Q.parts.equivFin.symm j).1.card * (-c / (4 * Real.pi)) : ℝ) : ℂ) from by
        have ha_le : (Q.parts.equivFin.symm j).1.card ≤ 4 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
        dsimp only [alphaOneLimTerm, φ_rt]; rw [prod_erase_partPowSchwartz _ Q hQcard j]
        dsimp only [partPowSchwartz, g₁]; rw [integral_gaussianSchwartz1D_block
          (hB_ge1 Q (Q.parts.equivFin.symm j).2) (card_sub_part_pos Q hQcard j) (by omega),
          Nat.cast_sub ha_le, Nat.cast_ofNat]; push_cast; ring, ← Complex.ofReal_sum]
      exact congrArg Complex.ofReal (by rw [← Finset.sum_mul, (Q.parts.equivFin.symm.sum_comp
        (fun B : Q.parts ↦ φ_rt B.1.card)).trans (Finset.sum_coe_sort Q.parts
          (fun B ↦ φ_rt B.card))])
  dsimp only [alphaOneLimCumulant]; rw [Finset.sum_congr rfl fun n hn ↦
    congrArg _ (Finset.sum_congr rfl fun Q hQ ↦ hQ_eval n hn Q hQ)]
  simp_rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re, ← Finset.sum_mul, ← mul_assoc, ← Finset.sum_mul, hS24 φ_rt, hc23.1,
    hc23.2]; simp only [φ_rt]
  norm_num [(Real.sqrt_eq_cases.mpr (by norm_num) : Real.sqrt 4 = 2)]; ring

/-- **Theorem 4.1 Part 2**: when $f(x) = e^{-x^2}$, the limiting
distribution from Part 1 is not Gaussian, since
$\kappa_4(\mu) = \frac{c}{4\pi}(8\sqrt{3}-12) > 0$. -/
theorem thm_no_clt_alpha_1_part2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) 1 c)
    {μ : ProbabilityMeasure ℝ}
    (hμ : TendstoInDistribution
      (fun r ω ↦ nonStatLinearStat1D gaussianSchwartz1D ξ r ω - r * ∫ x : ℝ, gaussianSchwartz1D x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ)) :
    ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure ℝ) ≠ gaussianReal m v := by
  obtain ⟨_, ⟨_, hcum, htid⟩, _⟩ :=
    existsUnique_limit_alpha_1 hξ_indep hξ_id hc hφ gaussianSchwartz1D
  have hpos : 0 < diagCumulant 4 id (μ : Measure ℝ) := by
    rw [probabilityMeasure_eq_of_tendsto_id hμ htid, hcum 4 (by omega),
      alphaOneLimCumulant_gaussianSchwartz1D_four]
    exact mul_pos (div_pos hc (by positivity)) (sub_pos.mpr (by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]))
  intro m v heq; rw [heq, diagCumulant_id_gaussianReal_of_three_le m v (by omega)] at hpos
  exact lt_irrefl 0 hpos

/-- **Theorem 4.1** (bundled): in dimension $1$ with
$1 - \varphi(x) \sim c|x|$ ($c > 0$), (1) $T_r^0 - r \int_{\mathbb{R}} f(x)\,\mathrm{d}x$
converges in distribution to a unique moment-determinate limit $\mu$, and (2) for
$f(x) = e^{-x^2}$, $\mu$ is not Gaussian. -/
theorem thm_no_clt_alpha_1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) 1 c) :
    (∀ f : 𝓢(ℝ, ℝ), ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      TendstoInDistribution (fun r ω ↦ nonStatLinearStat1D f ξ r ω - r * ∫ x : ℝ, f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ)) ∧
    (∀ μ : ProbabilityMeasure ℝ, TendstoInDistribution
      (fun r ω ↦ nonStatLinearStat1D gaussianSchwartz1D ξ r ω - r * ∫ x : ℝ, gaussianSchwartz1D x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) →
      ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure ℝ) ≠ gaussianReal m v) :=
  ⟨thm_no_clt_alpha_1_part1 hξ_indep hξ_id hc hφ,
    fun _ hμ ↦ thm_no_clt_alpha_1_part2 hξ_indep hξ_id hc hφ hμ⟩

/-- Euclidean `Fin 1` bundled formulation of Theorem 4.1. -/
theorem thm_no_clt_alpha_1_dim_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x : Fin 1 → ℤ, IdentDistrib (ξ x) (ξ 0) P P) {c : ℝ} (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) 1 (fun _ ↦ c)) :
    (∀ f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ), ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      TendstoInDistribution
        (fun r ω ↦ nonStatLinearStat f ξ r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ)) ∧
    (∀ μ : ProbabilityMeasure ℝ, TendstoInDistribution
      (fun r ω ↦ nonStatLinearStat (schwartzOneEquiv.symm gaussianSchwartz1D) ξ r ω -
        r * ∫ x : EuclideanSpace ℝ (Fin 1), schwartzOneEquiv.symm gaussianSchwartz1D x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (μ : Measure ℝ) →
      ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure ℝ) ≠ gaussianReal m v) :=
  ⟨thm_no_clt_alpha_1_dim_one_part1 hξ_indep hξ_id hc hφ, fun _ hμ ↦
    thm_no_clt_alpha_1_part2 (proj1D_iIndepFun hξ_indep) (proj1D_identDistrib hξ_id) hc
      (proj1D_hasCharFun hφ) (hμ.congr (fun r ↦ Eventually.of_forall fun ω ↦ by
        dsimp only; rw [nonStatLinearStat_dim_one_eq, schwartzOneEquiv.apply_symm_apply,
          integral_schwartzOneEquiv_symm]) (Eventually.of_forall fun _ ↦ rfl))⟩

end Papers.arxiv_2503_02627
