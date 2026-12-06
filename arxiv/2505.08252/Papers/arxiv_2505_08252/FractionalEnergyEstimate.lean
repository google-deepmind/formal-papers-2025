module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Fayziev, Shakhnoza Jumaeva, "On the
   Cauchy problem for the Langevin-type fractional equation", arXiv:2505.08252v2,
   https://arxiv.org/abs/2505.08252v2, DOI: https://doi.org/10.29229/uzmj.2025-2-10. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08252.HilbertOperatorCalculus
public import Papers.arxiv_2505_08252.MittagLefflerEstimates

import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Fractional Energy Estimates and Uniform Eigenfunction Tail Bounds

Formalizes Lemma 2.6 (`\label{Lemma6}`, `\label{epsiloneq}`) of Fayziev–Jumaeva together with
the uniform $\ell^2$-tail estimates used in Section 3 to establish continuity and operator-domain
membership of the eigenfunction expansion on $(0, T]$ and $[0, T]$.

## Main declarations

* `Papers.«arxiv-2505.08252».exists_tsum_norm_sq_inner_tail_lt_of_isCompact`: Dini-type uniform
  $\ell^2$-tail convergence on compact subsets of a Hilbert space.
* `Papers.«arxiv-2505.08252».continuousOn_of_continuousOn_rpow_apply`: graph-norm continuity
  transfer from $D(A^\varepsilon)$ to $H$.
* `Papers.«arxiv-2505.08252».tsum_norm_mul_rpow_mittagLeffler_integral_tail_le`,
  `Papers.«arxiv-2505.08252».tsum_norm_mul_rpow_mittagLeffler_integral_le`,
  `Papers.«arxiv-2505.08252».exists_tsum_norm_mul_rpow_mittagLeffler_integral_tail_lt`:
  Lemma 2.6 (`\label{Lemma6}`, `\label{epsiloneq}`) and its uniform $\ell^2$-tail form on
  $[0, T]$ ($AS_j^3$ and $K_3(t)$ in Section 3).

## Source correspondence

* `main.tex`: Section 2 (`\label{Lemma6}`, `\label{epsiloneq}`),
  Section 3 (`\label{Asj}`, `\label{yig2}`, `\label{deralpha}`).
-/

public section

namespace Papers.arxiv_2505_08252

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Interval _root_.LinearPMap NNReal _root_.Real

section UniformTailCompact

/-- Dini-type uniform $\ell^2$-tail convergence on compact subsets of a Hilbert space. -/
theorem exists_tsum_norm_sq_inner_tail_lt_of_isCompact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {K : Set H} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ y ∈ K, ∑' k : ℕ, ‖⟪v (k + N), y⟫_ℂ‖ ^ 2 < δ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ hy ↦ False.elim hy⟩
  let r : ℝ := Real.sqrt (δ / 5)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨S, _, hS_fin, hS_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self hr⟩)
  have hS_tail : ∀ x ∈ S, ∃ N : ℕ, ∑' k : ℕ, ‖⟪v (k + N), x⟫_ℂ‖ ^ 2 < δ / 5 := by
    intro x _
    have hsum := v.summable_norm_sq_inner x
    have htend : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖⟪v (k + N), x⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, ‖⟪v k, x⟫_ℂ‖ ^ 2) -
          ∑ k ∈ Finset.range N, ‖⟪v k, x⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
        rw [← sub_self (∑' k : ℕ, ‖⟪v k, x⟫_ℂ‖ ^ 2)]
        exact (tendsto_const_nhds (x := ∑' k : ℕ, ‖⟪v k, x⟫_ℂ‖ ^ 2)).sub hsum.hasSum.tendsto_sum_nat
      refine h1.congr fun N ↦ ?_
      have hsp := hsum.sum_add_tsum_nat_add N
      linarith
    exact ((tendsto_order.1 htend).2 (δ / 5) (by positivity)).exists
  choose N_of hN_of using hS_tail
  let Sfin : Finset H := hS_fin.toFinset
  let N : ℕ := Sfin.attach.sup fun x ↦ N_of x.1 (hS_fin.mem_toFinset.1 x.2)
  refine ⟨N, fun y hy ↦ ?_⟩
  obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.1 (hS_cov hy)
  have hxSfin : x ∈ Sfin := hS_fin.mem_toFinset.2 hxS
  have hxN_le : N_of x hxS ≤ N := Finset.le_sup
    (f := fun z : ↥Sfin ↦ N_of z.1 (hS_fin.mem_toFinset.1 z.2))
    (Finset.mem_attach Sfin ⟨x, hxSfin⟩)
  have htail_x : ∑' k : ℕ, ‖⟪v (k + N), x⟫_ℂ‖ ^ 2 < δ / 5 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hxN_le
    rw [hm]
    have hsp := ((summable_nat_add_iff (N_of x hxS)).2
      (v.summable_norm_sq_inner x)).sum_add_tsum_nat_add m
    have hnn : 0 ≤ ∑ k ∈ Finset.range m, ‖⟪v (k + N_of x hxS), x⟫_ℂ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcg : ∑' k : ℕ, ‖⟪v (k + (m + N_of x hxS)), x⟫_ℂ‖ ^ 2 =
        ∑' k : ℕ, ‖⟪v (k + m + N_of x hxS), x⟫_ℂ‖ ^ 2 := tsum_congr fun k ↦ by ring_nf
    linarith [hN_of x hxS]
  have htail_diff : ∑' k : ℕ, ‖⟪v (k + N), y - x⟫_ℂ‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    calc ∑' k : ℕ, ‖⟪v (k + N), y - x⟫_ℂ‖ ^ 2
        ≤ ∑' k : ℕ, ‖⟪v k, y - x⟫_ℂ‖ ^ 2 := by
          have hsp := (v.summable_norm_sq_inner (y - x)).sum_add_tsum_nat_add N
          have hnn : 0 ≤ ∑ k ∈ Finset.range N, ‖⟪v k, y - x⟫_ℂ‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
      _ = ‖y - x‖ ^ 2 := v.tsum_norm_sq_inner (y - x)
  have hdiff_lt : ‖y - x‖ ^ 2 < δ / 5 := by
    have hd : ‖y - x‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.1 hyx
    calc ‖y - x‖ ^ 2 < r ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hr.le).2 hd
      _ = δ / 5 := Real.sq_sqrt (by positivity)
  have hpt : ∀ k : ℕ, ‖⟪v (k + N), y⟫_ℂ‖ ^ 2 ≤
      2 * ‖⟪v (k + N), x⟫_ℂ‖ ^ 2 + 2 * ‖⟪v (k + N), y - x⟫_ℂ‖ ^ 2 := fun k ↦ by
    have heq : ⟪v (k + N), y⟫_ℂ = ⟪v (k + N), x⟫_ℂ + ⟪v (k + N), y - x⟫_ℂ := by
      rw [← inner_add_right, add_sub_cancel]
    have htri : ‖⟪v (k + N), y⟫_ℂ‖ ≤ ‖⟪v (k + N), x⟫_ℂ‖ + ‖⟪v (k + N), y - x⟫_ℂ‖ := by
      rw [heq]; exact norm_add_le _ _
    have hsq : (‖⟪v (k + N), x⟫_ℂ‖ + ‖⟪v (k + N), y - x⟫_ℂ‖) ^ 2 ≤
        2 * ‖⟪v (k + N), x⟫_ℂ‖ ^ 2 + 2 * ‖⟪v (k + N), y - x⟫_ℂ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖⟪v (k + N), x⟫_ℂ‖ - ‖⟪v (k + N), y - x⟫_ℂ‖)]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri).trans hsq
  have hsum_y := (summable_nat_add_iff N).2 (v.summable_norm_sq_inner y)
  have hsum_x := (summable_nat_add_iff N).2 (v.summable_norm_sq_inner x)
  have hsum_d := (summable_nat_add_iff N).2 (v.summable_norm_sq_inner (y - x))
  calc ∑' k : ℕ, ‖⟪v (k + N), y⟫_ℂ‖ ^ 2
      ≤ ∑' k : ℕ, (2 * ‖⟪v (k + N), x⟫_ℂ‖ ^ 2 + 2 * ‖⟪v (k + N), y - x⟫_ℂ‖ ^ 2) :=
        hsum_y.tsum_le_tsum hpt ((hsum_x.mul_left 2).add (hsum_d.mul_left 2))
    _ = 2 * ∑' k : ℕ, ‖⟪v (k + N), x⟫_ℂ‖ ^ 2 +
          2 * ∑' k : ℕ, ‖⟪v (k + N), y - x⟫_ℂ‖ ^ 2 := by
        rw [(hsum_x.mul_left 2).tsum_add (hsum_d.mul_left 2), tsum_mul_left, tsum_mul_left]
    _ < 2 * (δ / 5) + 2 * (δ / 5) := by linarith
    _ = 4 * δ / 5 := by ring
    _ < δ := by linarith

end UniformTailCompact

section EnergyEstimates

/-- Positive constant $C_{\alpha, \mu, \varepsilon} > 0$ from Lemma 2.2 (`\label{Lemma2}`)
satisfying $|t^{\alpha - 1} E_{\alpha, \mu}(-\lambda t^\alpha)| \le C \lambda^{\varepsilon - 1}
t^{\varepsilon \alpha - 1}$. -/
def mlRpowConst {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo 0 1) : ℝ :=
  Classical.choose (Complex.exists_norm_rpow_mul_mittagLeffler_neg_le hα (μ : ℂ) hε)

theorem mlRpowConst_pos {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    0 < mlRpowConst hα μ hε :=
  (Classical.choose_spec (Complex.exists_norm_rpow_mul_mittagLeffler_neg_le hα (μ : ℂ) hε)).1

theorem mlRpowConst_spec {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    ‖((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * t ^ α : ℝ) : ℂ))‖ ≤
      mlRpowConst hα μ hε * lam ^ (ε - 1) * t ^ (ε * α - 1) :=
  (Classical.choose_spec
    (Complex.exists_norm_rpow_mul_mittagLeffler_neg_le hα (μ : ℂ) hε)).2 hlam ht

/-- Continuity of `t ↦ A^ε ⟨f t, hf_dom t ht⟩` on `[0, T]` implies `ContinuousOn f (Icc 0 T)`
when eigenvalues satisfy `0 < c₀ ≤ lam k` and `0 ≤ ε`. -/
theorem continuousOn_of_continuousOn_rpow_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hlam : ∀ k : ℕ, c₀ ≤ lam k) {ε T : ℝ} (hε : 0 ≤ ε)
    {f : ℝ → H} (hf_dom : ∀ t ∈ Icc 0 T, f t ∈ (A.rpow hA hA_nn ε).domain)
    (hf_cont : ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 T then
        A.rpow hA hA_nn ε ⟨f t, hf_dom t ht⟩ else 0) (Icc 0 T)) :
    ContinuousOn f (Icc 0 T) := by
  rw [Metric.continuousOn_iff] at hf_cont ⊢
  intro t ht δ hδ
  have hc_pos : 0 < c₀ ^ ε := Real.rpow_pos_of_pos hc₀ ε
  obtain ⟨η, hη, hball⟩ := hf_cont t ht (c₀ ^ ε * δ) (mul_pos hc_pos hδ)
  refine ⟨η, hη, fun s hs hst ↦ ?_⟩
  have hsub_dom : f s - f t ∈ (A.rpow hA hA_nn ε).domain :=
    (A.rpow hA hA_nn ε).domain.sub_mem (hf_dom s hs) (hf_dom t ht)
  have hsub_eq : A.rpow hA hA_nn ε ⟨f s - f t, hsub_dom⟩ =
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ - A.rpow hA hA_nn ε ⟨f t, hf_dom t ht⟩ := by
    have hvec : (⟨f s - f t, hsub_dom⟩ : (A.rpow hA hA_nn ε).domain) =
        ⟨f s, hf_dom s hs⟩ - ⟨f t, hf_dom t ht⟩ := Subtype.ext rfl
    rw [hvec]
    exact LinearPMap.map_sub (A.rpow hA hA_nn ε) _ _
  have hcoerc := LinearPMap.mul_norm_le_norm_rpow_apply_of_hilbertBasis hA hA_nn v hv hc₀ hlam hε
    ⟨f s - f t, hsub_dom⟩
  have hdist := hball s hs hst
  simp only [hs, ht, ↓reduceDIte, dist_eq_norm] at hdist hcoerc ⊢
  rw [hsub_eq] at hcoerc
  exact (mul_lt_mul_iff_of_pos_left hc_pos).1 (lt_of_le_of_lt hcoerc hdist)

/-- **Tail version of Lemma 2.6** (`\label{Lemma6}`, `\label{epsiloneq}`): for $\alpha, \varepsilon
\in (0, 1)$, $\mu > 0$, $T \ge 0$, positive eigenvalues $\lambda_k > 0$, continuous
$f \in C([0, T]; H)$ with $f(s) \in D(A^\varepsilon)$ and tail $D(A^\varepsilon)$-energy bounded by
$M^2$, the shifted $\ell^2$ sum starting at index $N$ is bounded by
$(C T^{\varepsilon \alpha} / (\varepsilon \alpha))^2 M^2$. -/
theorem tsum_norm_mul_rpow_mittagLeffler_integral_tail_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α ε T M : ℝ} (hα : α ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    (μ : ℝ) (hM : 0 ≤ M) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain) (N : ℕ)
    (hM_bd : ∀ s ∈ Icc 0 T,
      ∑' k : ℕ, (lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f s⟫_ℂ‖ ^ 2 ≤ M ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable (fun k : ℕ ↦ ‖(lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t,
      ((t - η) ^ (α - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
          ⟪v (k + N), f η⟫_ℂ)‖ ^ 2) ∧
    ∑' k : ℕ, ‖(lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t,
      ((t - η) ^ (α - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
          ⟪v (k + N), f η⟫_ℂ)‖ ^ 2 ≤
      (mlRpowConst hα μ hε * T ^ (ε * α) / (ε * α)) ^ 2 * M ^ 2 := by
  let C : ℝ := mlRpowConst hα μ hε
  have hC : 0 < C := mlRpowConst_pos hα μ hε
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hT : 0 ≤ T := ht.2
    simp only [intervalIntegral.integral_same, mul_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, summable_zero, tsum_zero, true_and]
    positivity
  · have hεα : 0 < ε * α := mul_pos hε.1 hα.1
    let g : ℕ → ℝ → ℂ := fun k η ↦ (lam (k + N) : ℂ) *
      (((t - η) ^ (α - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
          ⟪v (k + N), f η⟫_ℂ))
    have hg_int : ∀ k : ℕ, IntegrableOn (g k) (Ioo 0 t) := by
      intro k
      have hfk_cont : ContinuousOn (fun η ↦ ⟪v (k + N), f η⟫_ℂ) (Icc 0 t) :=
        (((innerSL ℂ (v (k + N))).restrictScalars ℝ).continuous.comp_continuousOn
          (hf_cont.mono (Icc_subset_Icc_right ht.2)))
      have hpow_cont : ContinuousOn (fun η : ℝ ↦ (t - η) ^ α) (Icc 0 t) :=
        (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hα.1.le
      have hml_cont : ContinuousOn (fun η : ℝ ↦
          Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)))
          (Icc 0 t) :=
        (Complex.differentiable_mittagLeffler (by simpa using hα.1) _).continuous.comp_continuousOn
          ((Complex.ofRealCLM.continuous.comp_continuousOn
            (continuousOn_const.mul hpow_cont)).neg)
      let hrest : ℝ → ℂ := fun η ↦ (lam (k + N) : ℂ) *
        (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
          ⟪v (k + N), f η⟫_ℂ)
      have hrest_cont : ContinuousOn hrest (Icc 0 t) :=
        continuousOn_const.mul (hml_cont.mul hfk_cont)
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hrest_cont
      have hrpow_ii : IntervalIntegrable (fun η : ℝ ↦ (t - η) ^ (α - 1)) volume 0 t := by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
          (r := α - 1) (by linarith [hα.1])).comp_sub_left t).symm
      have hrpow_int : IntegrableOn (fun η : ℝ ↦ (((t - η) ^ (α - 1) : ℝ) : ℂ)) (Ioo 0 t) :=
        Complex.ofRealCLM.integrable_comp
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).1 hrpow_ii)
      refine (hrpow_int.bdd_mul
        (hrest_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun η hη ↦
          hM₀ η (Ioo_subset_Icc_self hη))).congr (Eventually.of_forall fun η ↦ ?_)
      dsimp only [g, hrest]
      rw [Complex.real_smul]; ring
    have hpt_bd : ∀ η ∈ Ioo 0 t, ∀ k : ℕ, ‖g k η‖ ^ 2 ≤
        (C * (t - η) ^ (ε * α - 1)) ^ 2 *
          ((lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2) := by
      intro η hη k
      have hts : 0 < t - η := sub_pos.mpr hη.2
      have hlam_pos : 0 < lam (k + N) := hlam (k + N)
      dsimp only [g]
      have hnorm_eq : ‖(lam (k + N) : ℂ) * (((t - η) ^ (α - 1) : ℝ) •
            (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
              ⟪v (k + N), f η⟫_ℂ))‖ =
          lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
            Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ *
            ‖⟪v (k + N), f η⟫_ℂ‖ := by
        rw [Complex.real_smul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hlam_pos.le]; ring
      rw [hnorm_eq]
      have hbd1 : ‖((t - η) ^ (α - 1) : ℝ) *
            Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ ≤
          C * (lam (k + N)) ^ (ε - 1) * (t - η) ^ (ε * α - 1) :=
        mlRpowConst_spec hα μ hε hlam_pos hts
      have hmul_le : lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
            Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ ≤
          (C * (t - η) ^ (ε * α - 1)) * (lam (k + N)) ^ ε := by
        calc lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
              Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖
            ≤ lam (k + N) * (C * (lam (k + N)) ^ (ε - 1) * (t - η) ^ (ε * α - 1)) :=
              mul_le_mul_of_nonneg_left hbd1 hlam_pos.le
          _ = C * (t - η) ^ (ε * α - 1) * (lam (k + N) * (lam (k + N)) ^ (ε - 1)) := by ring
          _ = C * (t - η) ^ (ε * α - 1) * (lam (k + N)) ^ ε := by
              rw [← Real.rpow_one_add' hlam_pos.le (by linarith [hε.1]),
                show 1 + (ε - 1) = ε by ring]
      have hnorm_le : lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
            Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ *
            ‖⟪v (k + N), f η⟫_ℂ‖ ≤
          (C * (t - η) ^ (ε * α - 1)) * ((lam (k + N)) ^ ε * ‖⟪v (k + N), f η⟫_ℂ‖) := by
        calc _ ≤ ((C * (t - η) ^ (ε * α - 1)) * (lam (k + N)) ^ ε) * ‖⟪v (k + N), f η⟫_ℂ‖ :=
              mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
          _ = _ := by ring
      calc (lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
              Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ *
              ‖⟪v (k + N), f η⟫_ℂ‖) ^ 2
          ≤ ((C * (t - η) ^ (ε * α - 1)) * ((lam (k + N)) ^ ε * ‖⟪v (k + N), f η⟫_ℂ‖)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hnorm_le 2
        _ = (C * (t - η) ^ (ε * α - 1)) ^ 2 *
              ((lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((lam (k + N)) ^ ε) 2,
              ← Real.rpow_mul hlam_pos.le]
            ring_nf
    have hsum_pt : ∀ η ∈ Ioo 0 t, Summable fun k : ℕ ↦ ‖g k η‖ ^ 2 := by
      intro η hη
      have hη_mem : η ∈ Icc 0 T := ⟨hη.1.le, hη.2.le.trans ht.2⟩
      have hs0 := (LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis hA hA_nn v hv
        (fun j ↦ (hlam j).le) ε (f η)).1 (hf_dom η hη_mem)
      exact (((summable_nat_add_iff N).2 hs0).mul_left _).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) (hpt_bd η hη)
    let B : ℝ → ℝ := fun η ↦ C * M * (t - η) ^ (ε * α - 1)
    have hB_int : IntegrableOn B (Ioo 0 t) := by
      have h1 : IntervalIntegrable (fun η : ℝ ↦ (t - η) ^ (ε * α - 1)) volume 0 t := by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
          (r := ε * α - 1) (by linarith)).comp_sub_left t).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).1 h1).const_mul (C * M)
    have hB_le : ∀ᵐ η ∂volume.restrict (Ioo 0 t),
        Real.sqrt (∑' k : ℕ, ‖g k η‖ ^ 2) ≤ B η := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
      have hη_mem : η ∈ Icc 0 T := ⟨hη.1.le, hη.2.le.trans ht.2⟩
      have hts : 0 < t - η := sub_pos.mpr hη.2
      have hs0 := ((summable_nat_add_iff N).2
        ((LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis
          hA hA_nn v hv (fun j ↦ (hlam j).le) ε (f η)).1 (hf_dom η hη_mem))).mul_left
        ((C * (t - η) ^ (ε * α - 1)) ^ 2)
      have htsum_le : ∑' k : ℕ, ‖g k η‖ ^ 2 ≤ (B η) ^ 2 := by
        calc ∑' k : ℕ, ‖g k η‖ ^ 2
            ≤ ∑' k : ℕ, (C * (t - η) ^ (ε * α - 1)) ^ 2 *
                ((lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2) :=
              (hsum_pt η hη).tsum_le_tsum (hpt_bd η hη) hs0
          _ = (C * (t - η) ^ (ε * α - 1)) ^ 2 *
                ∑' k : ℕ, (lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2 := tsum_mul_left
          _ ≤ (C * (t - η) ^ (ε * α - 1)) ^ 2 * M ^ 2 :=
              mul_le_mul_of_nonneg_left (hM_bd η hη_mem) (sq_nonneg _)
          _ = (B η) ^ 2 := by dsimp only [B]; ring
      exact Real.sqrt_le_iff.mpr ⟨by
        dsimp only [B]
        exact mul_nonneg (mul_nonneg hC.le hM) (Real.rpow_nonneg hts.le _), htsum_le⟩
    obtain ⟨hsumm_g, hmink⟩ := MeasureTheory.tsum_norm_setIntegral_Ioo_sq_le_of_bound ht_pos.le g
      hg_int (ae_restrict_of_forall_mem measurableSet_Ioo hsum_pt) hB_int hB_le
    have hint_eq : ∀ k : ℕ, (∫ η in Ioo 0 t, g k η) = (lam (k + N) : ℂ) *
        ∫ η in (0 : ℝ)..t, ((t - η) ^ (α - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
            ⟪v (k + N), f η⟫_ℂ) := fun k ↦ by
      rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
    have hB_eval : ∫ η in Ioo 0 t, B η = C * M * (t ^ (ε * α) / (ε * α)) := by
      simp_rw [B, integral_const_mul]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (ε * α - 1)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hεα.ne', sub_zero,
        sub_zero]
    have ht_pow : t ^ (ε * α) ≤ T ^ (ε * α) := Real.rpow_le_rpow ht.1 ht.2 hεα.le
    refine ⟨hsumm_g.congr fun k ↦ by rw [hint_eq k], ?_⟩
    calc ∑' k : ℕ, ‖(lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t,
            ((t - η) ^ (α - 1) : ℝ) •
              (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
                ⟪v (k + N), f η⟫_ℂ)‖ ^ 2
        = ∑' k : ℕ, ‖∫ η in Ioo 0 t, g k η‖ ^ 2 := tsum_congr fun k ↦ by rw [hint_eq k]
      _ ≤ (∫ η in Ioo 0 t, B η) ^ 2 := hmink
      _ = (C * M * (t ^ (ε * α) / (ε * α))) ^ 2 := by rw [hB_eval]
      _ ≤ (C * M * (T ^ (ε * α) / (ε * α))) ^ 2 := by gcongr
      _ = (C * T ^ (ε * α) / (ε * α)) ^ 2 * M ^ 2 := by ring

/-- **Lemma 2.6** (`\label{Lemma6}`, `\label{epsiloneq}`): for $\alpha, \varepsilon \in (0, 1)$,
$\mu \in \mathbb{R}$, $T \ge 0$, positive eigenvalues $\lambda_k > 0$, and
$f \in C([0, T]; D(A^\varepsilon))$ with $\sup_{s \in [0, T]} \|A^\varepsilon f(s)\| \le M$,
$$\sum_{k=0}^\infty \left\| \lambda_k \int_0^t (t - \eta)^{\alpha - 1}
  E_{\alpha, \mu}(-\lambda_k(t - \eta)^\alpha) \langle v_k, f(\eta) \rangle\,\mathrm{d}\eta
  \right\|^2 \le C_\varepsilon M^2$$
for all $t \in [0, T]$. -/
theorem tsum_norm_mul_rpow_mittagLeffler_integral_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α ε T M : ℝ} (hα : α ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    (μ : ℝ) (hM : 0 ≤ M) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hM_bd : ∀ s, (hs : s ∈ Icc 0 T) → ‖A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩‖ ≤ M) :
    ∃ C_ε > 0, ∀ {t : ℝ}, t ∈ Icc 0 T →
      Summable (fun k : ℕ ↦ ‖(lam k : ℂ) * ∫ η in (0 : ℝ)..t,
        ((t - η) ^ (α - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam k * (t - η) ^ α : ℝ) : ℂ)) *
            ⟪v k, f η⟫_ℂ)‖ ^ 2) ∧
      ∑' k : ℕ, ‖(lam k : ℂ) * ∫ η in (0 : ℝ)..t,
        ((t - η) ^ (α - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam k * (t - η) ^ α : ℝ) : ℂ)) *
            ⟪v k, f η⟫_ℂ)‖ ^ 2 ≤ C_ε * M ^ 2 := by
  refine ⟨(mlRpowConst hα μ hε * T ^ (ε * α) / (ε * α)) ^ 2 + 1, by positivity, fun {t} ht ↦ ?_⟩
  obtain ⟨hsumm, hle⟩ := tsum_norm_mul_rpow_mittagLeffler_integral_tail_le hA hA_nn
    v hv hlam hα hε μ hM hf_cont hf_dom 0 (fun s hs ↦ by
      simp only [add_zero]
      rw [← LinearPMap.norm_sq_rpow_apply_eq_tsum_of_hilbertBasis hA hA_nn v hv
        (fun j ↦ (hlam j).le) ε ⟨f s, hf_dom s hs⟩]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM_bd s hs) 2) ht
  simp only [add_zero] at hsumm hle
  exact ⟨hsumm, hle.trans (by nlinarith [sq_nonneg M])⟩

/-- **Uniform $\ell^2$-tail convergence for Lemma 2.6** on $[0, T]$ when
$s \mapsto A^\varepsilon f(s)$ is continuous on $[0, T]$ ($AS_j^3$ and $K_3(t)$ in Section 3). -/
theorem exists_tsum_norm_mul_rpow_mittagLeffler_integral_tail_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α ε T : ℝ} (hα : α ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 1)
    (μ : ℝ) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ t ∈ Icc 0 T,
      ∑' k : ℕ, ‖(lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t,
        ((t - η) ^ (α - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
            ⟪v (k + N), f η⟫_ℂ)‖ ^ 2 < δ := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · exact ⟨0, fun t ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2))⟩
  let Kconst : ℝ := (mlRpowConst hα μ hε * T ^ (ε * α) / (ε * α)) ^ 2 + 1
  have hK_pos : 0 < Kconst := by positivity
  let Φ : ℝ → H := fun s ↦ if hs : s ∈ Icc 0 T then A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0
  have hcomp : IsCompact (Φ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hf_rpow_cont
  obtain ⟨N, hN⟩ := exists_tsum_norm_sq_inner_tail_lt_of_isCompact v hcomp (div_pos hδ hK_pos)
  refine ⟨N, fun t ht ↦ ?_⟩
  let η₀ : ℝ := Real.sqrt (δ / Kconst)
  have hη₀ : 0 < η₀ := Real.sqrt_pos.mpr (div_pos hδ hK_pos)
  have htail := tsum_norm_mul_rpow_mittagLeffler_integral_tail_le hA hA_nn v hv
    hlam hα hε μ hη₀.le hf_cont hf_dom N (fun s hs ↦ ?_) ht
  · refine lt_of_le_of_lt htail.2 ?_
    have hη_sq : η₀ ^ 2 = δ / Kconst := Real.sq_sqrt (div_pos hδ hK_pos).le
    calc (mlRpowConst hα μ hε * T ^ (ε * α) / (ε * α)) ^ 2 * η₀ ^ 2
        < Kconst * (δ / Kconst) := by
          rw [hη_sq]; exact mul_lt_mul_of_pos_right (by dsimp only [Kconst]; linarith)
            (div_pos hδ hK_pos)
      _ = δ := mul_div_cancel₀ δ hK_pos.ne'
  · have hΦ_mem : Φ s ∈ Φ '' Icc 0 T := ⟨s, hs, rfl⟩
    have htail_lt := hN (Φ s) hΦ_mem
    have hinner_eq : ∀ k : ℕ, ‖⟪v (k + N), Φ s⟫_ℂ‖ ^ 2 =
        (lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f s⟫_ℂ‖ ^ 2 := fun k ↦ by
      dsimp only [Φ]
      rw [dite_eq_left hs, LinearPMap.inner_eigenbasis_rpow_apply hA hA_nn v hv
        (fun j ↦ (hlam j).le) ε ⟨f s, hf_dom s hs⟩ (k + N), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hlam _).le _), mul_pow,
        ← Real.rpow_natCast ((lam (k + N)) ^ ε) 2, ← Real.rpow_mul (hlam _).le]
      congr 2; ring
    simp_rw [hinner_eq] at htail_lt
    exact htail_lt.le.trans_eq (Real.sq_sqrt (div_pos hδ hK_pos).le).symm

end EnergyEstimates

end

end Papers.arxiv_2505_08252
