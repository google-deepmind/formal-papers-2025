module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "A Novel Interpretation of
   the Radon Transform's Ray- and Pixel-Driven Discretizations under Balanced Resolutions",
   arXiv:2501.11451 (v1), https://arxiv.org/abs/2501.11451, DOI:
   https://doi.org/10.1007/978-3-031-92366-1_11. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11451.Defs
public import Papers.arxiv_2501_11451.GridGeometry
public import Papers.arxiv_2501_11451.WeightsAndLemma1
public import Papers.arxiv_2501_11451.ContinuousOperators

/-!
# Convolutional Radon and Backprojection Operators on $L^2$

This module constructs the bounded linear convolutional Radon transform
$\mathcal{R}_\omega : L^2(\Omega) \to L^2(\mathcal{S})$ and convolutional backprojection
$\mathcal{R}_\omega^* : L^2(\mathcal{S}) \to L^2(\Omega)$ of Definition 2
(`SSVM_minipaper.tex:474-486`), proves their exact Hilbert-space adjointness, evaluates
`convBackprojFun` at spatial pixel centers, and derives the discrete Schur-test $L^2$ norm
identities and operator-norm bounds for `convRadonCLM`, `convBackprojCLM`, `rayRadonCLM`,
`rayBackprojCLM`, `pixelBackprojCLM`, and `pixelRadonCLM`.
-/

public section

namespace Papers.arxiv_2501_11451

open MeasureTheory Set Filter
open scoped Real ENNReal InnerProductSpace BigOperators

/-! ### Generic $L^2$ grid-kernel and Cauchy--Schwarz helpers -/

private lemma sq_sum_indicator_of_pairwiseDisjoint {α ι : Type*} [Fintype ι]
    (A : ι → Set α) (hdisj : Pairwise (Function.onFun Disjoint A)) (c : ι → ℝ) (x : α) :
    (∑ i : ι, (A i).indicator (fun _ ↦ (1 : ℝ)) x * c i) ^ 2 =
      ∑ i : ι, (A i).indicator (fun _ ↦ c i ^ 2) x := by
  by_cases hex : ∃ i₀ : ι, x ∈ A i₀
  · rcases hex with ⟨i₀, hi₀⟩
    have hnot : ∀ i, i ≠ i₀ → x ∉ A i := fun i hne hm ↦ Set.disjoint_left.mp (hdisj hne) hm hi₀
    rw [Finset.sum_eq_single i₀ (fun i _ hn ↦ by rw [indicator_of_notMem (hnot i hn), zero_mul])
      (by simp), Finset.sum_eq_single i₀ (fun i _ hn ↦ indicator_of_notMem (hnot i hn) _)
      (by simp)]; simp [indicator_of_mem hi₀]
  · push Not at hex; simp_rw [indicator_of_notMem (hex _), zero_mul]; simp

private lemma l2_norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, sq])

private lemma sq_setIntegral_le_measureReal_mul_setIntegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) {S : Set α} (hS : MeasurableSet S) :
    (∫ x in S, u x ∂μ) ^ 2 ≤ μ.real S * ∫ x in S, (u x) ^ 2 ∂μ := by
  have huS := (Lp.memLp u).indicator hS.nullMeasurableSet
  have hχS : MemLp (S.indicator (fun _ ↦ (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet
  let uS := huS.toLp (S.indicator u); let χS := hχS.toLp (S.indicator (fun _ ↦ (1 : ℝ)))
  have hinner : ⟪uS, χS⟫_ℝ = ∫ x in S, u x ∂μ := by
    rw [L2.inner_def, ← integral_indicator hS]; refine integral_congr_ae ?_
    filter_upwards [huS.coeFn_toLp, hχS.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, RCLike.conj_to_real, h1, h2]; by_cases hx : x ∈ S <;> simp [hx]
  have huS_sq : ‖uS‖ ^ 2 = ∫ x in S, (u x) ^ 2 ∂μ := by
    rw [l2_norm_sq_eq, ← integral_indicator hS]; refine integral_congr_ae ?_
    filter_upwards [huS.coeFn_toLp] with x hx; rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS]
  have hχS_sq : ‖χS‖ ^ 2 = μ.real S := by
    have hae : (fun x ↦ (χS x) ^ 2) =ᵐ[μ] S.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hχS.coeFn_toLp] with x hx; rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS]
    rw [l2_norm_sq_eq, integral_congr_ae hae, integral_indicator hS, setIntegral_const,
      smul_eq_mul, mul_one]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm uS χS) 2
  rwa [sq_abs, mul_pow, hinner, huS_sq, hχS_sq, mul_comm] at hsq

private lemma abs_setIntegral_le_sqrt_mul_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) {S : Set α} (hS : MeasurableSet S) :
    |∫ x in S, u x ∂μ| ≤ Real.sqrt (μ.real S) * ‖u‖ := by
  have hint := (setIntegral_le_integral (s := S) (Lp.memLp u).integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)).trans_eq (l2_norm_sq_eq u).symm
  refine abs_le_of_sq_le_sq ((sq_setIntegral_le_measureReal_mul_setIntegral_sq u hS).trans ?_)
    (by positivity)
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left hint (by positivity)

private noncomputable def gridKernelFun {α β ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace β] (ν : Measure β) (A : ι₁ → Set α) (B : ι₂ → Set β)
    (K : ι₁ → ι₂ → ℝ) (u : β → ℝ) (x : α) : ℝ :=
  ∑ i : ι₁, (A i).indicator (fun _ ↦ (1 : ℝ)) x * ∑ j : ι₂, K i j * ∫ y in B j, u y ∂ν

private lemma memLp_gridKernelFun {α β ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsFiniteMeasure μ]
    (ν : Measure β) {A : ι₁ → Set α} (hA : ∀ i, MeasurableSet (A i)) (B : ι₂ → Set β)
    (K : ι₁ → ι₂ → ℝ) (u : β → ℝ) : MemLp (gridKernelFun ν A B K u) 2 μ := by
  refine MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ ?_
  let c := ∑ j : ι₂, K i j * ∫ y in B j, u y ∂ν
  exact ((memLp_const c).indicator (hA i).nullMeasurableSet).ae_eq
    (.of_forall fun x ↦ by by_cases hx : x ∈ A i <;> simp [c, hx])

private lemma gridKernelFun_congr {α β ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace β] (ν : Measure β) (A : ι₁ → Set α) (B : ι₂ → Set β) (K : ι₁ → ι₂ → ℝ)
    {u₁ u₂ : β → ℝ} (hu₁ : Integrable u₁ ν) (hu₂ : Integrable u₂ ν) (h : u₁ =ᵐ[ν] u₂) :
    gridKernelFun ν A B K u₁ = gridKernelFun ν A B K u₂ := by
  ext x; refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦
    congrArg _ (sub_eq_zero.mp ((integral_sub hu₁.integrableOn hu₂.integrableOn).symm.trans
      (integral_eq_zero_of_ae ((ae_restrict_of_ae h).mono fun _ hy ↦ sub_eq_zero.mpr hy)))))

private noncomputable def gridKernelCLM {α β ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (A : ι₁ → Set α) (B : ι₂ → Set β)
    (hB : ∀ j, MeasurableSet (B j)) (K : ι₁ → ι₂ → ℝ) (F : (β → ℝ) → α → ℝ)
    (hF_mem : ∀ u, MemLp (F u) 2 μ) (hF_eq : ∀ u, F u = gridKernelFun ν A B K u) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  let M := ∑ i : ι₁, ∑ j : ι₂, |K i j| * Real.sqrt (ν.real univ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  LinearMap.mkContinuous {
    toFun := fun u ↦ (hF_mem u).toLp (F u)
    map_add' := fun u₁ u₂ ↦ by
      rw [← MemLp.toLp_add (hF_mem u₁) (hF_mem u₂)]
      refine MemLp.toLp_congr (hF_mem _) ((hF_mem u₁).add (hF_mem u₂)) (.of_forall fun x ↦ ?_)
      have hc := gridKernelFun_congr ν A B K ((Lp.memLp (u₁ + u₂)).integrable one_le_two)
        (((Lp.memLp u₁).integrable one_le_two).add ((Lp.memLp u₂).integrable one_le_two))
        (Lp.coeFn_add u₁ u₂)
      rw [hF_eq, congrFun hc x, hF_eq, hF_eq]; simp only [Pi.add_apply, gridKernelFun,
        integral_add ((Lp.memLp u₁).integrable one_le_two).integrableOn
          ((Lp.memLp u₂).integrable one_le_two).integrableOn, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c u ↦ by
      simp only [RingHom.id_apply]; rw [← MemLp.toLp_const_smul c (hF_mem u)]
      refine MemLp.toLp_congr (hF_mem _) ((hF_mem u).const_smul c) (.of_forall fun x ↦ ?_)
      have hc := gridKernelFun_congr ν A B K ((Lp.memLp (c • u)).integrable one_le_two)
        (((Lp.memLp u).integrable one_le_two).const_mul c) (Lp.coeFn_smul c u)
      rw [hF_eq, congrFun hc x, hF_eq]; simp only [Pi.smul_apply, smul_eq_mul, gridKernelFun,
        integral_const_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  } (Real.sqrt (μ.real univ) * M) fun u ↦ by
    have hbd : ∀ x, |F u x| ≤ M * ‖u‖ := fun x ↦ by
      rw [hF_eq]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)).trans_eq
        (by simp only [M, one_mul, ← Finset.sum_mul, ← mul_assoc] :
          (∑ i : ι₁, 1 * ∑ j : ι₂, |K i j| * (Real.sqrt (ν.real univ) * ‖u‖)) = M * ‖u‖)
      rw [abs_mul]; refine mul_le_mul (by by_cases hx : x ∈ A i <;> simp [hx])
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_setIntegral_le_sqrt_mul_norm u
            (hB j)).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (measureReal_mono
              (subset_univ _))) (norm_nonneg u))) (abs_nonneg _))) (abs_nonneg _) zero_le_one
    have hsq : ‖(hF_mem u).toLp (F u)‖ ^ 2 ≤ (Real.sqrt (μ.real univ) * M * ‖u‖) ^ 2 := by
      rw [l2_norm_sq_eq]
      refine ((integral_congr_ae ((hF_mem u).coeFn_toLp.mono fun x hx ↦ congrArg (· ^ 2)
        hx)).trans_le (integral_mono (hF_mem u).integrable_sq (integrable_const ((M * ‖u‖) ^ 2))
          fun x ↦ (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2))).trans_eq
        (by rw [integral_const, smul_eq_mul]; simp_rw [mul_pow]; rw [Real.sq_sqrt
          measureReal_nonneg, mul_assoc])
    exact (abs_of_nonneg (norm_nonneg _)).symm.trans_le (abs_le_of_sq_le_sq hsq (by positivity))

private lemma norm_sq_toLp_gridKernelFun_eq {α β ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsFiniteMeasure μ]
    (ν : Measure β) {A A' : ι₁ → Set α} (hA' : ∀ i, MeasurableSet (A' i))
    (hdisj' : Pairwise (Function.onFun Disjoint A')) (hAe : ∀ i, (A' i : Set α) =ᵐ[μ] A i)
    (B : ι₂ → Set β) (K : ι₁ → ι₂ → ℝ) (u : β → ℝ)
    {F : α → ℝ} (hF_mem : MemLp F 2 μ) (hF_eq : F = gridKernelFun ν A B K u) :
    ‖hF_mem.toLp F‖ ^ 2 =
      ∑ i : ι₁, μ.real (A i) * (∑ j : ι₂, K i j * ∫ y in B j, u y ∂ν) ^ 2 := by
  let c : ι₁ → ℝ := fun i ↦ ∑ j : ι₂, K i j * ∫ y in B j, u y ∂ν
  have hind : ∀ i : ι₁, (fun x ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[μ]
      fun x ↦ (A' i).indicator (fun _ ↦ (1 : ℝ)) x := fun i ↦ (hAe i).symm.mono fun x hx ↦ by
    simp only [Set.indicator]; split_ifs with h1 h2 <;> simp_all
  have hae_sq : (fun x ↦ (hF_mem.toLp F x) ^ 2) =ᵐ[μ]
      fun x ↦ ∑ i : ι₁, (A' i).indicator (fun _ ↦ c i ^ 2) x := by
    filter_upwards [hF_mem.coeFn_toLp,
      (eventually_all_finset Finset.univ).mpr fun i _ ↦ hind i] with x hx1 hx2
    rw [hx1, hF_eq]
    have hsum : gridKernelFun ν A B K u x = ∑ i : ι₁, (A' i).indicator (fun _ ↦ (1 : ℝ)) x * c i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hx2 i hi]
    rw [hsum]; exact sq_sum_indicator_of_pairwiseDisjoint A' hdisj' c x
  rw [l2_norm_sq_eq, integral_congr_ae hae_sq, MeasureTheory.integral_finsetSum Finset.univ
    fun i _ ↦ (integrable_const (c i ^ 2)).indicator (hA' i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_indicator (hA' i), setIntegral_const, smul_eq_mul, measureReal_congr (hAe i)]

private lemma inner_toLp_gridKernelFun_left {α β ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] {A : ι₁ → Set α} (hA : ∀ i, MeasurableSet (A i))
    (B : ι₂ → Set β) (K : ι₁ → ι₂ → ℝ) (u : β → ℝ) (v : Lp ℝ 2 μ)
    {F : α → ℝ} (hF_mem : MemLp F 2 μ) (hF_eq : F = gridKernelFun ν A B K u) :
    ⟪hF_mem.toLp F, v⟫_ℝ =
      ∑ i : ι₁, ∑ j : ι₂, K i j * (∫ y in B j, u y ∂ν) * (∫ x in A i, v x ∂μ) := by
  let c : ι₁ → ℝ := fun i ↦ ∑ j : ι₂, K i j * ∫ y in B j, u y ∂ν
  have hae : (fun x ↦ inner ℝ (hF_mem.toLp F x) (v x)) =ᵐ[μ]
      fun x ↦ ∑ i : ι₁, (A i).indicator (fun x ↦ c i * v x) x := by
    filter_upwards [hF_mem.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, RCLike.conj_to_real, hx, hF_eq, gridKernelFun, mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hm : x ∈ A i <;> simp [c, hm, mul_comm]
  rw [L2.inner_def, integral_congr_ae hae, MeasureTheory.integral_finsetSum Finset.univ
    fun i _ ↦ (((Lp.memLp v).integrable one_le_two).const_mul (c i)).indicator (hA i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_indicator (hA i), integral_const_mul]; dsimp only [c]; rw [Finset.sum_mul]

private lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) : (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  rw [show (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
      ∑ ab : α × β, ∑ cd : γ × δ, f ab.1 ab.2 cd.1 cd.2 by simp [Fintype.sum_prod_type],
    Finset.sum_comm]; simp [Fintype.sum_prod_type]

private lemma card_filter_affine_le {N : ℕ} {a b R : ℝ} (ha : a ≠ 0) (hR : 0 ≤ R) :
    ((Finset.univ.filter fun k : Fin N ↦ |(k : ℝ) * a + b| ≤ R).card : ℝ) ≤ 2 * R / |a| + 1 := by
  let S := Finset.univ.filter fun k : Fin N ↦ |(k : ℝ) * a + b| ≤ R
  change (S.card : ℝ) ≤ 2 * R / |a| + 1
  by_cases hS : S.Nonempty
  · let k₀ := S.min' hS; let M : ℕ := Nat.floor (2 * R / |a|)
    have hsub : S.image Fin.val ⊆ Finset.Icc k₀.1 (k₀.1 + M) := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have hk_ge : k₀ ≤ k := S.min'_le k hk
      have hdiff : ((k : ℝ) - (k₀ : ℝ)) * |a| ≤ 2 * R := by
        rw [← abs_of_nonneg (sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hk_ge)), ← abs_mul,
          show ((k : ℝ) - (k₀ : ℝ)) * a = ((k : ℝ) * a + b) - ((k₀ : ℝ) * a + b) by ring]
        exact (abs_sub _ _).trans (by
          linarith [(Finset.mem_filter.mp (S.min'_mem hS)).2, (Finset.mem_filter.mp hk).2])
      have hltM : (k : ℝ) - (k₀ : ℝ) < (M : ℝ) + 1 :=
        ((le_div_iff₀ (abs_pos.mpr ha)).mpr hdiff).trans_lt (Nat.lt_floor_add_one _)
      have h1 : k.1 < k₀.1 + M + 1 := by exact_mod_cast (by linarith : (k : ℝ) < k₀ + M + 1)
      exact Finset.mem_Icc.mpr ⟨hk_ge, by omega⟩
    have hcard_nat : S.card ≤ M + 1 := ((Finset.card_image_of_injective S Fin.val_injective
      ).symm.trans_le (Finset.card_le_card hsub)).trans (by simp [Nat.card_Icc]; omega)
    exact (by exact_mod_cast hcard_nat : (S.card : ℝ) ≤ (M : ℝ) + 1).trans
      (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R / |a|)])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]; positivity

private lemma sinoPixel_pairwiseDisjoint (d : Discretization) :
    Pairwise (Function.onFun Disjoint fun qp : Fin d.Nphi × Fin d.Ns ↦
      d.anglePixel qp.1 ×ˢ d.detPixel qp.2) := fun qp₁ qp₂ hne ↦ by
  by_cases hq : qp₁.1 = qp₂.1
  · exact (d.detPixel_pairwiseDisjoint fun hp ↦ hne (Prod.ext hq hp)).set_prod_right _ _
  · exact (d.anglePixel_pairwiseDisjoint hq).set_prod_left _ _

private lemma pixelOpenSquare_ae_eq_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    (d.pixelOpenSquare i j : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[diskMeasure] d.pixelSquare i j := by
  rw [ae_eq_set]; refine ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.mpr fun x hx ↦ by
      rw [d.mem_pixelOpenSquare_iff] at hx; rw [d.mem_pixelSquare_iff]; exact ⟨hx.1.le, hx.2.le⟩,
      measure_empty]
  · rw [← d.frontier_pixelSquare_eq_diff, ← le_zero_iff]
    exact (diskMeasure_def ▸ Measure.restrict_apply_le _ _).trans_eq
      (d.volume_frontier_pixelSquare i j)

private lemma measurableSet_sinoProd (d : Discretization) (qp : Fin d.Nphi × Fin d.Ns) :
    MeasurableSet (d.anglePixel qp.1 ×ˢ d.detPixel qp.2) :=
  (d.measurableSet_anglePixel qp.1).prod (d.measurableSet_detPixel qp.2)

private lemma measurableSet_pixelSquareProd (d : Discretization) (ij : Fin d.Nx × Fin d.Nx) :
    MeasurableSet (d.pixelSquare ij.1 ij.2) := d.measurableSet_pixelSquare ij.1 ij.2

private lemma convRadonFun_eq_gridKernelFun (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : convRadonFun d ω f = gridKernelFun diskMeasure
      (fun qp : Fin d.Nphi × Fin d.Ns ↦ d.anglePixel qp.1 ×ˢ d.detPixel qp.2)
      (fun ij : Fin d.Nx × Fin d.Nx ↦ d.pixelSquare ij.1 ij.2) (fun qp ij ↦ ω (d.phi qp.1)
        (⟪d.pixelCenter ij.1 ij.2, unitDir (d.phi qp.1)⟫_ℝ - d.detCenter qp.2)) f := by
  ext ps; simp only [convRadonFun_apply, gridKernelFun, Fintype.sum_prod_type]

private lemma convBackprojFun_eq_gridKernelFun (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) : convBackprojFun d ω g = gridKernelFun sinoMeasure
      (fun ij : Fin d.Nx × Fin d.Nx ↦ d.pixelSquare ij.1 ij.2)
      (fun qp : Fin d.Nphi × Fin d.Ns ↦ d.anglePixel qp.1 ×ˢ d.detPixel qp.2) (fun ij qp ↦
        ω (d.phi qp.1) (⟪d.pixelCenter ij.1 ij.2, unitDir (d.phi qp.1)⟫_ℝ - d.detCenter qp.2))
      g := by ext x; simp only [convBackprojFun_apply, gridKernelFun, Fintype.sum_prod_type]

/-! ### Convolutional Radon and backprojection operators on $L^2$ -/

/-- The point-level convolutional Radon transform belongs to $L^2(\mathcal{S})$. -/
theorem memLp_convRadonFun (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : MemLp (convRadonFun d ω f) 2 sinoMeasure := by
  rw [convRadonFun_eq_gridKernelFun]
  exact memLp_gridKernelFun sinoMeasure diskMeasure (measurableSet_sinoProd d) _ _ f

/-- Congruence of `convRadonFun` under almost-everywhere equality on $\Omega$. -/
theorem ae_convRadonFun_congr (d : Discretization) (ω : ℝ → ℝ → ℝ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₁ : Integrable f₁ diskMeasure)
    (hf₂ : Integrable f₂ diskMeasure) (h : f₁ =ᵐ[diskMeasure] f₂) :
    convRadonFun d ω f₁ = convRadonFun d ω f₂ := by
  simp_rw [convRadonFun_eq_gridKernelFun d ω]
  exact gridKernelFun_congr diskMeasure _ _ _ hf₁ hf₂ h

/-- The convolutional Radon transform $\mathcal{R}_\omega : L^2(\Omega) \to L^2(\mathcal{S})$. -/
noncomputable def convRadonCLM (d : Discretization) (ω : ℝ → ℝ → ℝ) :
    Lp ℝ 2 diskMeasure →L[ℝ] Lp ℝ 2 sinoMeasure :=
  gridKernelCLM sinoMeasure diskMeasure
    (fun qp : Fin d.Nphi × Fin d.Ns ↦ d.anglePixel qp.1 ×ˢ d.detPixel qp.2)
    (fun ij : Fin d.Nx × Fin d.Nx ↦ d.pixelSquare ij.1 ij.2) (measurableSet_pixelSquareProd d)
    (fun qp ij ↦ ω (d.phi qp.1) (⟪d.pixelCenter ij.1 ij.2, unitDir (d.phi qp.1)⟫_ℝ -
      d.detCenter qp.2)) (convRadonFun d ω) (memLp_convRadonFun d ω)
    (convRadonFun_eq_gridKernelFun d ω)

@[simp] theorem convRadonCLM_apply (d : Discretization) (ω : ℝ → ℝ → ℝ) (f : Lp ℝ 2 diskMeasure) :
    convRadonCLM d ω f = (memLp_convRadonFun d ω f).toLp (convRadonFun d ω f) := by rfl

lemma convRadonCLM_def (d : Discretization) (ω : ℝ → ℝ → ℝ) :
    (convRadonCLM d ω : Lp ℝ 2 diskMeasure → Lp ℝ 2 sinoMeasure) =
      fun (f : Lp ℝ 2 diskMeasure) ↦ (memLp_convRadonFun d ω f).toLp (convRadonFun d ω f) := by
  funext f; exact convRadonCLM_apply d ω f

/-- Almost-everywhere evaluation of `convRadonCLM`. -/
theorem coeFn_convRadonCLM (d : Discretization) (ω : ℝ → ℝ → ℝ) (f : Lp ℝ 2 diskMeasure) :
    (convRadonCLM d ω f : ℝ × ℝ → ℝ) =ᵐ[sinoMeasure] convRadonFun d ω f :=
  (memLp_convRadonFun d ω f).coeFn_toLp

/-- The ray-driven Radon transform $\mathcal{R}_\delta^{\mathrm{rd}}$. -/
noncomputable def rayRadonCLM (d : Discretization) :
    Lp ℝ 2 diskMeasure →L[ℝ] Lp ℝ 2 sinoMeasure := convRadonCLM d (rayWeight d)

lemma rayRadonCLM_def (d : Discretization) : rayRadonCLM d = convRadonCLM d (rayWeight d) := by rfl

/-- The pixel-driven Radon transform $\mathcal{R}_\delta^{\mathrm{pd}}$. -/
noncomputable def pixelRadonCLM (d : Discretization) :
    Lp ℝ 2 diskMeasure →L[ℝ] Lp ℝ 2 sinoMeasure := convRadonCLM d (fun _ t ↦ pixelWeight d t)

lemma pixelRadonCLM_def (d : Discretization) :
    pixelRadonCLM d = convRadonCLM d (fun _ t ↦ pixelWeight d t) := by rfl

/-- The point-level convolutional backprojection belongs to $L^2(\Omega)$. -/
theorem memLp_convBackprojFun (d : Discretization) (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ) :
    MemLp (convBackprojFun d ω g) 2 diskMeasure := by
  rw [convBackprojFun_eq_gridKernelFun]
  exact memLp_gridKernelFun diskMeasure sinoMeasure (measurableSet_pixelSquareProd d) _ _ g

/-- Congruence of `convBackprojFun` under almost-everywhere equality on $\mathcal{S}$. -/
theorem ae_convBackprojFun_congr (d : Discretization) (ω : ℝ → ℝ → ℝ)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : Integrable g₁ sinoMeasure) (hg₂ : Integrable g₂ sinoMeasure)
    (h : g₁ =ᵐ[sinoMeasure] g₂) : convBackprojFun d ω g₁ = convBackprojFun d ω g₂ := by
  simp_rw [convBackprojFun_eq_gridKernelFun d ω]
  exact gridKernelFun_congr sinoMeasure _ _ _ hg₁ hg₂ h

/-- The convolutional backprojection $\mathcal{R}_\omega^* : L^2(\mathcal{S}) \to L^2(\Omega)$. -/
noncomputable def convBackprojCLM (d : Discretization) (ω : ℝ → ℝ → ℝ) :
    Lp ℝ 2 sinoMeasure →L[ℝ] Lp ℝ 2 diskMeasure :=
  gridKernelCLM diskMeasure sinoMeasure
    (fun ij : Fin d.Nx × Fin d.Nx ↦ d.pixelSquare ij.1 ij.2)
    (fun qp : Fin d.Nphi × Fin d.Ns ↦ d.anglePixel qp.1 ×ˢ d.detPixel qp.2)
    (measurableSet_sinoProd d) (fun ij qp ↦ ω (d.phi qp.1)
      (⟪d.pixelCenter ij.1 ij.2, unitDir (d.phi qp.1)⟫_ℝ - d.detCenter qp.2))
    (convBackprojFun d ω) (memLp_convBackprojFun d ω) (convBackprojFun_eq_gridKernelFun d ω)

@[simp] theorem convBackprojCLM_apply (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (g : Lp ℝ 2 sinoMeasure) :
    convBackprojCLM d ω g = (memLp_convBackprojFun d ω g).toLp (convBackprojFun d ω g) := by rfl

lemma convBackprojCLM_def (d : Discretization) (ω : ℝ → ℝ → ℝ) :
    (convBackprojCLM d ω : Lp ℝ 2 sinoMeasure → Lp ℝ 2 diskMeasure) = fun (g : Lp ℝ 2 sinoMeasure) ↦
      (memLp_convBackprojFun d ω g).toLp (convBackprojFun d ω g) := by
  funext g; exact convBackprojCLM_apply d ω g

/-- Almost-everywhere evaluation of `convBackprojCLM`. -/
theorem coeFn_convBackprojCLM (d : Discretization) (ω : ℝ → ℝ → ℝ) (g : Lp ℝ 2 sinoMeasure) :
    (convBackprojCLM d ω g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskMeasure]
      convBackprojFun d ω g := (memLp_convBackprojFun d ω g).coeFn_toLp

/-- The ray-driven backprojection $(\mathcal{R}_\delta^{\mathrm{rd}})^*$. -/
noncomputable def rayBackprojCLM (d : Discretization) :
    Lp ℝ 2 sinoMeasure →L[ℝ] Lp ℝ 2 diskMeasure := convBackprojCLM d (rayWeight d)

lemma rayBackprojCLM_def (d : Discretization) :
    rayBackprojCLM d = convBackprojCLM d (rayWeight d) := by rfl

/-- The pixel-driven backprojection $(\mathcal{R}_\delta^{\mathrm{pd}})^*$. -/
noncomputable def pixelBackprojCLM (d : Discretization) :
    Lp ℝ 2 sinoMeasure →L[ℝ] Lp ℝ 2 diskMeasure := convBackprojCLM d (fun _ t ↦ pixelWeight d t)

lemma pixelBackprojCLM_def (d : Discretization) :
    pixelBackprojCLM d = convBackprojCLM d (fun _ t ↦ pixelWeight d t) := by rfl

/-! ### Exact Hilbert-space adjointness and pixel-center evaluation -/

/-- Exact Hilbert-space adjointness $\langle \mathcal{R}_\omega f, g \rangle_{L^2(\mathcal{S})} =
\langle f, \mathcal{R}_\omega^* g \rangle_{L^2(\Omega)}$. -/
theorem inner_convRadonCLM_eq_inner_convBackprojCLM (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (f : Lp ℝ 2 diskMeasure) (g : Lp ℝ 2 sinoMeasure) :
    ⟪convRadonCLM d ω f, g⟫_ℝ = ⟪f, convBackprojCLM d ω g⟫_ℝ := by
  rw [convRadonCLM_apply, inner_toLp_gridKernelFun_left sinoMeasure diskMeasure
    (measurableSet_sinoProd d) _ _ f g _ (convRadonFun_eq_gridKernelFun d ω f),
    real_inner_comm, convBackprojCLM_apply, inner_toLp_gridKernelFun_left diskMeasure sinoMeasure
    (measurableSet_pixelSquareProd d) _ _ g f _ (convBackprojFun_eq_gridKernelFun d ω g),
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact adjoint identity $\mathcal{R}_\omega^* = (\mathcal{R}_\omega)^\dagger$. -/
theorem convBackprojCLM_eq_adjoint (d : Discretization) (ω : ℝ → ℝ → ℝ) :
    convBackprojCLM d ω = (convRadonCLM d ω).adjoint :=
  (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun g f ↦ by
    simpa only [real_inner_comm] using (inner_convRadonCLM_eq_inner_convBackprojCLM d ω f g).symm

/-- Exact adjoint identity for the ray-driven operators. -/
theorem rayBackprojCLM_eq_adjoint (d : Discretization) :
    rayBackprojCLM d = (rayRadonCLM d).adjoint := convBackprojCLM_eq_adjoint d (rayWeight d)

/-- Exact adjoint identity for the pixel-driven operators. -/
theorem pixelBackprojCLM_eq_adjoint (d : Discretization) :
    pixelBackprojCLM d = (pixelRadonCLM d).adjoint :=
  convBackprojCLM_eq_adjoint d (fun _ t ↦ pixelWeight d t)

private lemma pixelCenter_mem_pixelSquare_iff (d : Discretization) (i j i' j' : Fin d.Nx) :
    d.pixelCenter i j ∈ d.pixelSquare i' j' ↔ i' = i ∧ j' = j := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ hi ▸ hj ▸ d.pixelCenter_mem_pixelSquare _ _⟩
  rw [d.mem_pixelSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_zero,
    d.pixelCenter_ofLp_one, d.pixelCenter_ofLp_one] at h
  have hc : ∀ a b : Fin d.Nx,
      |((a : ℝ) + 1 / 2) * d.δx - 1 - (((b : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2 → b = a := by
    intro a b hab
    rw [show ((a : ℝ) + 1 / 2) * d.δx - 1 - (((b : ℝ) + 1 / 2) * d.δx - 1) =
        ((a : ℝ) - (b : ℝ)) * d.δx by ring, abs_mul, abs_of_pos d.δx_pos] at hab
    have hle := abs_le.mp ((mul_le_mul_iff_of_pos_right d.δx_pos).mp
      (hab.trans_eq (by ring) : |((a : ℝ) - (b : ℝ))| * d.δx ≤ (1 / 2) * d.δx))
    have h1 : a.1 < b.1 + 1 := by exact_mod_cast (by linarith : (a : ℝ) < b + 1)
    have h2 : b.1 < a.1 + 1 := by exact_mod_cast (by linarith : (b : ℝ) < a + 1)
    exact Fin.ext (by omega)
  exact ⟨hc i i' h.1, hc j j' h.2⟩

/-- Pointwise evaluation of `convBackprojFun` at a spatial pixel center $x_{ij}$. -/
theorem convBackprojFun_pixelCenter (d : Discretization) (ω : ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (i j : Fin d.Nx) :
    convBackprojFun d ω g (d.pixelCenter i j) =
      ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
        ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          ∫ ps in d.anglePixel q ×ˢ d.detPixel p, g ps ∂sinoMeasure := by
  rw [convBackprojFun_apply, Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦
    by simp [mt (fun h ↦ ((pixelCenter_mem_pixelSquare_iff d i j i' j').mp h).1) hi']) (by simp),
    Finset.sum_eq_single j (fun j' _ hj' ↦ by
      simp [mt (fun h ↦ ((pixelCenter_mem_pixelSquare_iff d i j i j').mp h).2) hj']) (by simp)]
  simp [d.pixelCenter_mem_pixelSquare i j]

/-! ### Discrete $L^2$ norm identities, Schur test, and operator-norm bounds -/

/-- Exact discrete $L^2$ norm formula for `convRadonCLM`. -/
theorem norm_sq_convRadonCLM_eq (d : Discretization) (ω : ℝ → ℝ → ℝ) (f : Lp ℝ 2 diskMeasure) :
    ‖convRadonCLM d ω f‖ ^ 2 =
      ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns, d.angleWidth q * d.δs *
        (∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
          ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
            ∫ x in d.pixelSquare i j, f x ∂diskMeasure) ^ 2 := by
  rw [convRadonCLM_apply, norm_sq_toLp_gridKernelFun_eq sinoMeasure diskMeasure
    (A := fun qp : Fin d.Nphi × Fin d.Ns ↦ d.anglePixel qp.1 ×ˢ d.detPixel qp.2)
    (measurableSet_sinoProd d) (sinoPixel_pairwiseDisjoint d)
    (fun _ ↦ ae_eq_set.mpr ⟨by simp, by simp⟩) _ _ f _
    (convRadonFun_eq_gridKernelFun d ω f), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by
    rw [Measure.real_def, d.sinoMeasure_prod_anglePixel_detPixel q p,
      ENNReal.toReal_ofReal (mul_nonneg (d.angleWidth_pos q).le d.δs_pos.le), Fintype.sum_prod_type]

/-- Exact discrete $L^2$ norm formula for `convBackprojCLM`. -/
theorem norm_sq_convBackprojCLM_eq (d : Discretization) (ω : ℝ → ℝ → ℝ) (g : Lp ℝ 2 sinoMeasure) :
    ‖convBackprojCLM d ω g‖ ^ 2 =
      ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, diskMeasure.real (d.pixelSquare i j) *
        (∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
          ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
            ∫ ps in d.anglePixel q ×ˢ d.detPixel p, g ps ∂sinoMeasure) ^ 2 := by
  rw [convBackprojCLM_apply, norm_sq_toLp_gridKernelFun_eq diskMeasure sinoMeasure
    (fun ij ↦ d.measurableSet_pixelOpenSquare ij.1 ij.2) (fun _ _ h ↦ d.pixelOpenSquare_disjoint h)
    (fun ij ↦ pixelOpenSquare_ae_eq_pixelSquare d ij.1 ij.2) _ _ g _
    (convBackprojFun_eq_gridKernelFun d ω g), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp_rw [Fintype.sum_prod_type]

/-- Discrete Schur-test $L^2$ operator-norm bound for `convRadonCLM`. -/
theorem norm_convRadonCLM_le_of_schur (d : Discretization) (ω : ℝ → ℝ → ℝ) {A B : ℝ}
    (hω : ∀ q p, 0 ≤ ω (d.phi q) p) (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hrow : ∀ q p, ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
      d.δx ^ 2 * ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) ≤ A)
    (hcol : ∀ i j, ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
      d.angleWidth q * d.δs *
        ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) ≤ B) :
    ‖convRadonCLM d ω‖ ≤ Real.sqrt (A * B) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦
    (abs_of_nonneg (norm_nonneg _)).symm.trans_le (abs_le_of_sq_le_sq ?_ (by positivity))
  let w := fun q p i j ↦ ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p)
  let c := fun i j ↦ ∫ x in d.pixelSquare i j, f x ∂diskMeasure
  let e := fun i j ↦ ∫ x in d.pixelSquare i j, (f x) ^ 2 ∂diskMeasure
  have he_nn : ∀ i j, 0 ≤ e i j := fun i j ↦
    setIntegral_nonneg (d.measurableSet_pixelSquare i j) fun _ _ ↦ sq_nonneg _
  have hc_sq : ∀ i j, (c i j) ^ 2 ≤ d.δx ^ 2 * e i j := fun i j ↦
    (sq_setIntegral_le_measureReal_mul_setIntegral_sq f (d.measurableSet_pixelSquare i j)).trans
      (mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (d.diskMeasure_pixelSquare_le i j)).trans_eq (ENNReal.toReal_ofReal (by positivity)))
        (he_nn i j))
  have hqp_bd : ∀ q p, (∑ i : Fin d.Nx, ∑ j : Fin d.Nx, w q p i j * c i j) ^ 2 ≤
      A * ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, w q p i j * e i j := fun q p ↦ by
    let u : Fin d.Nx × Fin d.Nx → ℝ := fun ij ↦ d.δx * Real.sqrt (w q p ij.1 ij.2)
    let v : Fin d.Nx × Fin d.Nx → ℝ := fun ij ↦ Real.sqrt (w q p ij.1 ij.2) / d.δx * c ij.1 ij.2
    have huv : (∑ i : Fin d.Nx, ∑ j : Fin d.Nx, w q p i j * c i j) = ∑ ij, u ij * v ij := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      calc w q p i j * c i j = Real.sqrt (w q p i j) * Real.sqrt (w q p i j) * c i j := by
            rw [Real.mul_self_sqrt (hω q _)]
        _ = u (i, j) * v (i, j) := by dsimp only [u, v]; field_simp [d.δx_ne_zero]
    have hv2 : ∑ ij, v ij ^ 2 ≤ ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, w q p i j * e i j := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [v]; rw [mul_pow, div_pow, Real.sq_sqrt (hω q _), div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos d.δx_pos 2)]
      exact (mul_le_mul_of_nonneg_left (hc_sq i j) (hω q _)).trans_eq (by dsimp [w]; ring)
    exact huv ▸ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v).trans (mul_le_mul
      (by rw [Fintype.sum_prod_type]; simpa only [u, w, mul_pow, Real.sq_sqrt (hω q _)] using
        hrow q p) hv2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA_nn)
  rw [norm_sq_convRadonCLM_eq, mul_pow, Real.sq_sqrt (mul_nonneg hA_nn hB_nn)]
  calc ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns, d.angleWidth q * d.δs *
        (∑ i : Fin d.Nx, ∑ j : Fin d.Nx, w q p i j * c i j) ^ 2
      ≤ ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns, d.angleWidth q * d.δs *
          (A * ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, w q p i j * e i j) :=
        Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (hqp_bd q p) (mul_nonneg (d.angleWidth_pos q).le d.δs_pos.le)
    _ = A * ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
          (∑ q : Fin d.Nphi, ∑ p : Fin d.Ns, d.angleWidth q * d.δs * w q p i j) * e i j := by
        simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [sum4_swap]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ A * ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, B * e i j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hcol i j) (he_nn i j)) hA_nn
    _ = A * B * ‖f‖ ^ 2 := by
        dsimp only [e]; simp_rw [← Finset.mul_sum]
        rw [l2_norm_sq_eq, ← mul_assoc,
          d.diskMeasure_sum_integral_pixelSquare (Lp.memLp f).integrable_sq]

/-- Discrete Schur-test $L^2$ operator-norm bound for `convBackprojCLM`. -/
theorem norm_convBackprojCLM_le_of_schur (d : Discretization) (ω : ℝ → ℝ → ℝ) {A B : ℝ}
    (hω : ∀ q p, 0 ≤ ω (d.phi q) p) (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hrow : ∀ q p, ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
      d.δx ^ 2 * ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) ≤ A)
    (hcol : ∀ i j, ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
      d.angleWidth q * d.δs *
        ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) ≤ B) :
    ‖convBackprojCLM d ω‖ ≤ Real.sqrt (A * B) := by
  rw [convBackprojCLM_eq_adjoint, LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
  exact norm_convRadonCLM_le_of_schur d ω hω hA_nn hB_nn hrow hcol

private lemma pixelBasis_bounds_and_support (d : Discretization) (i j : Fin d.Nx)
    (x : EuclideanSpace ℝ (Fin 2)) : d.pixelBasis i j x ≤ 1 ∧
      (d.pixelBasis i j x ≠ 0 → x ∈ d.pixelSquare i j) ∧ (x ∈ d.pixelSquare i j → ‖x‖ ^ 2 ≤ 2) := by
  have hhalf := d.pixelBasis_eq_half_add i j x
  refine ⟨?_, ?_, ?_⟩
  · rw [hhalf]; by_cases h1 : x ∈ d.pixelSquare i j <;>
      by_cases h2 : x ∈ d.pixelOpenSquare i j <;> simp [h1, h2] <;> norm_num
  · intro hne; by_contra hnot
    have hnot' : x ∉ d.pixelOpenSquare i j := fun ho ↦ hnot ((d.mem_pixelSquare_iff _ _ _).mpr
      (by rw [d.mem_pixelOpenSquare_iff] at ho; exact ⟨ho.1.le, ho.2.le⟩))
    rw [hhalf, indicator_of_notMem hnot, indicator_of_notMem hnot'] at hne; norm_num at hne
  · intro hx; rw [d.mem_pixelSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one] at hx
    have hc : ∀ (k : Fin d.Nx) (u : ℝ), |u - (((k : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2 →
        |u| ≤ 1 := fun k u hu ↦ by
      have hk := abs_le.mp hu; have h0 := mul_nonneg (Nat.cast_nonneg k.1) d.δx_pos.le
      have hN : ((k : ℝ) + 1) * d.δx ≤ 2 := (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt k.2) d.δx_pos.le).trans_eq d.Nx_mul_δx
      rw [abs_le]; constructor <;> linarith
    have hx0 := abs_le.mp (hc i (x.ofLp 0) hx.1); have hx1 := abs_le.mp (hc j (x.ofLp 1) hx.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith

/-- Row Schur bound for the ray-driven kernel:
$\sum_{i,j} \delta_x^2\,\omega_\delta^{\mathrm{rd}}(\phi_q, x_{ij}\cdot\vartheta_q - s_p)
\le 8\sqrt{2}$. -/
theorem rayWeight_row_sum_le (d : Discretization) (q : Fin d.Nphi) (p : Fin d.Ns) :
    ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, d.δx ^ 2 *
        rayWeight d (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) ≤
      8 * Real.sqrt 2 := by
  have hφ : d.phi q ∈ Ico 0 Real.pi := ⟨d.hphi_nonneg q, d.hphi_lt_pi q⟩
  let L : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ d.detCenter p • unitDir (d.phi q) + t • unitPerp (d.phi q)
  have hrew : ∀ i j : Fin d.Nx, d.δx ^ 2 * rayWeight d (d.phi q)
      (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) =
      ∫ t : ℝ, d.pixelBasis i j (L t) := fun i j ↦ by
    have hrad := realRadonTransform_pixelBasis d i j hφ (d.detCenter p)
    rw [realRadonTransform_apply] at hrad; simp_rw [← unitDir_def, ← unitPerp_def] at hrad
    exact hrad.symm
  have hint_j : ∀ i : Fin d.Nx, Integrable (fun t : ℝ ↦ ∑ j : Fin d.Nx, d.pixelBasis i j (L t))
      volume := fun i ↦ MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    integrable_pixelBasis_line d i j (d.phi q) (d.detCenter p)
  have hcard2 : ∀ u : ℝ, ((Finset.univ.filter fun k : Fin d.Nx ↦
      |u - (((k : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2).card : ℝ) ≤ 2 := fun u ↦ by
    have heq : (Finset.univ.filter fun k : Fin d.Nx ↦ |u - (((k : ℝ) + 1 / 2) * d.δx - 1)| ≤
        d.δx / 2) = Finset.univ.filter fun k : Fin d.Nx ↦ |(k : ℝ) * d.δx +
          ((1 / 2) * d.δx - 1 - u)| ≤ d.δx / 2 := Finset.filter_congr fun k _ ↦ by
      rw [← abs_neg (u - (((k : ℝ) + 1 / 2) * d.δx - 1)), show -(u - (((k : ℝ) + 1 / 2) * d.δx -
        1)) = (k : ℝ) * d.δx + ((1 / 2) * d.δx - 1 - u) by ring]
    rw [heq]; exact (card_filter_affine_le d.δx_ne_zero (by linarith [d.δx_pos])).trans_eq (by
      rw [abs_of_pos d.δx_pos]; field_simp [d.δx_ne_zero]; ring)
  have hpoint : ∀ t : ℝ, ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, d.pixelBasis i j (L t) ≤
      (Icc (-Real.sqrt 2) (Real.sqrt 2)).indicator (fun _ ↦ (4 : ℝ)) t := fun t ↦ by
    have hsupp : ∀ i j, d.pixelBasis i j (L t) ≠ 0 →
        |(L t).ofLp 0 - (((i : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2 ∧
        |(L t).ofLp 1 - (((j : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2 := fun i j hne ↦ by
      have hm := (pixelBasis_bounds_and_support d i j (L t)).2.1 hne
      rwa [d.mem_pixelSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one] at hm
    by_cases ht : t ∈ Icc (-Real.sqrt 2) (Real.sqrt 2)
    · rw [indicator_of_mem ht]
      let Sx := Finset.univ.filter fun i : Fin d.Nx ↦
        |(L t).ofLp 0 - (((i : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2
      let Sy := Finset.univ.filter fun j : Fin d.Nx ↦
        |(L t).ofLp 1 - (((j : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2
      rw [← Finset.sum_subset (Finset.subset_univ Sx) fun i _ hnot ↦ Finset.sum_eq_zero fun j _ ↦
        by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hsupp i j hne).1⟩)]
      have hsub : ∑ i ∈ Sx, ∑ j : Fin d.Nx, d.pixelBasis i j (L t) =
          ∑ i ∈ Sx, ∑ j ∈ Sy, d.pixelBasis i j (L t) := Finset.sum_congr rfl fun i _ ↦
        (Finset.sum_subset (Finset.subset_univ Sy) fun j _ hn ↦ by_contra fun hne ↦
          hn (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hsupp i j hne).2⟩)).symm
      rw [hsub]; refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (pixelBasis_bounds_and_support d i j (L t)).1).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (mul_le_mul (hcard2 _) (hcard2 _) (Nat.cast_nonneg _) (by norm_num)).trans_eq (by
        norm_num)
    · rw [indicator_of_notMem ht]; refine le_of_eq (Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ by_contra fun hne ↦ ?_)
      have hsq := (pixelBasis_bounds_and_support d i j (L t)).2.2
        ((pixelBasis_bounds_and_support d i j (L t)).2.1 hne)
      have hnsq : ‖L t‖ ^ 2 = (d.detCenter p) ^ 2 + t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [L, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, unitDir_ofLp_zero, unitDir_ofLp_one, unitPerp_ofLp_zero,
          unitPerp_ofLp_one, Real.norm_eq_abs, sq_abs]
        linear_combination ((d.detCenter p) ^ 2 + t ^ 2) * Real.cos_sq_add_sin_sq (d.phi q)
      exact ht (abs_le.mp ((Real.sqrt_sq_eq_abs t).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg (d.detCenter p)]))))
  have hsum_j : ∀ i : Fin d.Nx, (∑ j : Fin d.Nx, ∫ t : ℝ, d.pixelBasis i j (L t)) =
      ∫ t : ℝ, ∑ j : Fin d.Nx, d.pixelBasis i j (L t) := fun i ↦
    (MeasureTheory.integral_finsetSum Finset.univ
      fun j _ ↦ integrable_pixelBasis_line d i j (d.phi q) (d.detCenter p)).symm
  simp_rw [hrew, hsum_j]; rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_j i]
  refine (integral_mono (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_j i)
    ((integrableOn_const (C := (4 : ℝ)) (hs := by rw [Real.volume_Icc]; exact
      ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc) hpoint).trans_eq (by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg 2])]; ring)

/-- Column Schur bound for the ray-driven kernel:
$\sum_{q,p} |\Phi_q|\,\delta_s\,\omega_\delta^{\mathrm{rd}}(\phi_q, x_{ij}\cdot\vartheta_q - s_p)
\le \pi (1 + \sqrt{2}\,\delta_s/\delta_x)$. -/
theorem rayWeight_col_sum_le (d : Discretization) (i j : Fin d.Nx) :
    ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns, d.angleWidth q * d.δs *
        rayWeight d (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) ≤
      Real.pi * (1 + Real.sqrt 2 * (d.δs / d.δx)) := by
  have hrew : (∑ q : Fin d.Nphi, ∑ p : Fin d.Ns, d.angleWidth q * d.δs * rayWeight d (d.phi q)
        (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p)) =
      ∑ q : Fin d.Nphi, d.angleWidth q * ∑ p : Fin d.Ns, d.δs * rayWeight d (d.phi q)
        (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) :=
    Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hrew]
  refine (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_
    (d.angleWidth_pos q).le).trans_eq (by rw [← Finset.sum_mul, d.sum_angleWidth])
  have hφ : d.phi q ∈ Ico 0 Real.pi := ⟨d.hphi_nonneg q, d.hphi_lt_pi q⟩
  exact (unimodal_riemann_sum_le (rayWeight_neg d (d.phi q)) (rayWeight_nonneg d (d.phi q))
    (rayWeight_antitoneOn_Ici d hφ) (rayWeight_le_sqrt_two_div d (d.phi q))
    (integrable_rayWeight d hφ) (integral_rayWeight d hφ) d _).trans_eq (by ring)

/-- Schur-test $L^2$ operator-norm bound for `rayRadonCLM`. -/
theorem norm_rayRadonCLM_le (d : Discretization) :
    ‖rayRadonCLM d‖ ≤
      Real.sqrt (8 * Real.sqrt 2 * (Real.pi * (1 + Real.sqrt 2 * (d.δs / d.δx)))) := by
  have hds := d.δs_pos; have hdx := d.δx_pos; rw [rayRadonCLM_def]
  exact norm_convRadonCLM_le_of_schur d (rayWeight d) (fun q p ↦ rayWeight_nonneg d (d.phi q) p)
    (by positivity) (mul_nonneg Real.pi_pos.le (by positivity))
    (rayWeight_row_sum_le d) (rayWeight_col_sum_le d)

/-- Schur-test $L^2$ operator-norm bound for `rayBackprojCLM`. -/
theorem norm_rayBackprojCLM_le (d : Discretization) :
    ‖rayBackprojCLM d‖ ≤
      Real.sqrt (8 * Real.sqrt 2 * (Real.pi * (1 + Real.sqrt 2 * (d.δs / d.δx)))) := by
  rw [rayBackprojCLM_eq_adjoint, LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
  exact norm_rayRadonCLM_le d

private lemma pixelWeight_slice_sum_le (d : Discretization) {c0 c1 : ℝ}
    (hc0 : 1 / Real.sqrt 2 ≤ |c0|) (s : ℝ) :
    ∑ k : Fin d.Nx, d.δx ^ 2 * pixelWeight d ((((k : ℝ) + 1 / 2) * d.δx - 1) * c0 + c1 - s) ≤
      (2 * Real.sqrt 2 * (d.δs / d.δx) + 1) * (d.δx ^ 2 / d.δs) := by
  have hds := d.δs_pos; have hdx := d.δx_pos
  let b := ((1 / 2) * d.δx - 1) * c0 + c1 - s
  let S := Finset.univ.filter (fun k : Fin d.Nx ↦ |(k : ℝ) * (d.δx * c0) + b| ≤ d.δs)
  have hc0_ne : d.δx * c0 ≠ 0 := mul_ne_zero d.δx_ne_zero fun h ↦ by
    rw [h, abs_zero] at hc0; exact absurd hc0 (not_le_of_gt (by positivity))
  have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt 2 * (d.δs / d.δx) + 1 := by
    have hdiv : 2 * d.δs / |d.δx * c0| ≤ 2 * Real.sqrt 2 * (d.δs / d.δx) := by
      rw [abs_mul, abs_of_pos hdx]; exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hc0 hdx.le)).trans_eq (by field_simp [d.δx_ne_zero])
    linarith [card_filter_affine_le (N := d.Nx) (b := b) hc0_ne hds.le]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by
    have hgt : d.δs < |(((k : ℝ) + 1 / 2) * d.δx - 1) * c0 + c1 - s| := by
      rw [show (((k : ℝ) + 1 / 2) * d.δx - 1) * c0 + c1 - s = (k : ℝ) * (d.δx * c0) + b by
        dsimp [b]; ring]
      exact lt_of_not_ge fun hle ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)
    rw [pixelWeight_eq_zero_of_le_abs d hgt.le, mul_zero]]
  calc ∑ k ∈ S, d.δx ^ 2 * pixelWeight d ((((k : ℝ) + 1 / 2) * d.δx - 1) * c0 + c1 - s)
      ≤ ∑ _ ∈ S, d.δx ^ 2 / d.δs := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [pixelWeight_def]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le
          (by linarith [abs_nonneg ((((k : ℝ) + 1 / 2) * d.δx - 1) * c0 + c1 - s)]) hds.le)
          (by positivity)) (sq_nonneg _)).trans_eq (by field_simp [d.δs_ne_zero])
    _ = (S.card : ℝ) * (d.δx ^ 2 / d.δs) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt 2 * (d.δs / d.δx) + 1) * (d.δx ^ 2 / d.δs) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg (sq_nonneg d.δx) hds.le)

/-- Row Schur bound for the pixel-driven kernel:
$\sum_{i,j} \delta_x^2\,\omega_\delta^{\mathrm{pd}}(x_{ij}\cdot\vartheta_q - s_p)
\le 4\sqrt{2} + 2\delta_x/\delta_s$. -/
theorem pixelWeight_row_sum_le (d : Discretization) (q : Fin d.Nphi) (p : Fin d.Ns) :
    ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
      d.δx ^ 2 * pixelWeight d (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) ≤
      4 * Real.sqrt 2 + 2 * (d.δx / d.δs) := by
  have htrig : 1 / Real.sqrt 2 ≤ |Real.cos (d.phi q)| ∨ 1 / Real.sqrt 2 ≤ |Real.sin (d.phi q)| := by
    by_contra hnot; push Not at hnot
    have hsq : ∀ x : ℝ, |x| < 1 / Real.sqrt 2 → x ^ 2 < 1 / 2 := fun x hx ↦ by
      have h := pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : 2 ≠ 0)
      rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h
    linarith [hsq _ hnot.1, hsq _ hnot.2, Real.cos_sq_add_sin_sq (d.phi q)]
  have hinner : ∀ i j : Fin d.Nx, ⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p =
      (((i : ℝ) + 1 / 2) * d.δx - 1) * Real.cos (d.phi q) +
        (((j : ℝ) + 1 / 2) * d.δx - 1) * Real.sin (d.phi q) - d.detCenter p := fun i j ↦ by
    rw [inner_eq_coord, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one]
  have hrhs : ∑ _ : Fin d.Nx, (2 * Real.sqrt 2 * (d.δs / d.δx) + 1) * (d.δx ^ 2 / d.δs) =
      4 * Real.sqrt 2 + 2 * (d.δx / d.δs) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (d.Nx : ℝ) * ((2 * Real.sqrt 2 * (d.δs / d.δx) + 1) * (d.δx ^ 2 / d.δs)) =
        ((d.Nx : ℝ) * d.δx) * (2 * Real.sqrt 2 + d.δx / d.δs) by
          field_simp [d.δx_ne_zero, d.δs_ne_zero], d.Nx_mul_δx]; ring
  rcases htrig with hcos | hsin
  · rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq hrhs
    simp_rw [hinner]; exact pixelWeight_slice_sum_le d hcos (d.detCenter p)
  · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hrhs
    have hcomm : ∀ j : Fin d.Nx, ⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p =
        (((j : ℝ) + 1 / 2) * d.δx - 1) * Real.sin (d.phi q) +
          (((i : ℝ) + 1 / 2) * d.δx - 1) * Real.cos (d.phi q) - d.detCenter p :=
      fun j ↦ by rw [hinner i j]; ring
    simp_rw [hcomm]; exact pixelWeight_slice_sum_le d hsin (d.detCenter p)

/-- Column Schur bound for the pixel-driven kernel:
$\sum_{q,p} |\Phi_q|\,\delta_s\,\omega_\delta^{\mathrm{pd}}(x_{ij}\cdot\vartheta_q -
  s_p) \le \pi$. -/
theorem pixelWeight_col_sum_le (d : Discretization) (i j : Fin d.Nx) :
    ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns, d.angleWidth q * d.δs *
        pixelWeight d (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) ≤ Real.pi := by
  have hrew : (∑ q : Fin d.Nphi, ∑ p : Fin d.Ns, d.angleWidth q * d.δs * pixelWeight d
        (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p)) =
      ∑ q : Fin d.Nphi, (d.angleWidth q * d.δs) * ∑ p : Fin d.Ns,
        pixelWeight d (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) :=
    Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]
  rw [hrew]
  refine (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (lemma1_pixel_sum_le d _)
    (mul_nonneg (d.angleWidth_pos q).le d.δs_pos.le)).trans_eq ?_
  have hterm : ∀ q : Fin d.Nphi, (d.angleWidth q * d.δs) * (1 / d.δs) = d.angleWidth q :=
    fun q ↦ by field_simp [d.δs_ne_zero]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, d.sum_angleWidth]

/-- Schur-test $L^2$ operator-norm bound for `pixelBackprojCLM`. -/
theorem norm_pixelBackprojCLM_le (d : Discretization) :
    ‖pixelBackprojCLM d‖ ≤ Real.sqrt ((4 * Real.sqrt 2 + 2 * (d.δx / d.δs)) * Real.pi) := by
  have hdx := d.δx_pos; have hds := d.δs_pos; rw [pixelBackprojCLM_def]
  exact norm_convBackprojCLM_le_of_schur d (fun _ t ↦ pixelWeight d t)
    (fun _ t ↦ pixelWeight_nonneg d t) (by positivity) Real.pi_pos.le
    (pixelWeight_row_sum_le d) (pixelWeight_col_sum_le d)

/-- Schur-test $L^2$ operator-norm bound for `pixelRadonCLM`. -/
theorem norm_pixelRadonCLM_le (d : Discretization) :
    ‖pixelRadonCLM d‖ ≤ Real.sqrt ((4 * Real.sqrt 2 + 2 * (d.δx / d.δs)) * Real.pi) := by
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (pixelRadonCLM d),
    ← pixelBackprojCLM_eq_adjoint]
  exact norm_pixelBackprojCLM_le d

end Papers.arxiv_2501_11451
