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

public import Papers.arxiv_2504_08249.FilterRegularity

import Papers.arxiv_2504_08249.ParametricConvexSensitivity

/-!
# Bridge from Parametric Convex Projection Stability to Safety-Filter Sensitivity

Connects the Janin–Liu parametric convex projection Lipschitz stability theorem
(`exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank`) to the CBF safety
filter `cbfFilter` for general convex $C^{1,1}$ operational constraints $\ell_j(\theta, x) \le 0$.

## Main declarations

- `Papers.arxiv_2504_08249.cbfFilter_locallyLipschitzOn_of_convex`: local Lipschitz continuity of
  `cbfFilter sys κ h α ℓ` on an open set `U` under Assumption 2 on `U` and joint $(\theta, x)$
  local Lipschitz regularity of $\ell_j$ and $\nabla_\theta \ell_j$.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2504_08249

private noncomputable def cbfBdryNormal {n m N : ℕ} (sys : ControlAffineSystem n m)
    (h : Fin N → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun p ↦ -fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ Pi.single p 1))

private noncomputable def cbfBdryRhs {n m N : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin N) : ℝ :=
  fderiv ℝ (h i) x (sys.nominalField κ x) + α i (h i x)

private lemma inner_cbfBdryNormal_eq {n m N : ℕ} (sys : ControlAffineSystem n m)
    (h : Fin N → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin N)
    (θ : EuclideanSpace ℝ (Fin m)) :
    ⟪cbfBdryNormal sys h x i, θ⟫_ℝ = -fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ θ.ofLp) := by
  rw [cbfBdryNormal, PiLp.inner_apply]
  have hvec : θ.ofLp = ∑ p : Fin m, θ.ofLp p • Pi.single p (1 : ℝ) := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  have hmul : sys.inputMatrix x *ᵥ θ.ofLp =
      ∑ p : Fin m, θ.ofLp p • (sys.inputMatrix x *ᵥ Pi.single p 1) := by
    conv_lhs => rw [hvec]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Matrix.mulVec_smul _ _ _
  rw [hmul, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, map_smul, smul_eq_mul]; ring

private lemma field_add_eq_nominal_bridge {n m : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    sys.field (κ x + v) x = sys.nominalField κ x + sys.inputMatrix x *ᵥ v := by
  rw [ControlAffineSystem.field_apply, ControlAffineSystem.nominalField_apply,
    ControlAffineSystem.field_apply, Matrix.mulVec_add, add_assoc]

private noncomputable def piDualEquivBridge (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) where
  toFun w :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) w).comp
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap
  invFun L :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      (L.comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap)
  map_add' _ _ := by ext dir; simp
  map_smul' _ _ := by ext dir; simp
  left_inv w := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v; simp
  right_inv L := by
    ext dir
    change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (L.comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap)))
      (WithLp.toLp 2 dir) = L dir
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl

private noncomputable def piDualToEuclideanCLM (m : ℕ) :
    ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (Fin m → ℝ) ℝ).flip
      (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap)

private lemma toDual_piDualToEuclideanCLM (m : ℕ) (L : (Fin m → ℝ) →L[ℝ] ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (piDualToEuclideanCLM m L) =
      L.comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).apply_symm_apply _

private lemma locallyLipschitzOn_of_locallyLipschitz_b {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : LocallyLipschitz f) (U : Set X) : LocallyLipschitzOn U f :=
  fun x _ ↦ let ⟨K, s, hs, hlip⟩ := hf x; ⟨K, s, nhdsWithin_le_nhds hs, hlip⟩

private lemma locallyLipschitzOn_comp_lipschitzWith_b {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {K : ℝ≥0} {g : Y → Z} (hg : LipschitzWith K g) {U : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn U f) : LocallyLipschitzOn U (fun x ↦ g (f x)) :=
  fun _ hx ↦ let ⟨Kf, s, hs, hlip⟩ := hf hx; ⟨K * Kf, s, hs, hg.comp_lipschitzOnWith hlip⟩

private lemma locallyLipschitzOn_comp_locallyLipschitz_b {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {g : Y → Z} (hg : LocallyLipschitz g) {U : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn U f) : LocallyLipschitzOn U (fun x ↦ g (f x)) := by
  intro x hx
  obtain ⟨Kf, sf, hsf, hlipf⟩ := hf hx
  obtain ⟨Kg, sg, hsg, hlipg⟩ := hg (f x)
  have hcont : ContinuousWithinAt f sf x :=
    hlipf.continuousOn.continuousWithinAt (mem_of_mem_nhdsWithin hx hsf)
  have hpre : f ⁻¹' sg ∈ 𝓝[U] x :=
    Filter.mem_of_superset (inter_mem hsf (hcont.mono_of_mem_nhdsWithin hsf hsg)) fun _ hz ↦ hz.2
  refine ⟨Kg * Kf, sf ∩ f ⁻¹' sg, inter_mem hsf hpre, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  rw [NNReal.coe_mul, mul_assoc]
  exact (hlipg.dist_le_mul (f u) hu.2 (f v) hv.2).trans
    (mul_le_mul_of_nonneg_left (hlipf.dist_le_mul u hu.1 v hv.1) Kg.coe_nonneg)

private lemma locallyLipschitzOn_add_normed_b {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {U : Set X} {f g : X → E}
    (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g) :
    LocallyLipschitzOn U (fun x ↦ f x + g x) := by
  intro x hx
  obtain ⟨Kf, sf, hsf, hlipf⟩ := hf hx; obtain ⟨Kg, sg, hsg, hlipg⟩ := hg hx
  refine ⟨Kf + Kg, sf ∩ sg, inter_mem hsf hsg, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [dist_eq_norm, add_sub_add_comm, NNReal.coe_add, add_mul]
  have h1 : ‖f u - f v‖ ≤ Kf * dist u v := by
    simpa only [dist_eq_norm] using hlipf.dist_le_mul u hu.1 v hv.1
  have h2 : ‖g u - g v‖ ≤ Kg * dist u v := by
    simpa only [dist_eq_norm] using hlipg.dist_le_mul u hu.2 v hv.2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma locallyLipschitzOn_neg_normed_b {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {U : Set X} {f : X → E}
    (hf : LocallyLipschitzOn U f) : LocallyLipschitzOn U (fun x ↦ -f x) := by
  intro x hx
  obtain ⟨Kf, sf, hsf, hlipf⟩ := hf hx
  refine ⟨Kf, sf, hsf, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  simpa only [dist_neg_neg] using hlipf.dist_le_mul u hu v hv

private lemma locallyLipschitzOn_clm_apply_b {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X} {D : X → (E →L[ℝ] F)} {w : X → E}
    (hD : LocallyLipschitzOn U D) (hw : LocallyLipschitzOn U w) :
    LocallyLipschitzOn U (fun x ↦ D x (w x)) := by
  intro x hx
  obtain ⟨KD, sD, hsD, hlipD⟩ := hD hx; obtain ⟨Kw, sw, hsw, hlipw⟩ := hw hx
  let s : Set X := sD ∩ sw ∩ Metric.ball x 1
  have hs : s ∈ 𝓝[U] x :=
    inter_mem (inter_mem hsD hsw) (nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one))
  let MD : ℝ≥0 := KD + ‖D x‖₊; let Mw : ℝ≥0 := Kw + ‖w x‖₊
  refine ⟨KD * Mw + MD * Kw, s, hs, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hwy : ‖w y‖ ≤ (Mw : ℝ) := (norm_le_norm_sub_add (w y) (w x)).trans <| by
    have hd1 : ‖w y - w x‖ ≤ Kw * dist y x := by
      simpa only [dist_eq_norm] using hlipw.dist_le_mul y hy.1.2 x (mem_of_mem_nhdsWithin hx hsw)
    have hd2 := hd1.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy.2).le Kw.coe_nonneg)
    have hcoe : (Mw : ℝ) = Kw + ‖w x‖ := by simp only [Mw, NNReal.coe_add, coe_nnNorm]
    linarith
  have hDz : ‖D z‖ ≤ (MD : ℝ) := (norm_le_norm_sub_add (D z) (D x)).trans <| by
    have hd1 : ‖D z - D x‖ ≤ KD * dist z x := by
      simpa only [dist_eq_norm] using hlipD.dist_le_mul z hz.1.1 x (mem_of_mem_nhdsWithin hx hsD)
    have hd2 := hd1.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz.2).le KD.coe_nonneg)
    have hcoe : (MD : ℝ) = KD + ‖D x‖ := by simp only [MD, NNReal.coe_add, coe_nnNorm]
    linarith
  have hsplit : D y (w y) - D z (w z) = (D y - D z) (w y) + D z (w y - w z) := by
    simp only [sub_apply, map_sub]; abel
  rw [dist_eq_norm, hsplit]
  have hD_yz : ‖D y - D z‖ ≤ KD * dist y z := by
    simpa only [dist_eq_norm] using hlipD.dist_le_mul y hy.1.1 z hz.1.1
  have hw_yz : ‖w y - w z‖ ≤ Kw * dist y z := by
    simpa only [dist_eq_norm] using hlipw.dist_le_mul y hy.1.2 z hz.1.2
  have ht1 : ‖(D y - D z) (w y)‖ ≤ (KD : ℝ) * (Mw : ℝ) * dist y z := calc
    ‖(D y - D z) (w y)‖ ≤ ‖D y - D z‖ * ‖w y‖ := (D y - D z).le_opNorm (w y)
    _ ≤ (KD * dist y z) * (Mw : ℝ) := mul_le_mul hD_yz hwy (norm_nonneg _) (by positivity)
    _ = (KD : ℝ) * (Mw : ℝ) * dist y z := by ring
  have ht2 : ‖D z (w y - w z)‖ ≤ (MD : ℝ) * (Kw : ℝ) * dist y z := calc
    ‖D z (w y - w z)‖ ≤ ‖D z‖ * ‖w y - w z‖ := (D z).le_opNorm (w y - w z)
    _ ≤ (MD : ℝ) * (Kw * dist y z) := mul_le_mul hDz hw_yz (norm_nonneg _) MD.coe_nonneg
    _ = (MD : ℝ) * (Kw : ℝ) * dist y z := by ring
  calc ‖(D y - D z) (w y) + D z (w y - w z)‖
    _ ≤ ‖(D y - D z) (w y)‖ + ‖D z (w y - w z)‖ := norm_add_le _ _
    _ ≤ (KD : ℝ) * (Mw : ℝ) * dist y z + (MD : ℝ) * (Kw : ℝ) * dist y z := add_le_add ht1 ht2
    _ = ↑(KD * Mw + MD * Kw) * dist y z := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring

private noncomputable def matrixMulVecCLM_b (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v i; simp
      map_smul' := fun _ _ ↦ by ext v i; simp }

private lemma locallyLipschitzOn_mulVec_b {X : Type*} [PseudoMetricSpace X] {n m : ℕ}
    {U : Set X} {G : X → Matrix (Fin n) (Fin m) ℝ} {w : X → (Fin m → ℝ)}
    (hG : LocallyLipschitzOn U G) (hw : LocallyLipschitzOn U w) :
    LocallyLipschitzOn U (fun x ↦ G x *ᵥ w x) :=
  locallyLipschitzOn_clm_apply_b
    (locallyLipschitzOn_comp_lipschitzWith_b (matrixMulVecCLM_b n m).lipschitzWith hG) hw

private lemma locallyLipschitzOn_of_pi_b {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {U : Set X} {f : X → (Fin m → ℝ)}
    (hf : ∀ p : Fin m, LocallyLipschitzOn U (fun x ↦ f x p)) :
    LocallyLipschitzOn U f := by
  intro x hx
  choose K s hs hlip using fun p : Fin m ↦ hf p hx
  refine ⟨∑ p : Fin m, K p, ⋂ p : Fin m, s p, Filter.iInter_mem.mpr hs,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro p
  have hp : dist (f y p) (f z p) ≤ K p * dist y z :=
    (hlip p).dist_le_mul y (Set.mem_iInter.mp hy p) z (Set.mem_iInter.mp hz p)
  have hle : (K p : ℝ) ≤ ↑(∑ q : Fin m, K q) := by
    rw [NNReal.coe_sum]
    exact Finset.single_le_sum (fun q _ ↦ (K q).coe_nonneg) (Finset.mem_univ p)
  exact hp.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

private lemma locallyLipschitzOn_toLp_b {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {U : Set X} {f : X → (Fin m → ℝ)} (hf : LocallyLipschitzOn U f) :
    LocallyLipschitzOn U (fun x ↦ WithLp.toLp 2 (f x)) :=
  locallyLipschitzOn_comp_lipschitzWith_b
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.lipschitzWith hf

private lemma inner_proj_le_zero_of_min_half_norm_sq_b {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hconv : Convex ℝ K) {ξ₀ : EuclideanSpace ℝ (Fin m)}
    (hξ₀ : ξ₀ ∈ K) (hmin : ∀ w ∈ K, (1 / 2 : ℝ) * ‖ξ₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ∈ K) :
    ⟪(0 : EuclideanSpace ℝ (Fin m)) - ξ₀, ξ - ξ₀⟫_ℝ ≤ 0 := by
  rw [zero_sub, inner_neg_left, neg_nonpos]
  by_contra hneg; push Not at hneg
  let δ : ℝ := -⟪ξ₀, ξ - ξ₀⟫_ℝ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let t : ℝ := min 1 (δ / (‖ξ - ξ₀‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hwt_mem : (1 - t) • ξ₀ + t • ξ ∈ K :=
    hconv hξ₀ hξ (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (by ring)
  have hwt_eq : (1 - t) • ξ₀ + t • ξ = ξ₀ + t • (ξ - ξ₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hle := hmin _ hwt_mem
  rw [hwt_eq, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg ht_pos.le, mul_pow] at hle
  have ht_bound : t * (‖ξ - ξ₀‖ ^ 2 + 1) ≤ δ := by
    have h1 := mul_le_mul_of_nonneg_right
      (min_le_right 1 (δ / (‖ξ - ξ₀‖ ^ 2 + 1))) (by positivity : 0 ≤ ‖ξ - ξ₀‖ ^ 2 + 1)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  have hinner : ⟪ξ₀, ξ - ξ₀⟫_ℝ = -δ := by dsimp [δ]; ring
  rw [hinner] at hle; nlinarith [mul_pos ht_pos hδ]

private lemma half_norm_sq_le_of_inner_proj_le_zero_b {m : ℕ} {p ξ : EuclideanSpace ℝ (Fin m)}
    (hproj : ⟪(0 : EuclideanSpace ℝ (Fin m)) - p, ξ - p⟫_ℝ ≤ 0) :
    (1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
  rw [zero_sub, inner_neg_left] at hproj
  have hxi : ξ = p + (ξ - p) := by abel
  have hsq : ‖ξ‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, ξ - p⟫_ℝ + ‖ξ - p‖ ^ 2 := by
    conv_lhs => rw [hxi]; exact norm_add_sq_real p (ξ - p)
  nlinarith [sq_nonneg ‖ξ - p‖]

private lemma norm_ofLp_le_euclidean_b {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ‖w.ofLp‖ ≤ ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
  intro p
  have hsq : ‖w.ofLp p‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖w.ofLp q‖) (Finset.mem_univ p)
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) hsq

/-- Local Lipschitz continuity of `cbfFilter sys κ h α ℓ` on an open set `U` for general convex
$C^{1,1}$ additional constraints $\ell_j(\theta, x) \le 0$ under MFCQ and CRCQ on `U`. -/
theorem cbfFilter_locallyLipschitzOn_of_convex {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : ∀ x ∈ U,
      (∀ j : Fin L, ConvexOn ℝ Set.univ (fun θ ↦ ℓ j θ x) ∧ ContDiff ℝ 1 (fun θ ↦ ℓ j θ x)) ∧
      (cbfFeasibleSet sys κ h α ℓ x).Nonempty ∧
      ∀ θ : Fin m → ℝ, WithLp.toLp 2 θ ∈ cbfFeasibleSet sys κ h α ℓ x →
        SatisfiesMFCQAt sys κ h α ℓ θ x ∧ SatisfiesCRCQAt sys κ h α ℓ θ x)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (hℓ_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2))
    (hℓ_grad_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ fderiv ℝ (fun θ ↦ ℓ j θ p.2) p.1)) :
    LocallyLipschitzOn U (cbfFilter sys κ h α ℓ) := by
  have hnom : LocallyLipschitzOn U (sys.nominalField κ) := by
    have heq : sys.nominalField κ = fun x ↦ sys.drift x + sys.inputMatrix x *ᵥ κ x :=
      funext fun x ↦ ControlAffineSystem.nominalField_eq sys κ x
    rw [heq]; exact locallyLipschitzOn_add_normed_b hdrift (locallyLipschitzOn_mulVec_b hin hκ)
  have hC_lip : ∀ i : Fin N, LocallyLipschitzOn U (fun x ↦ cbfBdryNormal sys h x i) := fun i ↦ by
    unfold cbfBdryNormal
    exact locallyLipschitzOn_toLp_b (locallyLipschitzOn_of_pi_b fun p ↦
      locallyLipschitzOn_neg_normed_b (locallyLipschitzOn_clm_apply_b (hh_deriv i)
        (locallyLipschitzOn_mulVec_b hin
          (locallyLipschitzOn_of_locallyLipschitz_b (LipschitzWith.const _).locallyLipschitz U))))
  have hd_lip : ∀ i : Fin N,
      LocallyLipschitzOn U (fun x ↦ cbfBdryRhs sys κ h α x i) := fun i ↦ by
    unfold cbfBdryRhs
    exact locallyLipschitzOn_add_normed_b (locallyLipschitzOn_clm_apply_b (hh_deriv i) hnom)
      (locallyLipschitzOn_comp_locallyLipschitz_b (hα i) (hh i))
  intro x₀ hx₀
  let θ₀ : Fin m → ℝ := cbfFilter sys κ h α ℓ x₀
  let ξ₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 θ₀
  choose KC sC hsC hlipC using fun i : Fin N ↦ hC_lip i hx₀
  choose Kd sd hsd hlipd using fun i : Fin N ↦ hd_lip i hx₀
  have hnhdsU : 𝓝[U] x₀ = 𝓝 x₀ := hU.nhdsWithin_eq hx₀
  have hnhdsP : 𝓝[Set.univ ×ˢ U] (θ₀, x₀) = 𝓝 (θ₀, x₀) :=
    (isOpen_univ.prod hU).nhdsWithin_eq ⟨trivial, hx₀⟩
  choose Kℓ sℓ hsℓ hlipℓ using fun j : Fin L ↦ hℓ_lip j (x := (θ₀, x₀)) ⟨trivial, hx₀⟩
  choose Kg sg hsg hlipg using fun j : Fin L ↦ hℓ_grad_lip j (x := (θ₀, x₀)) ⟨trivial, hx₀⟩
  let φ_lp : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) → (Fin m → ℝ) × (Fin n → ℝ) :=
    fun p ↦ (p.1.ofLp, p.2)
  have hφ_cont : Continuous φ_lp :=
    (EuclideanSpace.equiv (Fin m) ℝ).continuous.prodMap continuous_id
  let S₀ : Set (Fin n → ℝ) := U ∩ (⋂ i, sC i) ∩ (⋂ i, sd i)
  have hS₀ : S₀ ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (hU.mem_nhds hx₀) (Filter.iInter_mem.mpr fun i ↦ hnhdsU ▸ hsC i))
      (Filter.iInter_mem.mpr fun i ↦ hnhdsU ▸ hsd i)
  let Sprod : Set (EuclideanSpace ℝ (Fin m) × (Fin n → ℝ)) :=
    (Set.univ ×ˢ S₀) ∩ (φ_lp ⁻¹' (⋂ j, sℓ j)) ∩ (φ_lp ⁻¹' (⋂ j, sg j))
  have hSprod : Sprod ∈ 𝓝 (ξ₀, x₀) :=
    inter_mem (inter_mem (prod_mem_nhds univ_mem hS₀)
      (hφ_cont.continuousAt (Filter.iInter_mem.mpr fun j ↦ hnhdsP ▸ hsℓ j)))
      (hφ_cont.continuousAt (Filter.iInter_mem.mpr fun j ↦ hnhdsP ▸ hsg j))
  obtain ⟨δ₀, hδ₀, hball_prod⟩ := (Metric.nhds_basis_ball (x := (ξ₀, x₀))).mem_iff.mp hSprod
  have hball_mem : ∀ {ξ x}, ξ ∈ Metric.ball ξ₀ δ₀ → x ∈ Metric.ball x₀ δ₀ → (ξ, x) ∈ Sprod :=
    fun hξ hx ↦ hball_prod (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hξ, hx⟩)
  have hball_U : ∀ {x}, x ∈ Metric.ball x₀ δ₀ → x ∈ U :=
    fun hx ↦ (hball_mem (Metric.mem_ball_self hδ₀) hx).1.1.2.1.1
  let c : Fin L ⊕ Fin N → EuclideanSpace ℝ (Fin m) → (Fin n → ℝ) → ℝ := fun k ξ x ↦
    match k with
    | Sum.inl j => ℓ j ξ.ofLp x
    | Sum.inr i => ⟪cbfBdryNormal sys h x i, ξ⟫_ℝ - cbfBdryRhs sys κ h α x i
  let W : Fin L ⊕ Fin N → EuclideanSpace ℝ (Fin m) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun k ξ x ↦ match k with
    | Sum.inl j => piDualToEuclideanCLM m (fderiv ℝ (fun θ' ↦ ℓ j θ' x) ξ.ofLp)
    | Sum.inr i => cbfBdryNormal sys h x i
  have hc_inr_eq : ∀ i ξ x, c (Sum.inr i) ξ x =
      -(fderiv ℝ (h i) x (sys.field (κ x + ξ.ofLp) x) + α i (h i x)) := fun i ξ x ↦ by
    change ⟪cbfBdryNormal sys h x i, ξ⟫_ℝ - cbfBdryRhs sys κ h α x i = _
    rw [inner_cbfBdryNormal_eq, cbfBdryRhs, field_add_eq_nominal_bridge, map_add]; ring
  let Keq : ℝ≥0 := ‖piDualToEuclideanCLM m‖₊
  let L₀ : ℝ := (∑ j : Fin L, ((Kℓ j : ℝ) + (Keq : ℝ) * (Kg j : ℝ))) +
    ∑ i : Fin N, (‖cbfBdryNormal sys h x₀ i‖ + (KC i : ℝ) * δ₀ +
      (KC i : ℝ) * (‖ξ₀‖ + δ₀) + (KC i : ℝ) + (Kd i : ℝ)) + 1
  have hL₀_nn : 0 ≤ L₀ := by positivity
  have hc_conv : ∀ k, ∀ x ∈ Metric.ball x₀ δ₀, ConvexOn ℝ Set.univ (fun ζ ↦ c k ζ x) := by
    rintro (j | i) x hx
    · refine ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hcs ↦ ?_⟩
      exact ((hA2 x (hball_U hx)).1 j).1.2 (Set.mem_univ u.ofLp) (Set.mem_univ v.ofLp) hc₁ hc₂ hcs
    · refine ⟨convex_univ, fun u _ v _ c₁ c₂ _ _ hcs ↦ ?_⟩
      change ⟪cbfBdryNormal sys h x i, c₁ • u + c₂ • v⟫_ℝ - cbfBdryRhs sys κ h α x i ≤
        c₁ * (⟪cbfBdryNormal sys h x i, u⟫_ℝ - cbfBdryRhs sys κ h α x i) +
        c₂ * (⟪cbfBdryNormal sys h x i, v⟫_ℝ - cbfBdryRhs sys κ h α x i)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hd_eq : c₁ * cbfBdryRhs sys κ h α x i + c₂ * cbfBdryRhs sys κ h α x i =
          cbfBdryRhs sys κ h α x i := by
        rw [← add_mul, hcs, one_mul]
      linarith
  have hc_grad : ∀ k ξ, ∀ x ∈ Metric.ball x₀ δ₀,
      HasGradientAt (fun ζ ↦ c k ζ x) (W k ξ x) ξ := by
    rintro (j | i) ξ x hx
    · have hd := (((hA2 x (hball_U hx)).1 j).2.differentiable one_ne_zero ξ.ofLp).hasFDerivAt
      have heqCLM :=
        ((EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap.hasFDerivAt : HasFDerivAt _ _ ξ)
      rw [hasGradientAt_iff_hasFDerivAt, toDual_piDualToEuclideanCLM]
      exact hd.comp ξ heqCLM
    · rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (cbfBdryNormal sys h x i)).hasFDerivAt.sub_const (cbfBdryRhs sys κ h α x i)
  have hc_cont_on : ∀ k, ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
      c k p.1 p.2) (Set.univ ×ˢ Metric.ball x₀ δ₀) := by
    rintro (j | i)
    · have hmem : Set.MapsTo φ_lp (Set.univ ×ˢ Metric.ball x₀ δ₀) (Set.univ ×ˢ U) :=
        fun p hp ↦ ⟨trivial, hball_U hp.2⟩
      exact (hℓ_lip j).continuousOn.comp hφ_cont.continuousOn hmem
    · have hC_cont : ContinuousOn (fun x ↦ cbfBdryNormal sys h x i) (Metric.ball x₀ δ₀) :=
        (hC_lip i).continuousOn.mono fun x hx ↦ hball_U hx
      have hd_cont : ContinuousOn (fun x ↦ cbfBdryRhs sys κ h α x i) (Metric.ball x₀ δ₀) :=
        (hd_lip i).continuousOn.mono fun x hx ↦ hball_U hx
      have hsnd : Set.MapsTo Prod.snd
          ((Set.univ : Set (EuclideanSpace ℝ (Fin m))) ×ˢ Metric.ball x₀ δ₀)
          (Metric.ball x₀ δ₀) := fun _ h' ↦ h'.2
      exact ((hC_cont.comp continuousOn_snd hsnd).inner continuousOn_fst).sub
        (hd_cont.comp continuousOn_snd hsnd)
  have hprod_dist : ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m), ∀ x y : Fin n → ℝ,
      dist (ξ₁.ofLp, x) (ξ₂.ofLp, y) ≤ ‖ξ₁ - ξ₂‖ + ‖x - y‖ := fun ξ₁ ξ₂ x y ↦ by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le
      ((norm_ofLp_le_euclidean_b (ξ₁ - ξ₂)).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hcLip : ∀ k, ∀ ξ₁ ∈ Metric.ball ξ₀ δ₀, ∀ ξ₂ ∈ Metric.ball ξ₀ δ₀,
      ∀ x ∈ Metric.ball x₀ δ₀, ∀ y ∈ Metric.ball x₀ δ₀,
        |c k ξ₁ x - c k ξ₂ y| ≤ L₀ * (‖ξ₁ - ξ₂‖ + ‖x - y‖) := by
    rintro (j | i) ξ₁ hξ₁ ξ₂ hξ₂ x hx y hy
    · have h1 := (hlipℓ j).dist_le_mul (ξ₁.ofLp, x)
        (Set.mem_iInter.mp (hball_mem hξ₁ hx).1.2 j)
        (ξ₂.ofLp, y) (Set.mem_iInter.mp (hball_mem hξ₂ hy).1.2 j)
      rw [Real.dist_eq] at h1
      have hK_le : (Kℓ j : ℝ) ≤ L₀ := by
        have hs := Finset.single_le_sum (f := fun q : Fin L ↦ (Kℓ q : ℝ) + (Keq : ℝ) * (Kg q : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
        have hb : (Kℓ j : ℝ) ≤ ∑ q : Fin L, ((Kℓ q : ℝ) + (Keq : ℝ) * (Kg q : ℝ)) :=
          (le_add_of_nonneg_right (by positivity)).trans hs
        have hsum_nn : 0 ≤ ∑ q : Fin N, (‖cbfBdryNormal sys h x₀ q‖ + (KC q : ℝ) * δ₀ +
            (KC q : ℝ) * (‖ξ₀‖ + δ₀) + (KC q : ℝ) + (Kd q : ℝ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        dsimp only [L₀]; linarith
      exact h1.trans (mul_le_mul hK_le (hprod_dist ξ₁ ξ₂ x y) dist_nonneg hL₀_nn)
    · have hCx := (hlipC i).dist_le_mul x (Set.mem_iInter.mp (hball_mem hξ₁ hx).1.1.2.1.2 i)
        y (Set.mem_iInter.mp (hball_mem hξ₂ hy).1.1.2.1.2 i)
      have hCy0 := (hlipC i).dist_le_mul y (Set.mem_iInter.mp (hball_mem hξ₂ hy).1.1.2.1.2 i)
        x₀ (Set.mem_iInter.mp (hball_mem (Metric.mem_ball_self hδ₀)
          (Metric.mem_ball_self hδ₀)).1.1.2.1.2 i)
      have hdx := (hlipd i).dist_le_mul x (Set.mem_iInter.mp (hball_mem hξ₁ hx).1.1.2.2 i)
        y (Set.mem_iInter.mp (hball_mem hξ₂ hy).1.1.2.2 i)
      rw [dist_eq_norm] at hCx hCy0; rw [Real.dist_eq] at hdx
      have hξ₁_norm : ‖ξ₁‖ ≤ ‖ξ₀‖ + δ₀ := by
        have hd1 : ‖ξ₁ - ξ₀‖ < δ₀ := by simpa [dist_eq_norm] using hξ₁
        linarith [norm_le_norm_sub_add ξ₁ ξ₀]
      have hCy_norm : ‖cbfBdryNormal sys h y i‖ ≤ ‖cbfBdryNormal sys h x₀ i‖ + (KC i : ℝ) * δ₀ := by
        have hy0 : ‖y - x₀‖ < δ₀ := by simpa [dist_eq_norm] using hy
        have hle := hCy0.trans (mul_le_mul_of_nonneg_left hy0.le (KC i).coe_nonneg)
        linarith [norm_le_norm_sub_add (cbfBdryNormal sys h y i) (cbfBdryNormal sys h x₀ i)]
      have hsplit : ⟪cbfBdryNormal sys h x i, ξ₁⟫_ℝ - ⟪cbfBdryNormal sys h y i, ξ₂⟫_ℝ =
          ⟪cbfBdryNormal sys h x i - cbfBdryNormal sys h y i, ξ₁⟫_ℝ +
          ⟪cbfBdryNormal sys h y i, ξ₁ - ξ₂⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]; ring
      have ht1 : |⟪cbfBdryNormal sys h x i - cbfBdryNormal sys h y i, ξ₁⟫_ℝ| ≤
          ((KC i : ℝ) * (‖ξ₀‖ + δ₀)) * ‖x - y‖ :=
        (abs_real_inner_le_norm _ _).trans (by
          calc ‖cbfBdryNormal sys h x i - cbfBdryNormal sys h y i‖ * ‖ξ₁‖
              ≤ ((KC i : ℝ) * ‖x - y‖) * (‖ξ₀‖ + δ₀) :=
                mul_le_mul hCx hξ₁_norm (norm_nonneg _) (by positivity)
            _ = ((KC i : ℝ) * (‖ξ₀‖ + δ₀)) * ‖x - y‖ := by ring)
      have ht2 : |⟪cbfBdryNormal sys h y i, ξ₁ - ξ₂⟫_ℝ| ≤
          (‖cbfBdryNormal sys h x₀ i‖ + (KC i : ℝ) * δ₀) * ‖ξ₁ - ξ₂‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hCy_norm (norm_nonneg _))
      have hKi_le : (‖cbfBdryNormal sys h x₀ i‖ + (KC i : ℝ) * δ₀ +
          (KC i : ℝ) * (‖ξ₀‖ + δ₀) + (Kd i : ℝ)) ≤ L₀ := by
        have hs := Finset.single_le_sum (f := fun q : Fin N ↦ ‖cbfBdryNormal sys h x₀ q‖ +
          (KC q : ℝ) * δ₀ + (KC q : ℝ) * (‖ξ₀‖ + δ₀) + (KC q : ℝ) + (Kd q : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)
        have hsum_nn : 0 ≤ ∑ q : Fin L, ((Kℓ q : ℝ) + (Keq : ℝ) * (Kg q : ℝ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        dsimp only [L₀]; linarith [(KC i).coe_nonneg]
      calc |c (Sum.inr i) ξ₁ x - c (Sum.inr i) ξ₂ y|
          = |(⟪cbfBdryNormal sys h x i, ξ₁⟫_ℝ - ⟪cbfBdryNormal sys h y i, ξ₂⟫_ℝ) -
              (cbfBdryRhs sys κ h α x i - cbfBdryRhs sys κ h α y i)| := by dsimp only [c]; ring_nf
        _ ≤ |⟪cbfBdryNormal sys h x i, ξ₁⟫_ℝ - ⟪cbfBdryNormal sys h y i, ξ₂⟫_ℝ| +
              |cbfBdryRhs sys κ h α x i - cbfBdryRhs sys κ h α y i| := abs_sub _ _
        _ ≤ (|⟪cbfBdryNormal sys h x i - cbfBdryNormal sys h y i, ξ₁⟫_ℝ| +
              |⟪cbfBdryNormal sys h y i, ξ₁ - ξ₂⟫_ℝ|) +
              |cbfBdryRhs sys κ h α x i - cbfBdryRhs sys κ h α y i| := by
            rw [hsplit]; exact add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (‖cbfBdryNormal sys h x₀ i‖ + (KC i : ℝ) * δ₀ + (KC i : ℝ) * (‖ξ₀‖ + δ₀) +
              (Kd i : ℝ)) * (‖ξ₁ - ξ₂‖ + ‖x - y‖) := by
            rw [dist_eq_norm] at hdx
            have hA : 0 ≤ ‖cbfBdryNormal sys h x₀ i‖ + (KC i : ℝ) * δ₀ := by positivity
            have hB : 0 ≤ (KC i : ℝ) * (‖ξ₀‖ + δ₀) + (Kd i : ℝ) := by positivity
            nlinarith [norm_nonneg (ξ₁ - ξ₂), norm_nonneg (x - y)]
        _ ≤ L₀ * (‖ξ₁ - ξ₂‖ + ‖x - y‖) :=
            mul_le_mul_of_nonneg_right hKi_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hWLip : ∀ k, ∀ ξ₁ ∈ Metric.ball ξ₀ δ₀, ∀ ξ₂ ∈ Metric.ball ξ₀ δ₀,
      ∀ x ∈ Metric.ball x₀ δ₀, ∀ y ∈ Metric.ball x₀ δ₀,
        ‖W k ξ₁ x - W k ξ₂ y‖ ≤ L₀ * (‖ξ₁ - ξ₂‖ + ‖x - y‖) := by
    rintro (j | i) ξ₁ hξ₁ ξ₂ hξ₂ x hx y hy
    · have h1 := (hlipg j).dist_le_mul (ξ₁.ofLp, x)
        (Set.mem_iInter.mp (hball_mem hξ₁ hx).2 j)
        (ξ₂.ofLp, y) (Set.mem_iInter.mp (hball_mem hξ₂ hy).2 j)
      have h2 := (piDualToEuclideanCLM m).lipschitzWith.dist_le_mul
        (fderiv ℝ (fun θ' ↦ ℓ j θ' x) ξ₁.ofLp) (fderiv ℝ (fun θ' ↦ ℓ j θ' y) ξ₂.ofLp)
      rw [dist_eq_norm] at h2
      have h3 : ‖W (Sum.inl j) ξ₁ x - W (Sum.inl j) ξ₂ y‖ ≤
          (Keq : ℝ) * (Kg j : ℝ) * (‖ξ₁ - ξ₂‖ + ‖x - y‖) := by
        calc ‖W (Sum.inl j) ξ₁ x - W (Sum.inl j) ξ₂ y‖
            ≤ (Keq : ℝ) * dist (fderiv ℝ (fun θ' ↦ ℓ j θ' x) ξ₁.ofLp)
                (fderiv ℝ (fun θ' ↦ ℓ j θ' y) ξ₂.ofLp) := h2
          _ ≤ (Keq : ℝ) * ((Kg j : ℝ) * dist (ξ₁.ofLp, x) (ξ₂.ofLp, y)) :=
              mul_le_mul_of_nonneg_left h1 Keq.coe_nonneg
          _ ≤ (Keq : ℝ) * ((Kg j : ℝ) * (‖ξ₁ - ξ₂‖ + ‖x - y‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hprod_dist ξ₁ ξ₂ x y) (Kg j).coe_nonneg) Keq.coe_nonneg
          _ = (Keq : ℝ) * (Kg j : ℝ) * (‖ξ₁ - ξ₂‖ + ‖x - y‖) := by ring
      have hK_le : (Keq : ℝ) * (Kg j : ℝ) ≤ L₀ := by
        have hs := Finset.single_le_sum (f := fun q : Fin L ↦ (Kℓ q : ℝ) + (Keq : ℝ) * (Kg q : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
        have hsum_nn : 0 ≤ ∑ q : Fin N, (‖cbfBdryNormal sys h x₀ q‖ + (KC q : ℝ) * δ₀ +
            (KC q : ℝ) * (‖ξ₀‖ + δ₀) + (KC q : ℝ) + (Kd q : ℝ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        dsimp only [L₀]; linarith [(Kℓ j).coe_nonneg]
      exact h3.trans (mul_le_mul_of_nonneg_right hK_le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    · have hCx := (hlipC i).dist_le_mul x (Set.mem_iInter.mp (hball_mem hξ₁ hx).1.1.2.1.2 i)
        y (Set.mem_iInter.mp (hball_mem hξ₂ hy).1.1.2.1.2 i)
      rw [dist_eq_norm, dist_eq_norm] at hCx
      have hK_le : (KC i : ℝ) ≤ L₀ := by
        have hs := Finset.single_le_sum (f := fun q : Fin N ↦ ‖cbfBdryNormal sys h x₀ q‖ +
          (KC q : ℝ) * δ₀ + (KC q : ℝ) * (‖ξ₀‖ + δ₀) + (KC q : ℝ) + (Kd q : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)
        have hsum_nn : 0 ≤ ∑ q : Fin L, ((Kℓ q : ℝ) + (Keq : ℝ) * (Kg q : ℝ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        dsimp only [L₀]
        nlinarith [norm_nonneg (cbfBdryNormal sys h x₀ i), (KC i).coe_nonneg,
          (Kd i).coe_nonneg, norm_nonneg ξ₀, hδ₀]
      exact hCx.trans (mul_le_mul hK_le (le_add_of_nonneg_left (norm_nonneg _))
        (norm_nonneg _) hL₀_nn)
  obtain ⟨hℓ₀, hne₀, hqual₀⟩ := hA2 x₀ hx₀
  have hξ₀_mem : ξ₀ ∈ cbfFeasibleSet sys κ h α ℓ x₀ :=
    cbfFilter_mem_feasibleSet sys κ h α ℓ x₀ hne₀
  have hconv₀ : Convex ℝ (cbfFeasibleSet sys κ h α ℓ x₀) :=
    convex_cbfFeasibleSet sys κ h α ℓ x₀ fun j ↦ (hℓ₀ j).1
  have hcl₀ : IsClosed (cbfFeasibleSet sys κ h α ℓ x₀) :=
    isClosed_cbfFeasibleSet sys κ h α ℓ x₀ fun j ↦ (hℓ₀ j).2.continuous
  have hmin₀ := cbfFilter_half_norm_sq_le sys κ h α ℓ x₀ hne₀ hconv₀ hcl₀
  have hc_mem_iff : ∀ {ξ x}, (∀ k, c k ξ x ≤ 0) ↔ ξ ∈ cbfFeasibleSet sys κ h α ℓ x :=
    fun {ξ x} ↦ by
      rw [mem_cbfFeasibleSet_iff]; constructor
      · intro hk; exact ⟨fun j ↦ hk (Sum.inl j), fun i ↦ by
          have hi := hk (Sum.inr i); rw [hc_inr_eq] at hi; linarith⟩
      · rintro ⟨h1, h2⟩ (j | i)
        · exact h1 j
        · rw [hc_inr_eq]; linarith [h2 i]
  have hc_act_iff : ∀ {k θ x}, c k (WithLp.toLp 2 θ) x = 0 ↔
      k ∈ activeConstraintSet sys κ h α ℓ θ x := fun {k θ x} ↦ by
    rcases k with j | i
    · exact mem_activeConstraintSet_inl_iff.symm
    · rw [hc_inr_eq, mem_activeConstraintSet_inr_iff]; exact neg_eq_zero
  have hW_eq_grad : ∀ k ξ x, (piDualEquivBridge m).toLinearMap (W k ξ x) =
      constraintGradTheta sys κ h α ℓ k ξ.ofLp x := fun k ξ x ↦ by
    rcases k with j | i
    · rw [constraintGradTheta_inl]; exact (piDualEquivBridge m).apply_symm_apply _
    · ext dir; change ⟪cbfBdryNormal sys h x i, WithLp.toLp 2 dir⟫_ℝ = _
      rw [constraintGradTheta_inr_apply, inner_cbfBdryNormal_eq]
  obtain ⟨hmfcq₀, hcrcq₀⟩ := hqual₀ θ₀ hξ₀_mem
  obtain ⟨d_mfcq, hd_mfcq⟩ := satisfiesMFCQAt_iff.mp hmfcq₀
  obtain ⟨V_crcq, hV_crcq, hrank_crcq⟩ := satisfiesCRCQAt_iff.mp hcrcq₀
  obtain ⟨r, hr, L_proj, hL_proj, P, _, hP_opt, hP_lip⟩ :=
    exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank
      (v := fun _ : Fin n → ℝ ↦ (0 : EuclideanSpace ℝ (Fin m))) c W hc_conv hc_grad
      hc_cont_on hδ₀ hδ₀ hL₀_nn
      (fun _ _ _ _ ↦ by simp only [sub_self, norm_zero]; exact mul_nonneg hL₀_nn (norm_nonneg _))
      hcLip hWLip (hc_mem_iff.mpr hξ₀_mem)
      (fun ξ hξ ↦ inner_proj_le_zero_of_min_half_norm_sq_b hconv₀ hξ₀_mem hmin₀
        (hc_mem_iff.mp hξ))
      ⟨WithLp.toLp 2 d_mfcq, fun k hk_eq ↦ by
        have hlt := hd_mfcq k (hc_act_iff.mp hk_eq)
        rw [← hW_eq_grad k ξ₀ x₀] at hlt
        exact hlt⟩
      (fun I hI_eq ↦ by
        let J : Set (Fin L ⊕ Fin N) := (I : Set (Fin L ⊕ Fin N))
        have hJ_sub : J ⊆ activeConstraintSet sys κ h α ℓ θ₀ x₀ :=
          fun k hk ↦ hc_act_iff.mp (hI_eq k hk)
        have hev_crcq : ∀ᶠ p : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) in 𝓝 (ξ₀, x₀),
            (p.1.ofLp, p.2) ∈ V_crcq := hφ_cont.continuousAt hV_crcq
        filter_upwards [hev_crcq] with p hpV
        have hfin_eq (q : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ)) :
            Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ W j.1 q.1 q.2)) =
            Module.finrank ℝ (Submodule.span ℝ
              (Set.range fun k : J ↦ constraintGradTheta sys κ h α ℓ k q.1.ofLp q.2)) := by
          let S := Set.range fun j : I ↦ W j.1 q.1 q.2
          have hlin :=
            ((piDualEquivBridge m).submoduleMap (Submodule.span ℝ S)).finrank_eq
          rw [hlin, Submodule.map_span]
          have hrange : (piDualEquivBridge m).toLinearMap '' S =
              Set.range fun k : J ↦ constraintGradTheta sys κ h α ℓ k q.1.ofLp q.2 := by
            ext φ; constructor
            · rintro ⟨w, ⟨⟨k, hk⟩, rfl⟩, rfl⟩; exact ⟨⟨k, hk⟩, (hW_eq_grad k q.1 q.2).symm⟩
            · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨W k q.1 q.2, ⟨⟨k, hk⟩, rfl⟩, hW_eq_grad k q.1 q.2⟩
          dsimp only [S]; rw [hrange]
        rw [hfin_eq p, hfin_eq (ξ₀, x₀)]
        exact hrank_crcq J hJ_sub (p.1.ofLp, p.2) hpV)
  let r₁ : ℝ := min r δ₀
  have hr₁ : 0 < r₁ := lt_min hr hδ₀
  have hP_eq : ∀ x ∈ Metric.ball x₀ r₁, cbfFilter sys κ h α ℓ x = (P x).ofLp := fun x hx ↦ by
    have hxr : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left r δ₀) hx
    have hxU : x ∈ U := hball_U (Metric.ball_subset_ball (min_le_right r δ₀) hx)
    have hconv_x : Convex ℝ (cbfFeasibleSet sys κ h α ℓ x) :=
      convex_cbfFeasibleSet sys κ h α ℓ x fun j ↦ ((hA2 x hxU).1 j).1
    obtain ⟨hPx_le, hPx_proj⟩ := hP_opt x hxr
    refine cbfFilter_eq_of_min_half_norm_sq sys κ h α ℓ x hconv_x (hc_mem_iff.mp hPx_le)
      fun ξ hξ ↦ half_norm_sq_le_of_inner_proj_le_zero_b (hPx_proj ξ (hc_mem_iff.mpr hξ))
  refine ⟨⟨L_proj, hL_proj⟩, Metric.ball x₀ r₁,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr₁),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hP_eq x hx, hP_eq y hy]
  exact (norm_ofLp_le_euclidean_b (P x - P y)).trans
    (hP_lip x (Metric.ball_subset_ball (min_le_left r δ₀) hx)
      y (Metric.ball_subset_ball (min_le_left r δ₀) hy))

end Papers.arxiv_2504_08249
