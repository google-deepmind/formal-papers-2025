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

public import Papers.arxiv_2504_08249.NeuralNetworkInclusion

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Lattice

/-!
# Mixed-Monotone Embedding Systems and Interval Reachability

Formalization in Lean under standard Lean axioms of general mixed-monotone face-enclosure
comparison theory and the repaired mixed-monotone embedding systems for FNN-controlled
control-affine systems from Section 3.1 of Ajeyemi, Jafarpour, and Dall'Anese,
*Neural Network-assisted Interval Reachability for Systems with Control Barrier Function-Based
Safe Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **Mixed-monotone face-enclosure comparison theory**: `IsMixedMonotoneEmbeddingOn`,
  `IsCoordLatticeClosed`, `isCoordLatticeClosed_Icc`, `mixedMonotone_order_preserving`,
  `mixedMonotone_trajectory_enclosure`, `mixedMonotone_trajectory_enclosure_Icc`.
- **Repaired embedding systems & reachable-set over-approximations**: `intervalMatVecLo`,
  `intervalMatVecHi`, `intervalMatVecLo_le_mulVec_le_intervalMatVecHi`,
  `locallyLipschitz_intervalMatVecLo`, `locallyLipschitz_intervalMatVecHi`, `repairedEmbeddingLo`,
  `repairedEmbeddingHi`, `repairedEmbedding_isMixedMonotone`,
  `nnReachSet_subset_repairedEmbedding`, `constMatrixEmbeddingLo`, `constMatrixEmbeddingHi`,
  `constMatrixEmbedding_isMixedMonotone`, `nnReachSet_subset_constMatrixEmbedding`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 3.1 (lines 236–257):
  - Repaired mixed-monotone embedding systems for Eq. (7):
    `intervalMatVecLo`, `intervalMatVecHi`, `repairedEmbeddingLo`, `repairedEmbeddingHi`,
    `constMatrixEmbeddingLo`, `constMatrixEmbeddingHi`.
  - Hyper-rectangular reachable-set enclosure Eq. (8):
    `mixedMonotone_order_preserving`, `mixedMonotone_trajectory_enclosure`,
    `nnReachSet_subset_repairedEmbedding`, `nnReachSet_subset_constMatrixEmbedding`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal Matrix Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2504_08249

/-! ### 1. General Mixed-Monotone Face-Enclosure Comparison Theory -/

section MixedMonotoneComparison

/-- Mixed-monotone face-enclosure property for `(E_lo, E_hi)` relative to `F` on `D`. -/
def IsMixedMonotoneEmbeddingOn {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (E_lo E_hi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ u v, u ∈ D → v ∈ D → u ≤ v →
    ∀ x ∈ Set.Icc u v, ∀ i : Fin n,
      (x i = u i → E_lo u v i ≤ F x i) ∧ (x i = v i → F x i ≤ E_hi u v i)

theorem isMixedMonotoneEmbeddingOn_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (E_lo E_hi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (D : Set (Fin n → ℝ)) :
    IsMixedMonotoneEmbeddingOn F E_lo E_hi D = (∀ u v, u ∈ D → v ∈ D → u ≤ v →
      ∀ x ∈ Set.Icc u v, ∀ i : Fin n,
        (x i = u i → E_lo u v i ≤ F x i) ∧ (x i = v i → F x i ≤ E_hi u v i)) := by rfl

@[grind =] theorem isMixedMonotoneEmbeddingOn_iff {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {E_lo E_hi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {D : Set (Fin n → ℝ)} :
    IsMixedMonotoneEmbeddingOn F E_lo E_hi D ↔ ∀ u v, u ∈ D → v ∈ D → u ≤ v →
      ∀ x ∈ Set.Icc u v, ∀ i : Fin n,
        (x i = u i → E_lo u v i ≤ F x i) ∧ (x i = v i → F x i ≤ E_hi u v i) := Iff.rfl

/-- Predicate asserting that `D` is closed under coordinatewise `min` and `max`. -/
def IsCoordLatticeClosed {n : ℕ} (D : Set (Fin n → ℝ)) : Prop :=
  (∀ u ∈ D, ∀ v ∈ D, (fun i ↦ min (u i) (v i)) ∈ D) ∧
    (∀ u ∈ D, ∀ v ∈ D, (fun i ↦ max (u i) (v i)) ∈ D)

theorem isCoordLatticeClosed_def {n : ℕ} (D : Set (Fin n → ℝ)) : IsCoordLatticeClosed D =
    ((∀ u ∈ D, ∀ v ∈ D, (fun i ↦ min (u i) (v i)) ∈ D) ∧
      (∀ u ∈ D, ∀ v ∈ D, (fun i ↦ max (u i) (v i)) ∈ D)) := by rfl

@[grind =] theorem isCoordLatticeClosed_iff {n : ℕ} {D : Set (Fin n → ℝ)} :
    IsCoordLatticeClosed D ↔
      (∀ u ∈ D, ∀ v ∈ D, (fun i ↦ min (u i) (v i)) ∈ D) ∧
        (∀ u ∈ D, ∀ v ∈ D, (fun i ↦ max (u i) (v i)) ∈ D) := Iff.rfl

/-- Every hyper-rectangle `Set.Icc Y_lo Y_hi` is closed under coordinatewise `min` and `max`. -/
theorem isCoordLatticeClosed_Icc {n : ℕ} (Y_lo Y_hi : Fin n → ℝ) :
    IsCoordLatticeClosed (Set.Icc Y_lo Y_hi) :=
  ⟨fun _ hu _ hv ↦ ⟨fun i ↦ le_min (hu.1 i) (hv.1 i), fun i ↦ min_le_of_left_le (hu.2 i)⟩,
    fun _ hu _ hv ↦ ⟨fun i ↦ le_max_of_le_left (hu.1 i), fun i ↦ max_le (hu.2 i) (hv.2 i)⟩⟩

private def hingeSq (s : ℝ) : ℝ := (1 / 2 : ℝ) * (max s 0) ^ 2
private lemma hingeSq_nonneg (s : ℝ) : 0 ≤ hingeSq s := by dsimp [hingeSq]; positivity
private lemma hingeSq_eq_zero_iff (s : ℝ) : hingeSq s = 0 ↔ s ≤ 0 := by
  dsimp [hingeSq]; rw [mul_eq_zero, sq_eq_zero_iff, max_eq_right_iff]; norm_num

private lemma hasDerivAt_hingeSq (s : ℝ) : HasDerivAt hingeSq (max s 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun x (hx : x < 0) ↦ by
        simp [hingeSq, max_eq_right hx.le])
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [hingeSq, zero_add, max_self, zero_pow two_ne_zero, mul_zero, sub_zero, smul_zero,
      Real.norm_eq_abs]
    have hsq : (max h 0) ^ 2 ≤ |h| ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (le_max_right h 0), abs_abs]; exact max_le (le_abs_self h) (abs_nonneg h))
    rw [abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg h]
  · rw [max_eq_left hs.le]
    exact (((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x (hx : 0 < x) ↦ by
        simp [hingeSq, max_eq_left hx.le])).congr_deriv (by ring)

private lemma hasDerivWithinAt_hingeSq_comp {f : ℝ → ℝ} {df : ℝ} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f df S t) :
    HasDerivWithinAt (fun s ↦ hingeSq (f s)) (max (f t) 0 * df) S t :=
  (hasDerivAt_hingeSq (f t)).comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_coord {n : ℕ} {f : ℝ → (Fin n → ℝ)} {df : Fin n → ℝ}
    {S : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f df S t) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ f s i) (df i) S t := hasDerivWithinAt_pi.mp hf i

private lemma hasDerivWithinAt_sum_hingeSq_sub {n : ℕ} {T : ℝ} {f g f' g' : ℝ → (Fin n → ℝ)}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ ∑ i : Fin n, hingeSq (f s i - g s i))
      (∑ i : Fin n, max (f t i - g t i) 0 * (f' t i - g' t i)) (Ici t) t := by
  have ht_icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have hd_icc : HasDerivWithinAt (fun s ↦ ∑ i : Fin n, hingeSq (f s i - g s i))
      (∑ i : Fin n, max (f t i - g t i) 0 * (f' t i - g' t i)) (Icc 0 T) t :=
    HasDerivWithinAt.fun_sum (A := fun i s ↦ hingeSq (f s i - g s i)) fun i _ ↦
      hasDerivWithinAt_hingeSq_comp
        ((hasDerivWithinAt_coord (hf t ht_icc) i).fun_sub (hasDerivWithinAt_coord (hg t ht_icc) i))
  exact (hd_icc.mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

private lemma continuousOn_sum_hingeSq_sub {n : ℕ} {T : ℝ} {f g : ℝ → (Fin n → ℝ)}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun s ↦ ∑ i : Fin n, hingeSq (f s i - g s i)) (Icc 0 T) := by fun_prop [hingeSq]

private lemma gronwall_sum_hingeSq_nonpos {T C : ℝ} {W W' : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Icc 0 T))
    (hW_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt W (W' t) (Ici t) t)
    (hW_le : ∀ t ∈ Ico 0 T, W' t ≤ C * W t) (hW0 : W 0 = 0) :
    ∀ t ∈ Icc 0 T, W t ≤ 0 := fun t ht ↦ by
  simpa [hW0] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -C) hW_cont
    hW_deriv (fun s hs ↦ by simpa only [neg_neg] using hW_le s hs) ht

private lemma dist_pi_le_sum_of_coord_le {n : ℕ} {x y b : Fin n → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hxy : ∀ j, |x j - y j| ≤ b j) : dist x y ≤ ∑ j : Fin n, b j := by
  rw [dist_pi_le_iff (Finset.sum_nonneg fun j _ ↦ hb j)]
  exact fun j ↦ (by simpa only [Real.dist_eq] using hxy j : dist (x j) (y j) ≤ b j).trans
    (Finset.single_le_sum (fun k _ ↦ hb k) (Finset.mem_univ j))

private lemma sq_sum_fin_le {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, a i ^ 2 := by
  calc (∑ i : Fin n, a i) ^ 2
    _ = ∑ i : Fin n, a i * ∑ j : Fin n, a j := by rw [sq, Finset.sum_mul]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * (a i ^ 2 + a j ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
            nlinarith [sq_nonneg (a i - a j)]
    _ = (n : ℝ) * ∑ i : Fin n, a i ^ 2 := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring

private lemma le_zero_of_sum_hingeSq_le_zero {n : ℕ} {x : Fin n → ℝ}
    (h : ∑ i : Fin n, hingeSq (x i) ≤ 0) : ∀ i : Fin n, x i ≤ 0 := fun i ↦
  (hingeSq_eq_zero_iff (x i)).mp (((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    hingeSq_nonneg (x j)).mp (le_antisymm h (Finset.sum_nonneg fun _ _ ↦ hingeSq_nonneg _)))
    i (Finset.mem_univ i))

private lemma abs_sub_min_eq_max_sub (a b : ℝ) : |a - min a b| = max (a - b) 0 := by
  rcases le_or_gt a b with h | h
  · rw [min_eq_left h, sub_self, abs_zero, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h.le, abs_of_pos (sub_pos.mpr h), max_eq_left (sub_nonneg.mpr h.le)]

private lemma abs_sub_max_eq_max_sub (a b : ℝ) : |b - max a b| = max (a - b) 0 := by
  rcases le_or_gt a b with h | h
  · rw [max_eq_right h, sub_self, abs_zero, max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left h.le, abs_of_neg (sub_neg.mpr h), neg_sub, max_eq_left (sub_nonneg.mpr h.le)]

private lemma abs_sub_clamp_eq (u v z : ℝ) (huv : u ≤ v) :
    |z - max u (min v z)| = max (u - z) 0 + max (z - v) 0 := by
  rcases lt_trichotomy z u with hlt | rfl | hgt
  · rw [min_eq_right (hlt.le.trans huv), max_eq_left hlt.le, abs_of_neg (sub_neg.mpr hlt),
      neg_sub, max_eq_left (sub_nonneg.mpr hlt.le),
      max_eq_right (sub_nonpos.mpr (hlt.le.trans huv)), add_zero]
  · simp [min_eq_right huv, max_eq_right (sub_nonpos.mpr huv)]
  · rcases le_or_gt z v with hle | hgt2
    · rw [min_eq_right hle, max_eq_right hgt.le, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr hgt.le), max_eq_right (sub_nonpos.mpr hle), add_zero]
    · rw [min_eq_left hgt2.le, max_eq_right huv, abs_of_pos (sub_pos.mpr hgt2),
        max_eq_right (sub_nonpos.mpr hgt.le), max_eq_left (sub_nonneg.mpr hgt2.le), zero_add]

private lemma face_hinge_bound {LF : ℝ≥0} {S a b E_a F_z F_zh dist_zzh : ℝ}
    (hF_i : |F_zh - F_z| ≤ LF * dist_zzh) (hdist : dist_zzh ≤ S) (hcase : b < a → E_a ≤ F_zh) :
    max (a - b) 0 * (E_a - F_z) ≤ (LF : ℝ) * max (a - b) 0 * S := by
  rcases le_or_gt a b with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle)]; simp
  · have hE := hcase hgt
    have hdiff : F_zh - F_z ≤ (LF : ℝ) * dist_zzh := (le_abs_self _).trans hF_i
    have hmul := mul_le_mul_of_nonneg_left hdist LF.coe_nonneg
    calc max (a - b) 0 * (E_a - F_z)
      _ ≤ max (a - b) 0 * ((LF : ℝ) * S) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
      _ = (LF : ℝ) * max (a - b) 0 * S := by ring

/-- **Order preservation for mixed-monotone embedding systems**: if `D` is order-connected and
closed under coordinatewise `min` and `max`, `F` is locally Lipschitz on `D`, `(E_lo, E_hi)` is
locally Lipschitz on `D ×ˢ D` and satisfies `IsMixedMonotoneEmbeddingOn F E_lo E_hi D`, and
`(x_lo, x_hi)` solves the embedding ODE in `D` on `[0, T]` with `x_lo 0 ≤ x_hi 0`, then
`x_lo t ≤ x_hi t` for all `t ∈ [0, T]`. -/
theorem mixedMonotone_order_preserving {n : ℕ} {D : Set (Fin n → ℝ)} (hD : IsCoordLatticeClosed D)
    (hD_ord : Set.OrdConnected D) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {E_lo E_hi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hF_lip : LocallyLipschitzOn D F)
    (hE_lip : LocallyLipschitzOn (D ×ˢ D)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (E_lo p.1 p.2, E_hi p.1 p.2)))
    (hEmb : IsMixedMonotoneEmbeddingOn F E_lo E_hi D)
    {T : ℝ} {x_lo x_hi : ℝ → (Fin n → ℝ)}
    (hx_lo_mem : ∀ t ∈ Set.Icc 0 T, x_lo t ∈ D) (hx_hi_mem : ∀ t ∈ Set.Icc 0 T, x_hi t ∈ D)
    (hx_lo_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_lo (E_lo (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hx_hi_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_hi (E_hi (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hinit : x_lo 0 ≤ x_hi 0) : ∀ t ∈ Set.Icc 0 T, x_lo t ≤ x_hi t := by
  have hx_lo_cont : ContinuousOn x_lo (Icc 0 T) := fun t ht ↦ (hx_lo_deriv t ht).continuousWithinAt
  have hx_hi_cont : ContinuousOn x_hi (Icc 0 T) := fun t ht ↦ (hx_hi_deriv t ht).continuousWithinAt
  let u_hat : ℝ → (Fin n → ℝ) := fun t i ↦ min (x_lo t i) (x_hi t i)
  let v_hat : ℝ → (Fin n → ℝ) := fun t i ↦ max (x_lo t i) (x_hi t i)
  have hu_hat_cont : ContinuousOn u_hat (Icc 0 T) := continuousOn_pi.mpr fun i ↦
    ((continuous_apply i).comp_continuousOn hx_lo_cont).inf
      ((continuous_apply i).comp_continuousOn hx_hi_cont)
  have hv_hat_cont : ContinuousOn v_hat (Icc 0 T) := continuousOn_pi.mpr fun i ↦
    ((continuous_apply i).comp_continuousOn hx_lo_cont).sup
      ((continuous_apply i).comp_continuousOn hx_hi_cont)
  have hK_comp : IsCompact (((fun t ↦ (x_lo t, x_hi t)) '' Icc 0 T) ∪
      ((fun t ↦ (u_hat t, v_hat t)) '' Icc 0 T)) :=
    (isCompact_Icc.image_of_continuousOn (hx_lo_cont.prodMk hx_hi_cont)).union
      (isCompact_Icc.image_of_continuousOn (hu_hat_cont.prodMk hv_hat_cont))
  have hK_sub : (((fun t ↦ (x_lo t, x_hi t)) '' Icc 0 T) ∪
      ((fun t ↦ (u_hat t, v_hat t)) '' Icc 0 T)) ⊆ D ×ˢ D := union_subset
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨hx_lo_mem t ht, hx_hi_mem t ht⟩)
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨hD.1 _ (hx_lo_mem t ht) _ (hx_hi_mem t ht),
      hD.2 _ (hx_lo_mem t ht) _ (hx_hi_mem t ht)⟩)
  obtain ⟨L, hL⟩ := (hE_lip.mono hK_sub).exists_lipschitzOnWith_of_compact hK_comp
  let KF : Set (Fin n → ℝ) :=
    (u_hat '' Icc 0 T) ∪ ⋃ i : Fin n, (fun t ↦ Function.update (u_hat t) i (v_hat t i)) '' Icc 0 T
  have hKF_comp : IsCompact KF := (isCompact_Icc.image_of_continuousOn hu_hat_cont).union
    (isCompact_iUnion fun i ↦ isCompact_Icc.image_of_continuousOn (continuousOn_pi.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; exact ((continuous_apply j).comp_continuousOn hv_hat_cont).congr fun _ _ ↦ by
          simp
      · exact ((continuous_apply j).comp_continuousOn hu_hat_cont).congr fun _ _ ↦ by
          simp [hji]))
  have hKF_sub : KF ⊆ D := union_subset
    (by rintro _ ⟨t, ht, rfl⟩; exact hD.1 _ (hx_lo_mem t ht) _ (hx_hi_mem t ht))
    (iUnion_subset fun i ↦ by
      rintro _ ⟨t, ht, rfl⟩
      refine hD_ord.out (hD.1 _ (hx_lo_mem t ht) _ (hx_hi_mem t ht))
        (hD.2 _ (hx_lo_mem t ht) _ (hx_hi_mem t ht)) ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [u_hat]; by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact min_le_max
        · rw [Function.update_of_ne hji]
      · dsimp only [u_hat, v_hat]; by_cases hji : j = i
        · subst hji; rw [Function.update_self]
        · rw [Function.update_of_ne hji]; exact min_le_max)
  obtain ⟨LF, hLF⟩ := (hF_lip.mono hKF_sub).exists_lipschitzOnWith_of_compact hKF_comp
  let V : ℝ → ℝ := fun t ↦ ∑ i : Fin n, hingeSq (x_lo t i - x_hi t i)
  let V' : ℝ → ℝ := fun t ↦
    ∑ i : Fin n, max (x_lo t i - x_hi t i) 0 * (E_lo (x_lo t) (x_hi t) i - E_hi (x_lo t) (x_hi t) i)
  have hV_le : ∀ t ∈ Ico 0 T, V' t ≤ (2 * (n : ℝ) * (2 * (L : ℝ) + (LF : ℝ))) * V t := by
    intro t ht; have ht_icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    let u := x_lo t; let v := x_hi t; let uh := u_hat t; let vh := v_hat t
    have huh_mem : uh ∈ D := hD.1 u (hx_lo_mem t ht_icc) v (hx_hi_mem t ht_icc)
    have hvh_mem : vh ∈ D := hD.2 u (hx_lo_mem t ht_icc) v (hx_hi_mem t ht_icc)
    have huh_le_vh : uh ≤ vh := fun j ↦ min_le_max
    have hdist_uv : dist (u, v) (uh, vh) ≤ ∑ j : Fin n, max (u j - v j) 0 := by
      rw [Prod.dist_eq, max_le_iff]
      exact ⟨dist_pi_le_sum_of_coord_le (fun _ ↦ le_max_right _ _)
          (fun j ↦ (abs_sub_min_eq_max_sub (u j) (v j)).le),
        dist_pi_le_sum_of_coord_le (fun _ ↦ le_max_right _ _)
          (fun j ↦ (abs_sub_max_eq_max_sub (u j) (v j)).le)⟩
    have hE_dist :=
      hL.dist_le_mul (u, v) (Or.inl ⟨t, ht_icc, rfl⟩) (uh, vh) (Or.inr ⟨t, ht_icc, rfl⟩)
    have hsum_le : V' t ≤ (2 * (L : ℝ) + (LF : ℝ)) * (∑ i : Fin n, max (u i - v i) 0) ^ 2 := by
      dsimp only [V']
      change ∑ i : Fin n, max (u i - v i) 0 * (E_lo u v i - E_hi u v i) ≤ _
      calc ∑ i : Fin n, max (u i - v i) 0 * (E_lo u v i - E_hi u v i)
        _ ≤ ∑ i : Fin n, (2 * (L : ℝ) + (LF : ℝ)) * max (u i - v i) 0 *
              (∑ j : Fin n, max (u j - v j) 0) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rcases le_or_gt (u i) (v i) with hle | hgt
            · rw [max_eq_right (sub_nonpos.mpr hle)]; simp
            · let w := Function.update uh i (vh i)
              have hw_icc : w ∈ Set.Icc uh vh := ⟨fun j ↦ by
                by_cases hji : j = i
                · subst hji; simp [w, huh_le_vh j]
                · simp [w, hji], fun j ↦ by
                by_cases hji : j = i
                · subst hji; simp [w]
                · simp [w, hji, huh_le_vh j]⟩
              have hlo_i := (hEmb uh vh huh_mem hvh_mem huh_le_vh uh ⟨le_rfl, huh_le_vh⟩ i).1 rfl
              have hhi_i := (hEmb uh vh huh_mem hvh_mem huh_le_vh w hw_icc i).2 (by simp [w])
              have hdist_w : dist uh w ≤ ∑ j : Fin n, max (u j - v j) 0 :=
                dist_pi_le_sum_of_coord_le (fun _ ↦ le_max_right _ _) fun j ↦ by
                  by_cases hji : j = i
                  · subst hji; dsimp [w, uh, vh, u_hat, v_hat]
                    rw [Function.update_self, min_eq_right hgt.le, max_eq_left hgt.le,
                      abs_of_neg (sub_neg.mpr hgt), neg_sub, max_eq_left (sub_nonneg.mpr hgt.le)]
                  · simp [w, hji]
              have hF_dist := hLF.dist_le_mul uh (Or.inl ⟨t, ht_icc, rfl⟩) w
                (Or.inr (mem_iUnion.mpr ⟨i, ⟨t, ht_icc, rfl⟩⟩))
              have hF_gap : F uh i - F w i ≤ (LF : ℝ) * dist uh w := (le_abs_self _).trans
                ((by simpa only [Real.dist_eq] using dist_le_pi_dist (F uh) (F w) i :
                  |F uh i - F w i| ≤ dist (F uh) (F w)).trans hF_dist)
              have hdiff_lo : E_lo u v i - E_lo uh vh i ≤ (L : ℝ) * dist (u, v) (uh, vh) :=
                (le_abs_self _).trans ((by
                  rw [← Real.dist_eq]
                  exact dist_le_pi_dist (E_lo u v) (E_lo uh vh) i :
                  |E_lo u v i - E_lo uh vh i| ≤ dist (E_lo u v) (E_lo uh vh)).trans
                  ((le_max_left _ _).trans hE_dist))
              have hdiff_hi : E_hi uh vh i - E_hi u v i ≤ (L : ℝ) * dist (u, v) (uh, vh) :=
                (le_abs_self _).trans ((by
                  rw [abs_sub_comm, ← Real.dist_eq]
                  exact dist_le_pi_dist (E_hi u v) (E_hi uh vh) i :
                  |E_hi uh vh i - E_hi u v i| ≤ dist (E_hi u v) (E_hi uh vh)).trans
                  ((le_max_right _ _).trans hE_dist))
              have hmul_E := mul_le_mul_of_nonneg_left hdist_uv L.coe_nonneg
              have hmul_F := mul_le_mul_of_nonneg_left hdist_w LF.coe_nonneg
              have hgap : E_lo u v i - E_hi u v i ≤
                  (2 * (L : ℝ) + (LF : ℝ)) * ∑ j : Fin n, max (u j - v j) 0 := by linarith
              exact (mul_le_mul_of_nonneg_left hgap (le_max_right _ _)).trans_eq (by ring)
        _ = (2 * (L : ℝ) + (LF : ℝ)) * (∑ i : Fin n, max (u i - v i) 0) ^ 2 := by
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    have hcs := sq_sum_fin_le (fun i : Fin n ↦ max (u i - v i) 0)
    have hV_eq : ∑ i : Fin n, (max (u i - v i) 0) ^ 2 = 2 * V t := by
      dsimp [V, hingeSq, u, v]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * (L : ℝ) + (LF : ℝ))
    rw [hV_eq] at h1; linarith
  have hV_nonpos := gronwall_sum_hingeSq_nonpos (W := V) (W' := V')
    (continuousOn_sum_hingeSq_sub hx_lo_cont hx_hi_cont)
    (fun s hs ↦ hasDerivWithinAt_sum_hingeSq_sub hx_lo_deriv hx_hi_deriv hs) hV_le
    (Finset.sum_eq_zero fun i _ ↦ (hingeSq_eq_zero_iff _).mpr (sub_nonpos.mpr (hinit i)))
  exact fun t ht i ↦ sub_nonpos.mp (le_zero_of_sum_hingeSq_le_zero (hV_nonpos t ht) i)

/-- **General mixed-monotone face-enclosure theorem**: if `D` is order-connected and closed under
coordinatewise `min` and `max`, `F` is locally Lipschitz on `D`, `(E_lo, E_hi)` is locally
Lipschitz on `D ×ˢ D` and satisfies `IsMixedMonotoneEmbeddingOn F E_lo E_hi D`, `x` solves
`x' = F(x)` in `D` on `[0, T]`, `(x_lo, x_hi)` solves `(x_lo', x_hi') = (E_lo(x_lo, x_hi),
E_hi(x_lo, x_hi))` in `D` on `[0, T]`, and `x_lo 0 ≤ x 0 ∧ x 0 ≤ x_hi 0`, then `x_lo t ≤ x_hi t`
and `x t ∈ Set.Icc (x_lo t) (x_hi t)` for all `t ∈ [0, T]`. -/
theorem mixedMonotone_trajectory_enclosure {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsCoordLatticeClosed D) (hD_ord : Set.OrdConnected D)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {E_lo E_hi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hF_lip : LocallyLipschitzOn D F)
    (hE_lip : LocallyLipschitzOn (D ×ˢ D)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (E_lo p.1 p.2, E_hi p.1 p.2)))
    (hEmb : IsMixedMonotoneEmbeddingOn F E_lo E_hi D)
    {T : ℝ} {x x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ D)
    (hx_lo_mem : ∀ t ∈ Set.Icc 0 T, x_lo t ∈ D) (hx_hi_mem : ∀ t ∈ Set.Icc 0 T, x_hi t ∈ D)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (F (x t)) (Set.Icc 0 T) t)
    (hx_lo_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_lo (E_lo (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hx_hi_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_hi (E_hi (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hinit : x_lo 0 ≤ x 0 ∧ x 0 ≤ x_hi 0) :
    ∀ t ∈ Set.Icc 0 T, x_lo t ≤ x_hi t ∧ x t ∈ Set.Icc (x_lo t) (x_hi t) := by
  have horder := mixedMonotone_order_preserving hD hD_ord hF_lip hE_lip hEmb hx_lo_mem hx_hi_mem
    hx_lo_deriv hx_hi_deriv (fun i ↦ (hinit.1 i).trans (hinit.2 i))
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hx_lo_cont : ContinuousOn x_lo (Icc 0 T) := fun t ht ↦ (hx_lo_deriv t ht).continuousWithinAt
  have hx_hi_cont : ContinuousOn x_hi (Icc 0 T) := fun t ht ↦ (hx_hi_deriv t ht).continuousWithinAt
  let x_hat : ℝ → (Fin n → ℝ) := fun t i ↦ max (x_lo t i) (min (x_hi t i) (x t i))
  have hx_hat_cont : ContinuousOn x_hat (Icc 0 T) := continuousOn_pi.mpr fun i ↦
    ((continuous_apply i).comp_continuousOn hx_lo_cont).sup
      (((continuous_apply i).comp_continuousOn hx_hi_cont).inf
        ((continuous_apply i).comp_continuousOn hx_cont))
  have hKF_comp : IsCompact ((x '' Icc 0 T) ∪ (x_hat '' Icc 0 T)) :=
    (isCompact_Icc.image_of_continuousOn hx_cont).union
      (isCompact_Icc.image_of_continuousOn hx_hat_cont)
  have hKF_sub : ((x '' Icc 0 T) ∪ (x_hat '' Icc 0 T)) ⊆ D := union_subset
    (by rintro _ ⟨t, ht, rfl⟩; exact hx_mem t ht)
    (by rintro _ ⟨t, ht, rfl⟩
        exact hD.2 _ (hx_lo_mem t ht) _ (hD.1 _ (hx_hi_mem t ht) _ (hx_mem t ht)))
  obtain ⟨LF, hLF⟩ := (hF_lip.mono hKF_sub).exists_lipschitzOnWith_of_compact hKF_comp
  let W : ℝ → ℝ := fun t ↦
    ∑ i : Fin n, (hingeSq (x_lo t i - x t i) + hingeSq (x t i - x_hi t i))
  let W' : ℝ → ℝ := fun t ↦
    ∑ i : Fin n,
      (max (x_lo t i - x t i) 0 * (E_lo (x_lo t) (x_hi t) i - F (x t) i) +
        max (x t i - x_hi t i) 0 * (F (x t) i - E_hi (x_lo t) (x_hi t) i))
  have hW_cont : ContinuousOn W (Icc 0 T) := by dsimp only [W]; fun_prop [hingeSq]
  have hW_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt W (W' t) (Ici t) t := by
    intro t ht; have ht_icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have hd_icc : HasDerivWithinAt W (W' t) (Icc 0 T) t :=
      HasDerivWithinAt.fun_sum
        (A := fun i s ↦ hingeSq (x_lo s i - x s i) + hingeSq (x s i - x_hi s i)) fun i _ ↦
        (hasDerivWithinAt_hingeSq_comp ((hasDerivWithinAt_coord (hx_lo_deriv t ht_icc) i).fun_sub
          (hasDerivWithinAt_coord (hx_deriv t ht_icc) i))).fun_add
          (hasDerivWithinAt_hingeSq_comp ((hasDerivWithinAt_coord (hx_deriv t ht_icc) i).fun_sub
            (hasDerivWithinAt_coord (hx_hi_deriv t ht_icc) i)))
    exact (hd_icc.mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
  have hW_le : ∀ t ∈ Ico 0 T, W' t ≤ (4 * (n : ℝ) * (LF : ℝ)) * W t := by
    intro t ht; have ht_icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    let u := x_lo t; let v := x_hi t; let z := x t; let zh := x_hat t
    have huv : u ≤ v := horder t ht_icc
    have hzh_icc : zh ∈ Set.Icc u v :=
      ⟨fun j ↦ le_max_left _ _, fun j ↦ max_le (huv j) (min_le_left _ _)⟩
    have hdist_z : dist z zh ≤ ∑ j : Fin n, (max (u j - z j) 0 + max (z j - v j) 0) :=
      dist_pi_le_sum_of_coord_le (fun _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
        (fun j ↦ (abs_sub_clamp_eq (u j) (v j) (z j) (huv j)).le)
    have hF_dist := hLF.dist_le_mul z (Or.inl ⟨t, ht_icc, rfl⟩) zh (Or.inr ⟨t, ht_icc, rfl⟩)
    have hsum_le :
        W' t ≤ (LF : ℝ) * (∑ i : Fin n, (max (u i - z i) 0 + max (z i - v i) 0)) ^ 2 := by
      dsimp only [W']
      change ∑ i : Fin n, (max (u i - z i) 0 * (E_lo u v i - F z i) +
        max (z i - v i) 0 * (F z i - E_hi u v i)) ≤ _
      calc ∑ i : Fin n, (max (u i - z i) 0 * (E_lo u v i - F z i) +
            max (z i - v i) 0 * (F z i - E_hi u v i))
        _ ≤ ∑ i : Fin n, (LF : ℝ) * (max (u i - z i) 0 + max (z i - v i) 0) *
              (∑ j : Fin n, (max (u j - z j) 0 + max (z j - v j) 0)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hd : |F zh i - F z i| ≤ LF * dist z zh := by
              rw [abs_sub_comm, ← Real.dist_eq]
              exact (dist_le_pi_dist (F z) (F zh) i).trans hF_dist
            have h1 := face_hinge_bound (LF := LF) hd hdist_z fun hgt ↦
              (hEmb u v (hx_lo_mem t ht_icc) (hx_hi_mem t ht_icc) huv zh hzh_icc i).1
                (by dsimp [zh, x_hat, u, v, z]
                    rw [min_eq_right (hgt.le.trans (huv i)), max_eq_left hgt.le])
            have h2 := face_hinge_bound (LF := LF) (F_z := -F z i) (F_zh := -F zh i)
              (by rw [neg_sub_neg, abs_sub_comm]; exact hd) hdist_z fun hgt ↦ neg_le_neg
                ((hEmb u v (hx_lo_mem t ht_icc) (hx_hi_mem t ht_icc) huv zh hzh_icc i).2
                  (by dsimp [zh, x_hat, u, v, z]; rw [min_eq_left hgt.le, max_eq_right (huv i)]))
            have h2' : max (z i - v i) 0 * (F z i - E_hi u v i) ≤
                (LF : ℝ) * max (z i - v i) 0 *
                  ∑ j : Fin n, (max (u j - z j) 0 + max (z j - v j) 0) :=
              (by ring : max (z i - v i) 0 * (F z i - E_hi u v i) =
                max (z i - v i) 0 * (-E_hi u v i - (-F z i))).trans_le h2
            linarith
        _ = (LF : ℝ) * (∑ i : Fin n, (max (u i - z i) 0 + max (z i - v i) 0)) ^ 2 := by
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    have hcs := sq_sum_fin_le (fun i : Fin n ↦ max (u i - z i) 0 + max (z i - v i) 0)
    have hsq2 : ∑ i : Fin n, (max (u i - z i) 0 + max (z i - v i) 0) ^ 2 ≤ 4 * W t := by
      dsimp [W, hingeSq, u, v, z]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg (max (x_lo t i - x t i) 0 - max (x t i - x_hi t i) 0)]
    have h1 := mul_le_mul_of_nonneg_left hcs LF.coe_nonneg
    have h2 := mul_le_mul_of_nonneg_left hsq2 (by positivity : 0 ≤ (LF : ℝ) * (n : ℝ))
    linarith
  have hW_nonpos := gronwall_sum_hingeSq_nonpos (W := W) (W' := W') hW_cont hW_deriv hW_le
    (Finset.sum_eq_zero fun i _ ↦ by
      rw [add_eq_zero_iff_of_nonneg (hingeSq_nonneg _) (hingeSq_nonneg _),
        hingeSq_eq_zero_iff, hingeSq_eq_zero_iff]
      exact ⟨sub_nonpos.mpr (hinit.1 i), sub_nonpos.mpr (hinit.2 i)⟩)
  intro t ht
  have hWt : ∑ i : Fin n, hingeSq (x_lo t i - x t i) +
      ∑ i : Fin n, hingeSq (x t i - x_hi t i) ≤ 0 :=
    Finset.sum_add_distrib.symm.trans_le (hW_nonpos t ht)
  have hnn1 : 0 ≤ ∑ i : Fin n, hingeSq (x_lo t i - x t i) :=
    Finset.sum_nonneg fun _ _ ↦ hingeSq_nonneg _
  have hnn2 : 0 ≤ ∑ i : Fin n, hingeSq (x t i - x_hi t i) :=
    Finset.sum_nonneg fun _ _ ↦ hingeSq_nonneg _
  exact ⟨horder t ht, fun i ↦ sub_nonpos.mp
      (le_zero_of_sum_hingeSq_le_zero (x := fun j ↦ x_lo t j - x t j) (by linarith) i),
    fun i ↦ sub_nonpos.mp
      (le_zero_of_sum_hingeSq_le_zero (x := fun j ↦ x t j - x_hi t j) (by linarith) i)⟩

/-- Specialization of `mixedMonotone_trajectory_enclosure` to `Set.Icc Y_lo Y_hi`. -/
theorem mixedMonotone_trajectory_enclosure_Icc {n : ℕ} (Y_lo Y_hi : Fin n → ℝ)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {E_lo E_hi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hF_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi) F)
    (hE_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi ×ˢ Set.Icc Y_lo Y_hi)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (E_lo p.1 p.2, E_hi p.1 p.2)))
    (hEmb : IsMixedMonotoneEmbeddingOn F E_lo E_hi (Set.Icc Y_lo Y_hi))
    {T : ℝ} {x x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ Set.Icc Y_lo Y_hi)
    (hx_lo_mem : ∀ t ∈ Set.Icc 0 T, x_lo t ∈ Set.Icc Y_lo Y_hi)
    (hx_hi_mem : ∀ t ∈ Set.Icc 0 T, x_hi t ∈ Set.Icc Y_lo Y_hi)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (F (x t)) (Set.Icc 0 T) t)
    (hx_lo_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_lo (E_lo (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hx_hi_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_hi (E_hi (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hinit : x_lo 0 ≤ x 0 ∧ x 0 ≤ x_hi 0) :
    ∀ t ∈ Set.Icc 0 T, x_lo t ≤ x_hi t ∧ x t ∈ Set.Icc (x_lo t) (x_hi t) :=
  mixedMonotone_trajectory_enclosure (isCoordLatticeClosed_Icc Y_lo Y_hi) Set.ordConnected_Icc
    hF_lip hE_lip hEmb hx_mem hx_lo_mem hx_hi_mem hx_deriv hx_lo_deriv hx_hi_deriv hinit

end MixedMonotoneComparison

/-! ### 2. Repaired Mixed-Monotone Embedding Systems and Reachability Enclosures -/

section RepairedEmbedding

/-- Lower bound of the four-corner interval matrix-vector product `[A_lo, A_hi] * [u_lo, u_hi]`. -/
def intervalMatVecLo {n m : ℕ} (A_lo A_hi : Matrix (Fin n) (Fin m) ℝ)
    (u_lo u_hi : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j : Fin m,
    min (min (A_lo i j * u_lo j) (A_lo i j * u_hi j))
      (min (A_hi i j * u_lo j) (A_hi i j * u_hi j))

theorem intervalMatVecLo_def {n m : ℕ} (A_lo A_hi : Matrix (Fin n) (Fin m) ℝ)
    (u_lo u_hi : Fin m → ℝ) : intervalMatVecLo A_lo A_hi u_lo u_hi = fun i ↦ ∑ j : Fin m,
      min (min (A_lo i j * u_lo j) (A_lo i j * u_hi j))
        (min (A_hi i j * u_lo j) (A_hi i j * u_hi j)) := by rfl
@[simp, grind =] theorem intervalMatVecLo_apply {n m : ℕ} (A_lo A_hi : Matrix (Fin n) (Fin m) ℝ)
    (u_lo u_hi : Fin m → ℝ) (i : Fin n) : intervalMatVecLo A_lo A_hi u_lo u_hi i = ∑ j : Fin m,
      min (min (A_lo i j * u_lo j) (A_lo i j * u_hi j))
        (min (A_hi i j * u_lo j) (A_hi i j * u_hi j)) := by rfl

/-- Upper bound of the four-corner interval matrix-vector product `[A_lo, A_hi] * [u_lo, u_hi]`. -/
def intervalMatVecHi {n m : ℕ} (A_lo A_hi : Matrix (Fin n) (Fin m) ℝ)
    (u_lo u_hi : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j : Fin m,
    max (max (A_lo i j * u_lo j) (A_lo i j * u_hi j))
      (max (A_hi i j * u_lo j) (A_hi i j * u_hi j))

theorem intervalMatVecHi_def {n m : ℕ} (A_lo A_hi : Matrix (Fin n) (Fin m) ℝ)
    (u_lo u_hi : Fin m → ℝ) : intervalMatVecHi A_lo A_hi u_lo u_hi = fun i ↦ ∑ j : Fin m,
      max (max (A_lo i j * u_lo j) (A_lo i j * u_hi j))
        (max (A_hi i j * u_lo j) (A_hi i j * u_hi j)) := by rfl
@[simp, grind =] theorem intervalMatVecHi_apply {n m : ℕ} (A_lo A_hi : Matrix (Fin n) (Fin m) ℝ)
    (u_lo u_hi : Fin m → ℝ) (i : Fin n) : intervalMatVecHi A_lo A_hi u_lo u_hi i = ∑ j : Fin m,
      max (max (A_lo i j * u_lo j) (A_lo i j * u_hi j))
        (max (A_hi i j * u_lo j) (A_hi i j * u_hi j)) := by rfl

private lemma scalar_four_corner_bounds {a_lo a a_hi u_lo u u_hi : ℝ}
    (ha : a_lo ≤ a ∧ a ≤ a_hi) (hu : u_lo ≤ u ∧ u ≤ u_hi) :
    min (min (a_lo * u_lo) (a_lo * u_hi)) (min (a_hi * u_lo) (a_hi * u_hi)) ≤ a * u ∧
      a * u ≤ max (max (a_lo * u_lo) (a_lo * u_hi)) (max (a_hi * u_lo) (a_hi * u_hi)) := by
  have hmul (x y z w : ℝ) (h : x ≤ y ∧ y ≤ z) :
      min (x * w) (z * w) ≤ y * w ∧ y * w ≤ max (x * w) (z * w) := by
    rcases le_or_gt 0 w with h0 | h0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 h0),
        (mul_le_mul_of_nonneg_right h.2 h0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 h0.le),
        (mul_le_mul_of_nonpos_right h.1 h0.le).trans (le_max_left _ _)⟩
  have h_w (w : ℝ) := hmul a_lo a a_hi w ha
  have h_a : min (a * u_lo) (a * u_hi) ≤ a * u ∧ a * u ≤ max (a * u_lo) (a * u_hi) := by
    simpa only [mul_comm] using hmul u_lo u u_hi a hu
  exact ⟨(le_min ((min_le_min (min_le_left _ _) (min_le_left _ _)).trans (h_w u_lo).1)
      ((min_le_min (min_le_right _ _) (min_le_right _ _)).trans (h_w u_hi).1)).trans h_a.1,
    h_a.2.trans (max_le ((h_w u_lo).2.trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((h_w u_hi).2.trans (max_le_max (le_max_right _ _) (le_max_right _ _))))⟩

/-- Enclosure property of the four-corner interval matrix-vector product. -/
theorem intervalMatVecLo_le_mulVec_le_intervalMatVecHi {n m : ℕ}
    {A_lo A A_hi : Matrix (Fin n) (Fin m) ℝ} {u_lo u u_hi : Fin m → ℝ}
    (hA : ∀ i j, A_lo i j ≤ A i j ∧ A i j ≤ A_hi i j) (hu : u ∈ Set.Icc u_lo u_hi) :
    intervalMatVecLo A_lo A_hi u_lo u_hi ≤ A *ᵥ u ∧
      A *ᵥ u ≤ intervalMatVecHi A_lo A_hi u_lo u_hi := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [intervalMatVecLo_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ (scalar_four_corner_bounds (hA i j) ⟨hu.1 j, hu.2 j⟩).1
  · rw [intervalMatVecHi_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ (scalar_four_corner_bounds (hA i j) ⟨hu.1 j, hu.2 j⟩).2

private lemma abs_half_pm_sub_le (sgn : ℝ) (hsgn : |sgn| = 1) (a b c d : ℝ) :
    |((a + b) + sgn * |a - b|) / 2 - ((c + d) + sgn * |c - d|) / 2| ≤ |a - c| + |b - d| := by
  have heq : ((a + b) + sgn * |a - b|) / 2 - ((c + d) + sgn * |c - d|) / 2 =
      ((a - c) + (b - d) + sgn * (|a - b| - |c - d|)) / 2 := by ring
  rw [heq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ two_pos]
  have htri : |(|a - b| - |c - d|)| ≤ |(a - c) - (b - d)| := by
    simpa only [sub_sub_sub_comm] using abs_abs_sub_abs_le_abs_sub (a - b) (c - d)
  calc |(a - c) + (b - d) + sgn * (|a - b| - |c - d|)|
    _ ≤ |(a - c) + (b - d)| + |sgn * (|a - b| - |c - d|)| := abs_add_le _ _
    _ = |(a - c) + (b - d)| + |(|a - b| - |c - d|)| := by rw [abs_mul, hsgn, one_mul]
    _ ≤ (|a - c| + |b - d|) + |(a - c) - (b - d)| := add_le_add (abs_add_le _ _) htri
    _ ≤ (|a - c| + |b - d|) + (|a - c| + |b - d|) := add_le_add_right (abs_sub (a - c) (b - d)) _
    _ = (|a - c| + |b - d|) * 2 := by ring

private lemma abs_min_sub_min_le (a b c d : ℝ) : |min a b - min c d| ≤ |a - c| + |b - d| := by
  have hmin (x y : ℝ) : min x y = ((x + y) + (-1) * |x - y|) / 2 := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [hmin a b, hmin c d]; exact abs_half_pm_sub_le (-1) (by norm_num) a b c d

private lemma abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ |a - c| + |b - d| := by
  have hmax (x y : ℝ) : max x y = ((x + y) + 1 * |x - y|) / 2 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [hmax a b, hmax c d]; exact abs_half_pm_sub_le 1 abs_one a b c d

private lemma locallyLipschitz_fourCornerSum {n m : ℕ} (op : ℝ → ℝ → ℝ)
    (hop : ∀ a b c d : ℝ, |op a b - op c d| ≤ |a - c| + |b - d|) :
    LocallyLipschitz
      (fun q : (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) ×
          ((Fin m → ℝ) × (Fin m → ℝ)) ↦
        fun i : Fin n ↦ ∑ j : Fin m,
          op (op (q.1.1 i j * q.2.1 j) (q.1.1 i j * q.2.2 j))
            (op (q.1.2 i j * q.2.1 j) (q.1.2 i j * q.2.2 j))) := by
  refine fun q₀ ↦ ?_
  let R : ℝ := ‖q₀‖ + 1; let K_prod : ℝ≥0 := ⟨2 * R, by dsimp [R]; positivity⟩
  refine ⟨(m : ℝ≥0) * (4 * K_prod), Metric.ball q₀ 1, Metric.ball_mem_nhds q₀ zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  have hbd : ∀ q ∈ Metric.ball q₀ 1, ∀ i j,
      ‖q.1.1 i j‖ ≤ R ∧ ‖q.1.2 i j‖ ≤ R ∧ ‖q.2.1 j‖ ≤ R ∧ ‖q.2.2 j‖ ≤ R := fun q hq i j ↦ by
    have hq_norm : ‖q‖ ≤ R := (norm_le_norm_sub_add q q₀).trans
      (by rw [← dist_eq_norm]; linarith [(Metric.mem_ball.mp hq).le])
    exact ⟨(Matrix.norm_apply_le_norm q.1.1).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hq_norm)),
      (Matrix.norm_apply_le_norm q.1.2).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans hq_norm)),
      (norm_le_pi_norm q.2.1 j).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hq_norm)),
      (norm_le_pi_norm q.2.2 j).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hq_norm))⟩
  have hmul_lip (a₁ a₂ u₁ u₂ : ℝ) (ha₁ : |a₁| ≤ R) (hu₂ : |u₂| ≤ R)
      (hda : |a₁ - a₂| ≤ dist q₁ q₂) (hdu : |u₁ - u₂| ≤ dist q₁ q₂) :
      |a₁ * u₁ - a₂ * u₂| ≤ (K_prod : ℝ) * dist q₁ q₂ := by
    have hsplit : a₁ * u₁ - a₂ * u₂ = a₁ * (u₁ - u₂) + (a₁ - a₂) * u₂ := by ring
    change |a₁ * u₁ - a₂ * u₂| ≤ (2 * R) * dist q₁ q₂; rw [hsplit]
    have h1 := (abs_add_le (a₁ * (u₁ - u₂)) ((a₁ - a₂) * u₂)).trans (by rw [abs_mul, abs_mul])
    nlinarith [show |a₁| * |u₁ - u₂| ≤ R * dist q₁ q₂ by gcongr,
      show |a₁ - a₂| * |u₂| ≤ dist q₁ q₂ * R by gcongr]
  have hd1 : dist q₁.1 q₂.1 ≤ dist q₁ q₂ := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist q₁.2 q₂.2 ≤ dist q₁ q₂ := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hd11 : dist q₁.1.1 q₂.1.1 ≤ dist q₁ q₂ :=
    (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist q₁.1.1 q₂.1.1 ≤ dist q₁.1 q₂.1).trans hd1
  have hd12 : dist q₁.1.2 q₂.1.2 ≤ dist q₁ q₂ :=
    (by rw [Prod.dist_eq]; exact le_max_right _ _ : dist q₁.1.2 q₂.1.2 ≤ dist q₁.1 q₂.1).trans hd1
  have hd21 : dist q₁.2.1 q₂.2.1 ≤ dist q₁ q₂ :=
    (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist q₁.2.1 q₂.2.1 ≤ dist q₁.2 q₂.2).trans hd2
  have hd22 : dist q₁.2.2 q₂.2.2 ≤ dist q₁ q₂ :=
    (by rw [Prod.dist_eq]; exact le_max_right _ _ : dist q₁.2.2 q₂.2.2 ≤ dist q₁.2 q₂.2).trans hd2
  rw [dist_pi_le_iff (by positivity)]
  intro i; rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin m, (op (op (q₁.1.1 i j * q₁.2.1 j) (q₁.1.1 i j * q₁.2.2 j))
          (op (q₁.1.2 i j * q₁.2.1 j) (q₁.1.2 i j * q₁.2.2 j)) -
        op (op (q₂.1.1 i j * q₂.2.1 j) (q₂.1.1 i j * q₂.2.2 j))
          (op (q₂.1.2 i j * q₂.2.1 j) (q₂.1.2 i j * q₂.2.2 j)))|
    _ ≤ ∑ j : Fin m, |op (op (q₁.1.1 i j * q₁.2.1 j) (q₁.1.1 i j * q₁.2.2 j))
          (op (q₁.1.2 i j * q₁.2.1 j) (q₁.1.2 i j * q₁.2.2 j)) -
        op (op (q₂.1.1 i j * q₂.2.1 j) (q₂.1.1 i j * q₂.2.2 j))
          (op (q₂.1.2 i j * q₂.2.1 j) (q₂.1.2 i j * q₂.2.2 j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, (4 * (K_prod : ℝ)) * dist q₁ q₂ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        obtain ⟨ha1, hb1, hu1, hv1⟩ := hbd q₁ hq₁ i j
        obtain ⟨ha2, hb2, hu2, hv2⟩ := hbd q₂ hq₂ i j
        rw [Real.norm_eq_abs] at ha1 hb1 hu1 hv1 ha2 hb2 hu2 hv2
        have hda0 : |q₁.1.1 i j - q₂.1.1 i j| ≤ dist q₁.1.1 q₂.1.1 := by
          rw [← Real.dist_eq]; exact (dist_le_pi_dist (q₁.1.1 i) (q₂.1.1 i) j).trans
            (dist_le_pi_dist q₁.1.1 q₂.1.1 i)
        have hdb0 : |q₁.1.2 i j - q₂.1.2 i j| ≤ dist q₁.1.2 q₂.1.2 := by
          rw [← Real.dist_eq]; exact (dist_le_pi_dist (q₁.1.2 i) (q₂.1.2 i) j).trans
            (dist_le_pi_dist q₁.1.2 q₂.1.2 i)
        have hdu0 : |q₁.2.1 j - q₂.2.1 j| ≤ dist q₁.2.1 q₂.2.1 := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist q₁.2.1 q₂.2.1 j
        have hdv0 : |q₁.2.2 j - q₂.2.2 j| ≤ dist q₁.2.2 q₂.2.2 := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist q₁.2.2 q₂.2.2 j
        have hm1 := hmul_lip _ _ _ _ ha1 hu2 (hda0.trans hd11) (hdu0.trans hd21)
        have hm2 := hmul_lip _ _ _ _ ha1 hv2 (hda0.trans hd11) (hdv0.trans hd22)
        have hm3 := hmul_lip _ _ _ _ hb1 hu2 (hdb0.trans hd12) (hdu0.trans hd21)
        have hm4 := hmul_lip _ _ _ _ hb1 hv2 (hdb0.trans hd12) (hdv0.trans hd22)
        linarith [hop (op (q₁.1.1 i j * q₁.2.1 j) (q₁.1.1 i j * q₁.2.2 j))
            (op (q₁.1.2 i j * q₁.2.1 j) (q₁.1.2 i j * q₁.2.2 j))
            (op (q₂.1.1 i j * q₂.2.1 j) (q₂.1.1 i j * q₂.2.2 j))
            (op (q₂.1.2 i j * q₂.2.1 j) (q₂.1.2 i j * q₂.2.2 j)),
          hop (q₁.1.1 i j * q₁.2.1 j) (q₁.1.1 i j * q₁.2.2 j)
            (q₂.1.1 i j * q₂.2.1 j) (q₂.1.1 i j * q₂.2.2 j),
          hop (q₁.1.2 i j * q₁.2.1 j) (q₁.1.2 i j * q₁.2.2 j)
            (q₂.1.2 i j * q₂.2.1 j) (q₂.1.2 i j * q₂.2.2 j)]
    _ = ↑((m : ℝ≥0) * (4 * K_prod)) * dist q₁ q₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]; ring

/-- Local Lipschitz continuity of the lower four-corner interval matrix-vector product. -/
theorem locallyLipschitz_intervalMatVecLo {n m : ℕ} : LocallyLipschitz
    (fun q : (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) ×
        ((Fin m → ℝ) × (Fin m → ℝ)) ↦ intervalMatVecLo q.1.1 q.1.2 q.2.1 q.2.2) :=
  locallyLipschitz_fourCornerSum min abs_min_sub_min_le

/-- Local Lipschitz continuity of the upper four-corner interval matrix-vector product. -/
theorem locallyLipschitz_intervalMatVecHi {n m : ℕ} : LocallyLipschitz
    (fun q : (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) ×
        ((Fin m → ℝ) × (Fin m → ℝ)) ↦ intervalMatVecHi q.1.1 q.1.2 q.2.1 q.2.2) :=
  locallyLipschitz_fourCornerSum max abs_max_sub_max_le

private lemma isMixedMonotoneEmbeddingOn_of_decomp {n m : ℕ} {Y_lo Y_hi : Fin n → ℝ}
    {f_tilde : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {N : (Fin n → ℝ) → (Fin m → ℝ)} {F_tilde : InclusionMap n n}
    {C_lo C_hi : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hF : IsInclusionOn F_tilde f_tilde Y_lo Y_hi)
    (hC : ∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
      ∀ x ∈ Set.Icc u v, C_lo u v ≤ g x *ᵥ N x ∧ g x *ᵥ N x ≤ C_hi u v) :
    IsMixedMonotoneEmbeddingOn (nnControlledField f_tilde g N)
      (fun u v i ↦ F_tilde.lo u (coordReplace v u i) i + C_lo u v i)
      (fun u v i ↦ F_tilde.hi (coordReplace u v i) v i + C_hi u v i) (Set.Icc Y_lo Y_hi) := by
  intro u v hu hv huv x hx i
  obtain ⟨hClo, hChi⟩ := hC u v hu.1 huv hv.2 x hx
  rw [nnControlledField_apply]
  refine ⟨fun hxi ↦ ?_, fun hxi ↦ ?_⟩
  · have hface := mem_Icc_coordReplace_of_eq_left hx.1 hx.2 hxi
    have hcr := coordReplace_mem_Icc_left huv i
    exact add_le_add
      ((isInclusionOn_iff.mp hF u (coordReplace v u i) hu.1 hcr.1 (hcr.2.trans hv.2) x hface).1 i)
      (hClo i)
  · have hface := mem_Icc_coordReplace_of_eq_right hx.1 hx.2 hxi
    have hcr := coordReplace_mem_Icc_right huv i
    exact add_le_add
      ((isInclusionOn_iff.mp hF (coordReplace u v i) v (hu.1.trans hcr.1) hcr.2 hv.2 x hface).2 i)
      (hChi i)

/-- Lower vector field of the repaired mixed-monotone embedding system for `f̃(x) + g(x) 𝒩(x)`. -/
def repairedEmbeddingLo {n m : ℕ} (F_tilde : InclusionMap n n) (G : MatrixInclusionMap n m)
    (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  F_tilde.lo u (coordReplace v u i) i +
    intervalMatVecLo (G.lo u v) (G.hi u v) (A.toInclusionMap.lo u v) (A.toInclusionMap.hi u v) i
theorem repairedEmbeddingLo_def {n m : ℕ} (F_tilde : InclusionMap n n)
    (G : MatrixInclusionMap n m) (A : AffineEnclosure n m) (u v : Fin n → ℝ) :
    repairedEmbeddingLo F_tilde G A u v = fun i ↦ F_tilde.lo u (coordReplace v u i) i +
      intervalMatVecLo (G.lo u v) (G.hi u v)
        (A.toInclusionMap.lo u v) (A.toInclusionMap.hi u v) i := by rfl
@[simp, grind =] theorem repairedEmbeddingLo_apply {n m : ℕ} (F_tilde : InclusionMap n n)
    (G : MatrixInclusionMap n m) (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) :
    repairedEmbeddingLo F_tilde G A u v i = F_tilde.lo u (coordReplace v u i) i +
      intervalMatVecLo (G.lo u v) (G.hi u v)
        (A.toInclusionMap.lo u v) (A.toInclusionMap.hi u v) i := by rfl

/-- Upper vector field of the repaired mixed-monotone embedding system for `f̃(x) + g(x) 𝒩(x)`. -/
def repairedEmbeddingHi {n m : ℕ} (F_tilde : InclusionMap n n) (G : MatrixInclusionMap n m)
    (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  F_tilde.hi (coordReplace u v i) v i +
    intervalMatVecHi (G.lo u v) (G.hi u v) (A.toInclusionMap.lo u v) (A.toInclusionMap.hi u v) i
theorem repairedEmbeddingHi_def {n m : ℕ} (F_tilde : InclusionMap n n)
    (G : MatrixInclusionMap n m) (A : AffineEnclosure n m) (u v : Fin n → ℝ) :
    repairedEmbeddingHi F_tilde G A u v = fun i ↦ F_tilde.hi (coordReplace u v i) v i +
      intervalMatVecHi (G.lo u v) (G.hi u v)
        (A.toInclusionMap.lo u v) (A.toInclusionMap.hi u v) i := by rfl
@[simp, grind =] theorem repairedEmbeddingHi_apply {n m : ℕ} (F_tilde : InclusionMap n n)
    (G : MatrixInclusionMap n m) (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) :
    repairedEmbeddingHi F_tilde G A u v i = F_tilde.hi (coordReplace u v i) v i +
      intervalMatVecHi (G.lo u v) (G.hi u v)
        (A.toInclusionMap.lo u v) (A.toInclusionMap.hi u v) i := by rfl

/-- The repaired embedding system satisfies `IsMixedMonotoneEmbeddingOn` on `[Y_lo, Y_hi]`. -/
theorem repairedEmbedding_isMixedMonotone {n m : ℕ} {Y_lo Y_hi : Fin n → ℝ}
    {f_tilde : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {N : (Fin n → ℝ) → (Fin m → ℝ)} {F_tilde : InclusionMap n n}
    {G : MatrixInclusionMap n m} {A : AffineEnclosure n m}
    (hF : IsInclusionOn F_tilde f_tilde Y_lo Y_hi)
    (hG : IsMatrixInclusionOn G g Y_lo Y_hi) (hA : IsAffineEnclosureOn A N Y_lo Y_hi) :
    IsMixedMonotoneEmbeddingOn (nnControlledField f_tilde g N)
      (repairedEmbeddingLo F_tilde G A) (repairedEmbeddingHi F_tilde G A) (Set.Icc Y_lo Y_hi) :=
  isMixedMonotoneEmbeddingOn_of_decomp hF fun u v hu huv hv x hx ↦
    intervalMatVecLo_le_mulVec_le_intervalMatVecHi
      (isMatrixInclusionOn_iff.mp hG u v hu huv hv x hx)
      (isInclusionOn_iff.mp hA.toInclusionOn u v hu huv hv x hx)

private lemma nnReachSet_subset_of_emb {n : ℕ} {Y_lo Y_hi : Fin n → ℝ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {E_lo E_hi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hEmb : IsMixedMonotoneEmbeddingOn F E_lo E_hi (Set.Icc Y_lo Y_hi))
    (hF_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi) F)
    (hE_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi ×ˢ Set.Icc Y_lo Y_hi)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (E_lo p.1 p.2, E_hi p.1 p.2)))
    {T : ℝ} {x_lo_0 x_hi_0 : Fin n → ℝ} (hx0_box : x_lo_0 ≤ x_hi_0)
    {x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_lo_0 : x_lo 0 = x_lo_0) (hx_hi_0 : x_hi 0 = x_hi_0)
    (hx_lo_mem : ∀ t ∈ Set.Icc 0 T, x_lo t ∈ Set.Icc Y_lo Y_hi)
    (hx_hi_mem : ∀ t ∈ Set.Icc 0 T, x_hi t ∈ Set.Icc Y_lo Y_hi)
    (hx_lo_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_lo (E_lo (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hx_hi_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_hi (E_hi (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    {φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hφ_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_nn 0 x₀ = x₀)
    (hφ_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, φ_nn t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀) (F (φ_nn t x₀)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, x_lo t ≤ x_hi t ∧
      nnReachSet φ_nn t (Set.Icc x_lo_0 x_hi_0) ⊆ Set.Icc (x_lo t) (x_hi t) := by
  have horder := mixedMonotone_order_preserving (isCoordLatticeClosed_Icc Y_lo Y_hi)
    Set.ordConnected_Icc hF_lip hE_lip hEmb hx_lo_mem hx_hi_mem hx_lo_deriv hx_hi_deriv
    (by rw [hx_lo_0, hx_hi_0]; exact hx0_box)
  refine fun t ht ↦ ⟨horder t ht, ?_⟩
  rintro y hy
  obtain ⟨x₀, hx₀, rfl⟩ := mem_nnReachSet_iff.mp hy
  exact (mixedMonotone_trajectory_enclosure_Icc Y_lo Y_hi hF_lip hE_lip hEmb
    (hφ_mem x₀ hx₀) hx_lo_mem hx_hi_mem (hφ_deriv x₀ hx₀) hx_lo_deriv hx_hi_deriv
    ⟨by rw [hx_lo_0, hφ_init x₀ hx₀]; exact hx₀.1,
      by rw [hφ_init x₀ hx₀, hx_hi_0]; exact hx₀.2⟩ t ht).2

/-- **Reachable-set over-approximation for the repaired embedding system**. -/
theorem nnReachSet_subset_repairedEmbedding {n m : ℕ} {Y_lo Y_hi : Fin n → ℝ}
    {f_tilde : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {N : (Fin n → ℝ) → (Fin m → ℝ)} {F_tilde : InclusionMap n n} {G : MatrixInclusionMap n m}
    {A : AffineEnclosure n m} (hF : IsInclusionOn F_tilde f_tilde Y_lo Y_hi)
    (hG : IsMatrixInclusionOn G g Y_lo Y_hi) (hA : IsAffineEnclosureOn A N Y_lo Y_hi)
    (hF_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi) (nnControlledField f_tilde g N))
    (hE_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi ×ˢ Set.Icc Y_lo Y_hi)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (repairedEmbeddingLo F_tilde G A p.1 p.2, repairedEmbeddingHi F_tilde G A p.1 p.2)))
    {T : ℝ} {x_lo_0 x_hi_0 : Fin n → ℝ} (hx0_box : x_lo_0 ≤ x_hi_0)
    {x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_lo_0 : x_lo 0 = x_lo_0) (hx_hi_0 : x_hi 0 = x_hi_0)
    (hx_lo_mem : ∀ t ∈ Set.Icc 0 T, x_lo t ∈ Set.Icc Y_lo Y_hi)
    (hx_hi_mem : ∀ t ∈ Set.Icc 0 T, x_hi t ∈ Set.Icc Y_lo Y_hi)
    (hx_lo_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x_lo
      (repairedEmbeddingLo F_tilde G A (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hx_hi_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x_hi
      (repairedEmbeddingHi F_tilde G A (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    {φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hφ_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_nn 0 x₀ = x₀)
    (hφ_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, φ_nn t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
      (fun s ↦ φ_nn s x₀) (nnControlledField f_tilde g N (φ_nn t x₀)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, x_lo t ≤ x_hi t ∧
      nnReachSet φ_nn t (Set.Icc x_lo_0 x_hi_0) ⊆ Set.Icc (x_lo t) (x_hi t) :=
  nnReachSet_subset_of_emb (repairedEmbedding_isMixedMonotone hF hG hA) hF_lip hE_lip hx0_box
    hx_lo_0 hx_hi_0 hx_lo_mem hx_hi_mem hx_lo_deriv hx_hi_deriv hφ_init hφ_mem hφ_deriv

/-- Lower vector field of the tight embedding system when `g(x) ≡ G₀` is constant. -/
def constMatrixEmbeddingLo {n m : ℕ} (F_tilde : InclusionMap n n)
    (G₀ : Matrix (Fin n) (Fin m) ℝ) (A : AffineEnclosure n m) (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ F_tilde.lo u (coordReplace v u i) i +
    (posPartMatrix (G₀ * A.slope u v) *ᵥ u + negPartMatrix (G₀ * A.slope u v) *ᵥ v +
      posPartMatrix G₀ *ᵥ A.dLo u v + negPartMatrix G₀ *ᵥ A.dHi u v) i

theorem constMatrixEmbeddingLo_def {n m : ℕ} (F_tilde : InclusionMap n n)
    (G₀ : Matrix (Fin n) (Fin m) ℝ) (A : AffineEnclosure n m) (u v : Fin n → ℝ) :
    constMatrixEmbeddingLo F_tilde G₀ A u v = fun i ↦ F_tilde.lo u (coordReplace v u i) i +
      (posPartMatrix (G₀ * A.slope u v) *ᵥ u + negPartMatrix (G₀ * A.slope u v) *ᵥ v +
        posPartMatrix G₀ *ᵥ A.dLo u v + negPartMatrix G₀ *ᵥ A.dHi u v) i := by rfl
@[simp, grind =] theorem constMatrixEmbeddingLo_apply {n m : ℕ} (F_tilde : InclusionMap n n)
    (G₀ : Matrix (Fin n) (Fin m) ℝ) (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) :
    constMatrixEmbeddingLo F_tilde G₀ A u v i = F_tilde.lo u (coordReplace v u i) i +
      (posPartMatrix (G₀ * A.slope u v) *ᵥ u + negPartMatrix (G₀ * A.slope u v) *ᵥ v +
        posPartMatrix G₀ *ᵥ A.dLo u v + negPartMatrix G₀ *ᵥ A.dHi u v) i := by rfl

/-- Upper vector field of the tight embedding system when `g(x) ≡ G₀` is constant. -/
def constMatrixEmbeddingHi {n m : ℕ} (F_tilde : InclusionMap n n)
    (G₀ : Matrix (Fin n) (Fin m) ℝ) (A : AffineEnclosure n m) (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ F_tilde.hi (coordReplace u v i) v i +
    (posPartMatrix (G₀ * A.slope u v) *ᵥ v + negPartMatrix (G₀ * A.slope u v) *ᵥ u +
      posPartMatrix G₀ *ᵥ A.dHi u v + negPartMatrix G₀ *ᵥ A.dLo u v) i

theorem constMatrixEmbeddingHi_def {n m : ℕ} (F_tilde : InclusionMap n n)
    (G₀ : Matrix (Fin n) (Fin m) ℝ) (A : AffineEnclosure n m) (u v : Fin n → ℝ) :
    constMatrixEmbeddingHi F_tilde G₀ A u v = fun i ↦ F_tilde.hi (coordReplace u v i) v i +
      (posPartMatrix (G₀ * A.slope u v) *ᵥ v + negPartMatrix (G₀ * A.slope u v) *ᵥ u +
        posPartMatrix G₀ *ᵥ A.dHi u v + negPartMatrix G₀ *ᵥ A.dLo u v) i := by rfl
@[simp, grind =] theorem constMatrixEmbeddingHi_apply {n m : ℕ} (F_tilde : InclusionMap n n)
    (G₀ : Matrix (Fin n) (Fin m) ℝ) (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) :
    constMatrixEmbeddingHi F_tilde G₀ A u v i = F_tilde.hi (coordReplace u v i) v i +
      (posPartMatrix (G₀ * A.slope u v) *ᵥ v + negPartMatrix (G₀ * A.slope u v) *ᵥ u +
        posPartMatrix G₀ *ᵥ A.dHi u v + negPartMatrix G₀ *ᵥ A.dLo u v) i := by rfl

private lemma mulVec_nonneg_of_nonneg_entries {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {x y : Fin m → ℝ} (hxy : x ≤ y) : M *ᵥ x ≤ M *ᵥ y := by
  intro i; rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hM i j)

private lemma mulVec_antitone_of_nonpos_entries {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hM : ∀ i j, M i j ≤ 0) {x y : Fin m → ℝ} (hxy : x ≤ y) : M *ᵥ y ≤ M *ᵥ x := by
  intro i; rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonpos_left (hxy j) (hM i j)

/-- The constant-matrix embedding system satisfies `IsMixedMonotoneEmbeddingOn` on
`[Y_lo, Y_hi]`. -/
theorem constMatrixEmbedding_isMixedMonotone {n m : ℕ} {Y_lo Y_hi : Fin n → ℝ}
    {f_tilde : (Fin n → ℝ) → (Fin n → ℝ)} (G₀ : Matrix (Fin n) (Fin m) ℝ)
    {N : (Fin n → ℝ) → (Fin m → ℝ)} {F_tilde : InclusionMap n n} {A : AffineEnclosure n m}
    (hF : IsInclusionOn F_tilde f_tilde Y_lo Y_hi) (hA : IsAffineEnclosureOn A N Y_lo Y_hi) :
    IsMixedMonotoneEmbeddingOn (nnControlledField f_tilde (fun _ ↦ G₀) N)
      (constMatrixEmbeddingLo F_tilde G₀ A) (constMatrixEmbeddingHi F_tilde G₀ A)
      (Set.Icc Y_lo Y_hi) := by
  refine isMixedMonotoneEmbeddingOn_of_decomp hF fun u v hu huv hv x hx ↦ ?_
  obtain ⟨hN_lo, hN_hi⟩ := isAffineEnclosureOn_iff.mp hA u v hu huv hv x hx
  have hdecomp (w : Fin m → ℝ) (i : Fin n) :
      (G₀ *ᵥ w) i = (posPartMatrix G₀ *ᵥ w) i + (negPartMatrix G₀ *ᵥ w) i := by
    rw [← Pi.add_apply, ← Matrix.add_mulVec, posPartMatrix_add_negPartMatrix]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := posPartMatrix_mulVec_add_negPartMatrix_mulVec_le (G₀ * A.slope u v) hx i
    have h2 := mulVec_nonneg_of_nonneg_entries (posPartMatrix_nonneg G₀) hN_lo i
    have h3 := mulVec_antitone_of_nonpos_entries (negPartMatrix_nonpos G₀) hN_hi i
    have h4 := hdecomp (N x) i; have h5 := hdecomp (A.slope u v *ᵥ x) i
    rw [Matrix.mulVec_mulVec] at h5
    simp only [Pi.add_apply, Matrix.mulVec_add] at h1 h2 h3 h4 h5 ⊢; linarith
  · have h1 := le_posPartMatrix_mulVec_add_negPartMatrix_mulVec (G₀ * A.slope u v) hx i
    have h2 := mulVec_nonneg_of_nonneg_entries (posPartMatrix_nonneg G₀) hN_hi i
    have h3 := mulVec_antitone_of_nonpos_entries (negPartMatrix_nonpos G₀) hN_lo i
    have h4 := hdecomp (N x) i; have h5 := hdecomp (A.slope u v *ᵥ x) i
    rw [Matrix.mulVec_mulVec] at h5
    simp only [Pi.add_apply, Matrix.mulVec_add] at h1 h2 h3 h4 h5 ⊢; linarith

/-- **Reachable-set over-approximation for constant input matrices**. -/
theorem nnReachSet_subset_constMatrixEmbedding {n m : ℕ} {Y_lo Y_hi : Fin n → ℝ}
    {f_tilde : (Fin n → ℝ) → (Fin n → ℝ)} (G₀ : Matrix (Fin n) (Fin m) ℝ)
    {N : (Fin n → ℝ) → (Fin m → ℝ)} {F_tilde : InclusionMap n n} {A : AffineEnclosure n m}
    (hF : IsInclusionOn F_tilde f_tilde Y_lo Y_hi) (hA : IsAffineEnclosureOn A N Y_lo Y_hi)
    (hF_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi) (nnControlledField f_tilde (fun _ ↦ G₀) N))
    (hE_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi ×ˢ Set.Icc Y_lo Y_hi)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (constMatrixEmbeddingLo F_tilde G₀ A p.1 p.2,
          constMatrixEmbeddingHi F_tilde G₀ A p.1 p.2)))
    {T : ℝ} {x_lo_0 x_hi_0 : Fin n → ℝ} (hx0_box : x_lo_0 ≤ x_hi_0)
    {x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_lo_0 : x_lo 0 = x_lo_0) (hx_hi_0 : x_hi 0 = x_hi_0)
    (hx_lo_mem : ∀ t ∈ Set.Icc 0 T, x_lo t ∈ Set.Icc Y_lo Y_hi)
    (hx_hi_mem : ∀ t ∈ Set.Icc 0 T, x_hi t ∈ Set.Icc Y_lo Y_hi)
    (hx_lo_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x_lo
      (constMatrixEmbeddingLo F_tilde G₀ A (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hx_hi_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x_hi
      (constMatrixEmbeddingHi F_tilde G₀ A (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    {φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hφ_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_nn 0 x₀ = x₀)
    (hφ_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, φ_nn t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
      (fun s ↦ φ_nn s x₀) (nnControlledField f_tilde (fun _ ↦ G₀) N (φ_nn t x₀)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, x_lo t ≤ x_hi t ∧
      nnReachSet φ_nn t (Set.Icc x_lo_0 x_hi_0) ⊆ Set.Icc (x_lo t) (x_hi t) :=
  nnReachSet_subset_of_emb (constMatrixEmbedding_isMixedMonotone G₀ hF hA) hF_lip hE_lip hx0_box
    hx_lo_0 hx_hi_0 hx_lo_mem hx_hi_mem hx_lo_deriv hx_hi_deriv hφ_init hφ_mem hφ_deriv

end RepairedEmbedding

end Papers.arxiv_2504_08249
