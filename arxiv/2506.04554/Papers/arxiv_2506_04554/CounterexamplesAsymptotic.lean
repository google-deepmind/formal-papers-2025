module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Zelda B. Zabinsky, "Non-linear
   Multi-objective Optimization with Probabilistic Branch and Bound", arXiv:2506.04554 (v1),
   https://arxiv.org/abs/2506.04554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04554.Defs
import Papers.arxiv_2506_04554.Asymptotic

/-!
# Asymptotic High-Quality Inclusion Counterexample for `arXiv:2506.04554v1`

Genuine-carrier counterexample on `[0, 1] ⊆ MixedSpace 1 0` demonstrating the necessity of the
positivity guard `0 < qualityQuantile n₁ n₂ S f δ` in
`theorem4_mopbnbSo_subset_highQualitySet_prob_one`.

## Main declarations

- `Papers.arxiv_2506_04554.counterexample_theorem4_zero_quantile`: on `S = [0, 1] ⊆
  MixedSpace 1 0` with `m = 2`, `δ = 1 / 2`, continuous bi-objective `f`, contractive midpoint
  bisection (`B = 2`, `θ = 1 / 2`), and zero quantile threshold `qualityQuantile 1 0 S f (1 / 2) =
  0`, the active dyadic subinterval containing `1 / 5` intersects `paretoSet S f` at every step
  while never being contained in `highQualitySet 1 0 S f (1 / 2)`.

## Source correspondence

Anchored to `MCDA-articleMOPBnB_FINAL.tex` (`arXiv:2506.04554v1`):

- Theorem 4 (lines 859--865; Appendix lines 1396--1434):
  `counterexample_theorem4_zero_quantile`.

## Formalization Notes

Documents the quantile-positivity boundary for Theorem 4 recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_04554

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

private noncomputable def ceRealPt (u : ℝ) : MixedSpace 1 0 :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ u), 0)

@[simp]
private lemma ceRealPt_fst (u : ℝ) : (ceRealPt u).fst 0 = u := rfl

private lemma ceRealPt_eta (p : MixedSpace 1 0) : ceRealPt (p.fst 0) = p := by
  apply WithLp.ofLp_injective 2; ext1 <;> apply WithLp.ofLp_injective 2 <;> ext i
  · fin_cases i; rfl
  · exact Fin.elim0 i

private lemma ce_dist_mixed10 (p q : MixedSpace 1 0) : dist p q = |p.fst 0 - q.fst 0| := by
  have hsnd : (p - q).snd = 0 := by apply WithLp.ofLp_injective 2; ext i; exact Fin.elim0 i
  rw [dist_eq_norm, WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2, hsnd, norm_zero, Real.zero_rpow two_ne_zero, add_zero,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel two_ne_zero, Real.rpow_one]
  change ‖p.fst - q.fst‖ = |p.fst 0 - q.fst 0|
  rw [← dist_eq_norm, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs,
    abs_abs]

private lemma ce_isometry_realPt : Isometry ceRealPt :=
  Isometry.of_dist_eq fun u v ↦ by rw [ce_dist_mixed10, ceRealPt_fst, ceRealPt_fst, Real.dist_eq]

private lemma ce_isometry_mixed10_fst : Isometry (fun p : MixedSpace 1 0 ↦ p.fst 0) :=
  Isometry.of_dist_eq fun p q ↦ by rw [Real.dist_eq, ce_dist_mixed10]

private lemma ce_isCompact_mixed10_Icc (a b : ℝ) :
    IsCompact {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc a b} := by
  have heq : {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc a b} = ceRealPt '' Set.Icc a b := by
    ext p; simp only [Set.mem_ofPred, Set.mem_image]
    exact ⟨fun hp ↦ ⟨p.fst 0, hp, ceRealPt_eta p⟩, fun ⟨u, hu, hup⟩ ↦ hup ▸ hu⟩
  rw [heq]; exact isCompact_Icc.image ce_isometry_realPt.continuous

private lemma ce_mixedRefMeasure_10_set {A : Set ℝ} (hA : MeasurableSet A) :
    mixedRefMeasure 1 0 {p : MixedSpace 1 0 | p.fst 0 ∈ A} = volume A := by
  have heq : {p : MixedSpace 1 0 | p.fst 0 ∈ A} =
      {p | p.fst ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ A} ∧ p.snd ∈ Set.univ} := by ext p; simp
  rw [heq, mixedRefMeasure_prod]
  have huniv : (Set.univ : Set (PiLp 2 (fun _ : Fin 0 ↦ ℤ))) = {0} := by
    ext z; simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
    apply WithLp.ofLp_injective 2; ext i; exact Fin.elim0 i
  have hB_ms : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ A} :=
    hA.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hpre : WithLp.toLp 2 ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ A} =
      Set.univ.pi (fun _ : Fin 1 ↦ A) := by ext v; simp
  rw [huniv, Measure.count_singleton, mul_one,
    ← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage hB_ms.nullMeasurableSet,
    hpre, MeasureTheory.volume_pi_pi, Fin.prod_univ_one]

private lemma ce_qualityQuantile_eq_zero_of_le {n₁ n₂ m : ℕ} {S : Set (MixedSpace n₁ n₂)}
    {f : MixedSpace n₁ n₂ → Fin m → ℝ} {δ : ℝ} {xStar : MixedSpace n₁ n₂}
    (hxStar : xStar ∈ Multiobjective.paretoSet S f)
    (hge : δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x = 0}) :
    qualityQuantile n₁ n₂ S f δ = 0 := by
  have hfin : (uniformOnSubregion n₁ n₂ S) {x ∈ S | frontierDist S f x ≤ 0} ≠ ⊤ := by
    rw [uniformOnSubregion_def]
    exact measure_ne_top (ProbabilityTheory.cond (mixedRefMeasure n₁ n₂) S) _
  have h0_mem : (0 : ℝ) ∈ {y ∈ frontierDist S f '' S |
      δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} :=
    ⟨⟨xStar, hxStar.mem, frontierDist_eq_zero_of_mem_paretoSet hxStar⟩,
      hge.trans (measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.le⟩) hfin)⟩
  have hbdd : BddBelow {y ∈ frontierDist S f '' S |
      δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} := by
    refine ⟨0, fun y hy ↦ ?_⟩; rcases hy with ⟨⟨x, _, rfl⟩, _⟩; exact frontierDist_nonneg S f x
  exact le_antisymm (qualityQuantile_apply n₁ n₂ S f δ ▸ csInf_le hbdd h0_mem)
    (qualityQuantile_nonneg n₁ n₂ S f δ)

private lemma one_fifth_ne_dyadic (k : ℕ) (a : ℕ) : (1 : ℝ) / 5 ≠ (a : ℝ) / (2 : ℝ) ^ k := by
  intro heq
  have hne0 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hmul : (2 : ℝ) ^ k = 5 * (a : ℝ) := by
    calc (2 : ℝ) ^ k = 5 * ((1 / 5 : ℝ) * (2 : ℝ) ^ k) := by ring
      _ = 5 * (((a : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k) := by rw [heq]
      _ = 5 * (a : ℝ) := by rw [div_mul_cancel₀ _ hne0]
  have hnat : 2 ^ k = 5 * a := by exact_mod_cast hmul
  have h5 : 5 ∣ 2 ^ k := ⟨a, hnat⟩
  have h5p : Nat.Prime 5 := by decide
  have h5_2 := h5p.dvd_of_dvd_pow h5
  omega

private noncomputable def ce4Obj : MixedSpace 1 0 → Fin 2 → ℝ := fun p ↦
  ![max (p.fst 0) (min (1 / 2) (max (2 / 5 - p.fst 0) (2 * p.fst 0 - 1 / 5))),
    min (4 / 5) (max (1 - p.fst 0) (3 / 2 - 2 * p.fst 0))]

private lemma ce4Obj_zero_at_fifth : ce4Obj (ceRealPt (1 / 5)) = ![1 / 5, 4 / 5] := by
  ext ℓ; fin_cases ℓ <;> dsimp [ce4Obj] <;> norm_num

private lemma ce4Obj_one_fifth_lt {u : ℝ} (hu : u ≠ 1 / 5) :
    (1 / 5 : ℝ) < ce4Obj (ceRealPt u) 0 := by
  change (1 / 5 : ℝ) <
    max ((ceRealPt u).fst 0)
      (min (1 / 2) (max (2 / 5 - (ceRealPt u).fst 0) (2 * (ceRealPt u).fst 0 - 1 / 5)))
  rw [ceRealPt_fst]
  by_cases hlt : u < 1 / 5
  · refine lt_max_of_lt_right (lt_min (by norm_num) ?_)
    exact lt_max_of_lt_left (by linarith)
  · have hgt : 1 / 5 < u := lt_of_le_of_ne (not_lt.mp hlt) hu.symm
    exact lt_max_of_lt_left hgt

private lemma ce4Obj_ge_on_half_one {u : ℝ} (hu : 1 / 2 ≤ u) :
    ce4Obj (ceRealPt u) = ![u, 1 - u] := by
  ext ℓ; fin_cases ℓ
  · change max ((ceRealPt u).fst 0)
      (min (1 / 2) (max (2 / 5 - (ceRealPt u).fst 0) (2 * (ceRealPt u).fst 0 - 1 / 5))) = u
    rw [ceRealPt_fst]; exact max_eq_left ((min_le_left _ _).trans hu)
  · change min (4 / 5) (max (1 - (ceRealPt u).fst 0) (3 / 2 - 2 * (ceRealPt u).fst 0)) = 1 - u
    rw [ceRealPt_fst]
    have h1 : 3 / 2 - 2 * u ≤ 1 - u := by linarith
    have h2 : 1 - u ≤ 4 / 5 := by linarith
    rw [max_eq_left h1, min_eq_right h2]

private lemma ce4Obj_non_pareto {u : ℝ} (_h0 : 0 ≤ u) (_h1 : u ≤ 1) (hne : u ≠ 1 / 5)
    (hlt : u < 1 / 2) :
    ceRealPt u ∉ Multiobjective.paretoSet {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (0 : ℝ) 1}
      ce4Obj := by
  rw [Multiobjective.mem_paretoSet_iff, Multiobjective.isEfficient_iff]; rintro ⟨_, hnd⟩
  by_cases hu_low : u ≤ 7 / 20
  · refine hnd (ceRealPt (1 / 5)) ⟨by norm_num, by norm_num⟩ (Pi.lt_def.mpr ⟨fun ℓ ↦ ?_, 0, ?_⟩)
    · fin_cases ℓ
      · exact (ce4Obj_one_fifth_lt hne).le.trans' (by rw [ce4Obj_zero_at_fifth]; norm_num)
      · rw [ce4Obj_zero_at_fifth]
        change (4 / 5 : ℝ) ≤
          min (4 / 5) (max (1 - (ceRealPt u).fst 0) (3 / 2 - 2 * (ceRealPt u).fst 0))
        rw [ceRealPt_fst]
        exact le_min le_rfl (le_max_of_le_right (by linarith))
    · rw [ce4Obj_zero_at_fifth]; exact ce4Obj_one_fifth_lt hne
  · have hu_gt : 7 / 20 < u := not_le.mp hu_low
    refine hnd (ceRealPt (1 / 2)) ⟨by norm_num, by norm_num⟩ (Pi.lt_def.mpr ⟨fun ℓ ↦ ?_, 1, ?_⟩)
    · fin_cases ℓ
      · rw [ce4Obj_ge_on_half_one le_rfl]
        change (1 / 2 : ℝ) ≤ max ((ceRealPt u).fst 0)
          (min (1 / 2) (max (2 / 5 - (ceRealPt u).fst 0) (2 * (ceRealPt u).fst 0 - 1 / 5)))
        rw [ceRealPt_fst]
        exact le_max_of_le_right (le_min le_rfl (le_max_of_le_right (by linarith)))
      · rw [ce4Obj_ge_on_half_one le_rfl]
        change (1 - (1 / 2 : ℝ)) ≤
          min (4 / 5) (max (1 - (ceRealPt u).fst 0) (3 / 2 - 2 * (ceRealPt u).fst 0))
        rw [ceRealPt_fst]
        exact le_min (by norm_num) (le_max_of_le_right (by linarith))
    · rw [ce4Obj_ge_on_half_one le_rfl]
      change (1 - (1 / 2 : ℝ)) <
        min (4 / 5) (max (1 - (ceRealPt u).fst 0) (3 / 2 - 2 * (ceRealPt u).fst 0))
      rw [ceRealPt_fst]
      exact lt_min (by norm_num) (lt_max_of_lt_right (by linarith))

private noncomputable def dyadicInterval (k a : ℕ) : Set ℝ :=
  if k = 0 then Set.Icc 0 1
  else if a = 0 then Set.Icc 0 (1 / (2 : ℝ) ^ k)
  else Set.Ioc ((a : ℝ) / (2 : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)

private lemma mem_dyadicInterval_Icc_unit {k a : ℕ} (ha : a < 2 ^ k) {u : ℝ}
    (hu : u ∈ dyadicInterval k a) : u ∈ Set.Icc (0 : ℝ) 1 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  by_cases hk0 : k = 0
  · subst hk0; simpa [dyadicInterval] using hu
  · by_cases ha0 : a = 0
    · subst ha0; simp only [dyadicInterval, hk0, ↓reduceIte] at hu
      exact ⟨hu.1, hu.2.trans ((div_le_one h2k_pos).mpr (by exact_mod_cast Nat.one_le_two_pow))⟩
    · simp only [dyadicInterval, hk0, ha0, ↓reduceIte, Set.mem_Ioc] at hu
      have ha1 : (((a + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k ≤ 1 :=
        (div_le_one h2k_pos).mpr (by exact_mod_cast ha)
      exact ⟨(div_nonneg (Nat.cast_nonneg a) h2k_pos.le).trans hu.1.le, hu.2.trans ha1⟩

private lemma dyadicInterval_inf_sup {k a : ℕ} (ha : a < 2 ^ k) :
    sInf (dyadicInterval k a) = (a : ℝ) / (2 : ℝ) ^ k ∧
      sSup (dyadicInterval k a) = ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hLR : (a : ℝ) / (2 : ℝ) ^ k < ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self a) h2k_pos
  by_cases hk0 : k = 0
  · subst hk0; have ha0 : a = 0 := by simpa using ha
    subst ha0; simp [dyadicInterval]
  · by_cases ha0 : a = 0
    · subst ha0; simp only [dyadicInterval, hk0, ↓reduceIte, Nat.cast_zero, zero_div, zero_add,
        Nat.cast_one]
      exact ⟨csInf_Icc (by positivity), csSup_Icc (by positivity)⟩
    · simp only [dyadicInterval, hk0, ha0, ↓reduceIte]
      exact ⟨csInf_Ioc hLR, csSup_Ioc hLR⟩

private lemma dyadicInterval_le_mid {k a : ℕ} (ha : a < 2 ^ k) :
    {u ∈ dyadicInterval k a | u ≤ ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)} =
      dyadicInterval (k + 1) (2 * a) := by
  have hdiv_eq : (a : ℝ) / (2 : ℝ) ^ k = ((2 * a : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    push_cast; rw [pow_succ]; ring
  have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  by_cases hk0 : k = 0
  · subst hk0; have ha0 : a = 0 := by simpa using ha
    subst ha0
    have hmid : ((2 * 0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (0 + 1) = 1 / 2 := by norm_num
    rw [hmid]; ext u
    simp only [dyadicInterval, Nat.succ_ne_zero, ↓reduceIte, Nat.mul_zero, zero_add,
      pow_one, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
  · by_cases ha0 : a = 0
    · subst ha0; ext u
      simp only [dyadicInterval, hk0, hk_ne, ↓reduceIte, Nat.mul_zero, zero_add, Nat.cast_one,
        Set.mem_Icc]
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hle : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ k :=
        one_div_le_one_div_of_le h2k_pos (by rw [pow_succ]; linarith)
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hle⟩, h.2⟩⟩
    · have h2a_ne : 2 * a ≠ 0 := by omega
      ext u
      simp only [dyadicInterval, hk0, hk_ne, ha0, h2a_ne, ↓reduceIte, Set.mem_Ioc]
      rw [hdiv_eq]
      have hle : ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) ≤
          ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
        rw [show ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k =
          ((2 * a + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) by push_cast; rw [pow_succ]; ring]
        exact div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity)
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hle⟩, h.2⟩⟩

private lemma dyadicInterval_gt_mid {k a : ℕ} (ha : a < 2 ^ k) :
    {u ∈ dyadicInterval k a | ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) < u} =
      dyadicInterval (k + 1) (2 * a + 1) := by
  have hdiv_succ : ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k =
      ((2 * a + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    push_cast; rw [pow_succ]; ring
  have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have h2a1_ne : 2 * a + 1 ≠ 0 := Nat.succ_ne_zero (2 * a)
  by_cases hk0 : k = 0
  · subst hk0; have ha0 : a = 0 := by simpa using ha
    subst ha0
    have hmid : ((2 * 0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (0 + 1) = 1 / 2 := by norm_num
    rw [hmid]; ext u
    simp only [dyadicInterval, ↓reduceIte, hk_ne, Set.mem_Icc, Set.mem_Ioc, Nat.mul_zero,
      zero_add, pow_one, Nat.cast_one]
    have h1 : (((1 + 1 : ℕ) : ℝ)) / 2 = 1 := by norm_num
    rw [h1]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
  · by_cases ha0 : a = 0
    · subst ha0; ext u
      simp only [dyadicInterval, hk0, hk_ne, h2a1_ne, ↓reduceIte, Set.mem_Icc,
        Set.mem_Ioc, Nat.mul_zero, zero_add, Nat.cast_one]
      have heq : (1 : ℝ) / (2 : ℝ) ^ k = ((2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
        push_cast; rw [pow_succ]; ring
      rw [heq]
      have h0le : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 1) := by positivity
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h0le.trans h.1.le, h.2⟩, h.1⟩⟩
    · ext u
      simp only [dyadicInterval, hk0, hk_ne, ha0, h2a1_ne, ↓reduceIte, Set.mem_Ioc]
      rw [← hdiv_succ]
      have hlt : ((a : ℝ) / (2 : ℝ) ^ k) < ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
        rw [show (a : ℝ) / (2 : ℝ) ^ k = ((2 * a : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) by
          push_cast; rw [pow_succ]; ring]
        exact div_lt_div_of_pos_right (by norm_cast; omega) (by positivity)
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hlt.trans h.1, h.2⟩, h.1⟩⟩

/-- Counterexample showing that without `0 < qualityQuantile n₁ n₂ S f δ`,
contractive midpoint bisection in `MOPBnB(so)` with `qualityQuantile 1 0 S f (1 / 2) = 0` can
retain at every iteration `k` an active subregion `σ` intersecting `paretoSet S f` that is never a
subset of `highQualitySet 1 0 S f (1 / 2)`, even with zero noise (`M = 1`), deterministic dense
ball sampling, and all continuity, compactness, and shrinking-ball assumptions satisfied. -/
theorem counterexample_theorem4_zero_quantile :
    let S : Set (MixedSpace 1 0) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1}
    let f : MixedSpace 1 0 → Fin 2 → ℝ := fun p ↦
      ![max (p.fst 0) (min (1 / 2) (max (2 / 5 - p.fst 0) (2 * p.fst 0 - 1 / 5))),
        min (4 / 5) (max (1 - p.fst 0) (3 / 2 - 2 * p.fst 0))]
    let z0 : MixedSpace 1 0 := WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 5 : ℝ)), 0)
    let branch : Set (MixedSpace 1 0) → List (Set (MixedSpace 1 0)) := fun σ ↦
      let mid := (sInf ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ) +
        sSup ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ)) / 2
      [{p ∈ σ | p.fst 0 ≤ mid}, {p ∈ σ | mid < p.fst 0}]
    let isBranchable : Set (MixedSpace 1 0) → Prop := fun σ ↦ 0 < Metric.diam σ
    ∃ (κ : ℕ → Type) (_ : ∀ k, Fintype (κ k))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (r : ℕ → ℝ) (pts : ∀ k : ℕ, κ k → Ω → MixedSpace 1 0)
      (ε : ∀ k : ℕ, Fin 2 → κ k → Ω → ℝ),
      (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      IsCompact S ∧
      0 < mixedRefMeasure 1 0 S ∧
      IsContinuousOnMixedSlices S f ∧
      qualityQuantile 1 0 S f (1 / 2) = 0 ∧
      IsSubregionPartition S [S] ∧
      IsPartitionBranching branch isBranchable ∧
      (∀ σ, σ ⊆ S → isBranchable σ → (branch σ).length ≤ 2) ∧
      (∀ τ σ, σ ⊆ S → isBranchable σ → τ ∈ branch σ →
        Metric.diam τ ≤ (1 / 2 : ℝ) * Metric.diam σ) ∧
      (∀ σ, σ ⊆ S → ¬ isBranchable σ → Metric.diam σ = 0) ∧
      IsUniformlyBoundedStageNoise P ε ∧
      IsShrinkingBallSchedule P r pts z0 ∧
      IsUniformShrinkingBallSchedule P r pts ∧
      (let S_seq : ℕ → Ω → Finset (MixedSpace 1 0) := fun k ω ↦
          nonDominatedSamples (Finset.image (fun p ↦ pts k p ω) Finset.univ) (fun z ℓ ↦
            singleObsBallEstimate (r k) (fun p ↦ pts k p ω)
              (fun p ↦ f (pts k p ω) ℓ + ε k ℓ p ω) z)
       let st : Ω → ℕ → List (Set (MixedSpace 1 0)) × List (Set (MixedSpace 1 0)) :=
          fun ω k ↦ mopbnbSoRunRegions branch isBranchable [S] [] (fun n ↦ S_seq n ω) k
       P {ω | ∀ k : ℕ, ∃ σ ∈ (st ω k).1,
         (σ ∩ Multiobjective.paretoSet S f).Nonempty ∧
         ¬ σ ⊆ highQualitySet 1 0 S f (1 / 2)} = 1) := by
  dsimp only
  let S : Set (MixedSpace 1 0) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1}
  let f : MixedSpace 1 0 → Fin 2 → ℝ := ce4Obj
  let branch : Set (MixedSpace 1 0) → List (Set (MixedSpace 1 0)) := fun σ ↦
    let mid := (sInf ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ) +
      sSup ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ)) / 2
    [{p ∈ σ | p.fst 0 ≤ mid}, {p ∈ σ | mid < p.fst 0}]
  let isBranchable : Set (MixedSpace 1 0) → Prop := fun σ ↦ 0 < Metric.diam σ
  let M (k : ℕ) : ℕ := (k + 1) ^ 2
  let D (k : ℕ) : ℕ := 2 ^ (k + 2)
  let N_pts (k : ℕ) : ℕ := (D k + 1) * M k
  have hN_card : ∀ k : ℕ, N_pts k ≤ 4 * 2 ^ (k + 2) * (k + 1) ^ 2 := fun k ↦ by
    dsimp [N_pts, D, M]
    nlinarith [Nat.one_le_two_pow (n := k + 2)]
  let κ : ℕ → Type := fun k ↦ Fin (N_pts k)
  let Ω := Unit
  let P : Measure Ω := Measure.dirac ()
  let r : ℕ → ℝ := fun k ↦ 1 / ((2 : ℝ) ^ (k + 5))
  let ptsFun (k : ℕ) (i : κ k) : MixedSpace 1 0 :=
    let q := (i : ℕ) / M k
    if q = 0 then ceRealPt (1 / 5)
    else ceRealPt ((q - 1 : ℝ) / (D k : ℝ))
  let pts : ∀ k : ℕ, κ k → Ω → MixedSpace 1 0 := fun k i _ ↦ ptsFun k i
  let ε : ∀ k : ℕ, Fin 2 → κ k → Ω → ℝ := fun _ _ _ _ ↦ 0
  refine ⟨κ, inferInstance, Ω, inferInstance, P, inferInstance, r, pts, ε, ?_⟩
  have hS_meas : mixedRefMeasure 1 0 S = 1 := by
    rw [ce_mixedRefMeasure_10_set measurableSet_Icc, Real.volume_Icc]; norm_num
  have hc0 : Continuous (fun p : MixedSpace 1 0 ↦ p.fst 0) :=
    ce_isometry_mixed10_fst.continuous
  have hf_slices : IsContinuousOnMixedSlices S f := by
    rw [isContinuousOnMixedSlices_iff_isContinuousObjectiveOn, isContinuousObjectiveOn_iff]
    intro ℓ; fin_cases ℓ
    · exact (hc0.max (continuous_const.min ((continuous_const.sub hc0).max
        ((continuous_const.mul hc0).sub continuous_const)))).continuousOn
    · exact (continuous_const.min ((continuous_const.sub hc0).max
        (continuous_const.sub (continuous_const.mul hc0)))).continuousOn
  have hfifth_pareto : ceRealPt (1 / 5) ∈ Multiobjective.paretoSet S f := by
    rw [Multiobjective.mem_paretoSet_iff, Multiobjective.isEfficient_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun q _ hlt ↦ ?_⟩
    by_cases hq : q.fst 0 = 1 / 5
    · have hqe : q = ceRealPt (1 / 5) := by rw [← ceRealPt_eta q, hq]
      subst hqe; exact lt_irrefl _ hlt
    · have h0lt := ce4Obj_one_fifth_lt hq
      have h0le := (Pi.lt_def.mp hlt).1 0
      change ce4Obj q 0 ≤ ce4Obj (ceRealPt (1 / 5)) 0 at h0le
      rw [← ceRealPt_eta q] at h0le; rw [ce4Obj_zero_at_fifth] at h0le
      simp only [Matrix.cons_val_zero] at h0le; linarith
  have hhalf_one_pareto : {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (1 / 2 : ℝ) 1} ⊆
      Multiobjective.paretoSet S f := fun p hp ↦ by
    rw [Multiobjective.mem_paretoSet_iff, Multiobjective.isEfficient_iff]
    refine ⟨⟨by linarith [hp.1], hp.2⟩, fun q _ hlt ↦ ?_⟩
    rcases Pi.lt_def.mp hlt with ⟨hle, ℓ, hltℓ⟩
    have h0 := hle 0; have h1 := hle 1
    change f q 0 ≤ f p 0 at h0; change f q 1 ≤ f p 1 at h1
    dsimp only [f] at h0 h1 hltℓ
    rw [← ceRealPt_eta p, ce4Obj_ge_on_half_one hp.1] at h0 h1 hltℓ
    have hq_ge : 1 / 2 ≤ q.fst 0 := by
      by_contra hq_lt
      have hq_lt' : q.fst 0 < 1 / 2 := not_le.mp hq_lt
      have h1_lt : 1 / 2 < min (4 / 5) (max (1 - q.fst 0) (3 / 2 - 2 * q.fst 0)) :=
        lt_min (by norm_num) (lt_max_of_lt_left (by linarith))
      change min (4 / 5) (max (1 - q.fst 0) (3 / 2 - 2 * q.fst 0)) ≤
        ![p.fst 0, 1 - p.fst 0] 1 at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linarith [hp.1]
    rw [← ceRealPt_eta q, ce4Obj_ge_on_half_one hq_ge] at h0 h1 hltℓ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hq_eq : q.fst 0 = p.fst 0 := by linarith
    fin_cases ℓ
    · change q.fst 0 < p.fst 0 at hltℓ; linarith
    · change 1 - q.fst 0 < 1 - p.fst 0 at hltℓ; linarith
  have hpareto_eq : Multiobjective.paretoSet S f =
      {ceRealPt (1 / 5)} ∪ {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (1 / 2 : ℝ) 1} := by
    ext p; constructor
    · intro hp
      by_cases h5 : p.fst 0 = 1 / 5
      · exact Or.inl (by simp only [Set.mem_singleton_iff]; rw [← ceRealPt_eta p, h5])
      · by_cases hhalf : 1 / 2 ≤ p.fst 0
        · exact Or.inr ⟨hhalf, hp.mem.2⟩
        · exact False.elim (ce4Obj_non_pareto hp.mem.1 hp.mem.2 h5 (not_le.mp hhalf)
            (by rwa [ceRealPt_eta]))
    · rintro (rfl | hp)
      · exact hfifth_pareto
      · exact hhalf_one_pareto hp
  have hq_zero : qualityQuantile 1 0 S f (1 / 2) = 0 := by
    let : IsProbabilityMeasure (uniformOnSubregion 1 0 S) :=
      isProbabilityMeasure_uniformOnSubregion (by rw [hS_meas]; exact one_ne_zero)
        (by rw [hS_meas]; exact ENNReal.one_ne_top)
    have hA_val : (uniformOnSubregion 1 0 S).real
        {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (1 / 2 : ℝ) 1} = 1 / 2 := by
      have hinter : S ∩ {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (1 / 2 : ℝ) 1} =
          {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (1 / 2 : ℝ) 1} :=
        Set.inter_eq_right.mpr fun _ hp ↦ ⟨by linarith [hp.1], hp.2⟩
      rw [Measure.real, uniformOnSubregion_apply 1 0
          (ce_isCompact_mixed10_Icc 0 1).isClosed.measurableSet, hinter, hS_meas, inv_one, one_mul,
        ce_mixedRefMeasure_10_set measurableSet_Icc, Real.volume_Icc]
      norm_num
    refine ce_qualityQuantile_eq_zero_of_le hfifth_pareto ?_
    rw [← hA_val]
    exact measureReal_mono (fun p hp ↦ ⟨⟨by linarith [hp.1], hp.2⟩,
      frontierDist_eq_zero_of_mem_paretoSet (hhalf_one_pareto hp)⟩) (measure_ne_top _ _)
  have hhq_eq : highQualitySet 1 0 S f (1 / 2) = Multiobjective.paretoSet S f := by
    ext p; rw [mem_highQualitySet_iff, hq_zero]; constructor
    · rintro ⟨hpS, hfd⟩
      have hfd0 : frontierDist S f p = 0 := le_antisymm hfd (frontierDist_nonneg S f p)
      have hcl : p ∈ closure (Multiobjective.paretoSet S f) := by
        by_contra hnot
        have hcomp_p : IsCompact (Multiobjective.paretoSet S f) := by
          rw [hpareto_eq]; exact isCompact_singleton.union (ce_isCompact_mixed10_Icc (1 / 2) 1)
        have hf_cont_all : Continuous (fun q : MixedSpace 1 0 ↦ f q) :=
          continuous_pi fun ℓ ↦ by
            fin_cases ℓ
            · exact hc0.max (continuous_const.min ((continuous_const.sub hc0).max
                ((continuous_const.mul hc0).sub continuous_const)))
            · exact continuous_const.min ((continuous_const.sub hc0).max
                (continuous_const.sub (continuous_const.mul hc0)))
        have hne : (Multiobjective.paretoSet S f).Nonempty := ⟨ceRealPt (1 / 5), hfifth_pareto⟩
        have hdist_pos : ∃ ε > 0, ∀ q ∈ Multiobjective.paretoSet S f,
            ε ≤ √(∑ ℓ : Fin 2, (f p ℓ - f q ℓ) ^ 2) := by
          have hcont_d : Continuous (fun q : MixedSpace 1 0 ↦
              √(∑ ℓ : Fin 2, (f p ℓ - f q ℓ) ^ 2)) := by
            simp only [Fin.sum_univ_two]
            exact (((continuous_const.sub ((continuous_apply 0).comp hf_cont_all)).pow 2).add
              ((continuous_const.sub ((continuous_apply 1).comp hf_cont_all)).pow 2)).sqrt
          obtain ⟨q₀, hq₀, hmin⟩ := hcomp_p.exists_isMinOn hne hcont_d.continuousOn
          have hpos0 : 0 < √(∑ ℓ : Fin 2, (f p ℓ - f q₀ ℓ) ^ 2) := by
            rw [Real.sqrt_pos]
            by_contra hle; have h0 := le_antisymm (not_lt.mp hle)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h0
            have h00 := eq_of_sub_eq_zero (sq_eq_zero_iff.mp (h0 0 (Finset.mem_univ 0)))
            have h01 := eq_of_sub_eq_zero (sq_eq_zero_iff.mp (h0 1 (Finset.mem_univ 1)))
            rcases hpareto_eq ▸ hq₀ with hq15 | hqhalf
            · have hp_ne : p.fst 0 ≠ 1 / 5 := fun heq ↦
                hnot (subset_closure (by rw [← ceRealPt_eta p, heq]; exact hfifth_pareto))
              have hlt := ce4Obj_one_fifth_lt hp_ne
              dsimp only [f] at h00
              rw [← ceRealPt_eta p] at h00; rw [hq15, ce4Obj_zero_at_fifth] at h00
              simp only [Matrix.cons_val_zero] at h00; linarith
            · have hp_ge : 1 / 2 ≤ p.fst 0 := by
                by_contra hlt_p
                have hp_lt : p.fst 0 < 1 / 2 := not_le.mp hlt_p
                have hq0_eq : ceRealPt (q₀.fst 0) = q₀ := ceRealPt_eta q₀
                dsimp only [f] at h01
                rw [← hq0_eq, ce4Obj_ge_on_half_one hqhalf.1] at h01
                change min (4 / 5) (max (1 - p.fst 0) (3 / 2 - 2 * p.fst 0)) =
                  ![q₀.fst 0, 1 - q₀.fst 0] 1 at h01
                have hp1_gt : 1 / 2 < min (4 / 5) (max (1 - p.fst 0) (3 / 2 - 2 * p.fst 0)) :=
                  lt_min (by norm_num) (lt_max_of_lt_left (by linarith))
                simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h01
                linarith [hqhalf.1]
              have hq0_eq : ceRealPt (q₀.fst 0) = q₀ := ceRealPt_eta q₀
              dsimp only [f] at h00
              rw [← hq0_eq, ce4Obj_ge_on_half_one hqhalf.1, ← ceRealPt_eta p,
                ce4Obj_ge_on_half_one hp_ge] at h00
              simp only [Matrix.cons_val_zero] at h00
              exact hnot (subset_closure (hhalf_one_pareto ⟨hp_ge, hpS.2⟩))
          exact ⟨_, hpos0, fun q hq ↦ hmin hq⟩
        obtain ⟨ε₀, hε₀, hlb⟩ := hdist_pos
        have hle_fd : ε₀ ≤ frontierDist S f p := by
          rw [frontierDist_apply]
          refine le_csInf (hne.image _) ?_
          rintro _ ⟨q, hq, rfl⟩; exact hlb q hq
        linarith
      have hclosed : IsClosed (Multiobjective.paretoSet S f) := by
        rw [hpareto_eq]
        exact isClosed_singleton.union (ce_isCompact_mixed10_Icc (1 / 2) 1).isClosed
      exact hclosed.closure_eq ▸ hcl
    · exact fun hp ↦ ⟨hp.mem, (frontierDist_eq_zero_of_mem_paretoSet hp).le⟩
  have hr_pos : ∀ k, 0 < r k := fun k ↦ one_div_pos.mpr (by positivity)
  have hr_seq : IsShrinkingRadiusSeq r := isShrinkingRadiusSeq_iff.mpr ⟨hr_pos,
    fun a b hab ↦ one_div_lt_one_div_of_lt (by positivity) (by gcongr; norm_num),
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num) |>.comp
      (tendsto_add_atTop_nat 5))⟩
  have hsum_unif : ∀ γ : ℝ, 0 < γ →
      Summable (fun k : ℕ ↦ (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (M k : ℝ))) := by
    intro γ hγ
    let K₀ : ℕ := ⌈4 / γ⌉₊
    rw [← summable_nat_add_iff K₀]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hgeom : Summable (fun n : ℕ ↦ (128 / γ) * (Real.exp (-1)) ^ (n + K₀)) :=
      (((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective
          (add_left_injective K₀)).mul_left (128 / γ))
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
    set k := n + K₀
    have hk_ge : 4 / γ ≤ (k : ℝ) :=
      (Nat.le_ceil (4 / γ)).trans (by exact_mod_cast Nat.le_add_left K₀ n)
    have hx_le : ((k + 1 : ℝ) ^ 2) * Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) ≤ 2 / γ := by
      have hexp := Real.add_one_le_exp ((γ / 2) * (k + 1 : ℝ) ^ 2)
      have h1 : (k + 1 : ℝ) ^ 2 ≤ (2 / γ) * Real.exp ((γ / 2) * (k + 1 : ℝ) ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      calc (k + 1 : ℝ) ^ 2 * Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) ≤
            (2 / γ) * Real.exp ((γ / 2) * (k + 1 : ℝ) ^ 2) *
              Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = 2 / γ := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    have h2k : (2 : ℝ) ^ (k + 2) ≤ 4 * Real.exp (k : ℝ) := by
      rw [pow_add, mul_comm ((2 : ℝ) ^ k)]
      have h2k' : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) :=
        (pow_le_pow_left₀ (by norm_num) h2e k).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
      linarith
    have hexp_tail : Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) ≤ Real.exp (-2 * (k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq_ge : (k : ℝ) * (4 / γ) ≤ (k + 1 : ℝ) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ γ / 2)
      have hsimp : (γ / 2) * ((k : ℝ) * (4 / γ)) = 2 * (k : ℝ) := by field_simp; ring
      linarith
    have hcard_r : (Fintype.card (κ k) : ℝ) ≤ 4 * (2 : ℝ) ^ (k + 2) * (k + 1 : ℝ) ^ 2 := by
      rw [Fintype.card_fin]
      have hNat : (N_pts k : ℝ) ≤ ((4 * 2 ^ (k + 2) * (k + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hN_card k
      push_cast at hNat
      exact hNat
    have hsplit : Real.exp (-γ * (M k : ℝ)) =
        Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) * Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) := by
      dsimp [M]; push_cast; rw [← Real.exp_add]; congr 1; ring
    calc (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (M k : ℝ))
        ≤ (4 * (2 : ℝ) ^ (k + 2)) *
            (((k + 1 : ℝ) ^ 2) * Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2)) *
            Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) := by
          rw [hsplit]
          have := mul_le_mul_of_nonneg_right hcard_r
            (by positivity : 0 ≤ Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2) *
              Real.exp (-(γ / 2) * (k + 1 : ℝ) ^ 2))
          linarith
      _ ≤ (4 * (4 * Real.exp (k : ℝ))) * (2 / γ) * Real.exp (-2 * (k : ℝ)) := by gcongr
      _ ≤ (128 / γ) * (Real.exp (-1)) ^ k := by
          have hpow : Real.exp (k : ℝ) * Real.exp (-2 * (k : ℝ)) = (Real.exp (-1)) ^ k := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
          calc (4 * (4 * Real.exp (k : ℝ))) * (2 / γ) * Real.exp (-2 * (k : ℝ))
              = (32 / γ) * (Real.exp (k : ℝ) * Real.exp (-2 * (k : ℝ))) := by ring
            _ = (32 / γ) * (Real.exp (-1)) ^ k := by rw [hpow]
            _ ≤ (128 / γ) * (Real.exp (-1)) ^ k := by gcongr; norm_num
  have hpts_eq_of_div : ∀ (k : ℕ) (i j : κ k),
      (i : ℕ) / M k = (j : ℕ) / M k → ptsFun k i = ptsFun k j := fun k i j hdiv ↦ by
    dsimp [ptsFun]; rw [hdiv]
  have hpts_eq_zero_of_div : ∀ (k : ℕ) (i : κ k),
      (i : ℕ) / M k = 0 → ptsFun k i = ceRealPt (1 / 5) := fun k i hdiv ↦ by
    dsimp [ptsFun]; rw [hdiv]; rfl
  have hpts_eq_dyadic_of_div : ∀ (k : ℕ) (i : κ k),
      (i : ℕ) / M k ≠ 0 →
      ptsFun k i = ceRealPt (((((i : ℕ) / M k : ℕ) : ℝ) - 1) / (D k : ℝ)) := fun k i hne ↦ by
    dsimp [ptsFun]; split_ifs with h
    · exact absurd h hne
    · rfl
  have hcnt_same_block : ∀ (k : ℕ) (q₀ : ℕ) (hq₀ : q₀ ≤ D k),
      M k ≤ ∑ i : κ k, (Metric.ball (ptsFun k ⟨q₀ * M k, by
        have hM : 0 < M k := by dsimp [M]; positivity
        have : q₀ * M k < (D k + 1) * M k := by nlinarith
        exact this⟩) (r k)).indicator (1 : MixedSpace 1 0 → ℕ) (ptsFun k i) := by
    intro k q₀ hq₀
    have hM : 0 < M k := by dsimp [M]; positivity
    let emb : Fin (M k) ↪ κ k := ⟨fun t ↦ ⟨q₀ * M k + t.1, by
      dsimp [N_pts]; have := t.2; nlinarith⟩,
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hsame : ∀ t : Fin (M k), ptsFun k (emb t) = ptsFun k ⟨q₀ * M k, by
        dsimp [N_pts]; nlinarith⟩ := fun t ↦ hpts_eq_of_div k (emb t) ⟨q₀ * M k, by
          dsimp [N_pts]; nlinarith⟩ (by
      have h1 : ((emb t : ℕ)) = q₀ * M k + t.1 := rfl
      rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt t.2, zero_add,
        Nat.mul_div_left q₀ hM])
    let gInd : κ k → ℕ :=
      fun i ↦ (Metric.ball (ptsFun k ⟨q₀ * M k, by dsimp [N_pts]; nlinarith⟩) (r k)).indicator
        (1 : MixedSpace 1 0 → ℕ) (ptsFun k i)
    calc M k = ∑ _ : Fin (M k), 1 := by simp
      _ = ∑ t : Fin (M k), gInd (emb t) := Finset.sum_congr rfl fun t _ ↦ by
          dsimp [gInd]; rw [hsame t, Set.indicator_of_mem (Metric.mem_ball_self (hr_pos k))]; rfl
      _ = ∑ i ∈ Finset.univ.map emb, gInd i := (Finset.sum_map Finset.univ emb gInd).symm
      _ ≤ ∑ i : κ k, gInd i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hcnt_all : ∀ (k : ℕ) (j : κ k),
      M k ≤ ∑ i : κ k, (Metric.ball (ptsFun k j) (r k)).indicator
        (1 : MixedSpace 1 0 → ℕ) (ptsFun k i) := fun k j ↦ by
    have hM : 0 < M k := by dsimp [M]; positivity
    let q := (j : ℕ) / M k
    have hq_le : q ≤ D k := by
      have hj : (j : ℕ) < (D k + 1) * M k := j.2
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr hj)
    let emb : Fin (M k) ↪ κ k := ⟨fun t ↦ ⟨q * M k + t.1, by
      dsimp [N_pts]; have := t.2; nlinarith⟩,
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hsame : ∀ t : Fin (M k), ptsFun k (emb t) = ptsFun k j := fun t ↦
      hpts_eq_of_div k (emb t) j (by
        have h1 : ((emb t : ℕ)) = q * M k + t.1 := rfl
        rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt t.2, zero_add])
    let gInd : κ k → ℕ :=
      fun i ↦ (Metric.ball (ptsFun k j) (r k)).indicator (1 : MixedSpace 1 0 → ℕ) (ptsFun k i)
    calc M k = ∑ _ : Fin (M k), 1 := by simp
      _ = ∑ t : Fin (M k), gInd (emb t) := Finset.sum_congr rfl fun t _ ↦ by
          dsimp [gInd]; rw [hsame t, Set.indicator_of_mem (Metric.mem_ball_self (hr_pos k))]; rfl
      _ = ∑ i ∈ Finset.univ.map emb, gInd i := (Finset.sum_map Finset.univ emb gInd).symm
      _ ≤ ∑ i : κ k, gInd i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsched_pt : IsShrinkingBallSchedule P r pts (ceRealPt (1 / 5)) :=
    isShrinkingBallSchedule_iff.mpr ⟨hr_seq, M, fun γ hγ ↦
      Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦
        le_mul_of_one_le_left (Real.exp_pos _).le (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr
          ⟨⟨0, by
            have hM : 0 < M k := by dsimp [M]; positivity
            have : 0 < (D k + 1) * M k := Nat.mul_pos (Nat.succ_pos _) hM
            exact this⟩⟩)))
        (hsum_unif γ hγ),
      Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun k ↦ by
        have hM : 0 < M k := by dsimp [M]; positivity
        have h0lt : 0 * M k < N_pts k := by
          rw [Nat.zero_mul]; dsimp [N_pts]; exact Nat.mul_pos (Nat.succ_pos _) hM
        have hz0 : ptsFun k ⟨0 * M k, h0lt⟩ = ceRealPt (1 / 5) :=
          hpts_eq_zero_of_div k ⟨0 * M k, h0lt⟩ (by change (0 * M k) / M k = 0; simp)
        simpa only [pts, hz0] using hcnt_same_block k 0 (Nat.zero_le _)⟩
  have hsched_unif : IsUniformShrinkingBallSchedule P r pts :=
    isUniformShrinkingBallSchedule_iff.mpr ⟨hr_seq, M, hsum_unif,
      Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun k j ↦ hcnt_all k j⟩
  have hnoise : IsUniformlyBoundedStageNoise P ε := isUniformlyBoundedStageNoise_iff.mpr
    ⟨1, one_pos, fun k ℓ ↦ ⟨ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
      fun T sets _ ↦ by
        by_cases h0 : ∀ i ∈ T, (0 : ℝ) ∈ sets i
        · have hinter : (⋂ i ∈ T, ε k ℓ i ⁻¹' sets i) = Set.univ :=
            Set.eq_univ_of_forall fun ω ↦ Set.mem_iInter₂.mpr fun i hi ↦ h0 i hi
          have hAi : ∀ i ∈ T, ε k ℓ i ⁻¹' sets i = Set.univ :=
            fun i hi ↦ Set.eq_univ_of_forall fun _ ↦ h0 i hi
          rw [hinter, measure_univ, Finset.prod_congr rfl fun i hi ↦ by rw [hAi i hi, measure_univ],
            Finset.prod_const_one]
        · push Not at h0; rcases h0 with ⟨i₀, hi₀, hnot⟩
          have he : ε k ℓ i₀ ⁻¹' sets i₀ = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hnot
          have hinter_empty : (⋂ i ∈ T, ε k ℓ i ⁻¹' sets i) = ∅ :=
            Set.eq_empty_of_subset_empty (fun ω hω ↦ by
              have hmem : ω ∈ ε k ℓ i₀ ⁻¹' sets i₀ := Set.mem_iInter₂.mp hω i₀ hi₀
              rw [he] at hmem; exact hmem)
          rw [hinter_empty, measure_empty, eq_comm]
          exact Finset.prod_eq_zero hi₀ (by rw [he, measure_empty]),
      fun _ ↦ ⟨integrable_zero _ _ _, integral_zero _ _⟩,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [ε]⟩⟩
  have hpart_init : IsSubregionPartition S [S] :=
    isSubregionPartition_iff.mpr ⟨by simp [regionListUnion_def], by simp⟩
  have hpart_branch : IsPartitionBranching branch isBranchable :=
    isPartitionBranching_iff.mpr fun σ _ ↦ isSubregionPartition_iff.mpr
      ⟨Set.ext fun p ↦ by
        simp only [branch, regionListUnion_def, List.foldr, Set.union_empty, Set.mem_union,
          Set.mem_sep_iff]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hp ↦ (le_or_gt (p.fst 0) _).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩,
       by simp only [branch, List.pairwise_cons, List.mem_singleton, List.not_mem_nil,
            IsEmpty.forall_iff, implies_true, forall_eq, List.Pairwise.nil, and_true]
          exact Set.disjoint_left.mpr fun _ (hp0 : _ ∧ _) (hp1 : _ ∧ _) ↦ not_lt_of_ge hp0.2 hp1.2⟩
  have hbranch_diam : ∀ τ σ, σ ⊆ S → isBranchable σ → τ ∈ branch σ →
      Metric.diam τ ≤ (1 / 2 : ℝ) * Metric.diam σ := fun τ σ hσS hd_pos hτ ↦ by
    let A : Set ℝ := (fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ
    have hA_bdd : BddBelow A ∧ BddAbove A :=
      ⟨⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hσS hp).1⟩,
       ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact (hσS hp).2⟩⟩
    have hba : sSup A - sInf A ≤ Metric.diam σ := by
      rcases σ.eq_empty_or_nonempty with rfl | hne
      · have h0 : (0 : ℝ) < Metric.diam (∅ : Set (MixedSpace 1 0)) := hd_pos
        rw [Metric.diam_empty] at h0; exact absurd h0 (lt_irrefl 0)
      · rw [sub_le_iff_le_add]; refine csSup_le (hne.image _) ?_
        rintro _ ⟨q, hq, rfl⟩; rw [← sub_le_iff_le_add']; refine le_csInf (hne.image _) ?_
        rintro _ ⟨p, hp, rfl⟩
        have hd := Metric.dist_le_diam_of_mem (ce_isCompact_mixed10_Icc 0 1 |>.isBounded.subset hσS)
          hq hp
        rw [ce_dist_mixed10] at hd; linarith [le_abs_self (q.fst 0 - p.fst 0)]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ ?_
    rw [ce_dist_mixed10]
    rcases List.mem_cons.mp hτ with rfl | h1
    · rw [abs_le]; constructor <;>
        linarith [csInf_le hA_bdd.1 ⟨p, hp.1, rfl⟩, csInf_le hA_bdd.1 ⟨q, hq.1, rfl⟩, hp.2, hq.2]
    · rw [List.mem_singleton.mp h1] at hp hq; rw [abs_le]; constructor <;>
        linarith [le_csSup hA_bdd.2 ⟨p, hp.1, rfl⟩, le_csSup hA_bdd.2 ⟨q, hq.1, rfl⟩, hp.2, hq.2]
  let S_seq : ℕ → Ω → Finset (MixedSpace 1 0) := fun k ω ↦
    nonDominatedSamples (Finset.image (fun p ↦ pts k p ω) Finset.univ) (fun z ℓ ↦
      singleObsBallEstimate (r k) (fun p ↦ pts k p ω)
        (fun p ↦ f (pts k p ω) ℓ + ε k ℓ p ω) z)
  let st : Ω → ℕ → List (Set (MixedSpace 1 0)) × List (Set (MixedSpace 1 0)) :=
    fun ω k ↦ mopbnbSoRunRegions branch isBranchable [S] [] (fun n ↦ S_seq n ω) k
  have hfifth_nondom : ∀ k : ℕ, ceRealPt (1 / 5) ∈ S_seq k () := fun k ↦ by
    have hM0 : 0 < M k := by dsimp [M]; positivity
    have hN0 : 0 < N_pts k := by dsimp [N_pts]; exact Nat.mul_pos (Nat.succ_pos _) hM0
    rw [mem_nonDominatedSamples_iff]
    refine ⟨Finset.mem_image.mpr ⟨⟨0, hN0⟩, Finset.mem_univ _,
      hpts_eq_zero_of_div k ⟨0, hN0⟩ (Nat.zero_div _)⟩, fun y hy hlt ↦ ?_⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have hball_fifth : ∀ i : κ k, ptsFun k i ∈ Metric.ball (ceRealPt (1 / 5)) (r k) →
        ptsFun k i = ceRealPt (1 / 5) := fun i hi ↦ by
      rw [Metric.mem_ball, ce_dist_mixed10, ceRealPt_fst] at hi
      by_cases hq0 : (i : ℕ) / M k = 0
      · exact hpts_eq_zero_of_div k i hq0
      · exfalso
        have hi_eq : ptsFun k i = ceRealPt (((((i : ℕ) / M k : ℕ) : ℝ) - 1) / (D k : ℝ)) :=
          hpts_eq_dyadic_of_div k i hq0
        rw [hi_eq, ceRealPt_fst] at hi
        let m_int : ℤ := ((i : ℕ) / M k : ℕ) - 1
        have heq : (((i : ℕ) / M k : ℕ) - 1 : ℝ) / (D k : ℝ) - 1 / 5 =
            (5 * (m_int : ℝ) - (D k : ℝ)) / (5 * (D k : ℝ)) := by
          have hD0 : (D k : ℝ) ≠ 0 := by dsimp [D]; positivity
          have hm_cast : (m_int : ℝ) = (((i : ℕ) / M k : ℕ) : ℝ) - 1 := by
            dsimp [m_int]; push_cast; rfl
          rw [hm_cast]; field_simp [hD0]
        have hnz_int : 5 * m_int - (D k : ℤ) ≠ 0 := by
          intro hz
          have h5_2 : (5 : ℤ) ∣ (2 : ℤ) ^ (k + 2) := ⟨m_int, by dsimp [D] at hz; linarith⟩
          have h5_2n : 5 ∣ 2 ^ (k + 2) := by
            have := Int.natAbs_dvd_natAbs.mpr h5_2
            simpa using this
          have h5p : Nat.Prime 5 := by decide
          have := h5p.dvd_of_dvd_pow h5_2n
          omega
        have h1 : (1 : ℝ) ≤ |(5 * (m_int : ℝ) - (D k : ℝ))| := by
          have hpos_na : 1 ≤ Int.natAbs (5 * m_int - (D k : ℤ)) := Int.natAbs_pos.mpr hnz_int
          have h1' : (1 : ℝ) ≤ ((Int.natAbs (5 * m_int - (D k : ℤ)) : ℤ) : ℝ) := by
            exact_mod_cast hpos_na
          simpa [Int.cast_abs, D] using h1'
        have hdiff_ge : (1 : ℝ) / (5 * (D k : ℝ)) ≤
            |(((i : ℕ) / M k : ℕ) - 1 : ℝ) / (D k : ℝ) - 1 / 5| := by
          rw [heq, abs_div, abs_of_pos (by dsimp [D]; positivity : (0 : ℝ) < 5 * (D k : ℝ))]
          exact div_le_div_of_nonneg_right h1 (by dsimp [D]; positivity)
        have hr_lt : r k ≤ 1 / (5 * (D k : ℝ)) := by
          dsimp [r, D]; rw [one_div_le_one_div (by positivity) (by positivity)]
          push_cast
          calc 5 * (2 : ℝ) ^ (k + 2) ≤ 8 * (2 : ℝ) ^ (k + 2) := by gcongr; norm_num
            _ = (2 : ℝ) ^ (k + 5) := by rw [pow_add, pow_add]; norm_num; ring
        linarith
    have hval5 : singleObsBallEstimate (r k) (fun p ↦ pts k p ())
        (fun p ↦ f (pts k p ()) 0 + ε k 0 p ()) (ceRealPt (1 / 5)) = 1 / 5 := by
      classical
      rw [singleObsBallEstimate_eq_filter_div (hr_pos k)]
      let flt := Finset.univ.filter fun p : κ k ↦ pts k p () ∈ Metric.ball (ceRealPt (1 / 5)) (r k)
      have hne : flt.Nonempty := ⟨⟨0, hN0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hp0 : pts k ⟨0, hN0⟩ () = ceRealPt (1 / 5) :=
            hpts_eq_zero_of_div k ⟨0, hN0⟩ (Nat.zero_div _)
          rw [hp0]; exact Metric.mem_ball_self (hr_pos k)⟩⟩
      have hsum : (∑ p ∈ flt, (f (pts k p ()) 0 + ε k 0 p ())) =
          (flt.card : ℝ) * (1 / 5 : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun p hp ↦ by
          have hp_eq := hball_fifth p (Finset.mem_filter.mp hp).2
          simp only [pts, hp_eq, ε, add_zero]; change ce4Obj (ceRealPt (1 / 5)) 0 = 1 / 5
          rw [ce4Obj_zero_at_fifth]; norm_num
      rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
    have hle0 := (Pi.lt_def.mp hlt).1 0
    dsimp only at hle0
    rw [hval5] at hle0
    by_cases hj0 : (j : ℕ) / M k = 0
    · have hpt_eq : pts k j () = ceRealPt (1 / 5) := hpts_eq_zero_of_div k j hj0
      rw [hpt_eq] at hlt; exact lt_irrefl _ hlt
    · have hj_ne5 : ptsFun k j ≠ ceRealPt (1 / 5) := fun heq ↦ by
        have hj_val_eq : ptsFun k j = ceRealPt (((((j : ℕ) / M k : ℕ) : ℝ) - 1) / (D k : ℝ)) :=
          hpts_eq_dyadic_of_div k j hj0
        rw [hj_val_eq] at heq
        have hfst := congrArg (fun p : MixedSpace 1 0 ↦ p.fst 0) heq
        simp only [ceRealPt_fst] at hfst
        have hD_cast : (D k : ℝ) = (2 : ℝ) ^ (k + 2) := by dsimp [D]; push_cast; rfl
        have : ((((j : ℕ) / M k - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (k + 2) = 1 / 5 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj0), Nat.cast_one, ← hD_cast]; exact hfst
        exact one_fifth_ne_dyadic (k + 2) ((j : ℕ) / M k - 1) this.symm
      have hj_val : ∀ i : κ k, ptsFun k i ∈ Metric.ball (ptsFun k j) (r k) →
          ptsFun k i ≠ ceRealPt (1 / 5) := fun i hi heq ↦ by
        rw [heq, Metric.mem_ball_comm] at hi
        exact hj_ne5 (hball_fifth j hi)
      have hdist_5 : ∀ i : κ k, ptsFun k i ∈ Metric.ball (ptsFun k j) (r k) →
          (1 / 5 : ℝ) < f (ptsFun k i) 0 := fun i hi ↦ by
        have hne5 : (ptsFun k i).fst 0 ≠ 1 / 5 := fun heq ↦
          hj_val i hi (by rw [← ceRealPt_eta (ptsFun k i), heq])
        rw [← ceRealPt_eta (ptsFun k i)]
        exact ce4Obj_one_fifth_lt hne5
      classical
      rw [singleObsBallEstimate_eq_filter_div (hr_pos k)] at hle0
      let fltj := Finset.univ.filter fun p : κ k ↦ pts k p () ∈ Metric.ball (pts k j ()) (r k)
      have hnej : fltj.Nonempty := ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Metric.mem_ball_self (hr_pos k)⟩⟩
      have hsum_gt : (fltj.card : ℝ) * (1 / 5 : ℝ) <
          ∑ p ∈ fltj, (f (pts k p ()) 0 + ε k 0 p ()) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_lt_sum_of_nonempty hnej fun p hp ↦ by
          simpa [ε] using hdist_5 p (Finset.mem_filter.mp hp).2
      have hlt_est : (1 / 5 : ℝ) < (∑ p ∈ fltj, (f (pts k p ()) 0 + ε k 0 p ())) /
          (fltj.card : ℝ) :=
        (lt_div_iff₀ (Nat.cast_pos.mpr hnej.card_pos)).mpr (by linarith)
      linarith
  have hactive_dyadic : ∀ k : ℕ, ∃ a : ℕ, ∃ σ ∈ (st () k).1,
      a < 2 ^ k ∧ σ = {p : MixedSpace 1 0 | p.fst 0 ∈ dyadicInterval k a} ∧
      ceRealPt (1 / 5) ∈ σ := by
    intro k; induction k with
    | zero =>
      refine ⟨0, S, by simp [st, mopbnbSoRunRegions_zero], zero_lt_one, by simp [S, dyadicInterval],
        ⟨by norm_num, by norm_num⟩⟩
    | succ k ih =>
      rcases ih with ⟨a, σ, hσ_mem, ha_lt, hσ_eq, hfifth_mem⟩
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      let L : ℝ := (a : ℝ) / (2 : ℝ) ^ k
      let R : ℝ := ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
      have himg_eq : (fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ = dyadicInterval k a := by
        ext u; simp only [Set.mem_image]
        refine ⟨fun ⟨p, hp, hpu⟩ ↦ ?_, fun hu ↦ ⟨ceRealPt u, ?_, ceRealPt_fst u⟩⟩
        · rw [← hpu]; rw [hσ_eq] at hp; exact hp
        · rw [hσ_eq]; simpa [ceRealPt_fst] using hu
      have h_inf_sup := himg_eq ▸ dyadicInterval_inf_sup ha_lt
      have hdiam_pos : 0 < Metric.diam σ := by
        have hLR : L < R := div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self a) h2k_pos
        have hmem_open : ∀ u, L < u → u < R → ceRealPt u ∈ σ := fun u huL huR ↦ by
          rw [hσ_eq]; simp only [Set.mem_ofPred_eq, ceRealPt_fst]
          by_cases hk0 : k = 0
          · subst hk0; have ha0 : a = 0 := by simpa using ha_lt
            subst ha0; simp only [L, R, Nat.cast_zero, pow_zero, div_one, zero_add,
              Nat.cast_one] at huL huR
            simp only [dyadicInterval, ↓reduceIte, Set.mem_Icc]; exact ⟨huL.le, huR.le⟩
          · by_cases ha0 : a = 0
            · subst ha0
              simp only [L, R, Nat.cast_zero, zero_div, zero_add, Nat.cast_one] at huL huR
              simp only [dyadicInterval, hk0, ↓reduceIte, Set.mem_Icc]
              exact ⟨huL.le, huR.le⟩
            · simp only [dyadicInterval, hk0, ha0, ↓reduceIte, Set.mem_Ioc]
              exact ⟨huL, huR.le⟩
        have hbd : Bornology.IsBounded σ :=
          (ce_isCompact_mixed10_Icc 0 1).isBounded.subset fun p hp ↦
            mem_dyadicInterval_Icc_unit ha_lt (by rw [hσ_eq] at hp; exact hp)
        have hdist_pos :
            0 < dist (ceRealPt (L + (R - L) / 4)) (ceRealPt (L + 3 * (R - L) / 4)) := by
          rw [ce_dist_mixed10, ceRealPt_fst, ceRealPt_fst, abs_pos]; linarith
        exact hdist_pos.trans_le (Metric.dist_le_diam_of_mem hbd
          (hmem_open _ (by linarith) (by linarith)) (hmem_open _ (by linarith) (by linarith)))
      have hmid_eq : (sInf ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ) +
          sSup ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ)) / 2 =
          ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
        rw [h_inf_sup.1, h_inf_sup.2]; push_cast; rw [pow_succ]; ring
      have h_fifth_ne_mid : (1 : ℝ) / 5 ≠ ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) :=
        one_fifth_ne_dyadic (k + 1) (2 * a + 1)
      have hbr_step : ∀ τ ∈ branch σ, τ ∈ (st () (k + 1)).1 := fun τ hτ ↦ by
        simp only [st, mopbnbSoRunRegions_succ, mem_mopbnbSoStepRegions_fst_iff]
        refine ⟨σ, List.mem_append_left _ hσ_mem,
          ⟨ceRealPt (1 / 5), hfifth_nondom k, hfifth_mem⟩, ?_⟩
        rw [branchOrKeep_of_branchable branch hdiam_pos]; exact hτ
      rcases lt_or_gt_of_ne h_fifth_ne_mid with hlt_m | hgt_m
      · let τ := {p ∈ σ | p.fst 0 ≤ (sInf ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ) +
            sSup ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ)) / 2}
        refine ⟨2 * a, τ, hbr_step τ (List.mem_cons_self), by omega, ?_, ⟨hfifth_mem, ?_⟩⟩
        · rw [← dyadicInterval_le_mid ha_lt]; ext p
          have hmemσ : p ∈ σ ↔ p.fst 0 ∈ dyadicInterval k a := by rw [hσ_eq]; rfl
          change (p ∈ σ ∧ p.fst 0 ≤ (sInf ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ) +
              sSup ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ)) / 2) ↔
            (p.fst 0 ∈ dyadicInterval k a ∧ p.fst 0 ≤ ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))
          rw [hmemσ, hmid_eq]
        · rw [hmid_eq]; exact hlt_m.le
      · let τ := {p ∈ σ | (sInf ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ) +
            sSup ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ)) / 2 < p.fst 0}
        refine ⟨2 * a + 1, τ, hbr_step τ (List.mem_cons.mpr (Or.inr List.mem_cons_self)),
          by omega, ?_, ⟨hfifth_mem, ?_⟩⟩
        · rw [← dyadicInterval_gt_mid ha_lt]; ext p
          have hmemσ : p ∈ σ ↔ p.fst 0 ∈ dyadicInterval k a := by rw [hσ_eq]; rfl
          change (p ∈ σ ∧ (sInf ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ) +
              sSup ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ)) / 2 < p.fst 0) ↔
            (p.fst 0 ∈ dyadicInterval k a ∧ ((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) < p.fst 0)
          rw [hmemσ, hmid_eq]
        · rw [hmid_eq]; exact hgt_m
  refine ⟨⟨by norm_num, by norm_num⟩, ce_isCompact_mixed10_Icc 0 1,
    by rw [hS_meas]; exact zero_lt_one, hf_slices, hq_zero, hpart_init, hpart_branch,
    fun _ _ _ ↦ by simp, hbranch_diam,
    fun _ _ hnb ↦ le_antisymm (not_lt.mp hnb) Metric.diam_nonneg,
    hnoise, hsched_pt, hsched_unif, ?_⟩
  have hev_all : ∀ k : ℕ, ∃ σ ∈ (st () k).1,
      (σ ∩ Multiobjective.paretoSet S f).Nonempty ∧ ¬ σ ⊆ highQualitySet 1 0 S f (1 / 2) := by
    intro k
    obtain ⟨a, σ, hσ_mem, ha_lt, hσ_eq, hfifth_mem⟩ := hactive_dyadic k
    refine ⟨σ, hσ_mem, ⟨ceRealPt (1 / 5), hfifth_mem, hfifth_pareto⟩, fun hsub ↦ ?_⟩
    let u_bad : ℝ := 1 / 5 + 1 / (10 * (2 : ℝ) ^ k)
    have hupper_le : 1 / 5 ≤ (((a + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k := by
      have hmem' := hfifth_mem; rw [hσ_eq] at hmem'
      by_cases hk0 : k = 0
      · subst hk0; have ha0 : a = 0 := by simpa using ha_lt
        subst ha0; norm_num
      · by_cases ha0 : a = 0
        · subst ha0
          simp only [dyadicInterval, hk0, ↓reduceIte, Set.mem_ofPred_eq, ceRealPt_fst,
            Set.mem_Icc] at hmem'
          exact hmem'.2.trans (by simp)
        · simp only [dyadicInterval, hk0, ha0, ↓reduceIte, Set.mem_ofPred_eq, ceRealPt_fst,
            Set.mem_Ioc] at hmem'
          exact hmem'.2
    have hgap_ge : (1 : ℝ) / (5 * (2 : ℝ) ^ k) ≤ (((a + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k - 1 / 5 := by
      have hnz : 5 * (a + 1 : ℤ) - (2 : ℤ) ^ k ≠ 0 := by
        intro hz
        have h5_2 : (5 : ℤ) ∣ (2 : ℤ) ^ k := ⟨a + 1, by linarith⟩
        have h5_2n : 5 ∣ 2 ^ k := by
          have := Int.natAbs_dvd_natAbs.mpr h5_2
          simpa using this
        have h5p : Nat.Prime 5 := by decide
        have := h5p.dvd_of_dvd_pow h5_2n; omega
      have hpos_int : (0 : ℤ) < 5 * (a + 1 : ℤ) - (2 : ℤ) ^ k := by
        have h5le : ((2 : ℝ) ^ k) ≤ 5 * ((a + 1 : ℕ) : ℝ) := by
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hm : (1 / 5 : ℝ) * (2 : ℝ) ^ k ≤ ((a + 1 : ℕ) : ℝ) :=
            (le_div_iff₀ h2k_pos).mp hupper_le
          linarith
        have h5le' : (2 : ℤ) ^ k ≤ 5 * ((a + 1 : ℕ) : ℤ) := by exact_mod_cast h5le
        omega
      have h1 : (1 : ℝ) ≤ 5 * ((a + 1 : ℕ) : ℝ) - (2 : ℝ) ^ k := by exact_mod_cast hpos_int
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc (1 : ℝ) / (5 * (2 : ℝ) ^ k)
          ≤ (5 * ((a + 1 : ℕ) : ℝ) - (2 : ℝ) ^ k) / (5 * (2 : ℝ) ^ k) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - 1 / 5 := by field_simp [h2k_pos.ne']
    have hu_mem : ceRealPt u_bad ∈ σ := by
      have h15_u : 1 / 5 < u_bad := by
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        dsimp [u_bad]; linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < 10 * (2 : ℝ) ^ k)]
      have hu_lt_R : u_bad < ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hlt_10 : 1 / (10 * (2 : ℝ) ^ k) < 1 / (5 * (2 : ℝ) ^ k) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        dsimp [u_bad]; linarith
      rw [hσ_eq]; simp only [Set.mem_ofPred_eq, ceRealPt_fst]
      by_cases hk0 : k = 0
      · simp [dyadicInterval, hk0, u_bad]; constructor <;> norm_num
      · by_cases ha0 : a = 0
        · subst ha0; simp only [dyadicInterval, hk0, ↓reduceIte, Set.mem_Icc]
          exact ⟨by linarith, by simpa using hu_lt_R.le⟩
        · simp only [dyadicInterval, hk0, ha0, ↓reduceIte, Set.mem_Ioc]
          have hmem' := hfifth_mem
          rw [hσ_eq] at hmem'
          simp only [dyadicInterval, hk0, ha0, ↓reduceIte, Set.mem_ofPred_eq, ceRealPt_fst,
            Set.mem_Ioc] at hmem'
          exact ⟨hmem'.1.trans h15_u, hu_lt_R.le⟩
    have hu_hq := hsub hu_mem
    rw [hhq_eq, hpareto_eq] at hu_hq
    have hu_lt_half : u_bad < 1 / 2 := by
      have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow
      have hlt_10 : 1 / (10 * (2 : ℝ) ^ k) ≤ 1 / 10 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      dsimp [u_bad]; linarith
    rcases hu_hq with hu15 | huhalf
    · have hlt_u : (1 / 5 : ℝ) < u_bad := by
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        dsimp [u_bad]; linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < 10 * (2 : ℝ) ^ k)]
      have heq_u := congrArg (fun p : MixedSpace 1 0 ↦ p.fst 0) hu15
      simp only [ceRealPt_fst] at heq_u
      linarith
    · exact not_le_of_gt hu_lt_half huhalf.1
  let E : Set Ω := {ω | ∀ k : ℕ, ∃ σ ∈ (st ω k).1,
    (σ ∩ Multiobjective.paretoSet S f).Nonempty ∧ ¬ σ ⊆ highQualitySet 1 0 S f (1 / 2)}
  have hE_eq : E = Set.univ := Set.eq_univ_of_forall fun () ↦ hev_all
  change P E = 1
  rw [hE_eq, measure_univ]

end Papers.arxiv_2506_04554
