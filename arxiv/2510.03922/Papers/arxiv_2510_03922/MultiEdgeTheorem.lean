module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03922.CriticalSurface


/-!
# Characterization of the Critical Surface via the Characteristic Polynomial

This module formalizes Lemma `cor:rhocrit`, Theorem `thm:multi-edges`, and the explicit
$m = 2, l = 1, k = 2$ critical-curve calculation of Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Sections 1 and 2.1).

## Main declarations

- `Papers.arxiv_2510_03922.theta_pos_of_gt_inv_d_pow`: supercriticality when a single length
  class exceeds $(1/d)^{k_j}$.
- `Papers.arxiv_2510_03922.criticalSurface_subset_rhoQ_eq_inv_d`: Lemma `cor:rhocrit`,
  showing $\mathcal{S}_c \subseteq \{\mathbf{p} \in \prod_j [0, 1/d^{k_j}] :
  \rho_Q(\mathbf{p}) = 1/d\}$.
- `Papers.arxiv_2510_03922.criticalSurface_subset_charpoly_zero`: Theorem `thm:multi-edges`,
  showing $\mathcal{S}_c \subseteq \{\mathbf{p} \in \prod_j [0, 1/d^{k_j}] : P_Q(1/d) = 0\}$
  whenever $\gcd(k_1, \dots, k_m) = 1$.
- `Papers.arxiv_2510_03922.charpoly_twoEdge_one_two_eval_inv_d` and
  `Papers.arxiv_2510_03922.p_eq_rational_on_criticalSurface_one_two`: exact characteristic
  polynomial evaluation and explicit rational formula `\eqref{eq:pcexplicit}` for $p_c(q)$ in
  the $m = 2, l = 1, k = 2$ example.

## Source correspondence

- `multirange251208.tex`, Section 1 (lines 132–176, Theorem
  `thm:multi-edges` and equation `\eqref{eq:pcexplicit}`) and Section 2.1 (lines 485–532,
  Lemma `cor:rhocrit` and proof of Theorem `thm:multi-edges`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

/-! ### 1. Cylinder edge probabilities and single-length supercriticality -/

section MultiEdgeCharacterization

private theorem indepFun_measureReal_inter_preimage' {Ω α β : Type*}
    {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure Ω} {f : Ω → α} {g : Ω → β} (hind : IndepFun f g μ)
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (f ⁻¹' A ∩ g ⁻¹' B) = μ.real (f ⁻¹' A) * μ.real (g ⁻¹' B) := by
  simp only [Measure.real,
    (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind) A B hA hB,
    ENNReal.toReal_mul]

/-- Under the product Bernoulli measure `percMeasure d k p`, the probability that all edges in
a finite set `S` are simultaneously open is $\prod_{e \in S} p_{\mathrm{type}(e)}$. -/
theorem prob_finset_all_true {m d : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    (S : Finset (LongRangeEdge d k)) :
    (percMeasure d k p).real { ω : LongRangeEdge d k → Bool | ∀ e ∈ S, ω e = true } =
      ∏ e ∈ S, (p e.typeIdx : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have huniv : { ω : LongRangeEdge d k → Bool | ∀ e ∈ (∅ : Finset _), ω e = true } =
        Set.univ := by
      ext ω; simp
    rw [huniv, probReal_univ, Finset.prod_empty]
  | @insert e₀ S' he₀ ih =>
    let T₀ : Set (LongRangeEdge d k) := {e₀}
    let T₁ : Set (LongRangeEdge d k) := (S' : Set (LongRangeEdge d k))
    have hdisj : Disjoint T₀ T₁ := Set.disjoint_singleton_left.mpr he₀
    have hind : IndepFun (T₀.domRestrict : (LongRangeEdge d k → Bool) → T₀ → Bool)
        (T₁.domRestrict : (LongRangeEdge d k → Bool) → T₁ → Bool) (percMeasure d k p) :=
      ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure (edgeProbVec d k p) hdisj
    let idx₀ : T₀ := ⟨e₀, rfl⟩
    let A₀ : Set (T₀ → Bool) := { η | η idx₀ = true }
    let B₀ : Set (T₁ → Bool) := { η | ∀ e : T₁, η e = true }
    have hA₀_meas : MeasurableSet A₀ :=
      @measurable_pi_apply T₀ (fun _ ↦ Bool) _ idx₀ {true} (measurableSet_singleton true)
    have hB₀_meas : MeasurableSet B₀ := by
      have heq : B₀ = ⋂ e : T₁, (fun η : T₁ → Bool ↦ η e) ⁻¹' {true} := by
        ext η; simp [B₀]
      rw [heq]
      exact MeasurableSet.iInter fun e ↦
        @measurable_pi_apply T₁ (fun _ ↦ Bool) _ e {true} (measurableSet_singleton true)
    have hinter_eq : { ω : LongRangeEdge d k → Bool | ∀ e ∈ insert e₀ S', ω e = true } =
        (T₀.domRestrict ⁻¹' A₀) ∩ (T₁.domRestrict ⁻¹' B₀) := by
      ext ω
      simp [A₀, B₀, T₁, idx₀, Finset.mem_insert]
    have hpreA : (T₀.domRestrict ⁻¹' A₀) = { ω : LongRangeEdge d k → Bool | ω e₀ = true } := rfl
    have hpreB : (T₁.domRestrict ⁻¹' B₀) =
        { ω : LongRangeEdge d k → Bool | ∀ e ∈ S', ω e = true } := by
      ext ω; simp [B₀, T₁]
    have hA_prob : (percMeasure d k p).real { ω : LongRangeEdge d k → Bool | ω e₀ = true } =
        (p e₀.typeIdx : ℝ) := by
      have hcompl : { ω : LongRangeEdge d k → Bool | ω e₀ = true } =
          { ω : LongRangeEdge d k → Bool | ω e₀ = false }ᶜ := by
        ext ω; cases ω e₀ <;> simp
      have hfalse_meas : MeasurableSet { ω : LongRangeEdge d k → Bool | ω e₀ = false } :=
        @measurable_pi_apply (LongRangeEdge d k) (fun _ ↦ Bool) _ e₀ {false}
          (measurableSet_singleton false)
      have hfalse_prob :
          (percMeasure d k p).real { ω : LongRangeEdge d k → Bool | ω e₀ = false } =
            1 - (p e₀.typeIdx : ℝ) := by
        rw [percMeasure_def, ProbabilityTheory.bernoulliProdMeasure_real_eval_false]
        rfl
      have hsum : (percMeasure d k p).real { ω : LongRangeEdge d k → Bool | ω e₀ = true } +
          (percMeasure d k p).real { ω : LongRangeEdge d k → Bool | ω e₀ = false } = 1 := by
        rw [hcompl, ← measureReal_union disjoint_compl_left hfalse_meas
          (measure_ne_top _ _) (measure_ne_top _ _), compl_union_self, probReal_univ]
      linarith
    rw [hinter_eq, indepFun_measureReal_inter_preimage' hind hA₀_meas hB₀_meas,
      hpreA, hpreB, hA_prob, ih, Finset.prod_insert he₀]

/-- Along the fixed leftmost ray, chaining $r$ consecutive edges of length $k_j$ gives
$u_{r k_j}(\mathbf{p}) \ge p_j^r$. -/
theorem rayReachProb_mul_ge_pow (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (hk : StrictMono k) (p : Fin m → unitInterval) (j : Fin m) (r : ℕ) :
    (p j : ℝ) ^ r ≤ rayReachProb d hd k p (r * k j) := by
  let edgeAt : ℕ → LongRangeEdge d k := fun s ↦
    LongRangeEdge.mk' (rayVertex d hd (s * k j)) (rayVertex d hd ((s + 1) * k j)) j
      ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.mul_le_mul_right (k j) (Nat.le_succ s)))
      (by simp only [rayVertex_length, Nat.succ_mul])
  by_cases hkj0 : k j = 0
  · simp only [hkj0, Nat.mul_zero, rayReachProb_zero]
    exact pow_le_one₀ (p j).2.1 (p j).2.2
  · have hkj_pos : 0 < k j := Nat.pos_of_ne_zero hkj0
    have hedge_inj : Function.Injective edgeAt := by
      intro s₁ s₂ h
      have hlen := congrArg (fun e : LongRangeEdge d k ↦ e.1.1.length) h
      simp only [edgeAt, LongRangeEdge.mk'_fst, rayVertex_length] at hlen
      exact Nat.mul_right_cancel hkj_pos hlen
    let S : Finset (LongRangeEdge d k) := (Finset.range r).image edgeAt
    have hsub : { ω : LongRangeEdge d k → Bool | ∀ e ∈ S, ω e = true } ⊆
        rayTailEvent d hd k (r * k j) := by
      intro ω hω
      refine ⟨r * k j, le_rfl, ?_⟩
      induction r with
      | zero =>
        simp only [Nat.zero_mul, rayVertex_zero]
        exact OpenPath.refl k ω (rootVertex d)
      | succ s ih =>
        have ih' := ih fun e he ↦ hω e (by
          simp only [S, Finset.mem_image, Finset.mem_range] at he ⊢
          rcases he with ⟨t, ht, rfl⟩
          exact ⟨t, Nat.lt_succ_of_lt ht, rfl⟩)
        have hs_open :
            OpenAdj k ω (rayVertex d hd (s * k j)) (rayVertex d hd ((s + 1) * k j)) := by
          refine ⟨(edgeAt s).2, ?_⟩
          exact hω (edgeAt s)
            (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_self s), rfl⟩)
        exact ih'.trans (OpenPath.single hs_open)
    have hprob_S : (percMeasure d k p).real { ω | ∀ e ∈ S, ω e = true } = (p j : ℝ) ^ r := by
      rw [prob_finset_all_true, Finset.prod_image (fun a _ b _ hab ↦ hedge_inj hab)]
      have htype : ∀ s ∈ Finset.range r, (p (edgeAt s).typeIdx : ℝ) = (p j : ℝ) := by
        intro s _
        simp only [edgeAt]
        rw [LongRangeEdge.typeIdx_mk' hk]
      rw [Finset.prod_congr rfl htype, Finset.prod_const, Finset.card_range]
    calc (p j : ℝ) ^ r
        = (percMeasure d k p).real { ω | ∀ e ∈ S, ω e = true } := hprob_S.symm
      _ ≤ rayReachProb d hd k p (r * k j) := measureReal_mono hsub (measure_ne_top _ _)

/-- Lower bound $\rho_Q(\mathbf{p}) \ge p_j^{1/k_j}$ for every length class $j$. -/
theorem rhoQ_ge_rpow_of_pos (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) (j : Fin m) :
    (p j : ℝ) ^ ((k j : ℝ)⁻¹) ≤ rhoQ k p (km := km) := by
  have hkm : 0 < km := lt_of_lt_of_le (hk_pos j) (hk_le j)
  have hlim := tendsto_rayReachProb_rpow d hd k hk hk_pos hk_le p hkm
  have hsub_tendsto : Tendsto (fun r : ℕ ↦ (rayReachProb d hd k p ((r + 1) * k j)) ^
      ((((r + 1) * k j : ℕ) : ℝ)⁻¹)) atTop (𝓝 (rhoQ k p (km := km))) := by
    refine hlim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun r hr ↦ ?_⟩)
    calc N ≤ r + 1 := Nat.le_succ_of_le hr
      _ = (r + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (r + 1) * k j := Nat.mul_le_mul_left (r + 1) (hk_pos j)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hsub_tendsto (Eventually.of_forall fun r ↦ ?_)
  have hr_pos : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  have hkj_pos : (0 : ℝ) < (k j : ℕ) := Nat.cast_pos.mpr (hk_pos j)
  have hexp : ((r + 1 : ℕ) : ℝ) * (((r + 1) * k j : ℕ) : ℝ)⁻¹ = ((k j : ℝ)⁻¹) := by
    rw [Nat.cast_mul, _root_.mul_inv_rev, mul_comm (((k j : ℕ) : ℝ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hr_pos.ne', one_mul]
  calc (p j : ℝ) ^ ((k j : ℝ)⁻¹)
      = ((p j : ℝ) ^ (r + 1 : ℕ)) ^ ((((r + 1) * k j : ℕ) : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast (p j : ℝ) (r + 1), ← Real.rpow_mul (p j).2.1, hexp]
    _ ≤ (rayReachProb d hd k p ((r + 1) * k j)) ^ ((((r + 1) * k j : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (p j).2.1 _)
            (rayReachProb_mul_ge_pow d hd k hk p j (r + 1)) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- If $p_j > (1/d)^{k_j}$ for some length class $j$, then $\theta(\mathbf{p}) > 0$. -/
theorem theta_pos_of_gt_inv_d_pow (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (p : Fin m → unitInterval) (j : Fin m) (hpj : ((d : ℝ)⁻¹) ^ k j < (p j : ℝ)) :
    0 < theta d k p := by
  have hkm : 0 < km := lt_of_lt_of_le (hk_pos j) (hk_le j)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hkj_pos : (0 : ℝ) < (k j : ℕ) := Nat.cast_pos.mpr (hk_pos j)
  have hlt_rho : (d : ℝ)⁻¹ < rhoQ k p (km := km) := by
    calc (d : ℝ)⁻¹
        = (((d : ℝ)⁻¹) ^ (k j : ℕ)) ^ ((k j : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast ((d : ℝ)⁻¹) (k j),
              ← Real.rpow_mul (inv_nonneg.mpr hd_pos.le),
              mul_inv_cancel₀ hkj_pos.ne', Real.rpow_one]
      _ < (p j : ℝ) ^ ((k j : ℝ)⁻¹) :=
            Real.rpow_lt_rpow (pow_nonneg (inv_nonneg.mpr hd_pos.le) _) hpj
              (inv_pos.mpr hkj_pos)
      _ ≤ rhoQ k p (km := km) := rhoQ_ge_rpow_of_pos d hd k hk hk_pos hk_le p j
  exact theta_pos_of_inv_d_lt_rhoQ d hd k hk hk_pos hk_le p hkm hlt_rho

/-! ### 2. Lemma `cor:rhocrit` and Theorem `thm:multi-edges` -/

/-- **Lemma `cor:rhocrit` of `arXiv:2510.03922`**:
The critical surface $\mathcal{S}_c$ is contained in
$\{\mathbf{p} \in \prod_{j=1}^m [0, 1/d^{k_j}] : \rho_Q(\mathbf{p}) = 1/d\}$. -/
theorem criticalSurface_subset_rhoQ_eq_inv_d (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    {p : Fin m → unitInterval} (hp : p ∈ criticalSurface d k) :
    (∀ j : Fin m, (p j : ℝ) ≤ ((d : ℝ)⁻¹) ^ k j) ∧ rhoQ k p (km := km) = (d : ℝ)⁻¹ := by
  have hkm : 0 < km := lt_of_lt_of_le (hk_pos ⟨0, by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    have hp_eq : p = 0 := funext fun i ↦ Fin.elim0 i
    have hnot_clos : p ∉ closure { q : Fin 0 → unitInterval | 0 < theta d k q } := by
      intro hmem
      rw [mem_closure_iff] at hmem
      obtain ⟨q, _, hq_pos⟩ := hmem Set.univ isOpen_univ trivial
      have hq0 : q = 0 := funext fun i ↦ Fin.elim0 i
      change 0 < theta d k q at hq_pos
      rw [hq0, theta_zero] at hq_pos
      exact lt_irrefl 0 hq_pos
    exact hnot_clos hp.1⟩) (hk_le _)
  have hcont : Continuous (fun q : Fin m → unitInterval ↦ rhoQ k q (km := km)) :=
    continuous_rhoQ k hkm
  have hnot_gt : ¬ ((d : ℝ)⁻¹ < rhoQ k p (km := km)) := by
    intro hgt
    let U : Set (Fin m → unitInterval) := { q | (d : ℝ)⁻¹ < rhoQ k q (km := km) }
    have hU_open : IsOpen U := isOpen_lt continuous_const hcont
    have hU_inter : U ∩ { q : Fin m → unitInterval | theta d k q = 0 } = ∅ := by
      ext q
      simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hqU hq0
      have hpos := theta_pos_of_inv_d_lt_rhoQ d hd k hk hk_pos hk_le q hkm hqU
      linarith
    have hnot_clos : p ∉ closure { q : Fin m → unitInterval | theta d k q = 0 } := by
      rw [mem_closure_iff]
      push Not
      exact ⟨U, hU_open, hgt, hU_inter⟩
    exact hnot_clos hp.2
  have hnot_lt : ¬ (rhoQ k p (km := km) < (d : ℝ)⁻¹) := by
    intro hlt
    let U : Set (Fin m → unitInterval) := { q | rhoQ k q (km := km) < (d : ℝ)⁻¹ }
    have hU_open : IsOpen U := isOpen_lt hcont continuous_const
    have hU_inter : U ∩ { q : Fin m → unitInterval | 0 < theta d k q } = ∅ := by
      ext q
      simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hqU hqpos
      have hzero := theta_eq_zero_of_rhoQ_lt_inv_d d hd k hk hk_pos hk_le q hkm hqU
      linarith
    have hnot_clos : p ∉ closure { q : Fin m → unitInterval | 0 < theta d k q } := by
      rw [mem_closure_iff]
      push Not
      exact ⟨U, hU_open, hlt, hU_inter⟩
    exact hnot_clos hp.1
  have hrho_eq : rhoQ k p (km := km) = (d : ℝ)⁻¹ :=
    le_antisymm (not_lt.mp hnot_gt) (not_lt.mp hnot_lt)
  refine ⟨fun j ↦ ?_, hrho_eq⟩
  by_contra hgt_j
  push Not at hgt_j
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hkj_pos : (0 : ℝ) < (k j : ℕ) := Nat.cast_pos.mpr (hk_pos j)
  have hgt_rho : (d : ℝ)⁻¹ < rhoQ k p (km := km) := by
    calc (d : ℝ)⁻¹
        = (((d : ℝ)⁻¹) ^ (k j : ℕ)) ^ ((k j : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast ((d : ℝ)⁻¹) (k j),
              ← Real.rpow_mul (inv_nonneg.mpr hd_pos.le),
              mul_inv_cancel₀ hkj_pos.ne', Real.rpow_one]
      _ < (p j : ℝ) ^ ((k j : ℝ)⁻¹) :=
            Real.rpow_lt_rpow (pow_nonneg (inv_nonneg.mpr hd_pos.le) _) hgt_j
              (inv_pos.mpr hkj_pos)
      _ ≤ rhoQ k p (km := km) := rhoQ_ge_rpow_of_pos d hd k hk hk_pos hk_le p j
  exact hnot_gt hgt_rho

/-- **Theorem `thm:multi-edges` of `arXiv:2510.03922`**:
Suppose $\gcd\{k_1, \dots, k_m\} = 1$. Then
$\mathcal{S}_c \subseteq \{\mathbf{p} \in [0, 1/d^{k_1}] \times \dots \times [0, 1/d^{k_m}] :
P_Q(1/d) = 0\}$, where $P_Q$ is the characteristic polynomial of $Q(\mathbf{p})$. -/
theorem criticalSurface_subset_charpoly_zero (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    {km : ℕ} (hk : StrictMono k) (hk_pos : ∀ j, 0 < k j) (hk_le : ∀ j, k j ≤ km)
    (hgcd : Nat.setGcd (Set.range k) = 1)
    {p : Fin m → unitInterval} (hp : p ∈ criticalSurface d k) :
    (∀ j : Fin m, (p j : ℝ) ≤ ((d : ℝ)⁻¹) ^ k j) ∧
      (transMatrix k p (km := km)).charpoly.IsRoot ((d : ℝ)⁻¹) := by
  obtain ⟨hbound, hrho_eq⟩ :=
    criticalSurface_subset_rhoQ_eq_inv_d d hd k hk hk_pos hk_le hp
  have hkm : 0 < km := by
    by_cases hkm0 : km = 0
    · subst hkm0
      have hemp : Set.range k = ∅ := by
        ext x
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro j
        have := hk_pos j
        have := hk_le j
        omega
      rw [hemp, Nat.setGcd] at hgcd
      simp at hgcd
    · exact Nat.pos_of_ne_zero hkm0
  refine ⟨hbound, ?_⟩
  rw [← hrho_eq]
  exact rhoQ_isRoot_charpoly k p hkm

/-! ### 3. Worked example: $m = 2, l = 1, k = 2$ (`\eqref{eq:pcexplicit}`) -/

section TwoEdgeOneTwoExample

/-- Exact evaluation of the characteristic polynomial $P_Q(1/d)$ for $m = 2, l = 1, k = 2$:
$$\det\left(\frac{1}{d} I - Q(p, q)\right) =
\left(q^2 - \frac{q}{d} - \frac{q}{d^2} + \frac{1}{d^3}\right) -
p\left(q^2 - \frac{q}{d} - \frac{q}{d^2} + \frac{1}{d^2}\right).$$ -/
theorem charpoly_twoEdge_one_two_eval_inv_d (d : ℕ) (p q : unitInterval) :
    (transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2)).charpoly.eval ((d : ℝ)⁻¹) =
      ((q : ℝ) ^ 2 - (q : ℝ) / d - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 3) -
        (p : ℝ) * ((q : ℝ) ^ 2 - (q : ℝ) / d - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2) := by
  rw [Matrix.charpoly]
  change Polynomial.evalRingHom ((d : ℝ)⁻¹)
      (transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2)).charmatrix.det = _
  rw [RingHom.map_det]
  let s01 : NonzeroState 2 := ⟨![false, true], fun h ↦ by
    have := congrFun h 1; simp at this⟩
  let s10 : NonzeroState 2 := ⟨![true, false], fun h ↦ by
    have := congrFun h 0; simp at this⟩
  let s11 : NonzeroState 2 := ⟨![true, true], fun h ↦ by
    have := congrFun h 0; simp at this⟩
  let e : Fin 3 ≃ NonzeroState 2 :=
    { toFun := ![s01, s10, s11]
      invFun := fun x ↦
        if x.1 0 then (if x.1 1 then 2 else 1) else 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩
        apply Subtype.ext
        by_cases hv0 : v 0 = true <;> by_cases hv1 : v 1 = true
        · ext idx; fin_cases idx <;> simp [s01, s10, s11, hv0, hv1]
        · ext idx; fin_cases idx <;> simp [s01, s10, s11, hv0, hv1]
        · ext idx; fin_cases idx <;> simp [s01, s10, s11, hv0, hv1]
        · exact absurd (_root_.funext fun i ↦ by fin_cases i <;> simp [hv0, hv1]) hv }
  rw [← Matrix.det_reindex_self e.symm]
  rw [Matrix.det_fin_three]
  have hlen : twoEdgeLengths 1 2 = ![1, 2] := rfl
  have hprob : twoEdgeProb p q = ![p, q] := rfl
  have hQ01_01 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s01 s01 = 0 := by
    rw [transMatrix_def, fullTransMatrix_def, shiftBoolVec_def]
    simp [s01, _root_.funext_iff, Fin.forall_fin_two]
  have hQ01_10 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s01 s10 =
      1 - (p : ℝ) := by
    rw [transMatrix_def, fullTransMatrix_def, shiftBoolVec_def, surviveProb_def, hlen, hprob]
    simp [s01, s10, Fin.prod_univ_two, _root_.funext_iff, Fin.forall_fin_two]
  have hQ01_11 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s01 s11 =
      (p : ℝ) := by
    rw [transMatrix_def, fullTransMatrix_def, surviveProb_def, hlen, hprob]
    simp [shiftBoolVec_def, s01, s11, Fin.prod_univ_two, _root_.funext_iff, Fin.forall_fin_two]
  have hQ10_01 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s10 s01 =
      (q : ℝ) := by
    rw [transMatrix_def, fullTransMatrix_def, surviveProb_def, hlen, hprob]
    simp [shiftBoolVec_def, s10, s01, Fin.prod_univ_two, _root_.funext_iff, Fin.forall_fin_two]
  have hQ10_10 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s10 s10 = 0 := by
    rw [transMatrix_def, fullTransMatrix_def, shiftBoolVec_def]
    simp [s10, _root_.funext_iff, Fin.forall_fin_two]
  have hQ10_11 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s10 s11 = 0 := by
    rw [transMatrix_def, fullTransMatrix_def, shiftBoolVec_def]
    simp [s10, s11, _root_.funext_iff, Fin.forall_fin_two]
  have hQ11_01 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s11 s01 = 0 := by
    rw [transMatrix_def, fullTransMatrix_def, shiftBoolVec_def]
    simp [s11, s01, _root_.funext_iff, Fin.forall_fin_two]
  have hQ11_10 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s11 s10 =
      (1 - (p : ℝ)) * (1 - (q : ℝ)) := by
    rw [transMatrix_def, fullTransMatrix_def, shiftBoolVec_def, surviveProb_def, hlen, hprob]
    simp [s11, s10, Fin.prod_univ_two, _root_.funext_iff, Fin.forall_fin_two]
  have hQ11_11 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s11 s11 =
      1 - (1 - (p : ℝ)) * (1 - (q : ℝ)) := by
    rw [transMatrix_def, fullTransMatrix_def, surviveProb_def, hlen, hprob]
    simp [shiftBoolVec_def, s11, Fin.prod_univ_two, _root_.funext_iff, Fin.forall_fin_two]
  have hs01_10 : s01 ≠ s10 := fun h ↦ by
    have := congrArg (fun s : NonzeroState 2 ↦ s.1 0) h; simp [s01, s10] at this
  have hs10_01 : s10 ≠ s01 := hs01_10.symm
  have hs01_11 : s01 ≠ s11 := fun h ↦ by
    have := congrArg (fun s : NonzeroState 2 ↦ s.1 0) h; simp [s01, s11] at this
  have hs11_01 : s11 ≠ s01 := hs01_11.symm
  have hs10_11 : s10 ≠ s11 := fun h ↦ by
    have := congrArg (fun s : NonzeroState 2 ↦ s.1 1) h; simp [s10, s11] at this
  have hs11_10 : s11 ≠ s10 := hs10_11.symm
  have he0 : e 0 = s01 := rfl
  have he1 : e 1 = s10 := rfl
  have he2 : e 2 = s11 := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero, Matrix.diagonal_apply, hs01_10, hs10_01, hs01_11, hs11_01, hs10_11,
    hs11_10, he0, he1, he2, hQ01_01, hQ01_10, hQ01_11, hQ10_01, hQ10_10, hQ10_11, hQ11_01,
    hQ11_10, hQ11_11, ↓reduceIte]
  ring

/-- **Equation `\eqref{eq:pcexplicit}` of `arXiv:2510.03922`**:
Along the critical curve for $m = 2, l = 1, k = 2$, any point
`twoEdgeProb p q ∈ criticalSurface d (twoEdgeLengths 1 2)` satisfies
$$p = \frac{q^2 - \frac{q}{d} - \frac{q}{d^2} + \frac{1}{d^3}}{q^2 - \frac{q}{d} -
\frac{q}{d^2} + \frac{1}{d^2}}.$$ -/
theorem p_eq_rational_on_criticalSurface_one_two (d : ℕ) (hd : 2 ≤ d) (p q : unitInterval)
    (hcrit : twoEdgeProb p q ∈ criticalSurface d (twoEdgeLengths 1 2)) :
    (p : ℝ) =
      ((q : ℝ) ^ 2 - (q : ℝ) / d - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 3) /
        ((q : ℝ) ^ 2 - (q : ℝ) / d - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2) := by
  have hlen : twoEdgeLengths 1 2 = ![1, 2] := rfl
  have hk : StrictMono (twoEdgeLengths 1 2) := by
    intro i j hij
    rw [hlen]
    fin_cases i <;> fin_cases j <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < twoEdgeLengths 1 2 j := fun j ↦ by
    rw [hlen]; fin_cases j <;> simp
  have hk_le : ∀ j : Fin 2, twoEdgeLengths 1 2 j ≤ 2 := fun j ↦ by
    rw [hlen]; fin_cases j <;> simp
  have hgcd : Nat.setGcd (Set.range (twoEdgeLengths 1 2)) = 1 := by
    have hmem1 : (1 : ℤ) ∈ Ideal.span ((Nat.cast : ℕ → ℤ) '' Set.range (twoEdgeLengths 1 2)) :=
      Ideal.subset_span ⟨1, ⟨0, rfl⟩, rfl⟩
    rw [Submodule.IsPrincipal.mem_iff_eq_smul_generator] at hmem1
    obtain ⟨a, ha⟩ := hmem1
    have hunit : IsUnit (Submodule.IsPrincipal.generator
        (Ideal.span ((Nat.cast : ℕ → ℤ) '' Set.range (twoEdgeLengths 1 2)))) :=
      isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm, ← smul_eq_mul]; exact ha.symm⟩
    exact Int.isUnit_iff_natAbs_eq.mp hunit
  obtain ⟨hbound, hroot⟩ :=
    criticalSurface_subset_charpoly_zero d hd (twoEdgeLengths 1 2) hk hk_pos hk_le hgcd hcrit
  have hq_le : (q : ℝ) ≤ ((d : ℝ)⁻¹) ^ 2 := hbound 1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := Nat.one_lt_cast.mpr (by omega)
  have hinv_lt1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd_gt1
  have hq_lt_inv : (q : ℝ) < (d : ℝ)⁻¹ := by
    calc (q : ℝ) ≤ ((d : ℝ)⁻¹) ^ 2 := hq_le
      _ = (d : ℝ)⁻¹ * (d : ℝ)⁻¹ := sq _
      _ < (d : ℝ)⁻¹ * 1 := mul_lt_mul_of_pos_left hinv_lt1 (inv_pos.mpr hd_pos)
      _ = (d : ℝ)⁻¹ := mul_one _
  have hden_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) / d - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2 := by
    have h1 : (q : ℝ) / d + (q : ℝ) / (d : ℝ) ^ 2 < 1 / (d : ℝ) ^ 2 := by
      have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
      have hqd : (q : ℝ) * d < 1 := by
        have := mul_lt_mul_of_pos_right hq_lt_inv hd_pos
        rwa [inv_mul_cancel₀ hd_pos.ne'] at this
      have hq_le' : (q : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by simpa [inv_pow] using hq_le
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos hd_pos 2
      have hsum_le : (q : ℝ) / d + (q : ℝ) / (d : ℝ) ^ 2 ≤
          (1 / (d : ℝ) ^ 2) / d + (1 / (d : ℝ) ^ 2) / (d : ℝ) ^ 2 := by
        gcongr
      have hlt_one : 1 / (d : ℝ) + 1 / (d : ℝ) ^ 2 < 1 := by
        have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge2
        have : 1 / (d : ℝ) ^ 2 ≤ 1 / 4 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          nlinarith
        linarith
      calc (q : ℝ) / d + (q : ℝ) / (d : ℝ) ^ 2
          ≤ (1 / (d : ℝ) ^ 2) / d + (1 / (d : ℝ) ^ 2) / (d : ℝ) ^ 2 := hsum_le
        _ = (1 / (d : ℝ) + 1 / (d : ℝ) ^ 2) / (d : ℝ) ^ 2 := by ring
        _ < 1 / (d : ℝ) ^ 2 := div_lt_div_of_pos_right hlt_one hd2_pos
    have hsq_nonneg : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg _
    linarith
  have heval : (transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2)).charpoly.eval
      ((d : ℝ)⁻¹) = 0 := hroot
  rw [charpoly_twoEdge_one_two_eval_inv_d] at heval
  rw [eq_div_iff hden_pos.ne']
  linarith

end TwoEdgeOneTwoExample

end MultiEdgeCharacterization

end Papers.arxiv_2510_03922
