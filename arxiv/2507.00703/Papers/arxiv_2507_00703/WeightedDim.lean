module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, "Variational principles for
   BS dimension under amenable group actions", arXiv:2507.00703,
   https://arxiv.org/abs/2507.00703v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2507_00703.BasicBS

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Weighted BS Dimension, Equivalence, and Dynamical Frostman Lemma

Develops basic monotonicity and comparison properties of weighted BS premeasures and dimensions,
proves the equivalence between center-evaluated and supremum-evaluated weighted BS dimensions,
establishes the quantitative premeasure bounds and dimension equality between BS dimension and
weighted BS dimension, and proves the dynamical Frostman lemma via Hahn–Banach extension and the
Riesz–Markov–Kakutani representation theorem. All results are proved under standard Lean axioms.

## Main declarations

- **Weighted BS properties (`Proposition \ref{inter-1}`)**: `weightedBSPremeasure_mono_fn`,
  `weightedBSPremeasure_mono_horizon`, `weightedBSPremeasure_antitone_s`,
  `altWeightedBSPremeasure_mono_fn`, `altWeightedBSPremeasure_mono_horizon`,
  `altWeightedBSPremeasure_antitone_s`, `weightedBSPremeasure_le_bsPremeasure`,
  `altWeightedBSPremeasure_le_altBSPremeasure`, `weightedBSScaleDim_antitoneOn_radius`,
  `altWeightedBSScaleDim_antitone_radius`, `weightedBSDim_mono`, `altWeightedBSDim_mono`,
  `weightedBSDim_le_bsDim`, `weightedBSScaleDim_le_altWeightedBSScaleDim`,
  `mul_altWeightedBSScaleDim_le_weightedBSScaleDim`, `weightedBSDim_eq_altWeightedBSDim`.
- **BS vs. weighted BS dimension (`Proposition \ref{equality-1}`)**:
  `altBSPremeasure_five_mul_le_weightedBSPremeasure`, `bsDim_eq_weightedBSDim`.
- **Dynamical Frostman lemma**: `weightedBSPremeasure_indicator_lt_top_of_isCompact`,
  `exists_probabilityMeasure_actionBowenBall_le_of_weightedBSPremeasure_pos`,
  `exists_probabilityMeasure_actionBowenBall_le_of_weightedBSPremeasure_pos'`.

## Source correspondence

Corresponds to Section 3.1 (`Proposition \ref{inter-1}`, `Proposition \ref{equality-1}`) of
Zhongxuan Yang, *Variational principles for BS dimension under amenable group actions*
(`1.tex`, `arXiv:2507.00703v2`).
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

section WeightedOptionAux

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

private noncomputable def wOptionTerm (F : ℕ → Finset G) (ε : ℝ)
    (q : Option (X × ℕ × ℝ≥0)) (z : X) : ℝ≥0∞ :=
  match q with
  | none => 0
  | some p => (actionBowenBall (F p.2.1 : Set G) p.1 ε).indicator (fun _ ↦ (p.2.2 : ℝ≥0∞)) z
private noncomputable def wOptionCost (w : X × ℕ → ℝ≥0∞) (u : ℕ → Option (X × ℕ × ℝ≥0)) : ℝ≥0∞ :=
  ∑' i : ℕ, match u i with | none => 0 | some p => (p.2.2 : ℝ≥0∞) * w (p.1, p.2.1)
private noncomputable def wOptionPre (F : ℕ → Finset G) (g : X → ℝ) (N : ℕ) (ε : ℝ)
    (w : X × ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ × ℝ≥0)) (_ : ∀ i p, u i = some p → N ≤ p.2.1 ∧ 0 < p.2.2)
    (_ : ∀ z : X, ENNReal.ofReal (g z) ≤ ∑' i : ℕ, wOptionTerm F ε (u i) z), wOptionCost w u
private lemma weightedBSPremeasure_eq_wOptionPre (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    (s : ℝ) (N : ℕ) (ε : ℝ) : weightedBSPremeasure F Φ g s N ε = wOptionPre F g N ε
      (fun p ↦ ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F p.2) Φ p.1 ε))) := by
  rw [weightedBSPremeasure_def]; rfl
private lemma altWeightedBSPremeasure_eq_wOptionPre (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    (s : ℝ) (N : ℕ) (ε : ℝ) : altWeightedBSPremeasure F Φ g s N ε = wOptionPre F g N ε
      (fun p ↦ ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1))) := by
  rw [altWeightedBSPremeasure_def]; rfl
private lemma wOptionPre_mono_fn (F : ℕ → Finset G) {g₁ g₂ : X → ℝ} (hg : ∀ z, g₁ z ≤ g₂ z)
    (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : wOptionPre F g₁ N ε w ≤ wOptionPre F g₂ N ε w :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hcov ↦
    ⟨fun z ↦ (ENNReal.ofReal_le_ofReal (hg z)).trans (hcov z), le_rfl⟩
private lemma wOptionPre_mono_horizon (F : ℕ → Finset G) (g : X → ℝ) (ε : ℝ)
    (w : X × ℕ → ℝ≥0∞) : Monotone (fun N ↦ wOptionPre F g N ε w) := fun _ _ hN ↦
  iInf_mono fun _ ↦ iInf_mono' fun hu ↦
    ⟨fun i p hp ↦ ⟨hN.trans (hu i p hp).1, (hu i p hp).2⟩, le_rfl⟩
private lemma wOptionPre_mono_weight (F : ℕ → Finset G) (g : X → ℝ) (N : ℕ) (ε : ℝ)
    {w₁ w₂ : X × ℕ → ℝ≥0∞} (hw : ∀ p, w₁ p ≤ w₂ p) :
    wOptionPre F g N ε w₁ ≤ wOptionPre F g N ε w₂ :=
  iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ tsum_le_tsum fun i ↦ by
    cases u i with | none => exact le_rfl | some p => exact mul_le_mul_of_nonneg_left (hw _) zero_le
private lemma wOptionPre_anti_radius (F : ℕ → Finset G) (g : X → ℝ) (N : ℕ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {w₁ w₂ : X × ℕ → ℝ≥0∞} (hw : ∀ p, w₂ p ≤ w₁ p) :
    wOptionPre F g N ε₂ w₂ ≤ wOptionPre F g N ε₁ w₁ :=
  iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨fun z ↦ (hc z).trans
    (tsum_le_tsum fun i ↦ by
      cases u i with
      | none => exact le_rfl
      | some p =>
        dsimp only [wOptionTerm]
        exact Set.indicator_le_indicator_of_subset
          (actionBowenBall_mono (F p.2.1 : Set G) p.1 hε) (fun _ ↦ zero_le) z),
    tsum_le_tsum fun i ↦ by
      cases u i with
      | none => exact le_rfl
      | some p => exact mul_le_mul_of_nonneg_left (hw _) zero_le⟩
private lemma wOptionPre_eq_zero_of_nonpos (F : ℕ → Finset G) {g : X → ℝ} (hg : ∀ z, g z ≤ 0)
    (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) : wOptionPre F g N ε w = 0 :=
  nonpos_iff_eq_zero.mp <| (iInf_le_of_le (fun _ ↦ none) (iInf₂_le (fun _ _ h ↦ by simp at h)
    fun z ↦ by simp [ENNReal.ofReal_of_nonpos (hg z)])).trans_eq (by simp [wOptionCost])
private lemma wOptionPre_indicator_nonpos (F : ℕ → Finset G) (K : Set X) {f : X → ℝ}
    (hf : ∀ x ∈ K, f x ≤ 0) (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    wOptionPre F (Set.indicator K f) N ε w = 0 :=
  wOptionPre_eq_zero_of_nonpos F (fun z ↦ by by_cases hz : z ∈ K <;> simp [hz, hf]) N ε w
private lemma wOptionPre_indicator_le_unweighted (F : ℕ → Finset G) (H : Set X) (N : ℕ) (ε : ℝ)
    (w : X × ℕ → ℝ≥0∞) : wOptionPre F (Set.indicator H 1) N ε w ≤
      ⨅ (u : ℕ → Option (X × ℕ)) (_ : ∀ i p, u i = some p → N ≤ p.2)
        (_ : H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε),
          ∑' i : ℕ, match u i with | none => 0 | some p => w p := by
  refine le_iInf₂ fun u huN ↦ le_iInf fun hcov ↦ ?_
  let v : ℕ → Option (X × ℕ × ℝ≥0) := fun i ↦ (u i).map fun p ↦ (p.1, p.2, 1)
  refine (iInf_le_of_le v (iInf₂_le (fun i q hq ↦ by
    simp only [v, Option.map_eq_some_iff] at hq; rcases hq with ⟨p, h, rfl⟩
    exact ⟨huN i p h, zero_lt_one⟩) fun z ↦ by
    by_cases hz : z ∈ H
    · rw [Set.indicator_of_mem hz, Pi.one_apply, ENNReal.ofReal_one]
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hz); obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hi
      rw [Option.mem_def] at hp
      exact le_trans (by simp [wOptionTerm, v, hp, Set.indicator_of_mem hzp])
        (le_tsum (fun j ↦ wOptionTerm F ε (v j) z) i)
    · rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]; exact zero_le)).trans_eq ?_
  dsimp only [wOptionCost, v]; refine tsum_congr fun i ↦ ?_
  cases u i with | none => rfl | some _ => simp
private lemma ennreal_le_of_one_sub_div_mul_le {a b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal r * a ≤ b) : a ≤ b := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    rw [ENNReal.mul_top (by simp)] at hhalf; exact absurd hhalf (by simp [hb])
  · have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) * a)
        atTop (𝓝 (1 * a)) := ENNReal.Tendsto.mul_const (by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
        (by simpa using tendsto_const_nhds.sub h0)) (Or.inr ha)
    rw [one_mul] at htend; refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hpos_div : 0 < (1 : ℝ) / ((k : ℝ) + 2) := one_div_pos.mpr (by positivity)
    have hle_half : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact h (1 - 1 / ((k : ℝ) + 2)) (by linarith) (by linarith)

end WeightedOptionAux

section WeightedBSProps

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

/-- Monotonicity of `weightedBSPremeasure` in the weight function `g`. -/
theorem weightedBSPremeasure_mono_fn (F : ℕ → Finset G) (Φ : C(X, ℝ)) {g₁ g₂ : X → ℝ}
    (hg : ∀ z, g₁ z ≤ g₂ z) (s : ℝ) (N : ℕ) (ε : ℝ) :
    weightedBSPremeasure F Φ g₁ s N ε ≤ weightedBSPremeasure F Φ g₂ s N ε :=
  (weightedBSPremeasure_eq_wOptionPre _ _ _ _ _ _).trans_le
    ((wOptionPre_mono_fn F hg N ε _).trans_eq (weightedBSPremeasure_eq_wOptionPre _ _ _ _ _ _).symm)

/-- Monotonicity of `weightedBSPremeasure` in horizon `N`. -/
theorem weightedBSPremeasure_mono_horizon (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    (s : ℝ) (ε : ℝ) : Monotone (fun N ↦ weightedBSPremeasure F Φ g s N ε) := fun _ _ hN ↦ by
  simp_rw [weightedBSPremeasure_eq_wOptionPre]; exact wOptionPre_mono_horizon F g ε _ hN

/-- Antitonicity of `weightedBSPremeasure` in `s` on compact `X` when `Φ ≥ 0` and `0 < ε`. -/
theorem weightedBSPremeasure_antitone_s [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (g : X → ℝ) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) : Antitone (fun s : ℝ ↦ weightedBSPremeasure F Φ g s N ε) := by
  intro s₁ s₂ hs; simp_rw [weightedBSPremeasure_eq_wOptionPre]
  exact wOptionPre_mono_weight F g N ε fun p ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (by nlinarith [supOrbitPotentialSum_nonneg hΦ (F p.2) p.1 hε]))

/-- Monotonicity of `altWeightedBSPremeasure` in the weight function `g`. -/
theorem altWeightedBSPremeasure_mono_fn (F : ℕ → Finset G) (Φ : C(X, ℝ)) {g₁ g₂ : X → ℝ}
    (hg : ∀ z, g₁ z ≤ g₂ z) (s : ℝ) (N : ℕ) (ε : ℝ) :
    altWeightedBSPremeasure F Φ g₁ s N ε ≤ altWeightedBSPremeasure F Φ g₂ s N ε := by
  simp_rw [altWeightedBSPremeasure_eq_wOptionPre]; exact wOptionPre_mono_fn F hg N ε _

/-- Monotonicity of `altWeightedBSPremeasure` in horizon `N`. -/
theorem altWeightedBSPremeasure_mono_horizon (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    (s : ℝ) (ε : ℝ) : Monotone (fun N ↦ altWeightedBSPremeasure F Φ g s N ε) := fun _ _ hN ↦ by
  simp_rw [altWeightedBSPremeasure_eq_wOptionPre]; exact wOptionPre_mono_horizon F g ε _ hN

/-- Antitonicity of `altWeightedBSPremeasure` in `s` when `Φ ≥ 0`. -/
theorem altWeightedBSPremeasure_antitone_s (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x)
    (g : X → ℝ) (N : ℕ) (ε : ℝ) : Antitone (fun s : ℝ ↦ altWeightedBSPremeasure F Φ g s N ε) := by
  intro s₁ s₂ hs; simp_rw [altWeightedBSPremeasure_eq_wOptionPre]
  exact wOptionPre_mono_weight F g N ε fun p ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (by nlinarith [orbitPotentialSum_nonneg hΦ (F p.2) p.1]))

/-- Direct upper bound of `weightedBSPremeasure` by `bsPremeasure` via unit cover weights. -/
theorem weightedBSPremeasure_le_bsPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    weightedBSPremeasure F Φ (Set.indicator H 1) s N ε ≤ bsPremeasure F Φ H s N ε :=
  (weightedBSPremeasure_eq_wOptionPre _ _ _ _ _ _).trans_le
    ((wOptionPre_indicator_le_unweighted F H N ε _).trans_eq (bsPremeasure_def _ _ _ _ _ _).symm)

/-- Direct upper bound of `altWeightedBSPremeasure` by `altBSPremeasure`. -/
theorem altWeightedBSPremeasure_le_altBSPremeasure (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    altWeightedBSPremeasure F Φ (Set.indicator H 1) s N ε ≤ altBSPremeasure F Φ H s N ε :=
  (altWeightedBSPremeasure_eq_wOptionPre _ _ _ _ _ _).trans_le
    ((wOptionPre_indicator_le_unweighted F H N ε _).trans_eq (altBSPremeasure_def _ _ _ _ _ _).symm)

/-- Antitonicity of `weightedBSScaleDim` in radius `ε > 0`. -/
theorem weightedBSScaleDim_antitoneOn_radius [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    AntitoneOn (weightedBSScaleDim F Φ H) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ _ hε; simp_rw [weightedBSScaleDim_def]
  refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
  rw [← hs, weightedBSMeasure_def, weightedBSMeasure_def]
  simp_rw [weightedBSPremeasure_eq_wOptionPre]
  refine iSup_mono fun N ↦ wOptionPre_anti_radius F (Set.indicator H 1) N hε fun p ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr s.2)))
  rw [supOrbitPotentialSum_def]
  refine csSup_le (Set.Nonempty.image _ ⟨p.1, mem_actionBowenBall_self _ _ hε₁⟩) ?_
  rintro _ ⟨y, hy, rfl⟩; exact orbitPotentialSum_le_supOrbitPotentialSum _ Φ
    (actionBowenBall_mono _ _ hε hy)

/-- Antitonicity of `altWeightedBSScaleDim` in radius `ε`. -/
theorem altWeightedBSScaleDim_antitone_radius (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    Antitone (altWeightedBSScaleDim F Φ H) := by
  intro ε₁ ε₂ hε; simp_rw [altWeightedBSScaleDim_def]
  refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
  rw [← hs, altWeightedBSMeasure_def, altWeightedBSMeasure_def]
  simp_rw [altWeightedBSPremeasure_eq_wOptionPre]
  exact iSup_mono fun N ↦ wOptionPre_anti_radius F (Set.indicator H 1) N hε fun _ ↦ le_rfl

private lemma dim_mono_of_measure_le {f₁ f₂ : ℝ≥0 → ℝ → ℝ≥0∞}
    (hf : ∀ s ε, 0 < ε → f₁ s ε ≤ f₂ s ε) :
    (⨆ ε > (0 : ℝ), ⨅ (s : ℝ≥0) (_ : f₁ s ε = 0), (s : ℝ≥0∞)) ≤
      ⨆ ε > (0 : ℝ), ⨅ (s : ℝ≥0) (_ : f₂ s ε = 0), (s : ℝ≥0∞) :=
  iSup₂_mono fun ε hε ↦ iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp (hs ▸ hf s ε hε), le_rfl⟩

/-- Subset monotonicity of `weightedBSDim`. -/
theorem weightedBSDim_mono (F : ℕ → Finset G) (Φ : C(X, ℝ)) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) :
    weightedBSDim F Φ H₁ ≤ weightedBSDim F Φ H₂ := by
  simp_rw [weightedBSDim_def, weightedBSScaleDim_def, weightedBSMeasure_def]
  exact dim_mono_of_measure_le fun s ε _ ↦ iSup_mono fun N ↦ weightedBSPremeasure_mono_fn F Φ
    (Set.indicator_le_indicator_of_subset hH fun _ ↦ zero_le_one) (s : ℝ) N ε

/-- Subset monotonicity of `altWeightedBSDim`. -/
theorem altWeightedBSDim_mono (F : ℕ → Finset G) (Φ : C(X, ℝ)) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) :
    altWeightedBSDim F Φ H₁ ≤ altWeightedBSDim F Φ H₂ := by
  simp_rw [altWeightedBSDim_def, altWeightedBSScaleDim_def, altWeightedBSMeasure_def]
  exact dim_mono_of_measure_le fun s ε _ ↦ iSup_mono fun N ↦ altWeightedBSPremeasure_mono_fn F Φ
    (Set.indicator_le_indicator_of_subset hH fun _ ↦ zero_le_one) (s : ℝ) N ε

/-- Weighted BS dimension never exceeds BS dimension: `weightedBSDim F Φ H ≤ bsDim F Φ H`. -/
theorem weightedBSDim_le_bsDim (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    weightedBSDim F Φ H ≤ bsDim F Φ H := by
  simp_rw [weightedBSDim_def, bsDim_def, weightedBSScaleDim_def, bsScaleDim_def,
    weightedBSMeasure_def, bsMeasure_def]
  exact dim_mono_of_measure_le fun s ε _ ↦
    iSup_mono fun N ↦ weightedBSPremeasure_le_bsPremeasure F Φ H (s : ℝ) N ε

/-- At fixed `ε > 0`, `weightedBSScaleDim ≤ altWeightedBSScaleDim`. -/
theorem weightedBSScaleDim_le_altWeightedBSScaleDim [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) {ε : ℝ} (hε : 0 < ε) :
    weightedBSScaleDim F Φ H ε ≤ altWeightedBSScaleDim F Φ H ε := by
  rw [weightedBSScaleDim_def, altWeightedBSScaleDim_def]
  refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
  rw [← hs, weightedBSMeasure_def, altWeightedBSMeasure_def]
  simp_rw [weightedBSPremeasure_eq_wOptionPre, altWeightedBSPremeasure_eq_wOptionPre]
  refine iSup_mono fun N ↦ wOptionPre_mono_weight F (Set.indicator H 1) N ε fun p ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (orbitPotentialSum_le_supOrbitPotentialSum_self (F p.2) Φ p.1 hε) (neg_nonpos.mpr s.2)))

/-- Oscillation comparison between `altWeightedBSScaleDim` and `weightedBSScaleDim`. -/
theorem mul_altWeightedBSScaleDim_le_weightedBSScaleDim [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (H : Set X) {ε : ℝ} (hε : 0 < ε) (hosc : potOsc Φ ε ≤ minPotential Φ) :
    ENNReal.ofReal (1 - potOsc Φ ε / minPotential Φ) * altWeightedBSScaleDim F Φ H ε ≤
      weightedBSScaleDim F Φ H ε := by
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  let c : ℝ := 1 - potOsc Φ ε / minPotential Φ
  rcases eq_or_lt_of_le (sub_nonneg.mpr ((div_le_one hmin).mpr hosc)) with hc0 | hc_pos
  · simp [← hc0]
  rw [weightedBSScaleDim_def]; refine le_iInf₂ fun u hu ↦ ?_
  let t : ℝ≥0 := u / Real.toNNReal c
  have hct : c * (t : ℝ) = (u : ℝ) := by
    dsimp only [t]; rw [NNReal.coe_div, Real.coe_toNNReal c hc_pos.le, mul_div_cancel₀ _ hc_pos.ne']
  have ht0 : altWeightedBSMeasure F Φ H (t : ℝ) ε = 0 := by
    refine nonpos_iff_eq_zero.mp (hu ▸ ?_); rw [altWeightedBSMeasure_def, weightedBSMeasure_def]
    simp_rw [altWeightedBSPremeasure_eq_wOptionPre, weightedBSPremeasure_eq_wOptionPre]
    refine iSup_mono fun N ↦ wOptionPre_mono_weight F (Set.indicator H 1) N ε fun p ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsup_le := supOrbitPotentialSum_le_add_osc (F p.2) Φ p.1 hε
    have hdiv : ((F p.2).card : ℝ) ≤ supOrbitPotentialSum (F p.2) Φ p.1 ε / minPotential Φ :=
      (le_div_iff₀ hmin).mpr ((card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1).trans
        (orbitPotentialSum_le_supOrbitPotentialSum_self _ _ _ hε))
    have hm := mul_le_mul_of_nonneg_right hdiv (potOsc_nonneg Φ ε)
    have hmul : c * supOrbitPotentialSum (F p.2) Φ p.1 ε ≤ orbitPotentialSum (F p.2) Φ p.1 := by
      dsimp only [c]; rw [sub_mul, one_mul]
      linarith [show supOrbitPotentialSum (F p.2) Φ p.1 ε / minPotential Φ * potOsc Φ ε =
        potOsc Φ ε / minPotential Φ * supOrbitPotentialSum (F p.2) Φ p.1 ε from by ring]
    have h1 := mul_le_mul_of_nonneg_left hmul (NNReal.coe_nonneg t)
    rw [← mul_assoc, mul_comm (t : ℝ) c, hct] at h1; linarith
  have hscale : altWeightedBSScaleDim F Φ H ε ≤ (t : ℝ≥0∞) := by
    rw [altWeightedBSScaleDim_def]; exact iInf₂_le t ht0
  refine (mul_le_mul_of_nonneg_left hscale zero_le).trans_eq ?_
  change ENNReal.ofReal c * (t : ℝ≥0∞) = (u : ℝ≥0∞)
  rw [ENNReal.ofReal, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj, NNReal.coe_mul,
    Real.coe_toNNReal c hc_pos.le, hct]

/-- Equivalence of weighted BS dimension and center-evaluated weighted BS dimension. -/
theorem weightedBSDim_eq_altWeightedBSDim [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X) :
    weightedBSDim F Φ H = altWeightedBSDim F Φ H := by
  refine le_antisymm (by rw [weightedBSDim_def, altWeightedBSDim_def]; exact iSup₂_mono fun ε hε ↦
    weightedBSScaleDim_le_altWeightedBSScaleDim F Φ H hε) ?_
  rcases isEmpty_or_nonempty X with hX | hne
  · have : H = ∅ := Set.eq_empty_of_isEmpty H; subst this
    rw [altWeightedBSDim_def]; refine iSup₂_le fun ε _ ↦ ?_
    have h0 : altWeightedBSScaleDim F Φ ∅ ε ≤ (0 : ℝ≥0∞) := by
      rw [altWeightedBSScaleDim_def]; refine iInf₂_le (0 : ℝ≥0) ?_; rw [altWeightedBSMeasure_def]
      simp_rw [altWeightedBSPremeasure_eq_wOptionPre,
        wOptionPre_indicator_nonpos F ∅ (fun _ h ↦ False.elim h), iSup_zero]
    exact h0.trans zero_le
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  rw [altWeightedBSDim_def]; refine iSup₂_le fun ε₀ hε₀ ↦ ?_
  by_cases htop : weightedBSDim F Φ H = ⊤
  · exact htop ▸ le_top
  refine ennreal_le_of_one_sub_div_mul_le htop fun r hr0 hr1 ↦ ?_
  obtain ⟨η, hη, hη_uc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_potOsc_zero Φ)
    ((1 - r) * minPotential Φ) (mul_pos (sub_pos.mpr hr1) hmin)
  let ε : ℝ := min (η / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hη) (half_pos hε₀)
  have hosc_lt : potOsc Φ ε < (1 - r) * minPotential Φ := by
    have h1 := hη_uc hε_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε)] at h1
  refine ((mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [(div_le_iff₀ hmin).mpr hosc_lt.le]))
    (altWeightedBSScaleDim_antitone_radius F Φ H
      ((min_le_right _ _).trans_lt (half_lt_self hε₀)).le)).trans
    (mul_altWeightedBSScaleDim_le_weightedBSScaleDim F hΦ H hε_pos
      (hosc_lt.trans_le (mul_le_of_le_one_left hmin.le (by linarith))).le)).trans ?_
  rw [weightedBSDim_def]
  exact le_iSup₂ (f := fun (e : ℝ) (_ : 0 < e) ↦ weightedBSScaleDim F Φ H e) ε hε_pos

end WeightedBSProps

section EquivalenceWithBS

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

private lemma altBSPremeasure_iUnion_le (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : ℕ → Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    altBSPremeasure F Φ (⋃ m, H m) s N ε ≤ ∑' m : ℕ, altBSPremeasure F Φ (H m) s N ε := by
  by_cases htop : (∑' m : ℕ, altBSPremeasure F Φ (H m) s N ε) = ⊤
  · exact htop ▸ le_top
  refine ENNReal.le_of_forall_pos_le_add fun r hr hsum_lt ↦ ?_
  let term : Option (X × ℕ) → ℝ≥0∞ := fun q ↦ match q with
    | none => 0 | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1))
  choose u huN hucov hucost using fun m : ℕ ↦ show ∃ u : ℕ → Option (X × ℕ),
      (∀ i p, u i = some p → N ≤ p.2) ∧
      (H m ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε) ∧
      ((∑' i : ℕ, term (u i)) <
        altBSPremeasure F Φ (H m) s N ε + (r : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 1)) by
    have hfin : altBSPremeasure F Φ (H m) s N ε ≠ ⊤ :=
      (lt_of_le_of_lt (le_tsum (fun k ↦ altBSPremeasure F Φ (H k) s N ε) m) hsum_lt).ne
    have hne0 : (r : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≠ 0 :=
      mul_ne_zero (ENNReal.coe_ne_zero.mpr hr.ne') (pow_ne_zero _ (by simp))
    have hlt := ENNReal.lt_add_right hfin hne0
    rw [altBSPremeasure_def, iInf_lt_iff] at hlt; obtain ⟨u, hu⟩ := hlt
    rw [iInf_lt_iff] at hu; obtain ⟨huN, hu⟩ := hu; rw [iInf_lt_iff] at hu
    obtain ⟨hucov, hucost⟩ := hu; rw [← altBSPremeasure_def] at hucost
    exact ⟨u, huN, hucov, hucost⟩
  let v : ℕ → Option (X × ℕ) := fun k ↦ u (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
  rw [altBSPremeasure_def]
  refine (iInf_le_of_le v (iInf₂_le (fun k p hk ↦ huN _ _ _ hk) fun x hx ↦ by
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hx; obtain ⟨i, hxi⟩ := mem_iUnion.mp (hucov m hxm)
    exact mem_iUnion.mpr ⟨Nat.pairEquiv (m, i), by simpa [v] using hxi⟩)).trans ?_
  change (∑' k : ℕ, term (v k)) ≤ _
  rw [(Nat.pairEquiv.symm.tsum_eq fun p : ℕ × ℕ ↦ term (u p.1 p.2)).trans tsum_prod']
  refine (tsum_le_tsum fun m ↦ (hucost m).le).trans_eq ?_; rw [tsum_add, ENNReal.tsum_mul_left]
  simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
private lemma tsum_ennreal_one_div_nat_add_mul_le_one :
    (∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) ≤ 1 := by
  have hsum : HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
    have htele : (fun M : ℕ ↦ ∑ n ∈ Finset.range M, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
        fun M : ℕ ↦ 1 - 1 / ((M : ℝ) + 1) := by
      ext M; have hsub : ∀ n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
          1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := fun n ↦ by
        push_cast; have : (n : ℝ) + 1 ≠ 0 := by positivity
        have : (n : ℝ) + 2 ≠ 0 := by positivity
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 from by ring]; field_simp; ring
      simp_rw [hsub, Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) M]; simp
    rw [htele]; have h0 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]
omit [Monoid G] in
private lemma eventually_nat_mul_le_exp_of_div_log_tendsto {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ Real.exp (((F n).card : ℝ) * c) := by
  filter_upwards [tendsto_atTop.mp hgrow (3 / c), eventually_ge_atTop 3] with n hn hn3
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hpoly : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ (n : ℝ) ^ 3 := by
    nlinarith [show 0 ≤ ((n : ℝ) - 3) * (n : ℝ) ^ 2 by positivity]
  have hlog_le : Real.log (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 3 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) hpoly).trans_eq (by rw [Real.log_pow]; norm_num)
  have hcard : 3 * Real.log (n : ℝ) ≤ ((F n).card : ℝ) * c :=
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hlog_pos).mp hn) hc.le).trans_eq' (by field_simp)
  exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (hlog_le.trans hcard))

/-- Quantitative premeasure comparison between center-evaluated BS premeasure at scale `5 * ε`
and weighted BS premeasure at scale `ε`. -/
theorem altBSPremeasure_five_mul_le_weightedBSPremeasure [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      altBSPremeasure F Φ H (s + θ) N (5 * ε) ≤
        weightedBSPremeasure F Φ (Set.indicator H 1) s N ε ∧
      weightedBSPremeasure F Φ (Set.indicator H 1) s N ε ≤ bsPremeasure F Φ H s N ε := by
  rcases isEmpty_or_nonempty X with hX | hne
  · refine ⟨1, zero_lt_one, fun ε _ _ ↦ ⟨0, fun N _ ↦ ⟨le_trans ?_ zero_le,
      weightedBSPremeasure_le_bsPremeasure F Φ H s N ε⟩⟩⟩
    have : H = ∅ := Set.eq_empty_of_isEmpty H; subst this; rw [altBSPremeasure_def]
    exact (iInf_le _ (fun _ : ℕ ↦ (none : Option (X × ℕ)))).trans <|
      (iInf_le _ (fun _ _ h ↦ by simp at h)).trans <|
      (iInf_le _ (empty_subset _)).trans_eq (by simp)
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  obtain ⟨ε₀, hε₀, hε₀_uc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_potOsc_zero Φ)
    ((θ * minPotential Φ) / (6 * s)) (by positivity)
  refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
  have hosc : 3 * s * potOsc Φ ε ≤ θ * minPotential Φ / 2 := by
    have h1 := hε₀_uc hε (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε)] at h1
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 6 * s)).mp h1.le]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_nat_mul_le_exp_of_div_log_tendsto
    hgrow (by positivity : 0 < θ * minPotential Φ / 2))
  refine ⟨N₀, fun N hN ↦ ⟨?_, weightedBSPremeasure_le_bsPremeasure F Φ H s N ε⟩⟩
  rw [weightedBSPremeasure_eq_wOptionPre, wOptionPre]
  refine le_iInf fun u ↦ le_iInf fun huN ↦ le_iInf fun hucov ↦ ?_
  by_cases hcost_top : wOptionCost
      (fun p ↦ ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F p.2) Φ p.1 ε))) u = ⊤
  · exact hcost_top ▸ le_top
  let lvlTerm : ℕ → ℕ → X → ℝ≥0∞ := fun n m z ↦ match u m with
    | none => 0 | some p => if p.2.1 = n then wOptionTerm F ε (some p) z else 0
  let lvlWeight : ℕ → ℕ → ℝ≥0∞ := fun n m ↦ match u m with
    | none => 0 | some p => if p.2.1 = n then (p.2.2 : ℝ≥0∞) else 0
  let lvlCost : ℕ → ℕ → ℝ≥0∞ := fun n m ↦ match u m with
    | none => 0 | some p => if p.2.1 = n then (p.2.2 : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F n) Φ p.1 ε)) else 0
  refine ennreal_le_of_one_sub_div_mul_le hcost_top fun t ht0 ht1 ↦ ?_
  let tn : ℕ → ℝ := fun n ↦ t / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  let Hnt : ℕ → Set X := fun n ↦ {z ∈ H | ENNReal.ofReal (tn n) < ∑' m : ℕ, lvlTerm n m z}
  have hH_sub : H ⊆ ⋃ k : ℕ, Hnt (N + k) := by
    intro z hz; by_contra hnot; simp only [mem_iUnion, not_exists] at hnot
    have hdecomp : ∑' m : ℕ, wOptionTerm F ε (u m) z = ∑' k : ℕ, ∑' m : ℕ, lvlTerm (N + k) m z := by
      rw [tsum_comm]; refine tsum_congr fun m ↦ ?_; cases hm : u m with
      | none => simp [wOptionTerm, lvlTerm, hm]
      | some p =>
        rw [tsum_eq_single (p.2.1 - N) fun k hk ↦ by
          simp only [lvlTerm, hm, ite_eq_right_iff]; intro heq; omega]
        simp [lvlTerm, hm, Nat.add_sub_of_le (huN m p hm).1]
    have h1_le : (1 : ℝ≥0∞) ≤ ∑' k : ℕ, ENNReal.ofReal (tn (N + k)) := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (Set.indicator H 1 z) by
        rw [Set.indicator_of_mem hz, Pi.one_apply, ENNReal.ofReal_one]]
      exact (hucov z).trans (hdecomp.le.trans (tsum_le_tsum fun k ↦ by
        have hzk := hnot k; simp only [Hnt, mem_ofPred_eq, hz, true_and, not_lt] at hzk; exact hzk))
    have hsum_le : (∑' k : ℕ, ENNReal.ofReal (tn (N + k))) ≤ ENNReal.ofReal t := by
      refine (Summable.tsum_le_tsum_of_inj (fun k ↦ N + k) (fun _ _ h ↦ by dsimp at h; omega)
        (fun (n : ℕ) _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (tn n))) (fun _ ↦ le_rfl)
        CompleteLattice.summable CompleteLattice.summable).trans ?_
      rw [show (fun n : ℕ ↦ ENNReal.ofReal (tn n)) =
          fun n : ℕ ↦ ENNReal.ofReal t * ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) from
        funext fun n ↦ by dsimp only [tn]; rw [div_eq_mul_inv, one_div, ENNReal.ofReal_mul ht0.le],
        ENNReal.tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left tsum_ennreal_one_div_nat_add_mul_le_one zero_le).trans_eq
        (mul_one _)
    exact not_lt_of_ge (h1_le.trans hsum_le)
      (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht1)
  have h_level : ∀ k : ℕ, ENNReal.ofReal t *
      altBSPremeasure F Φ (Hnt (N + k)) (s + θ) N (5 * ε) ≤ ∑' m : ℕ, lvlCost (N + k) m := by
    intro k; let n : ℕ := N + k; have hnN : N ≤ n := Nat.le_add_right N k
    let ι := {m : ℕ // ∃ p, u m = some p ∧ p.2.1 = n ∧
      (actionBowenBall (F n : Set G) p.1 ε ∩ Hnt n).Nonempty}
    choose p hp_eq hp_n using fun i : ι ↦ show ∃ p, u i.1 = some p ∧ p.2.1 = n by
      obtain ⟨p, hp1, hp2, _⟩ := i.2; exact ⟨p, hp1, hp2⟩
    let x : ι → X := fun i ↦ (p i).1
    have hHnt_cov : Hnt n ⊆ ⋃ i : ι, actionBowenBall (F n : Set G) (x i) ε := by
      intro z hz; have hpos : (0 : ℝ≥0∞) < ∑' m : ℕ, lvlTerm n m z :=
        (ENNReal.ofReal_pos.mpr (by dsimp only [tn]; positivity)).trans hz.2
      obtain ⟨m, hm_ne⟩ : ∃ m : ℕ, lvlTerm n m z ≠ 0 := by
        by_contra! hall; rw [tsum_eq_zero_iff.mpr hall] at hpos; exact lt_irrefl 0 hpos
      cases hm : u m with
      | none => simp [lvlTerm, hm] at hm_ne
      | some q =>
        simp only [lvlTerm, hm, ne_eq, ite_eq_right_iff, not_forall] at hm_ne
        obtain ⟨hqn, hterm⟩ := hm_ne; have hzb : z ∈ actionBowenBall (F n : Set G) q.1 ε := by
          by_contra hnb; simp [wOptionTerm, hqn, Set.indicator_of_notMem hnb] at hterm
        let i : ι := ⟨m, q, hm, hqn, ⟨z, hzb, hz⟩⟩
        exact mem_iUnion.mpr ⟨i, by
          have := hp_eq i; rw [hm, Option.some.injEq] at this; simpa [x, ← this] using hzb⟩
    obtain ⟨J, hJ_pair, hJ_cov⟩ := exists_finset_actionBowenBall_five_cover (F n) x hε
    let S : ι → Set ℕ := fun j ↦ {m : ℕ | ∃ (hi : ∃ q, u m = some q ∧ q.2.1 = n ∧
      (actionBowenBall (F n : Set G) q.1 ε ∩ Hnt n).Nonempty),
      (actionBowenBall (F n : Set G) (x ⟨m, hi⟩) ε ∩
        actionBowenBall (F n : Set G) (x j) ε).Nonempty}
    have h_single_j : ∀ j ∈ J, ENNReal.ofReal t *
        ENNReal.ofReal (Real.exp (-(s + θ) * orbitPotentialSum (F n) Φ (x j))) ≤
        ∑' m : ℕ, (S j).indicator (lvlCost n) m := by
      intro j _; obtain ⟨q_j, hqj_eq, hqj_n, y_j, hyj_ball, hyj_H⟩ := j.2
      have hyj_sum : ENNReal.ofReal (tn n) ≤ ∑' m : ℕ, (S j).indicator (lvlWeight n) m := by
        refine hyj_H.2.le.trans (tsum_le_tsum fun m ↦ ?_)
        cases hm : u m with
        | none => simp [lvlTerm, hm]
        | some q =>
          by_cases hqn : q.2.1 = n
          · by_cases hyq : y_j ∈ actionBowenBall (F n : Set G) q.1 ε
            · have hi : ∃ q', u m = some q' ∧ q'.2.1 = n ∧
                  (actionBowenBall (F n : Set G) q'.1 ε ∩ Hnt n).Nonempty :=
                ⟨q, hm, hqn, ⟨y_j, hyq, hyj_H⟩⟩
              have hmSj : m ∈ S j := ⟨hi, ⟨y_j,
                by have := hp_eq ⟨m, hi⟩; rw [hm, Option.some.injEq] at this
                   simpa [x, ← this] using hyq,
                by have := hp_eq j; rw [hqj_eq, Option.some.injEq] at this
                   simpa [x, congrArg Prod.fst this] using hyj_ball⟩⟩
              simp [lvlTerm, lvlWeight, hm, hqn, wOptionTerm,
                Set.indicator_of_mem hyq, Set.indicator_of_mem hmSj]
            · simp [lvlTerm, hm, hqn, wOptionTerm, Set.indicator_of_notMem hyq]
          · simp [lvlTerm, hm, hqn]
      have h_term_le : ∀ m : ℕ, (S j).indicator (lvlWeight n) m *
          ENNReal.ofReal (Real.exp (-(s + θ) * orbitPotentialSum (F n) Φ (x j))) ≤
          ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
            (S j).indicator (lvlCost n) m := by
        intro m; by_cases hmSj : m ∈ S j
        · rw [Set.indicator_of_mem hmSj, Set.indicator_of_mem hmSj]
          obtain ⟨hi, z_m, hzl, hzj⟩ := hmSj; let l : ι := ⟨m, hi⟩
          dsimp only [lvlWeight, lvlCost]; rw [show u m = some (p l) from hp_eq l]; dsimp only
          rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (hp_n l) hne),
            ite_eq_left_iff.mpr (fun hne ↦ absurd (hp_n l) hne), ← mul_assoc,
            mul_comm (ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) _, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm (1 / _)]
          have hexp_arg : -(s + θ) * orbitPotentialSum (F n) Φ (x j) ≤
              -s * supOrbitPotentialSum (F n) Φ (x l) ε -
                ((F n).card : ℝ) * (θ * minPotential Φ / 2) := by
            have hs_sup := mul_le_mul_of_nonneg_left (show supOrbitPotentialSum (F n) Φ (x l) ε ≤
                orbitPotentialSum (F n) Φ (x j) + 3 * ((F n).card : ℝ) * potOsc Φ ε by
              linarith [supOrbitPotentialSum_le_add_osc (F n) Φ (x l) hε,
                abs_orbitPotentialSum_sub_le (F n) Φ hε
                  (actionBowenBall_subset_actionBowenClosedBall _ _ _ hzl),
                abs_orbitPotentialSum_sub_le (F n) Φ hε
                  (actionBowenBall_subset_actionBowenClosedBall _ _ _ hzj),
                neg_le_abs (orbitPotentialSum (F n) Φ z_m - orbitPotentialSum (F n) Φ (x ⟨m, hi⟩)),
                le_abs_self (orbitPotentialSum (F n) Φ z_m - orbitPotentialSum (F n) Φ (x j))])
              hs.le
            have hcard_osc : s * (3 * ((F n).card : ℝ) * potOsc Φ ε) ≤
                ((F n).card : ℝ) * (θ * minPotential Φ / 2) :=
              (mul_le_mul_of_nonneg_left hosc (Nat.cast_nonneg ((F n).card))).trans_eq' (by ring)
            have hcard_min : ((F n).card : ℝ) * (θ * minPotential Φ) ≤
                θ * orbitPotentialSum (F n) Φ (x j) :=
              (mul_le_mul_of_nonneg_left
                (card_mul_minPotential_le_orbitPotentialSum (F n) Φ (x j)) hθ.le).trans_eq'
                (by ring)
            linarith
          refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr hexp_arg).trans ?_)
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← one_div]
          exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
            (hN₀ n (hN.trans hnN))) (Real.exp_nonneg _)
        · simp [Set.indicator_of_notMem hmSj]
      have hne_poly : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≠ 0 := by positivity
      rw [show ENNReal.ofReal t = ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
        ENNReal.ofReal (tn n) by
        dsimp only [tn]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right hyj_sum zero_le).trans_eq
        ENNReal.tsum_mul_right.symm).trans (tsum_le_tsum h_term_le)) zero_le).trans_eq ?_
      rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) = 1
          from by field_simp, ENNReal.ofReal_one, one_mul]
    refine (((mul_le_mul_of_nonneg_left (altBSPremeasure_le_finset_sum F Φ (Hnt n) (s + θ) N
      (5 * ε) J (fun j ↦ (x j, n)) (fun _ _ ↦ hnN) (hHnt_cov.trans hJ_cov)) zero_le).trans_eq
      (Finset.mul_sum _ _ _)).trans ((Finset.sum_le_sum h_single_j).trans_eq
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm)).trans
      (tsum_le_tsum fun m ↦ ?_)
    by_cases hex_j : ∃ j ∈ J, m ∈ S j
    · obtain ⟨j₀, hj₀, hm₀⟩ := hex_j; rw [Finset.sum_eq_single j₀]
      · exact Set.indicator_le_self _ _ m
      · intro j hj hne; have hnotm : m ∉ S j := fun hm ↦
          Set.disjoint_left.mp (hJ_pair hj₀ hj hne.symm) hm₀.2 hm.2
        exact Set.indicator_of_notMem hnotm _
      · intro hnot; exact absurd hj₀ hnot
    · push Not at hex_j
      rw [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex_j j hj) _]; exact zero_le
  have h_union_le : altBSPremeasure F Φ H (s + θ) N (5 * ε) ≤
      ∑' k : ℕ, altBSPremeasure F Φ (Hnt (N + k)) (s + θ) N (5 * ε) := by
    refine (?_ : altBSPremeasure F Φ H (s + θ) N (5 * ε) ≤
      altBSPremeasure F Φ (⋃ k, Hnt (N + k)) (s + θ) N (5 * ε)).trans
      (altBSPremeasure_iUnion_le F Φ (fun k ↦ Hnt (N + k)) (s + θ) N (5 * ε))
    rw [altBSPremeasure_def, altBSPremeasure_def]
    exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hH_sub.trans hc, le_rfl⟩
  refine (((mul_le_mul_of_nonneg_left h_union_le zero_le).trans_eq ENNReal.tsum_mul_left.symm).trans
    (tsum_le_tsum h_level)).trans_eq (tsum_comm.trans ?_)
  dsimp only [wOptionCost]; refine tsum_congr fun m ↦ ?_; cases hm : u m with
  | none => simp [lvlCost, hm]
  | some p =>
    rw [tsum_eq_single (p.2.1 - N) fun k hk ↦ by
      simp only [lvlCost, hm, ite_eq_right_iff]; intro heq; omega]
    simp [lvlCost, hm, Nat.add_sub_of_le (huN m p hm).1]

/-- Equivalence of BS dimension and weighted BS dimension: when `|F n| / log n → ∞` and `Φ > 0`,
`bsDim F Φ H = weightedBSDim F Φ H`. -/
theorem bsDim_eq_weightedBSDim [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X) :
    bsDim F Φ H = weightedBSDim F Φ H := by
  refine le_antisymm ?_ (weightedBSDim_le_bsDim F Φ H)
  rw [bsDim_eq_altBSDim F hΦ H, altBSDim_def]
  refine iSup₂_le fun r hr ↦ le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
  obtain ⟨w, hw_gt, hw_lt⟩ := exists_between hu; lift w to ℝ≥0 using hw_lt.ne_top with s
  have hs_pos : 0 < (s : ℝ) := ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hw_gt)
  have h_add_θ : ∀ θ : ℝ, 0 < θ → altBSScaleDim F Φ H r ≤ (s : ℝ≥0∞) + ENNReal.ofReal θ := by
    intro θ hθ; obtain ⟨ε₀, hε₀, hε₀_prop⟩ :=
      altBSPremeasure_five_mul_le_weightedBSPremeasure F hgrow hΦ H hθ hs_pos
    let ε : ℝ := min (r / 5) (ε₀ / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hε₀)
    have hle_dim : weightedBSScaleDim F Φ H ε ≤ weightedBSDim F Φ H := by
      rw [weightedBSDim_def]
      exact le_iSup₂ (f := fun (e : ℝ) (_ : 0 < e) ↦ weightedBSScaleDim F Φ H e) ε hε_pos
    have hw_lt' : weightedBSScaleDim F Φ H ε < (s : ℝ≥0∞) := hle_dim.trans_lt hw_gt
    rw [weightedBSScaleDim_def, iInf_lt_iff] at hw_lt'; obtain ⟨t, ht⟩ := hw_lt'
    rw [iInf_lt_iff] at ht; obtain ⟨ht0, hts⟩ := ht
    have hs_meas : weightedBSMeasure F Φ H (s : ℝ) ε = 0 := by
      refine nonpos_iff_eq_zero.mp (ht0 ▸ ?_); rw [weightedBSMeasure_def, weightedBSMeasure_def]
      exact iSup_mono fun N ↦ weightedBSPremeasure_antitone_s F (fun x ↦ (hΦ x).le)
        (Set.indicator H 1) N hε_pos (ENNReal.coe_lt_coe.mp hts).le
    have hs0 : ∀ N, weightedBSPremeasure F Φ (Set.indicator H 1) (s : ℝ) N ε = 0 := by
      rw [weightedBSMeasure_def, ENNReal.iSup_eq_zero] at hs_meas; exact hs_meas
    obtain ⟨N₀, hN₀⟩ := hε₀_prop ε hε_pos ((min_le_right _ _).trans_lt (half_lt_self hε₀))
    let st : ℝ≥0 := s + Real.toNNReal θ
    have hst_zero : altBSMeasure F Φ H (st : ℝ) (5 * ε) = 0 := by
      rw [show (st : ℝ) = (s : ℝ) + θ by dsimp only [st]; rw [NNReal.coe_add,
        Real.coe_toNNReal θ hθ.le], altBSMeasure_def, ENNReal.iSup_eq_zero]; intro N
      exact nonpos_iff_eq_zero.mp
        ((altBSPremeasure_mono_horizon F Φ H ((s : ℝ) + θ) (5 * ε) (le_max_left N N₀)).trans
          ((hN₀ (max N N₀) (le_max_right N N₀)).1.trans_eq (hs0 (max N N₀))))
    have h5ε : altBSScaleDim F Φ H (5 * ε) ≤ (st : ℝ≥0∞) := by
      rw [altBSScaleDim_def]; exact iInf₂_le st hst_zero
    refine (altBSScaleDim_antitone_radius F Φ H
      (by have : ε ≤ r / 5 := min_le_left _ _; linarith)).trans (h5ε.trans_eq ?_)
    dsimp only [st]; rw [ENNReal.coe_add, ENNReal.ofReal]
  have htend : Tendsto (fun k : ℕ ↦ (s : ℝ≥0∞) + ENNReal.ofReal (1 / ((k : ℝ) + 1)))
      atTop (𝓝 ((s : ℝ≥0∞) + 0)) := tendsto_const_nhds.add <| by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
  rw [add_zero] at htend; exact (ge_of_tendsto htend (Eventually.of_forall fun k : ℕ ↦
    h_add_θ (1 / ((k : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos k)))).trans hw_lt.le

end EquivalenceWithBS

section DynamicalFrostman

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

/-- Finiteness of `weightedBSPremeasure F Φ (Set.indicator K 1) s N ε` for compact `K`. -/
theorem weightedBSPremeasure_indicator_lt_top_of_isCompact [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) {K : Set X} (hK : IsCompact K) (s : ℝ) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) : weightedBSPremeasure F Φ (Set.indicator K 1) s N ε < ⊤ := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : X ↦ actionBowenBall (F N : Set G) x ε)
    (fun x ↦ isOpen_actionBowenBall (F N).finite_toSet x ε)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_actionBowenBall_self (F N : Set G) x hε⟩)
  let e : Fin t.card ≃ t := (Finset.equivFin t).symm
  let u : ℕ → Option (X × ℕ × ℝ≥0) := fun k ↦
    if hk : k < t.card then some ((e ⟨k, hk⟩).1, N, 1) else none
  rw [weightedBSPremeasure_eq_wOptionPre]
  refine (iInf_le_of_le u (iInf₂_le (fun k p hp ↦ by
    dsimp only [u] at hp; split_ifs at hp with hk; cases hp; exact ⟨le_rfl, zero_lt_one⟩)
    fun z ↦ by
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz, Pi.one_apply, ENNReal.ofReal_one]
        obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht hz); obtain ⟨k, hk⟩ := e.surjective ⟨x, hxt⟩
        exact le_trans
          (by simp [wOptionTerm, u, k.2, congrArg Subtype.val hk, Set.indicator_of_mem hzx])
          (le_tsum (fun j ↦ wOptionTerm F ε (u j) z) k.1)
      · rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]; exact zero_le)).trans_lt ?_
  dsimp only [wOptionCost, u]; rw [tsum_eq_sum (s := Finset.range t.card) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hk)]]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ by split_ifs <;> simp
private lemma weightedBSPremeasure_pos_smul (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g : X → ℝ)
    {a : ℝ} (ha : 0 < a) (s : ℝ) (N : ℕ) (ε : ℝ) : weightedBSPremeasure F Φ (a • g) s N ε =
      ENNReal.ofReal a * weightedBSPremeasure F Φ g s N ε := by
  have hge : ∀ (c : ℝ) (hc : 0 < c) (h : X → ℝ),
      ENNReal.ofReal c * weightedBSPremeasure F Φ h s N ε ≤
        weightedBSPremeasure F Φ (c • h) s N ε := fun c hc h ↦ by
    let c₀ : ℝ≥0 := ⟨c, hc.le⟩; have hc₀_ne : c₀ ≠ 0 := NNReal.coe_ne_zero.mp hc.ne'
    have hc_coe : ENNReal.ofReal c = (c₀ : ℝ≥0∞) := by rw [ENNReal.ofReal_eq_coe_nnreal hc.le]; rfl
    rw [weightedBSPremeasure_eq_wOptionPre, weightedBSPremeasure_eq_wOptionPre]
    nth_rw 2 [wOptionPre]; refine le_iInf fun v ↦ le_iInf fun hvN ↦ le_iInf fun hvcov ↦ ?_
    let u : ℕ → Option (X × ℕ × ℝ≥0) := fun i ↦ (v i).map fun p ↦ (p.1, p.2.1, c₀⁻¹ * p.2.2)
    have huN : ∀ i q, u i = some q → N ≤ q.2.1 ∧ 0 < q.2.2 := fun i q hq ↦ by
      simp only [u, Option.map_eq_some_iff] at hq; rcases hq with ⟨p, hi, rfl⟩
      exact ⟨(hvN i p hi).1, mul_pos (inv_pos.mpr hc) (hvN i p hi).2⟩
    have hucov : ∀ z : X, ENNReal.ofReal (h z) ≤ ∑' i : ℕ, wOptionTerm F ε (u i) z := fun z ↦ by
      rw [show ENNReal.ofReal (h z) = (c₀⁻¹ : ℝ≥0∞) * ENNReal.ofReal ((c • h) z) by
        rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc.le, hc_coe, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc₀_ne) ENNReal.coe_ne_top, one_mul],
        show (∑' i : ℕ, wOptionTerm F ε (u i) z) =
          (c₀⁻¹ : ℝ≥0∞) * ∑' i : ℕ, wOptionTerm F ε (v i) z by
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun i ↦ ?_; cases hi : v i with
          | none => simp [wOptionTerm, u, hi]
          | some p =>
            by_cases hz : z ∈ actionBowenBall (F p.2.1 : Set G) p.1 ε
            · simp only [u, hi, Option.map_some, wOptionTerm, Set.indicator_of_mem hz,
                ENNReal.coe_mul, ENNReal.coe_inv hc₀_ne]
            · simp [u, hi, wOptionTerm, Set.indicator_of_notMem hz]]
      exact mul_le_mul_of_nonneg_left (hvcov z) zero_le
    refine (mul_le_mul_of_nonneg_left (iInf_le_of_le u (iInf₂_le huN hucov)) zero_le).trans_eq ?_
    dsimp only [wOptionCost, u]; rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun i ↦ ?_
    cases hi : v i with | none => simp | some p =>
      simp only [Option.map_some, hc_coe, ← mul_assoc, ← ENNReal.coe_mul,
        mul_inv_cancel₀ hc₀_ne, one_mul]
  refine le_antisymm ?_ (hge a ha g)
  have hinv := hge a⁻¹ (inv_pos.mpr ha) (a • g); rw [inv_smul_smul₀ ha.ne' g] at hinv
  refine (mul_le_mul_of_nonneg_left hinv zero_le).trans_eq' ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
private lemma weightedBSPremeasure_add_le (F : ℕ → Finset G) (Φ : C(X, ℝ)) (g₁ g₂ : X → ℝ)
    (s : ℝ) (N : ℕ) (ε : ℝ) : weightedBSPremeasure F Φ (g₁ + g₂) s N ε ≤
      weightedBSPremeasure F Φ g₁ s N ε + weightedBSPremeasure F Φ g₂ s N ε := by
  simp_rw [weightedBSPremeasure_eq_wOptionPre]; nth_rw 2 [wOptionPre]; simp_rw [ENNReal.iInf_add]
  refine le_iInf fun u₁ ↦ le_iInf fun hu₁N ↦ le_iInf fun hu₁cov ↦ ?_
  nth_rw 2 [wOptionPre]; simp_rw [ENNReal.add_iInf]
  refine le_iInf fun u₂ ↦ le_iInf fun hu₂N ↦ le_iInf fun hu₂cov ↦ ?_
  let v : ℕ → Option (X × ℕ × ℝ≥0) := fun k ↦ Sum.elim u₁ u₂ (Equiv.natSumNatEquivNat.symm k)
  refine (iInf_le_of_le v (iInf₂_le (fun k p hp ↦ by
    dsimp only [v] at hp; cases hs_eq : Equiv.natSumNatEquivNat.symm k with
    | inl i => rw [hs_eq, Sum.elim_inl] at hp; exact hu₁N i p hp
    | inr j => rw [hs_eq, Sum.elim_inr] at hp; exact hu₂N j p hp) fun z ↦ by
    rw [Pi.add_apply, (Equiv.natSumNatEquivNat.symm.tsum_eq
      (fun x : ℕ ⊕ ℕ ↦ wOptionTerm F ε (Sum.elim u₁ u₂ x) z)).trans
      (CompleteLattice.summable.tsum_sum CompleteLattice.summable)]
    exact ENNReal.ofReal_add_le.trans (add_le_add (hu₁cov z) (hu₂cov z)))).trans_eq ?_
  dsimp only [wOptionCost, v]
  exact (Equiv.natSumNatEquivNat.symm.tsum_eq (fun x : ℕ ⊕ ℕ ↦ match Sum.elim u₁ u₂ x with
    | none => (0 : ℝ≥0∞) | some p => (p.2.2 : ℝ≥0∞) * ENNReal.ofReal
        (Real.exp (-s * supOrbitPotentialSum (F p.2.1) Φ p.1 ε)))).trans
    (CompleteLattice.summable.tsum_sum CompleteLattice.summable)

/-- **Dynamical Frostman lemma** for weighted BS premeasure: if `K` is compact and
`0 < weightedBSPremeasure F Φ (Set.indicator K 1) s N ε`, there exists a Borel probability measure
`μ` with `μ K = 1` satisfying the Frostman Bowen-ball upper bound at scale `ε` for all `n ≥ N`. -/
theorem exists_probabilityMeasure_actionBowenBall_le_of_weightedBSPremeasure_pos
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) {K : Set X} (hK : IsCompact K) {s : ℝ} {N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hpos : 0 < weightedBSPremeasure F Φ (Set.indicator K 1) s N ε) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ K = 1 ∧ ∀ (x : X) {n : ℕ}, N ≤ n →
        μ (actionBowenBall (F n : Set G) x ε) ≤
          ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F n) Φ x ε)) /
            weightedBSPremeasure F Φ (Set.indicator K 1) s N ε := by
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
    rw [weightedBSPremeasure_eq_wOptionPre,
      wOptionPre_indicator_nonpos F ∅ (fun _ h ↦ False.elim h)] at hpos; exact lt_irrefl 0 hpos
  let w₀ : ℝ≥0∞ := weightedBSPremeasure F Φ (Set.indicator K 1) s N ε
  have hw₀_lt_top : w₀ < ⊤ := weightedBSPremeasure_indicator_lt_top_of_isCompact F Φ hK s N hε
  let c : ℝ := w₀.toReal; have hc_pos : 0 < c := ENNReal.toReal_pos hpos.ne' hw₀_lt_top.ne
  have hofReal_c : ENNReal.ofReal c = w₀ := ENNReal.ofReal_toReal hw₀_lt_top.ne
  let p : C(X, ℝ) → ℝ := fun f ↦ (weightedBSPremeasure F Φ (Set.indicator K f) s N ε).toReal / c
  have hp_lt_top : ∀ f : C(X, ℝ), weightedBSPremeasure F Φ (Set.indicator K f) s N ε < ⊤ :=
      fun f ↦ by
    have hsmul := weightedBSPremeasure_pos_smul F Φ (Set.indicator K 1)
      (by positivity : 0 < ‖f‖ + 1) s N ε
    rw [show (‖f‖ + 1) • Set.indicator K (1 : X → ℝ) = fun z ↦ (‖f‖ + 1) * Set.indicator K 1 z
      from rfl] at hsmul
    exact (weightedBSPremeasure_mono_fn F Φ (fun z ↦ by
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Pi.one_apply, mul_one]
        linarith [(le_abs_self (f z)).trans
          ((Real.norm_eq_abs (f z)).symm.le.trans (ContinuousMap.norm_coe_le_norm f z))]
      · simp [Set.indicator_of_notMem hz]) s N ε).trans_lt
      (hsmul ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw₀_lt_top)
  have hp_hom : ∀ a : ℝ, 0 < a → ∀ f : C(X, ℝ), p (a • f) = a * p f := fun a ha f ↦ by
    dsimp only [p]; rw [show Set.indicator K (a • f) = a • Set.indicator K f from
      funext fun z ↦ by by_cases hz : z ∈ K <;> simp [hz],
      weightedBSPremeasure_pos_smul F Φ (Set.indicator K f) ha s N ε,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, mul_div_assoc]
  have hp_add : ∀ f₁ f₂ : C(X, ℝ), p (f₁ + f₂) ≤ p f₁ + p f₂ := fun f₁ f₂ ↦ by
    dsimp only [p]; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hc_pos.le
    rw [show Set.indicator K (f₁ + f₂) = Set.indicator K f₁ + Set.indicator K f₂ from
      funext fun z ↦ by by_cases hz : z ∈ K <;> simp [hz],
      ← ENNReal.toReal_add (hp_lt_top f₁).ne (hp_lt_top f₂).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hp_lt_top f₁).ne, (hp_lt_top f₂).ne⟩)
      (weightedBSPremeasure_add_le F Φ (Set.indicator K f₁) (Set.indicator K f₂) s N ε)
  have hp_nonpos : ∀ f : C(X, ℝ), (∀ x ∈ K, f x ≤ 0) → p f = 0 := fun f hf ↦ by
    dsimp only [p]; rw [weightedBSPremeasure_eq_wOptionPre, wOptionPre_indicator_nonpos F K hf,
      ENNReal.toReal_zero, zero_div]
  have h0_proof : ∀ t : ℝ, t • (1 : C(X, ℝ)) = 0 → (RingHom.id ℝ) t • (1 : ℝ) = 0 := fun t ht ↦ by
    obtain ⟨x₀, _⟩ := hK_ne; have h1 := DFunLike.congr_fun ht x₀; simp at h1; simp [h1]
  let f₀ : C(X, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' (1 : C(X, ℝ)) (1 : ℝ) h0_proof
  obtain ⟨L, hL_ext, hL_le⟩ := exists_extension_of_le_sublinear f₀ p hp_hom hp_add fun y ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp y.2
    have hmem : t • (1 : C(X, ℝ)) ∈ f₀.domain := ht ▸ y.2
    have hval : f₀ y = t := by
      rw [show y = ⟨t • (1 : C(X, ℝ)), hmem⟩ from Subtype.ext ht.symm]
      change (LinearPMap.mkSpanSingleton' (1 : C(X, ℝ)) (1 : ℝ) h0_proof) ⟨t • 1, hmem⟩ = t
      rw [LinearPMap.mkSpanSingleton'_apply (1 : C(X, ℝ)) (1 : ℝ) h0_proof t hmem]; simp
    rw [hval, ← ht]; rcases le_or_gt t 0 with ht_le | ht_pos
    · linarith [hp_nonpos (t • (1 : C(X, ℝ))) fun x _ ↦ by simp [ht_le]]
    · rw [hp_hom t ht_pos 1, show p 1 = 1 from div_self hc_pos.ne', mul_one]
  have hL1 : L 1 = 1 := (hL_ext ⟨1, Submodule.mem_span_singleton_self 1⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self (1 : C(X, ℝ)) (1 : ℝ) h0_proof _)
  obtain ⟨μ, hμ_prob, hμ_reg, hμ_int⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by rw [hL1]; exact zero_lt_one)
      fun h hh ↦ by
        have hneg := (hL_le (-h)).trans_eq (hp_nonpos (-h) fun x _ ↦ by simpa using hh x)
        rw [map_neg] at hneg; linarith
  have h_compact_le : ∀ (E : Set X) (f : C(X, ℝ)), IsCompact E → Set.EqOn f 1 E →
      (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) → (μ E).toReal ≤ L f := fun E f hE hfE hfIcc ↦ by
    rw [← div_one (L f), ← hL1, ← hμ_int f, ← show ∫ z, E.indicator (fun _ : X ↦ (1 : ℝ)) z ∂μ =
      (μ E).toReal by rw [MeasureTheory.integral_indicator_const 1 hE.isClosed.measurableSet,
        smul_eq_mul, mul_one, measureReal_def]]
    exact integral_mono ((integrableOn_const (hs := measure_ne_top μ E)).integrable_indicator
      hE.isClosed.measurableSet) (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace f)) fun z ↦ by
      by_cases hz : z ∈ E <;> [exact (Set.indicator_of_mem hz _).trans_le (hfE hz).ge;
        exact (Set.indicator_of_notMem hz _).trans_le (hfIcc z).1]
  refine ⟨μ, hμ_prob, ?_, ?_⟩
  · rw [← prob_compl_eq_zero_iff hK.isClosed.measurableSet,
      hμ_reg.innerRegular.measure_eq_iSup hK.isClosed.isOpen_compl, ENNReal.iSup_eq_zero]
    intro E; rw [ENNReal.iSup_eq_zero]; intro hEK; rw [ENNReal.iSup_eq_zero]; intro hE
    obtain ⟨f, hfK, hfE, hfIcc⟩ := exists_continuous_zero_one_of_isClosed hK.isClosed hE.isClosed
      (Set.disjoint_left.mpr fun x hxK hxE ↦ hEK hxE hxK)
    exact (ENNReal.toReal_eq_zero_iff (μ E)).mp (le_antisymm ((h_compact_le E f hE hfE hfIcc).trans
      ((hL_le f).trans_eq (hp_nonpos f fun z hz ↦ (hfK hz).le))) ENNReal.toReal_nonneg)
      |>.resolve_right (measure_ne_top μ E)
  · intro x n hn; let B : Set X := actionBowenBall (F n : Set G) x ε
    have hB_open : IsOpen B := isOpen_actionBowenBall (F n).finite_toSet x ε
    rw [hμ_reg.innerRegular.measure_eq_iSup hB_open]
    refine iSup₂_le fun E hEB ↦ iSup_le fun hE ↦ ?_
    obtain ⟨f, hfBc, hfE, hfIcc⟩ := exists_continuous_zero_one_of_isClosed
      hB_open.isClosed_compl hE.isClosed (Set.disjoint_left.mpr fun y hyBc hyE ↦ hyBc (hEB hyE))
    let u₀ : ℕ → Option (X × ℕ × ℝ≥0) := fun k ↦ if k = 0 then some (x, n, 1) else none
    have hw_le : weightedBSPremeasure F Φ (Set.indicator K f) s N ε ≤
        ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F n) Φ x ε)) := by
      rw [weightedBSPremeasure_eq_wOptionPre]
      refine (iInf_le_of_le u₀ (iInf₂_le (fun k q hq ↦ by
        dsimp only [u₀] at hq; split_ifs at hq with hk; cases hq; exact ⟨hn, zero_lt_one⟩)
        fun z ↦ by
          by_cases hzB : z ∈ B
          · refine (ENNReal.ofReal_le_ofReal (show Set.indicator K f z ≤ 1 by
              by_cases hzK : z ∈ K <;> simp [hzK, (hfIcc z).2])).trans ?_
            rw [ENNReal.ofReal_one]
            exact le_trans (by simp [wOptionTerm, u₀, B, Set.indicator_of_mem hzB])
              (le_tsum (fun k ↦ wOptionTerm F ε (u₀ k) z) 0)
          · rw [show Set.indicator K f z = 0 by
              by_cases hzK : z ∈ K <;> simp [hzK, hfBc hzB], ENNReal.ofReal_zero]; exact zero_le
        )).trans_eq ?_
      dsimp only [wOptionCost, u₀]; rw [tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp
    have hpf_le : p f ≤ Real.exp (-s * supOrbitPotentialSum (F n) Φ x ε) / c := by
      dsimp only [p]; refine div_le_div_of_nonneg_right ?_ hc_pos.le
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_le
      rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E),
      show weightedBSPremeasure F Φ (Set.indicator K 1) s N ε = ENNReal.ofReal c from
        hofReal_c.symm, ← ENNReal.ofReal_div_of_pos hc_pos]
    exact ENNReal.ofReal_le_ofReal (((h_compact_le E f hE hfE hfIcc).trans (hL_le f)).trans hpf_le)

/-- Center-evaluated corollary of the dynamical Frostman lemma when `0 ≤ s`. -/
theorem exists_probabilityMeasure_actionBowenBall_le_of_weightedBSPremeasure_pos'
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) {K : Set X} (hK : IsCompact K) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hpos : 0 < weightedBSPremeasure F Φ (Set.indicator K 1) s N ε) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ K = 1 ∧ ∀ (x : X) {n : ℕ}, N ≤ n →
        μ (actionBowenBall (F n : Set G) x ε) ≤
          ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F n) Φ x)) /
            weightedBSPremeasure F Φ (Set.indicator K 1) s N ε := by
  obtain ⟨μ, hμ_prob, hμK, hμ_bound⟩ :=
    exists_probabilityMeasure_actionBowenBall_le_of_weightedBSPremeasure_pos F Φ hK hε hpos
  exact ⟨μ, hμ_prob, hμK, fun x n hn ↦ (hμ_bound x hn).trans (ENNReal.div_le_div_right
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (orbitPotentialSum_le_supOrbitPotentialSum_self (F n) Φ x hε) (neg_nonpos.mpr hs)))) _)⟩
end DynamicalFrostman

end Papers.arxiv_2507_00703
