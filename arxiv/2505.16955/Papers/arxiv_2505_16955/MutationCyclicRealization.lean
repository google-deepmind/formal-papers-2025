module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2505_16955.AcyclicityAndUpperBound
public import Papers.arxiv_2505_16955.GeometricModels

/-!
# Mutation-Cyclic Hyperbolic Point Realization (`[FT2017, Theorem 3.6]`)

Proves from first principles under standard Lean axioms the mutation-cyclic geometric realization
classification cited at the beginning of Section 3 (`main.tex` lines 649--666) of
`arXiv:2505.16955v3` (`[FT2017, Theorem 3.6]`):

- Every `hyperbolicPointQuiver a₀ a₁ a₂` is mutation-cyclic (`¬ IsMutationAcyclic`), because every
  vertex mutation acts by a hyperbolic $\pi$-rotation on `hyperboloid E` up to global sign flip.
- Conversely, every mutation-cyclic skew-symmetric `3 × 3` real quiver satisfies
  `markovConstant B ≤ 4` and `2 ≤ minWeight B`, and is realized up to vertex relabeling and sign
  flip as `hyperbolicPointQuiver a₀ a₁ a₂` for three points
  `a₀, a₁, a₂ : hyperboloid (EuclideanSpace ℝ (Fin 2))`.
- Combining `[FT2017, Theorem 3.6]` with Cases (i) and (ii) (`GeometricModels.lean`) yields the
  complete alternative geometric proof of Theorem 1.1 for mutation-cyclic quivers
  (`isMutationBounded_iff_of_not_isMutationAcyclic_geometric`).

## Main declarations

- `Papers.arxiv_2505_16955.orderedMatrixMutation_hyperbolicPointQuiver_two`
- `Papers.arxiv_2505_16955.not_isMutationAcyclic_hyperbolicPointQuiver`
- `Papers.arxiv_2505_16955.markovConstant_le_four_and_two_le_minWeight_of_not_isMutationAcyclic`
- `Papers.arxiv_2505_16955.exists_hyperbolicPointQuiver_of_not_isMutationAcyclic`
- `Papers.arxiv_2505_16955.not_isMutationAcyclic_iff_exists_hyperbolicPointQuiver`
- `Papers.arxiv_2505_16955.isMutationBounded_iff_of_not_isMutationAcyclic_geometric`

## Source correspondence

- `main.tex` lines 649--666 (`[FT2017, Theorem 3.6]` and Cases (i)--(ii)):
  `not_isMutationAcyclic_iff_exists_hyperbolicPointQuiver`,
  `isMutationBounded_iff_of_not_isMutationAcyclic_geometric`.
-/

public section

namespace Papers.arxiv_2505_16955

open Filter Matrix Set TauCeti TauCeti.Hyperboloid
open scoped ENNReal RealInnerProductSpace Topology

/-- Mutating `hyperbolicPointQuiver a₀ a₁ a₂` at vertex `2` reflects `a₁` across `a₂` and negates
all arrows. -/
theorem orderedMatrixMutation_hyperbolicPointQuiver_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a₀ a₁ a₂ : hyperboloid E) :
    (hyperbolicPointQuiver a₀ a₁ a₂).orderedMatrixMutation 2 =
      -hyperbolicPointQuiver a₀ (hyperboloidPointReflect a₂ a₁) a₂ := by
  have hq : 0 ≤ hyperbolicPointWeight a₁ a₂ :=
    le_trans (by norm_num) (two_le_hyperbolicPointWeight a₁ a₂)
  have hr : 0 ≤ hyperbolicPointWeight a₂ a₀ :=
    le_trans (by norm_num) (two_le_hyperbolicPointWeight a₂ a₀)
  have hw12 : hyperbolicPointWeight (hyperboloidPointReflect a₂ a₁) a₂ =
      hyperbolicPointWeight a₁ a₂ := by
    rw [hyperbolicPointWeight_comm, hyperbolicPointWeight_def,
      hyperboloidDist_self_hyperboloidPointReflect, hyperbolicPointWeight_comm,
      hyperbolicPointWeight_def]
  have hw01 : hyperbolicPointWeight a₀ (hyperboloidPointReflect a₂ a₁) =
      hyperbolicPointWeight a₁ a₂ * hyperbolicPointWeight a₂ a₀ - hyperbolicPointWeight a₀ a₁ := by
    rw [hyperbolicPointWeight_hyperboloidPointReflect, hyperbolicPointWeight_comm a₀ a₂,
      hyperbolicPointWeight_comm a₂ a₁]
    ring
  rw [hyperbolicPointQuiver_def, orderedMatrixMutation_cyclicQuiverMatrix_two hq hr,
    hyperbolicPointQuiver_def, hw01, hw12, cyclicQuiverMatrix_def, neg_signedQuiverMatrix]
  congr 1 <;> ring

/-- Every `hyperbolicPointQuiver a₀ a₁ a₂` is mutation-cyclic (`¬ IsMutationAcyclic`). -/
theorem not_isMutationAcyclic_hyperbolicPointQuiver {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a₀ a₁ a₂ : hyperboloid E) :
    ¬ (hyperbolicPointQuiver a₀ a₁ a₂).IsMutationAcyclic := by
  have horb : ∀ (w : List (Fin 3)) (b₀ b₁ b₂ : hyperboloid E) (s : Bool),
      ∃ (c₀ c₁ c₂ : hyperboloid E) (t : Bool),
        (if s then -hyperbolicPointQuiver b₀ b₁ b₂
          else hyperbolicPointQuiver b₀ b₁ b₂).orderedMatrixAtWord w =
          if t then -hyperbolicPointQuiver c₀ c₁ c₂ else hyperbolicPointQuiver c₀ c₁ c₂ := by
    intro w
    induction w with
    | nil => intro b₀ b₁ b₂ s; exact ⟨b₀, b₁, b₂, s, by simp⟩
    | cons k w ih =>
      intro b₀ b₁ b₂ s
      rw [orderedMatrixAtWord_cons]
      have hstep : ∃ d₀ d₁ d₂ : hyperboloid E,
          (hyperbolicPointQuiver b₀ b₁ b₂).orderedMatrixMutation k =
            -hyperbolicPointQuiver d₀ d₁ d₂ := by
        fin_cases k
        · exact ⟨b₀, hyperboloidPointReflect b₀ b₁, b₂,
            orderedMatrixMutation_hyperbolicPointQuiver_zero b₀ b₁ b₂⟩
        · exact ⟨hyperboloidPointReflect b₁ b₀, b₁, b₂,
            orderedMatrixMutation_hyperbolicPointQuiver_one b₀ b₁ b₂⟩
        · exact ⟨b₀, hyperboloidPointReflect b₂ b₁, b₂,
            orderedMatrixMutation_hyperbolicPointQuiver_two b₀ b₁ b₂⟩
      obtain ⟨d₀, d₁, d₂, hd⟩ := hstep
      cases s with
      | false =>
        simpa only [Bool.false_eq_true, ↓reduceIte, hd] using ih d₀ d₁ d₂ true
      | true =>
        simpa only [Bool.false_eq_true, ↓reduceIte, orderedMatrixMutation_neg, hd, neg_neg] using
          ih d₀ d₁ d₂ false
  rw [isMutationAcyclic_def]
  rintro ⟨B', hB'_mem, hacyc⟩
  obtain ⟨w, rfl⟩ := mem_orderedMutationClass_iff.mp hB'_mem
  obtain ⟨c₀, c₁, c₂, t, ht⟩ := horb w a₀ a₁ a₂ false
  simp only [Bool.false_eq_true, ↓reduceIte] at ht
  rw [ht] at hacyc
  cases t with
  | false =>
    exact not_isAcyclicWeightedQuiver_iff.mpr (isCyclicWeightedQuiver_hyperbolicPointQuiver _ _ _)
      hacyc
  | true =>
    exact not_isAcyclicWeightedQuiver_iff.mpr
      ((isCyclicWeightedQuiver_neg_iff (skewSymm_hyperbolicPointQuiver _ _ _)).mpr
        (isCyclicWeightedQuiver_hyperbolicPointQuiver _ _ _)) hacyc

private lemma cyclicMarkov_le_four_of_two_mul_le {p q r : ℝ}
    (hr0 : 0 < r) (hrq : r ≤ q) (hqp : q ≤ p) (h2p : 2 * p ≤ q * r) :
    cyclicMarkov p q r ≤ 4 := by
  have hq0 : 0 < q := hr0.trans_le hrq
  have hr2 : 2 ≤ r := by nlinarith
  have hq_quad : 0 ≤ q ^ 2 - r - 2 := by
    have : r ^ 2 - r - 2 = (r - 2) * (r + 1) := by ring
    nlinarith
  have hid : 4 - cyclicMarkov p q r =
      (p - q) * (q * r - p - q) + (r - 2) * (q ^ 2 - r - 2) := by
    rw [cyclicMarkov_def]; ring
  have h1 : 0 ≤ (p - q) * (q * r - p - q) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (r - 2) * (q ^ 2 - r - 2) := mul_nonneg (by linarith) hq_quad
  linarith

private lemma exists_cyclic_descent_step_of_not_isMutationAcyclic
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) (hnacyc : ¬ A.IsMutationAcyclic)
    (hC4 : 4 < markovConstant A) :
    ∃ A' ∈ A.orderedMutationClass,
      maxWeight A' + midWeight A' + minWeight A' =
        maxWeight A + midWeight A + minWeight A -
          (2 * maxWeight A - midWeight A * minWeight A) ∧
      0 < 2 * maxWeight A - midWeight A * minWeight A := by
  have hcyc : A.IsCyclicWeightedQuiver := by
    by_contra hnc; exact hnacyc (not_isCyclicWeightedQuiver_iff.mp hnc).isMutationAcyclic
  obtain ⟨σ, s, hsub⟩ := exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic hA hcyc
  set p := maxWeight A
  set q := midWeight A
  set r := minWeight A
  have hr0 : 0 < r := minWeight_pos_of_isCyclic hA hcyc
  have hrq : r ≤ q := minWeight_le_midWeight A
  have hqp : q ≤ p := midWeight_le_maxWeight A
  have hq0 : 0 < q := hr0.trans_le hrq
  have hCpqr : 4 < cyclicMarkov p q r := by
    rwa [← markovConstant_eq_sorted_of_isCyclic hcyc]
  let M := (cyclicQuiverMatrix p q r).orderedMatrixMutation 2
  have hMeq : M = signedQuiverMatrix (p - q * r) (-q) r :=
    orderedMatrixMutation_cyclicQuiverMatrix_two hq0.le hr0.le
  have hM_in_C : M ∈ (cyclicQuiverMatrix p q r).orderedMutationClass :=
    (cyclicQuiverMatrix p q r).orderedMatrixMutation_mem_orderedMutationClass 2
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    if s then -(M.submatrix σ.symm σ.symm) else M.submatrix σ.symm σ.symm
  have hA₁_mem : A₁ ∈ A.orderedMutationClass := by
    rw [← hsub] at hM_in_C
    have h1 := (mem_orderedMutationClass_submatrix_equiv_iff σ).mp hM_in_C
    cases s with
    | false => simpa [A₁] using h1
    | true =>
      simpa [A₁] using (mem_orderedMutationClass_neg_iff (B := A)).mp (by simpa using h1)
  have hp_lt_qr : p < q * r := by
    by_contra hge
    push Not at hge
    have hM_acyc : M.IsAcyclicWeightedQuiver := by
      rw [hMeq, ← not_isCyclicWeightedQuiver_iff,
        isCyclicWeightedQuiver_fin_three_iff (skewSymm_signedQuiverMatrix _ _ _)]
      simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
        signedQuiverMatrix_two_zero]
      rintro (⟨_, hq', _⟩ | ⟨hx', _, _⟩) <;> linarith
    have hA₁_acyc : A₁.IsAcyclicWeightedQuiver := by
      have hsub_acyc : (M.submatrix σ.symm σ.symm).IsAcyclicWeightedQuiver :=
        (isAcyclicWeightedQuiver_submatrix_equiv_iff σ.symm M).mpr hM_acyc
      have hM_skew : (M.submatrix σ.symm σ.symm)ᵀ = -(M.submatrix σ.symm σ.symm) := by
        rw [transpose_submatrix,
          skewSymm_orderedMatrixMutation (skewSymm_cyclicQuiverMatrix p q r) 2]; rfl
      cases s with
      | false => simpa [A₁] using hsub_acyc
      | true => simpa [A₁] using (isAcyclicWeightedQuiver_neg_iff hM_skew).mpr hsub_acyc
    exact hnacyc (isMutationAcyclic_def A |>.mpr ⟨A₁, hA₁_mem, hA₁_acyc⟩)
  have hqr_lt_2p : q * r < 2 * p := by
    by_contra h2p
    push Not at h2p
    linarith [cyclicMarkov_le_four_of_two_mul_le hr0 hrq hqp h2p]
  refine ⟨A₁, hA₁_mem, ?_, by linarith⟩
  have hM_skew : Mᵀ = -M := skewSymm_orderedMatrixMutation (skewSymm_cyclicQuiverMatrix p q r) 2
  have hA₁_sum : maxWeight A₁ + midWeight A₁ + minWeight A₁ =
      maxWeight M + midWeight M + minWeight M := by
    obtain ⟨e1, e2, e3⟩ := sortedWeights_submatrix_equiv hM_skew σ.symm
    cases s <;> simp [A₁, e1, e2, e3]
  rw [hA₁_sum, sum_sortedWeights, hMeq]
  simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two, signedQuiverMatrix_two_zero,
    abs_of_neg (by linarith : p - q * r < 0), abs_neg, abs_of_pos hq0, abs_of_pos hr0]
  ring

/-- Every mutation-cyclic skew-symmetric `3 × 3` real quiver satisfies `markovConstant B ≤ 4` and
`2 ≤ minWeight B` (`main.tex` line 649; `[FT2017, Proposition 3.5 / Theorem 3.6]`). -/
theorem markovConstant_le_four_and_two_le_minWeight_of_not_isMutationAcyclic
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hnacyc : ¬ B.IsMutationAcyclic) :
    markovConstant B ≤ 4 ∧ 2 ≤ minWeight B := by
  have hC_le : markovConstant B ≤ 4 := by
    by_contra hgt4
    push Not at hgt4
    let step (A : {X : Matrix (Fin 3) (Fin 3) ℝ // X ∈ B.orderedMutationClass}) :
        {X : Matrix (Fin 3) (Fin 3) ℝ // X ∈ B.orderedMutationClass} := by
      classical
      have hA_skew : A.1ᵀ = -A.1 := skewSymm_of_mem_orderedMutationClass hB A.2
      have hA_nacyc : ¬ A.1.IsMutationAcyclic := fun h ↦
        hnacyc ((isMutationAcyclic_iff_of_mem A.2).mp h)
      have hA_C : 4 < markovConstant A.1 := by
        rwa [markovConstant_of_mem_orderedMutationClass hB A.2]
      have hex := exists_cyclic_descent_step_of_not_isMutationAcyclic hA_skew hA_nacyc hA_C
      exact ⟨hex.choose,
        (Set.ext_iff.mp (orderedMutationClass_eq_of_mem A.2) hex.choose).mp hex.choose_spec.1⟩
    let seq : ℕ → {X : Matrix (Fin 3) (Fin 3) ℝ // X ∈ B.orderedMutationClass} :=
      fun n ↦ step^[n] ⟨B, B.self_mem_orderedMutationClass⟩
    have hstep_spec (n : ℕ) :
        maxWeight (seq (n + 1)).1 + midWeight (seq (n + 1)).1 + minWeight (seq (n + 1)).1 =
          maxWeight (seq n).1 + midWeight (seq n).1 + minWeight (seq n).1 -
            (2 * maxWeight (seq n).1 - midWeight (seq n).1 * minWeight (seq n).1) ∧
        0 < 2 * maxWeight (seq n).1 - midWeight (seq n).1 * minWeight (seq n).1 := by
      have hAn_skew : (seq n).1ᵀ = -(seq n).1 := skewSymm_of_mem_orderedMutationClass hB (seq n).2
      have hAn_nacyc : ¬ (seq n).1.IsMutationAcyclic := fun h ↦
        hnacyc ((isMutationAcyclic_iff_of_mem (seq n).2).mp h)
      have hAn_C : 4 < markovConstant (seq n).1 := by
        rwa [markovConstant_of_mem_orderedMutationClass hB (seq n).2]
      have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
      rw [hsucc]
      exact (exists_cyclic_descent_step_of_not_isMutationAcyclic hAn_skew hAn_nacyc
        hAn_C).choose_spec.2
    let S : ℕ → ℝ := fun n ↦ maxWeight (seq n).1 + midWeight (seq n).1 + minWeight (seq n).1
    have hS_anti : Antitone S := antitone_nat_of_succ_le fun n ↦ by
      dsimp only [S]; linarith [(hstep_spec n).1, (hstep_spec n).2]
    have hS_bdd : BddBelow (Set.range S) := ⟨0, by
      rintro _ ⟨n, rfl⟩
      linarith [maxWeight_nonneg (seq n).1, midWeight_nonneg (seq n).1,
        minWeight_nonneg (seq n).1]⟩
    have hS_lim : Tendsto S atTop (𝓝 (⨅ n, S n)) := tendsto_atTop_ciInf hS_anti hS_bdd
    have hdiff_zero : Tendsto (fun n ↦ 2 * maxWeight (seq n).1 -
        midWeight (seq n).1 * minWeight (seq n).1) atTop (𝓝 0) := by
      have heq : (fun n ↦ 2 * maxWeight (seq n).1 -
          midWeight (seq n).1 * minWeight (seq n).1) = fun n ↦ S n - S (n + 1) := by
        ext n; dsimp only [S]; linarith [(hstep_spec n).1]
      rw [heq, ← sub_self (⨅ n, S n)]
      exact hS_lim.sub (hS_lim.comp (tendsto_add_atTop_nat 1))
    let box : Set (ℝ × ℝ × ℝ) := Icc 0 (S 0) ×ˢ (Icc 0 (S 0) ×ˢ Icc 0 (S 0))
    have hcpt : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    let tr : ℕ → ℝ × ℝ × ℝ := fun n ↦
      (maxWeight (seq n).1, midWeight (seq n).1, minWeight (seq n).1)
    have htr_mem : ∀ n, tr n ∈ box := fun n ↦ by
      have hle0 : S n ≤ S 0 := hS_anti (Nat.zero_le n)
      have hp0 := maxWeight_nonneg (seq n).1
      have hq0 := midWeight_nonneg (seq n).1
      have hr0 := minWeight_nonneg (seq n).1
      dsimp only [S] at hle0
      exact ⟨⟨hp0, by linarith⟩, ⟨hq0, by linarith⟩, ⟨hr0, by linarith⟩⟩
    obtain ⟨⟨p_inf, q_inf, r_inf⟩, _, φ, hφ_mono, hφ_lim⟩ := hcpt.tendsto_subseq htr_mem
    have hp_lim : Tendsto (fun k ↦ maxWeight (seq (φ k)).1) atTop (𝓝 p_inf) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hq_lim : Tendsto (fun k ↦ midWeight (seq (φ k)).1) atTop (𝓝 q_inf) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
    have hr_lim : Tendsto (fun k ↦ minWeight (seq (φ k)).1) atTop (𝓝 r_inf) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
    have hr_inf0 : 0 ≤ r_inf := ge_of_tendsto' hr_lim fun k ↦ minWeight_nonneg _
    have hrq_inf : r_inf ≤ q_inf := le_of_tendsto_of_tendsto hr_lim hq_lim
      (Eventually.of_forall fun k ↦ minWeight_le_midWeight _)
    have hqp_inf : q_inf ≤ p_inf := le_of_tendsto_of_tendsto hq_lim hp_lim
      (Eventually.of_forall fun k ↦ midWeight_le_maxWeight _)
    have h2p_eq : 2 * p_inf - q_inf * r_inf = 0 := tendsto_nhds_unique
      (((tendsto_const_nhds.mul hp_lim).sub (hq_lim.mul hr_lim)))
      (hdiff_zero.comp hφ_mono.tendsto_atTop)
    have hC_lim : cyclicMarkov p_inf q_inf r_inf = markovConstant B := by
      have hconst : ∀ k, cyclicMarkov (maxWeight (seq (φ k)).1) (midWeight (seq (φ k)).1)
          (minWeight (seq (φ k)).1) = markovConstant B := fun k ↦ by
        have hcyc_k : (seq (φ k)).1.IsCyclicWeightedQuiver := by
          by_contra hnc
          exact hnacyc ((isMutationAcyclic_iff_of_mem (seq (φ k)).2).mp
            (not_isCyclicWeightedQuiver_iff.mp hnc).isMutationAcyclic)
        rw [← markovConstant_eq_sorted_of_isCyclic hcyc_k,
          markovConstant_of_mem_orderedMutationClass hB (seq (φ k)).2]
      have ht : Tendsto (fun k ↦ cyclicMarkov (maxWeight (seq (φ k)).1)
          (midWeight (seq (φ k)).1) (minWeight (seq (φ k)).1)) atTop
          (𝓝 (cyclicMarkov p_inf q_inf r_inf)) := by
        simp only [cyclicMarkov_def]
        exact (((hp_lim.pow 2).add (hq_lim.pow 2)).add (hr_lim.pow 2)).sub
          ((hp_lim.mul hq_lim).mul hr_lim)
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
    rcases eq_or_lt_of_le hr_inf0 with rfl | hr_inf_pos
    · have hp0 : p_inf = 0 := by linarith
      have hq0 : q_inf = 0 := by linarith
      rw [hp0, hq0, cyclicMarkov_def] at hC_lim
      linarith
    · linarith [cyclicMarkov_le_four_of_two_mul_le hr_inf_pos hrq_inf hqp_inf (by linarith)]
  refine ⟨hC_le, ?_⟩
  by_contra hmin_lt
  push Not at hmin_lt
  rcases le_or_gt (maxWeight B) 2 with hmax2 | hmax2
  · have hnorm2 : B.quiverNorm ≤ 2 := by rwa [← maxWeight_eq_quiverNorm hB]
    exact hnacyc (isMutationAcyclic_of_quiverNorm_le_two_of_minWeight_lt_two hB hnorm2 hmin_lt)
  · have hcyc : B.IsCyclicWeightedQuiver := by
      by_contra hnc; exact hnacyc (not_isCyclicWeightedQuiver_iff.mp hnc).isMutationAcyclic
    have hC4 : cyclicMarkov (maxWeight B) (midWeight B) (minWeight B) ≤ 4 := by
      rwa [← markovConstant_eq_sorted_of_isCyclic hcyc]
    set p := maxWeight B
    set q := midWeight B
    set r := minWeight B
    have hr0 : 0 < r := minWeight_pos_of_isCyclic hB hcyc
    have hid1 : cyclicMarkov p q r - 4 = (p - 2) * (p + 2 - q * r) + (q - r) ^ 2 := by
      rw [cyclicMarkov_def]; ring
    have hqr_gt4 : 4 < q * r := by nlinarith [sq_nonneg (q - r)]
    have hq_gt2 : 2 < q := by nlinarith
    have hid2 : (q ^ 2 - 4) * (r ^ 2 - 4) =
        (2 * p - q * r) ^ 2 + 4 * (4 - cyclicMarkov p q r) := by
      rw [cyclicMarkov_def]; ring
    have hneg : (q ^ 2 - 4) * (r ^ 2 - 4) < 0 :=
      mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith)
    nlinarith [sq_nonneg (2 * p - q * r)]

/-- `[FT2017, Theorem 3.6]` existence: every mutation-cyclic skew-symmetric `3 × 3` real quiver is
realized up to vertex relabeling and sign flip as `hyperbolicPointQuiver a₀ a₁ a₂` on
`hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
theorem exists_hyperbolicPointQuiver_of_not_isMutationAcyclic
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hnacyc : ¬ B.IsMutationAcyclic) :
    ∃ (σ : Fin 3 ≃ Fin 3) (s : Bool) (a₀ a₁ a₂ : hyperboloid (EuclideanSpace ℝ (Fin 2))),
      (if s then -B else B).submatrix σ σ = hyperbolicPointQuiver a₀ a₁ a₂ := by
  have hcyc : B.IsCyclicWeightedQuiver := by
    by_contra hnc; exact hnacyc (not_isCyclicWeightedQuiver_iff.mp hnc).isMutationAcyclic
  obtain ⟨hC_le, hmin2⟩ := markovConstant_le_four_and_two_le_minWeight_of_not_isMutationAcyclic hB
    hnacyc
  obtain ⟨σ, s, hsub⟩ := exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic hB hcyc
  set p := maxWeight B
  set q := midWeight B
  set r := minWeight B
  have hrq : r ≤ q := minWeight_le_midWeight B
  have hqp : q ≤ p := midWeight_le_maxWeight B
  have hp2 : 2 ≤ p := hmin2.trans (hrq.trans hqp)
  have hq2 : 2 ≤ q := hmin2.trans hrq
  have hCpqr : cyclicMarkov p q r ≤ 4 := by rwa [← markovConstant_eq_sorted_of_isCyclic hcyc]
  let a₀ : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization 0
  rcases eq_or_lt_of_le hp2 with hp_eq | hp_gt
  · have hq_eq : q = 2 := le_antisymm (hqp.trans hp_eq.symm.le) hq2
    have hr_eq : r = 2 := le_antisymm (hrq.trans hq_eq.le) hmin2
    refine ⟨σ, s, a₀, a₀, a₀, ?_⟩
    rw [hsub, ← hp_eq, hq_eq, hr_eq, hyperbolicPointQuiver_def, hyperbolicPointWeight_self]
  · set c₀₁ := p / 2
    set c₁₂ := q / 2
    set c₂₀ := r / 2
    have hc₀₁_gt : 1 < c₀₁ := by dsimp [c₀₁]; linarith
    have hc₂₀_ge : 1 ≤ c₂₀ := by dsimp [c₂₀]; linarith
    set s₀₁ := Real.sqrt (c₀₁ ^ 2 - 1)
    have hs₀₁_pos : 0 < s₀₁ := Real.sqrt_pos.mpr (by nlinarith)
    have hs₀₁_sq : s₀₁ ^ 2 = c₀₁ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s₀₁, 0]
    let a₁ : hyperboloid (EuclideanSpace ℝ (Fin 2)) := ⟨(c₀₁, v₁), mem_hyperboloid.mpr ⟨by linarith,
      by rw [minkowskiNormSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        Fin.sum_univ_two]
         simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
           conj_trivial]
         nlinarith [hs₀₁_sq]⟩⟩
    set x := (c₀₁ * c₂₀ - c₁₂) / s₀₁
    have hrem : 0 ≤ (4 - cyclicMarkov p q r) / (4 * s₀₁ ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    set y := Real.sqrt ((4 - cyclicMarkov p q r) / (4 * s₀₁ ^ 2))
    have hy_sq : y ^ 2 = (4 - cyclicMarkov p q r) / (4 * s₀₁ ^ 2) := Real.sq_sqrt hrem
    have hxy_sq : x ^ 2 + y ^ 2 = c₂₀ ^ 2 - 1 := by
      dsimp only [x]
      rw [hy_sq]
      have hne : s₀₁ ≠ 0 := hs₀₁_pos.ne'
      field_simp [hne]
      rw [hs₀₁_sq, cyclicMarkov_def]
      dsimp only [c₀₁, c₁₂, c₂₀]
      ring
    let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
    let a₂ : hyperboloid (EuclideanSpace ℝ (Fin 2)) := ⟨(c₂₀, v₂), mem_hyperboloid.mpr ⟨by linarith,
      by rw [minkowskiNormSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        Fin.sum_univ_two]
         simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
           conj_trivial]
         nlinarith [hxy_sq]⟩⟩
    have hw01 : hyperbolicPointWeight a₀ a₁ = p := by
      rw [hyperbolicPointWeight_eq_neg_two_lorentzForm, lorentzForm_apply]
      simp [a₀, a₁, coe_parametrization, c₀₁]; ring
    have hw20 : hyperbolicPointWeight a₂ a₀ = r := by
      rw [hyperbolicPointWeight_eq_neg_two_lorentzForm, lorentzForm_apply]
      simp [a₀, a₂, coe_parametrization, c₂₀]; ring
    have hw12 : hyperbolicPointWeight a₁ a₂ = q := by
      rw [hyperbolicPointWeight_eq_neg_two_lorentzForm, lorentzForm_apply, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp only [a₁, a₂, v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial, mul_zero, add_zero]
      dsimp only [x]
      field_simp [hs₀₁_pos.ne']
      dsimp only [c₁₂]
      ring
    exact ⟨σ, s, a₀, a₁, a₂, by rw [hsub, hyperbolicPointQuiver_def, hw01, hw12, hw20]⟩

/-- `[FT2017, Theorem 3.6]` full characterization: a skew-symmetric `3 × 3` real quiver is
mutation-cyclic if and only if up to vertex relabeling and sign flip it equals
`hyperbolicPointQuiver a₀ a₁ a₂` on `hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
theorem not_isMutationAcyclic_iff_exists_hyperbolicPointQuiver
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    ¬ B.IsMutationAcyclic ↔
      ∃ (σ : Fin 3 ≃ Fin 3) (s : Bool) (a₀ a₁ a₂ : hyperboloid (EuclideanSpace ℝ (Fin 2))),
        (if s then -B else B).submatrix σ σ = hyperbolicPointQuiver a₀ a₁ a₂ := by
  refine ⟨exists_hyperbolicPointQuiver_of_not_isMutationAcyclic hB, ?_⟩
  rintro ⟨σ, s, a₀, a₁, a₂, hsub⟩ hacyc
  have hacyc' : (hyperbolicPointQuiver a₀ a₁ a₂).IsMutationAcyclic := by
    rw [← hsub, isMutationAcyclic_submatrix_equiv_iff]
    cases s with
    | false => exact hacyc
    | true => exact (isMutationAcyclic_neg_iff hB).mpr hacyc
  exact not_isMutationAcyclic_hyperbolicPointQuiver a₀ a₁ a₂ hacyc'

/-- Alternative geometric proof of Theorem 1.1 in the mutation-cyclic case (`main.tex`
lines 649--666): via `[FT2017, Theorem 3.6]` and alternating hyperbolic $\pi$-rotations, a
mutation-cyclic skew-symmetric rank-3 real quiver is mutation-bounded iff it is a Markov quiver,
iff `B.quiverNorm ≤ 2 ∧ markovConstant B ≤ 4`. -/
theorem isMutationBounded_iff_of_not_isMutationAcyclic_geometric
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hnacyc : ¬ B.IsMutationAcyclic) :
    (B.IsMutationBounded ↔ IsMarkovQuiver B) ∧
      (B.IsMutationBounded ↔ B.quiverNorm ≤ 2 ∧ markovConstant B ≤ 4) := by
  obtain ⟨σ, s, a₀, a₁, a₂, hsub⟩ := exists_hyperbolicPointQuiver_of_not_isMutationAcyclic hB hnacyc
  have hbdd_iff : B.IsMutationBounded ↔ (hyperbolicPointQuiver a₀ a₁ a₂).IsMutationBounded := by
    rw [← hsub, isMutationBounded_submatrix_equiv_iff]
    cases s <;> simp
  have hnorm_eq : B.quiverNorm = (hyperbolicPointQuiver a₀ a₁ a₂).quiverNorm := by
    rw [← hsub, quiverNorm_submatrix_equiv]
    cases s <;> simp
  have hmc_eq : markovConstant B = markovConstant (hyperbolicPointQuiver a₀ a₁ a₂) := by
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsub
      rw [← hsub, markovConstant_submatrix_equiv hB σ]
    | true =>
      simp only [↓reduceIte] at hsub
      rw [← hsub, markovConstant_submatrix_equiv (by rw [transpose_neg, hB]) σ,
        markovConstant_neg hB]
  by_cases hcoinc : a₀ = a₁ ∧ a₁ = a₂
  · obtain ⟨hM_eq, hmc4, hbdd⟩ :=
      markovConstant_and_isMutationBounded_of_coincide hcoinc.1 hcoinc.2
    have hBM : IsMarkovQuiver B := by
      have hM0 : IsMarkovQuiver (hyperbolicPointQuiver a₀ a₁ a₂) :=
        hM_eq ▸ isMarkovQuiver_markovQuiver
      rw [isMarkovQuiver_iff_sorted] at hM0 ⊢
      have hcyc : B.IsCyclicWeightedQuiver := by
        by_contra hnc; exact hnacyc (not_isCyclicWeightedQuiver_iff.mp hnc).isMutationAcyclic
      obtain ⟨e1, e2, e3⟩ := sortedWeights_submatrix_equiv
        (show (if s then -B else B)ᵀ = -(if s then -B else B) by cases s <;> simp [hB]) σ
      rw [hsub] at e1 e2 e3
      cases s <;> simp_all
    have hnorm2 : B.quiverNorm ≤ 2 := by
      rw [hnorm_eq, hM_eq, ← maxWeight_eq_quiverNorm skewSymm_markovQuiver,
        (isMarkovQuiver_iff_sorted.mp isMarkovQuiver_markovQuiver).2.1]
    exact ⟨⟨fun _ ↦ hBM, fun _ ↦ hbdd_iff.mpr hbdd⟩,
      ⟨fun _ ↦ ⟨hnorm2, by linarith [hmc_eq, hmc4]⟩, fun _ ↦ hbdd_iff.mpr hbdd⟩⟩
  · have hunbdd : ¬ (hyperbolicPointQuiver a₀ a₁ a₂).IsMutationBounded := by
      by_cases h01 : a₀ = a₁
      · have h12 : a₁ ≠ a₂ := fun h12 ↦ hcoinc ⟨h01, h12⟩
        have hperm : (hyperbolicPointQuiver a₀ a₁ a₂).submatrix perm120 perm120 =
            hyperbolicPointQuiver a₁ a₂ a₀ := by
          rw [hyperbolicPointQuiver_def, hyperbolicPointQuiver_def]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [show perm120 0 = 1 from rfl, show perm120 1 = 2 from rfl,
              show perm120 2 = 0 from rfl]
        rw [← isMutationBounded_submatrix_equiv_iff perm120, hperm]
        exact not_isMutationBounded_hyperbolicPointQuiver h12 a₀
      · exact not_isMutationBounded_hyperbolicPointQuiver h01 a₂
    have hgt2 : 2 < B.quiverNorm := by
      rw [hnorm_eq, lt_quiverNorm_iff]
      by_cases h01 : a₀ = a₁
      · have h12 : a₁ ≠ a₂ := fun h12 ↦ hcoinc ⟨h01, h12⟩
        refine ⟨1, 2, ?_⟩
        simp only [hyperbolicPointQuiver_def, cyclicQuiverMatrix_one_two]
        rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (two_le_hyperbolicPointWeight a₁ a₂))]
        exact two_lt_hyperbolicPointWeight_iff.mpr h12
      · refine ⟨0, 1, ?_⟩
        simp only [hyperbolicPointQuiver_def, cyclicQuiverMatrix_zero_one]
        rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (two_le_hyperbolicPointWeight a₀ a₁))]
        exact two_lt_hyperbolicPointWeight_iff.mpr h01
    have hnM : ¬ IsMarkovQuiver B := fun hM ↦
      (not_le_of_gt hgt2) (by
        rw [← maxWeight_eq_quiverNorm hB, (isMarkovQuiver_iff_sorted.mp hM).2.1])
    exact ⟨⟨fun hb ↦ absurd (hbdd_iff.mp hb) hunbdd, fun hM ↦ absurd hM hnM⟩,
      ⟨fun hb ↦ absurd (hbdd_iff.mp hb) hunbdd, fun ⟨hle, _⟩ ↦ absurd hle (not_le_of_gt hgt2)⟩⟩

end Papers.arxiv_2505_16955
