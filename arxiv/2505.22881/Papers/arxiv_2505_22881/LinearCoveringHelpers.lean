module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungki Im, Wyame Benslimane, Paul Grigas,
   "Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust
   Constraints", arXiv:2505.22881 (v1), https://arxiv.org/abs/2505.22881v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Covering, Discretization, and VC-Shattering Helpers for Linear Predictors

Internal helper lemmas supporting the proof of `costRademacherComplexity_linear_le` in
`Papers.arxiv_2505_22881.GeneralizationBounds`: unit-sphere $\varepsilon$-net construction,
linear halfspace sign-pattern counting via Sauer–Shelah, linear kernel-subspace counting, and
finite-cover Massart Rademacher bounds.
-/

public section

namespace Papers.arxiv_2505_22881

open ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

private abbrev LinVec (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Absolute value of a Rademacher unit `ℤˣ` times a real number. -/
theorem abs_unit_mul_real (u : ℤˣ) (r : ℝ) : |((u : ℤ) : ℝ) * r| = |r| := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Expectation formula for `empiricalRademacherComplexity` over `Fin n → ℤˣ`. -/
theorem empiricalRademacherComplexity_eq_expect {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (s : Fin n → α) :
    empiricalRademacherComplexity ℱ s = 𝔼 ε : Fin n → ℤˣ, sSup ((fun g : α → ℝ ↦
        (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (s i)) '' ℱ) := by
  rw [empiricalRademacherComplexity_def]
  exact congrArg (fun u : Finset (Fin n → ℤˣ) ↦ u.expect _) (by ext; simp)

private lemma sum_Iic_choose_le_pow_add_one (N D : ℕ) :
    ∑ k ∈ Finset.Iic D, N.choose k ≤ (N + 1) ^ D := by
  calc ∑ k ∈ Finset.Iic D, N.choose k
      ≤ ∑ k ∈ Finset.Iic D, D.choose k * N ^ k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hpos : 1 ≤ D.choose k := Nat.choose_pos (Finset.mem_Iic.mp hk)
        calc N.choose k ≤ N ^ k := Nat.choose_le_pow N k
          _ = 1 * N ^ k := (one_mul _).symm
          _ ≤ D.choose k * N ^ k := Nat.mul_le_mul_right _ hpos
    _ = ∑ k ∈ Finset.range (D + 1), N ^ k * 1 ^ (D - k) * D.choose k := by
        rw [Nat.range_succ_eq_Iic]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
    _ = (N + 1) ^ D := (add_pow N 1 D).symm

/-- Sauer–Shelah cardinality bound on the family of strict linear halfspace sign patterns over
a finite index set `ι` and parameter dimension `Fintype.card κ`. -/
theorem card_range_linear_posSet_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → (κ → ℝ)) :
    (Set.range fun b : κ → ℝ ↦
        Finset.univ.filter fun i : ι ↦ 0 < ∑ j : κ, v i j * b j).toFinite.toFinset.card ≤
      (Fintype.card ι + 1) ^ Fintype.card κ := by
  classical
  let posSet : (κ → ℝ) → Finset ι :=
    fun b ↦ Finset.univ.filter fun i : ι ↦ 0 < ∑ j : κ, v i j * b j
  let 𝒜 : Finset (Finset ι) := (Set.range posSet).toFinite.toFinset
  have hvc : 𝒜.vcDim ≤ Fintype.card κ := by
    refine Finset.sup_le fun s hs ↦ ?_
    rw [Finset.mem_shatterer] at hs
    by_contra hlt
    have hcard : Fintype.card κ < s.card := lt_of_not_ge hlt
    have hnot_ind : ¬ LinearIndependent ℝ (fun i : s ↦ v i.1) := by
      intro hind
      have hle := hind.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_pi] at hle
      exact hcard.not_ge hle
    rw [Fintype.not_linearIndependent_iff] at hnot_ind
    obtain ⟨a, hsum, i₀, hi₀⟩ := hnot_ind
    let c : s → ℝ := if 0 < a i₀ then a else -a
    have hc_sum : ∑ i : s, c i • v i.1 = 0 := by
      dsimp only [c]; split_ifs
      · exact hsum
      · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hsum, neg_zero]
    have hc_pos : ∃ i : s, 0 < c i := by
      refine ⟨i₀, ?_⟩
      dsimp only [c]; split_ifs with h
      · exact h
      · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hi₀)
    let t : Finset ι := (s.attach.filter fun i ↦ 0 < c i).image Subtype.val
    have hts : t ⊆ s := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact i.2
    obtain ⟨u, hu𝒜, hsu⟩ := hs hts
    have hu_mem : u ∈ Set.range posSet := (Set.Finite.mem_toFinset _).mp hu𝒜
    obtain ⟨b, rfl⟩ := hu_mem
    have hpos_sum : 0 < ∑ i : s, c i * ∑ j : κ, v i.1 j * b j := by
      refine Finset.sum_pos' (fun i _ ↦ ?_) ?_
      · by_cases hci : 0 < c i
        · have hit : i.1 ∈ t := Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hci⟩, rfl⟩
          have hi_pos : i.1 ∈ posSet b := (Finset.mem_inter.mp (hsu ▸ hit)).2
          have hdot : 0 < ∑ j : κ, v i.1 j * b j := (Finset.mem_filter.mp hi_pos).2
          exact (mul_pos hci hdot).le
        · have hi_not_t : i.1 ∉ t := fun hit ↦ by
            rcases Finset.mem_image.mp hit with ⟨i', hi', heq⟩
            have : i' = i := Subtype.ext heq
            subst this; exact hci (Finset.mem_filter.mp hi').2
          have hi_not_pos : i.1 ∉ posSet b := fun hip ↦
            hi_not_t (hsu ▸ Finset.mem_inter.mpr ⟨i.2, hip⟩)
          have hdot : ∑ j : κ, v i.1 j * b j ≤ 0 := by
            by_contra hlt2
            exact hi_not_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt2⟩)
          exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hci) hdot
      · obtain ⟨i₁, hci₁⟩ := hc_pos
        refine ⟨i₁, Finset.mem_univ _, ?_⟩
        have hit : i₁.1 ∈ t := Finset.mem_image.mpr
          ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hci₁⟩, rfl⟩
        have hi_pos : i₁.1 ∈ posSet b := (Finset.mem_inter.mp (hsu ▸ hit)).2
        exact mul_pos hci₁ (Finset.mem_filter.mp hi_pos).2
    have hzero_sum : ∑ i : s, c i * ∑ j : κ, v i.1 j * b j = 0 := by
      calc ∑ i : s, c i * ∑ j : κ, v i.1 j * b j
          = ∑ i : s, ∑ j : κ, (c i * v i.1 j) * b j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : κ, (∑ i : s, c i * v i.1 j) * b j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hj := congrFun hc_sum j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
            rw [hj, zero_mul]
    linarith
  calc 𝒜.card ≤ 𝒜.shatterer.card := 𝒜.card_le_card_shatterer
    _ ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card ι).choose k := 𝒜.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Finset.Iic (Fintype.card κ), (Fintype.card ι).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ (Fintype.card ι + 1) ^ Fintype.card κ := sum_Iic_choose_le_pow_add_one _ _

/-- Bound `(n + 1)^p` on the number of zero sets `{i | B (x i) = 0}` realized by linear maps
`B : ℝ^p →L[ℝ] ℝ^d` on `n` fixed points `x : Fin n → ℝ^p`. -/
theorem card_range_zeroSet_le {p d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (Set.range fun B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
        Finset.univ.filter fun i : Fin n ↦ B (x i) = 0).toFinite.toFinset.card ≤
      (n + 1) ^ p := by
  classical
  let zeroSet : (LinVec p →L[ℝ] LinVec d) → Finset (Fin n) :=
    fun B ↦ Finset.univ.filter fun i : Fin n ↦ B (x i) = 0
  let 𝒵 : Finset (Finset (Fin n)) := (Set.range zeroSet).toFinite.toFinset
  let spanFilter : Finset (Fin n) → Finset (Fin n) :=
    fun J ↦ Finset.univ.filter fun i : Fin n ↦ x i ∈ Submodule.span ℝ (x '' (J : Set (Fin n)))
  let 𝒥 : Finset (Finset (Fin n)) := Finset.univ.powerset.filter fun J ↦ J.card ≤ p
  have hsub : 𝒵 ⊆ 𝒥.image spanFilter := by
    intro Z hZ
    obtain ⟨B, rfl⟩ := (Set.Finite.mem_toFinset _).mp hZ
    let 𝒞 : Finset (Finset (Fin n)) :=
      (zeroSet B).powerset.filter fun J ↦ LinearIndependent ℝ (fun j : J ↦ x j.1)
    have h𝒞_ne : 𝒞.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
      exact linearIndependent_empty_type
    obtain ⟨J, hJ_mem, hJ_max⟩ := 𝒞.exists_max_image Finset.card h𝒞_ne
    have hJ_sub : J ⊆ zeroSet B := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
    have hJ_ind : LinearIndependent ℝ (fun j : J ↦ x j.1) := (Finset.mem_filter.mp hJ_mem).2
    have hJ_card : J.card ≤ p := by
      have hle := hJ_ind.fintype_card_le_finrank
      rwa [Fintype.card_coe, finrank_euclideanSpace_fin] at hle
    have hJ_mem_𝒥 : J ∈ 𝒥 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hJ_card⟩
    refine Finset.mem_image.mpr ⟨J, hJ_mem_𝒥, ?_⟩
    ext i
    simp only [spanFilter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi_span
      have hker : Submodule.span ℝ (x '' (J : Set (Fin n))) ≤ LinearMap.ker B.toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp (hJ_sub hj)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker hi_span⟩
    · intro hiZ
      by_contra hi_not_span
      have hi_not_J : i ∉ J := fun hiJ ↦
        hi_not_span (Submodule.subset_span ⟨i, hiJ, rfl⟩)
      have h_ins_ind : LinearIndependent ℝ (fun j : ↥(insert i J) ↦ x j.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let ci : ℝ := c ⟨i, Finset.mem_insert_self i J⟩
        let cExt : Fin n → ℝ := fun k ↦ if hk : k ∈ insert i J then c ⟨k, hk⟩ else 0
        have hsum_ins : ∑ j : ↥(insert i J), c j • x j.1 = ∑ k ∈ insert i J, cExt k • x k := by
          rw [← Finset.sum_coe_sort (insert i J)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [cExt]; split_ifs with hj
          · rfl
          · exact False.elim (hj j.2)
        have hsum_J : ∑ j : ↥J, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • x j.1 =
            ∑ k ∈ J, cExt k • x k := by
          rw [← Finset.sum_coe_sort J]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [cExt]
        have hsplit : ∑ j : ↥(insert i J), c j • x j.1 =
            ci • x i + ∑ j : ↥J, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • x j.1 := by
          rw [hsum_ins, Finset.sum_insert hi_not_J, hsum_J]
          simp [cExt, ci]
        have hci0 : ci = 0 := by
          by_contra hne
          have hmem : x i ∈ Submodule.span ℝ (x '' (J : Set (Fin n))) := by
            have hlin : x i = (-ci⁻¹) •
                ∑ j : ↥J, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • x j.1 := by
              have h0 : ci • x i =
                  -∑ j : ↥J, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • x j.1 :=
                eq_neg_of_add_eq_zero_left (hsplit ▸ hc)
              calc x i = ci⁻¹ • (ci • x i) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                _ = (-ci⁻¹) • ∑ j : ↥J, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • x j.1 := by
                    rw [h0, smul_neg, neg_smul]
            rw [hlin]
            refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, j.2, rfl⟩))
          exact hi_not_span hmem
        have hJsum : ∑ j : ↥J, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • x j.1 = 0 := by
          rw [hci0, zero_smul, zero_add] at hsplit; exact hsplit.symm.trans hc
        have hJc := Fintype.linearIndependent_iff.mp hJ_ind _ hJsum
        intro j
        by_cases hji : j.1 = i
        · have hj_eq : j = ⟨i, Finset.mem_insert_self i J⟩ := Subtype.ext hji
          rwa [hj_eq]
        · have hjJ : j.1 ∈ J := (Finset.mem_insert.mp j.2).resolve_left hji
          exact hJc ⟨j.1, hjJ⟩
      have hins_mem : insert i J ∈ 𝒞 := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hiZ, hJ_sub⟩), h_ins_ind⟩
      have hle := hJ_max (insert i J) hins_mem
      rw [Finset.card_insert_of_notMem hi_not_J] at hle
      omega
  have h𝒥_card : 𝒥.card ≤ (n + 1) ^ p := by
    have h𝒥_eq : 𝒥 = (Finset.Iic p).biUnion fun k ↦ Finset.univ.powersetCard k := by
      ext J
      simp only [𝒥, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_powersetCard]
      exact ⟨fun h ↦ ⟨J.card, h, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩
    rw [h𝒥_eq]
    calc ((Finset.Iic p).biUnion fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k).card
        ≤ ∑ k ∈ Finset.Iic p, ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Iic p, n.choose k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.card_powersetCard, Finset.card_fin]
      _ ≤ (n + 1) ^ p := sum_Iic_choose_le_pow_add_one n p
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans h𝒥_card)

/-- Explicit `(1 / n)`-covering net of the Euclidean unit sphere in `ℝ^d` (`d ≥ 1`, `n ≥ 1`),
of cardinality `≤ 2` when `d = 1` and `≤ (3 * n * d)^d` when `d ≥ 2`. -/
theorem exists_unitSphere_net {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n) :
    ∃ U_net : Finset (EuclideanSpace ℝ (Fin d)), U_net.Nonempty ∧
      (∀ u ∈ U_net, ‖u‖ = 1) ∧
      (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        ∃ u ∈ U_net, ‖v - u‖ ≤ 1 / (n : ℝ)) ∧
      ((d = 1 ∧ U_net.card ≤ 2) ∨ (2 ≤ d ∧ U_net.card ≤ (3 * n * d) ^ d)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hd1 : d = 1
  · subst hd1
    let e0 : LinVec 1 := EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨{e0, -e0}, ⟨e0, Finset.mem_insert_self _ _⟩, fun u hu ↦ ?_, fun v hv ↦ ?_,
      Or.inl ⟨rfl, Finset.card_le_two⟩⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp [e0]
      · rw [Finset.mem_singleton.mp hu']; simp [e0]
    · have hnorm_sq : |⟪e0, v⟫| = 1 := by
        have hv_eq : v = ⟪e0, v⟫ • e0 := by
          ext i; rw [Fin.eq_zero i]; simp [e0, EuclideanSpace.inner_single_left]
        have h1 : ‖v‖ = |⟪e0, v⟫| := by
          conv_lhs => rw [hv_eq, norm_smul, Real.norm_eq_abs]
          simp [e0]
        linarith
      rcases abs_eq zero_le_one |>.mp hnorm_sq with hpos | hneg
      · refine ⟨e0, Finset.mem_insert_self _ _, ?_⟩
        have hv_eq : v = e0 := by
          ext i; rw [Fin.eq_zero i]
          simpa [e0, EuclideanSpace.inner_single_left] using hpos
        rw [hv_eq, sub_self, norm_zero]; positivity
      · refine ⟨-e0, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)), ?_⟩
        have hv_eq : v = -e0 := by
          ext i; rw [Fin.eq_zero i]
          simpa [e0, EuclideanSpace.inner_single_left] using hneg
        rw [hv_eq, sub_self, norm_zero]; positivity
  · have hd2 : 2 ≤ d := by omega
    let M : ℕ := Nat.ceil (2 * (n : ℝ) * √(d : ℝ))
    have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
    let gridIdx : LinVec d → (Fin d → Fin M) := fun v k ↦
      ⟨min (M - 1) ⌊((v k + 1) / 2) * (M : ℝ)⌋₊,
        lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)⟩
    let hasRep : (Fin d → Fin M) → Prop := fun idx ↦ ∃ v : LinVec d, ‖v‖ = 1 ∧ gridIdx v = idx
    let U_net : Finset (LinVec d) :=
      (Finset.univ.filter hasRep).image fun idx ↦ if h : hasRep idx then h.choose else 0
    have hM_ge : 2 * (n : ℝ) * √(d : ℝ) ≤ M := Nat.le_ceil _
    have hM_le : M ≤ 3 * n * d := by
      have hceil_lt : (M : ℝ) < 2 * (n : ℝ) * √(d : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hsqrt_le : √(d : ℝ) ≤ d := by
        rw [Real.sqrt_le_iff]
        exact ⟨Nat.cast_nonneg d, by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]⟩
      have h1 : (M : ℝ) < 2 * (n : ℝ) * (d : ℝ) + 1 := lt_of_lt_of_le hceil_lt (by nlinarith)
      have h2 : (1 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
        have : 1 ≤ n * d := Nat.mul_pos hn hd
        exact_mod_cast this
      have h3 : (M : ℝ) < ((3 * n * d : ℕ) : ℝ) := by push_cast; linarith
      exact (Nat.cast_lt.mp h3).le
    have he0_mem : ∃ u ∈ U_net, ‖u‖ = 1 := by
      let e0 : LinVec d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      have hrep : hasRep (gridIdx e0) := ⟨e0, he0_norm, rfl⟩
      refine ⟨if h : hasRep (gridIdx e0) then h.choose else 0,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep⟩), ?_⟩
      simp only [hrep, ↓reduceDIte]; exact hrep.choose_spec.1
    refine ⟨U_net, ⟨he0_mem.choose, he0_mem.choose_spec.1⟩, ?_, ?_, Or.inr ⟨hd2, ?_⟩⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨idx, hidx, rfl⟩
      have hrep : hasRep idx := (Finset.mem_filter.mp hidx).2
      simp only [hrep, ↓reduceDIte]; exact hrep.choose_spec.1
    · intro v hv
      have hrep : hasRep (gridIdx v) := ⟨v, hv, rfl⟩
      let u := if h : hasRep (gridIdx v) then h.choose else 0
      have hu_mem : u ∈ U_net :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep⟩)
      have hu_spec : ‖u‖ = 1 ∧ gridIdx u = gridIdx v := by
        dsimp only [u]; simp only [hrep, ↓reduceDIte]; exact hrep.choose_spec
      refine ⟨u, hu_mem, ?_⟩
      have hcoord : ∀ k : Fin d, |v k - u k| ≤ 1 / ((n : ℝ) * √(d : ℝ)) := fun k ↦ by
        have hbox : ∀ w : LinVec d, ‖w‖ = 1 →
            ((gridIdx w k : ℕ) : ℝ) ≤ ((w k + 1) / 2) * (M : ℝ) ∧
              ((w k + 1) / 2) * (M : ℝ) ≤ ((gridIdx w k : ℕ) : ℝ) + 1 := fun w hw ↦ by
          have hw_le : |w k| ≤ 1 := by
            have h1 := PiLp.norm_apply_le w k
            rw [Real.norm_eq_abs, hw] at h1; exact h1
          have ht_mem : ((w k + 1) / 2) * (M : ℝ) ∈ Icc (0 : ℝ) (M : ℝ) := by
            rcases abs_le.mp hw_le with ⟨hlo, hhi⟩
            constructor <;> nlinarith [show (0 : ℝ) ≤ M by positivity]
          have hfl_le : ⌊((w k + 1) / 2) * (M : ℝ)⌋₊ ≤ M := Nat.floor_le_of_le ht_mem.2
          dsimp only [gridIdx]
          by_cases hlt : ⌊((w k + 1) / 2) * (M : ℝ)⌋₊ ≤ M - 1
          · rw [min_eq_right hlt]
            exact ⟨Nat.floor_le ht_mem.1, (Nat.lt_floor_add_one _).le⟩
          · have heqM : ⌊((w k + 1) / 2) * (M : ℝ)⌋₊ = M := by omega
            have hmin : min (M - 1) ⌊((w k + 1) / 2) * (M : ℝ)⌋₊ = M - 1 := min_eq_left (by omega)
            rw [hmin]
            have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM_pos]; simp
            rw [hM1]
            have hM_le_t : (M : ℝ) ≤ ((w k + 1) / 2) * (M : ℝ) := by
              calc (M : ℝ) = (⌊((w k + 1) / 2) * (M : ℝ)⌋₊ : ℝ) := by exact_mod_cast heqM.symm
                _ ≤ ((w k + 1) / 2) * (M : ℝ) := Nat.floor_le ht_mem.1
            exact ⟨by linarith, by linarith [ht_mem.2]⟩
        obtain ⟨hv1, hv2⟩ := hbox v hv
        obtain ⟨hu1, hu2⟩ := hbox u hu_spec.1
        have hidx_eq : (gridIdx u k : ℕ) = (gridIdx v k : ℕ) :=
          congrArg Fin.val (congrFun hu_spec.2 k)
        rw [hidx_eq] at hu1 hu2
        have hdiff_t : |((v k + 1) / 2) * (M : ℝ) - ((u k + 1) / 2) * (M : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        have hdiff_w : |v k - u k| * (M : ℝ) ≤ 2 := by
          have hMabs : |(M : ℝ)| = (M : ℝ) := abs_of_nonneg (Nat.cast_nonneg M)
          have h2abs : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
          have heq : |((v k + 1) / 2) * (M : ℝ) - ((u k + 1) / 2) * (M : ℝ)| =
              |v k - u k| * (M : ℝ) / 2 := by
            rw [show ((v k + 1) / 2) * (M : ℝ) - ((u k + 1) / 2) * (M : ℝ) =
                (v k - u k) * (M : ℝ) / 2 by ring, abs_div, abs_mul, hMabs, h2abs]
          linarith
        have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
        calc |v k - u k| ≤ 2 / (M : ℝ) := (le_div_iff₀ hM_real_pos).mpr hdiff_w
          _ ≤ 2 / (2 * (n : ℝ) * √(d : ℝ)) := by gcongr
          _ = 1 / ((n : ℝ) * √(d : ℝ)) := by ring
      have hsq_le : ‖v - u‖ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ k : Fin d, ‖(v - u) k‖ ^ 2
            = ∑ k : Fin d, |v k - u k| ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs]
          _ ≤ ∑ _k : Fin d, (1 / ((n : ℝ) * √(d : ℝ))) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
          _ = (d : ℝ) * (1 / ((n : ℝ) * √(d : ℝ))) ^ 2 := by simp
          _ = (1 / (n : ℝ)) ^ 2 := by
              have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
              rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd_pos.le]; field_simp
      have hsqrt_le := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt_le
    · calc U_net.card ≤ (Finset.univ.filter hasRep).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin d → Fin M)).card := Finset.card_filter_le _ _
        _ = M ^ d := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        _ ≤ (3 * n * d) ^ d := Nat.pow_le_pow_left hM_le d

/-- Matrix-entry bilinear expansion of `⟪B x, u⟫` for a continuous linear map
`B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem clm_inner_eq_sum {p d : ℕ}
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪B x, u⟫ = ∑ jk : Fin d × Fin p,
      ((B (EuclideanSpace.single jk.2 (1 : ℝ))) jk.1) * (x jk.2 * u jk.1) := by
  have hx_eq : x = ∑ k : Fin p, x k • EuclideanSpace.single k (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hsum_apply : ∀ (s : Finset (Fin p)) (g : Fin p → LinVec d) (r : Fin d),
      (∑ k ∈ s, g k) r = ∑ k ∈ s, (g k) r := by
    intro s g r
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
  have hBx : ∀ r : Fin d,
      (B x) r = ∑ k : Fin p, (B (EuclideanSpace.single k (1 : ℝ))) r * x k := by
    intro r
    conv_lhs => rw [hx_eq]
    rw [map_sum, hsum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial]
  simp_rw [hBx, Finset.mul_sum]
  symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Massart finite-cover bound on `empiricalRademacherComplexity` for a function class `ℱ`
covered up to `ℓ∞`-error `C₀ / n` by a finite set `𝒩` of size `≤ Bbase ^ (4 * d^2 * p)` and
coordinate bound `Ω`. -/
theorem empiricalRademacherComplexity_le_of_finite_cover {α : Type*} {p d n : ℕ}
    {ℱ : Set (α → ℝ)} (hℱ_ne : ℱ.Nonempty) (hn : 0 < n) {Ω : ℝ} (hΩ : 0 ≤ Ω)
    {Bbase C₀ : ℝ} (hlog_nn : 0 ≤ Real.log Bbase)
    {sample : Fin n → α} {𝒩 : Finset (Fin n → ℝ)} (h𝒩 : 𝒩.Nonempty)
    (hcard : (𝒩.card : ℝ) ≤ Bbase ^ (4 * d ^ 2 * p))
    (hvbdd : ∀ v ∈ 𝒩, ∀ i : Fin n, |v i| ≤ Ω)
    (hnet : ∀ g ∈ ℱ, ∃ v ∈ 𝒩, ∀ i : Fin n, |g (sample i) - v i| ≤ C₀ / (n : ℝ)) :
    empiricalRademacherComplexity ℱ sample ≤
      2 * (d : ℝ) * Ω * √(2 * (p : ℝ) * Real.log Bbase / (n : ℝ)) + C₀ / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt_sup : ∀ ε : Fin n → ℤˣ, sSup ((fun g : α → ℝ ↦
        (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (sample i)) '' ℱ) ≤
      (n : ℝ)⁻¹ * 𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) + C₀ / (n : ℝ) := by
    intro ε; refine csSup_le (hℱ_ne.image _) ?_; rintro _ ⟨g, hg, rfl⟩
    dsimp only; rw [Fintype.card_fin]; obtain ⟨v, hv, hgv⟩ := hnet g hg
    have hsplit : (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (sample i)) =
        (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (sample i) - v i) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have h1 : (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) ≤
        (n : ℝ)⁻¹ * 𝒩.sup' h𝒩 (fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i) :=
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun w : Fin n → ℝ ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i) hv)
        (inv_nonneg.mpr hn_pos.le)
    have h2 : (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (sample i) - v i)) ≤
        C₀ / (n : ℝ) := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (sample i) - v i)|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * (g (sample i) - v i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (C₀ / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              rw [abs_unit_mul_real]; exact hgv i) (inv_nonneg.mpr hn_pos.le)
        _ = C₀ / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    rw [hsplit]; exact add_le_add h1 h2
  have hexp_le : empiricalRademacherComplexity ℱ sample ≤ (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
        𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i)) + C₀ / (n : ℝ) := by
    rw [empiricalRademacherComplexity_eq_expect]
    have hsum_exp : (𝔼 ε : Fin n → ℤˣ,
        ((n : ℝ)⁻¹ * 𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) + C₀ / (n : ℝ))) =
        (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
          𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i)) + C₀ / (n : ℝ) := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    rw [← hsum_exp]; exact Finset.expect_le_expect fun ε _ ↦ hpt_sup ε
  have hR : ∀ v ∈ 𝒩, √(∑ i : Fin n, (v i) ^ 2) ≤ √(n : ℝ) * Ω := fun v hv ↦ by
    have hsum : ∑ i : Fin n, (v i) ^ 2 ≤ (n : ℝ) * Ω ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ (sq_abs (v i)).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hvbdd v hv i) 2)).trans_eq (by simp)
    exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hΩ])
  have hmass := expect_sup'_sum_rademacher_le h𝒩 (by positivity) hR
  have hlog_card : Real.log (𝒩.card : ℝ) ≤ ((4 * d ^ 2 * p : ℕ) : ℝ) * Real.log Bbase :=
    (Real.log_le_log (Nat.cast_pos.mpr h𝒩.card_pos) hcard).trans_eq (Real.log_pow Bbase _)
  have halg :
      (n : ℝ)⁻¹ * ((√(n : ℝ) * Ω) * √(2 * (((4 * d ^ 2 * p : ℕ) : ℝ) * Real.log Bbase))) =
      2 * (d : ℝ) * Ω * √(2 * (p : ℝ) * Real.log Bbase / (n : ℝ)) := by
    have hsq_rad : 2 * (((4 * d ^ 2 * p : ℕ) : ℝ) * Real.log Bbase) =
        (2 * (d : ℝ)) ^ 2 * (2 * (p : ℝ) * Real.log Bbase) := by push_cast; ring
    have hdiv_sqrt : (n : ℝ)⁻¹ * √(n : ℝ) * √(2 * (p : ℝ) * Real.log Bbase) =
        √(2 * (p : ℝ) * Real.log Bbase / (n : ℝ)) := by
      rw [Real.sqrt_div (by positivity)]
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc (n : ℝ)⁻¹ * √(n : ℝ) * √(2 * (p : ℝ) * Real.log Bbase)
          = (√(n : ℝ) * √(n : ℝ))⁻¹ * √(n : ℝ) * √(2 * (p : ℝ) * Real.log Bbase) := by rw [hsq]
        _ = √(2 * (p : ℝ) * Real.log Bbase) / √(n : ℝ) := by field_simp
    rw [hsq_rad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← hdiv_sqrt]; ring
  calc empiricalRademacherComplexity ℱ sample ≤ (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
          𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i)) + C₀ / (n : ℝ) := hexp_le
    _ ≤ (n : ℝ)⁻¹ * ((√(n : ℝ) * Ω) * √(2 * Real.log (𝒩.card : ℝ))) + C₀ / (n : ℝ) := by gcongr
    _ ≤ (n : ℝ)⁻¹ * ((√(n : ℝ) * Ω) *
          √(2 * (((4 * d ^ 2 * p : ℕ) : ℝ) * Real.log Bbase))) + C₀ / (n : ℝ) := by gcongr
    _ = 2 * (d : ℝ) * Ω * √(2 * (p : ℝ) * Real.log Bbase / (n : ℝ)) + C₀ / (n : ℝ) := by rw [halg]

/-- Strong convexity ball containment for any closed ball of radius `R > 0` in a real inner product
space. -/
theorem closedBall_stronglyConvex_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 < R) (c : E) :
    ∀ x ∈ Metric.closedBall c R, ∀ y ∈ Metric.closedBall c R, ∀ t ∈ Icc (0 : ℝ) 1,
      Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ⊆
        Metric.closedBall c R := by
  intro x hx y hy t ht z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy hz ⊢
  let r : ℝ := t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hxy_le : ‖x - y‖ ≤ 2 * R := by
    calc ‖x - y‖ = ‖(x - c) - (y - c)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - c‖ + ‖y - c‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hx hy
      _ = 2 * R := by ring
  have ht_mul : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hr_le : r ≤ R := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc t * (1 - t) * ‖x - y‖ ^ 2 ≤ (1 / 4) * (2 * R) ^ 2 := by gcongr
      _ = R ^ 2 := by ring
      _ ≤ R * (2 * R) := by nlinarith
  have hm_sq : ‖t • x + (1 - t) • y - c‖ ^ 2 =
      t * ‖x - c‖ ^ 2 + (1 - t) * ‖y - c‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
    have hshift : t • x + (1 - t) • y - c = t • (x - c) + (1 - t) • (y - c) := by
      simp only [smul_sub]; module
    have hxy_diff : (x - c) - (y - c) = x - y := sub_sub_sub_cancel_right x y c
    rw [hshift, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht0, abs_of_nonneg ht1, real_inner_smul_left, real_inner_smul_right]
    have hnorm_xy : ‖x - y‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, y - c⟫ + ‖y - c‖ ^ 2 := by
      rw [← hxy_diff, norm_sub_sq_real]
    rw [hnorm_xy]; ring
  have hm_sq_le : ‖t • x + (1 - t) • y - c‖ ^ 2 ≤ (R - r) ^ 2 := by
    have hr_mul : 2 * R * r = t * (1 - t) * ‖x - y‖ ^ 2 := by dsimp [r]; field_simp
    have hxc_sq : ‖x - c‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - c)]
    have hyc_sq : ‖y - c‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (y - c)]
    calc ‖t • x + (1 - t) • y - c‖ ^ 2
        = t * ‖x - c‖ ^ 2 + (1 - t) * ‖y - c‖ ^ 2 - 2 * R * r := by rw [hm_sq, hr_mul]
      _ ≤ t * R ^ 2 + (1 - t) * R ^ 2 - 2 * R * r := by gcongr
      _ = R ^ 2 - 2 * R * r := by ring
      _ ≤ (R - r) ^ 2 := by nlinarith [sq_nonneg r]
  have hm_le : ‖t • x + (1 - t) • y - c‖ ≤ R - r := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (sub_nonneg.mpr hr_le)]
    exact Real.sqrt_le_sqrt hm_sq_le
  calc ‖z - c‖ = ‖(z - (t • x + (1 - t) • y)) + (t • x + (1 - t) • y - c)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖z - (t • x + (1 - t) • y)‖ + ‖t • x + (1 - t) • y - c‖ := norm_add_le _ _
    _ ≤ r + (R - r) := add_le_add hz hm_le
    _ = R := by ring

/-- Vial's normal-cone Lipschitz bound for linear minimization over a strongly convex set. -/
theorem stronglyConvex_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} {T : Set E} (hR : 0 < R)
    (hconv : ∀ x ∈ T, ∀ y ∈ T, ∀ t ∈ Icc (0 : ℝ) 1,
      Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ⊆ T)
    {x₁ x₂ v₁ v₂ : E} (hx₁ : x₁ ∈ T) (hx₂ : x₂ ∈ T) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hmin₁ : IsMinOn (fun w ↦ ⟪v₁, w⟫) T x₁) (hmin₂ : IsMinOn (fun w ↦ ⟪v₂, w⟫) T x₂) :
    ‖x₁ - x₂‖ ≤ (2 * R) * ‖v₁ - v₂‖ := by
  by_cases hx_eq : x₁ = x₂
  · subst hx_eq; rw [sub_self, norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
  have hx_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_eq)
  let r : ℝ := ‖x₁ - x₂‖ ^ 2 / (8 * R)
  have hr_nn : 0 ≤ r := by positivity
  let m : E := (1 / 2 : ℝ) • x₁ + (1 - 1 / 2 : ℝ) • x₂
  have hball : Metric.closedBall m r ⊆ T := by
    have hrad : (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * R) * ‖x₁ - x₂‖ ^ 2 = r := by dsimp [r]; ring
    rw [← hrad]
    exact hconv x₁ hx₁ x₂ hx₂ (1 / 2) ⟨by norm_num, by norm_num⟩
  have hz₁ : m - r • v₁ ∈ T := hball (by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr_nn, hv₁, mul_one])
  have hz₂ : m - r • v₂ ∈ T := hball (by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr_nn, hv₂, mul_one])
  have h1 : 2 * r ≤ ⟪v₁, x₂ - x₁⟫ := by
    have hopt : ⟪v₁, x₁⟫ ≤ ⟪v₁, m - r • v₁⟫ := hmin₁ hz₁
    dsimp only [m] at hopt
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv₁, one_pow, mul_one] at hopt
    rw [inner_sub_right]; linarith
  have h2 : 2 * r ≤ ⟪v₂, x₁ - x₂⟫ := by
    have hopt : ⟪v₂, x₂⟫ ≤ ⟪v₂, m - r • v₂⟫ := hmin₂ hz₂
    dsimp only [m] at hopt
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv₂, one_pow, mul_one] at hopt
    rw [inner_sub_right]; linarith
  have hadd : 4 * r ≤ ⟪v₂ - v₁, x₁ - x₂⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    rw [inner_sub_right] at h1 h2
    linarith
  have hcs : ‖x₁ - x₂‖ ^ 2 / (2 * R) ≤ ‖v₁ - v₂‖ * ‖x₁ - x₂‖ := by
    have h4r : 4 * r = ‖x₁ - x₂‖ ^ 2 / (2 * R) := by dsimp [r]; ring
    calc ‖x₁ - x₂‖ ^ 2 / (2 * R) = 4 * r := h4r.symm
      _ ≤ ⟪v₂ - v₁, x₁ - x₂⟫ := hadd
      _ ≤ ‖v₂ - v₁‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
      _ = ‖v₁ - v₂‖ * ‖x₁ - x₂‖ := by rw [norm_sub_rev]
  have hsq_le : ‖x₁ - x₂‖ * ‖x₁ - x₂‖ ≤ ((2 * R) * ‖v₁ - v₂‖) * ‖x₁ - x₂‖ := by
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hcs
    linarith [show ‖x₁ - x₂‖ ^ 2 = ‖x₁ - x₂‖ * ‖x₁ - x₂‖ from sq _]
  exact le_of_mul_le_mul_right hsq_le hx_pos

end Papers.arxiv_2505_22881
