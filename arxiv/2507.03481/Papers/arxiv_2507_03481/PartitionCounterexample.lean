module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirPouya Moeini, Albert Guillén i
   Fàbregas, "Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent",
   arXiv:2507.03481 (v1), https://arxiv.org/abs/2507.03481. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03481.PartitionCounterexampleBalanced

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample to Fixed-Threshold `lem-partition` without `Z > 0` (`arXiv:2507.03481v3`)

Completes the sub-logarithmic (`0 < R₀ < log 2` with `σ 1 = 0`) erasure-masking lower bound and
combines it with `PartitionCounterexampleBalanced` to prove
`lem_partition_fixed_threshold_zero_bhatt_counterexample`: although
`0 < dualPartitionExp pcPV pcW 1 pcQ < ⊤`, no threshold `R₀ > 0` and permutation
`σ : Equiv.Perm (Fin 2)` independent of `(k, n)` and target `E'` can achieve
`dualPartitionExp pcPV pcW 1 pcQ` via `thresholdPartition`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

section Subcase5

private def binEnt (x : ℝ) : ℝ := -(x * Real.log x + (1 - x) * Real.log (1 - x))

private def klHalf (x : ℝ) : ℝ := Real.log 2 - binEnt x

private lemma binEnt_continuousOn : ContinuousOn binEnt (Set.Ioo 0 1) := by
  refine ContinuousOn.neg (ContinuousOn.add ?_ ?_)
  · exact continuousOn_id.mul (continuousOn_id.log fun _ hx ↦ hx.1.ne')
  · exact (continuousOn_const.sub continuousOn_id).mul
      ((continuousOn_const.sub continuousOn_id).log fun _ hx ↦ by dsimp; linarith [hx.2])

private lemma klHalf_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ klHalf x ∧ klHalf x ≤ (2 * x - 1) ^ 2 := by
  have hx2 : 0 < 2 * x := by linarith
  have h1x : 0 < 1 - x := by linarith
  have h1x2 : 0 < 2 * (1 - x) := by linarith
  have hkl : klHalf x = x * Real.log (2 * x) + (1 - x) * Real.log (2 * (1 - x)) := by
    dsimp only [klHalf, binEnt]
    rw [Real.log_mul (by norm_num) hx0.ne', Real.log_mul (by norm_num) h1x.ne']; ring
  have hub1 := Real.log_le_sub_one_of_pos hx2
  have hub2 := Real.log_le_sub_one_of_pos h1x2
  have hlb1 := Real.log_le_sub_one_of_pos (inv_pos.2 hx2)
  have hlb2 := Real.log_le_sub_one_of_pos (inv_pos.2 h1x2)
  rw [Real.log_inv] at hlb1 hlb2
  have hm1 := mul_le_mul_of_nonneg_left (neg_le.1 hlb1) hx0.le
  have hm2 := mul_le_mul_of_nonneg_left (neg_le.1 hlb2) h1x.le
  rw [show x * -((2 * x)⁻¹ - 1) = x - 1 / 2 by field_simp; ring] at hm1
  rw [show (1 - x) * -((2 * (1 - x))⁻¹ - 1) = (1 - x) - 1 / 2 by field_simp; ring] at hm2
  rw [hkl]
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hub1 hx0.le, mul_le_mul_of_nonneg_left hub2 h1x.le]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h : Real.exp 1 < 2 ^ 2 := lt_trans Real.exp_one_lt_three (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma six_lt_log_999 : (6 : ℝ) < Real.log 999 := by
  have h : Real.exp 6 < 999 := by
    have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ 6 < (3 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
    linarith [show (3 : ℝ) ^ 6 < 999 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 6) h
  rwa [Real.log_exp] at hlog

private lemma subcase5_limit_gap {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    let p : ℝ := 1 / 2 - δ
    let p_bit : ℝ := binEnt p / (3 * Real.log 2)
    (p * Real.log (1000 * p) + (1 - p) * Real.log (1000 / 999 * (1 - p))) +
      3 * klHalf p_bit ≤ pcETrue - 5 * δ := by
  intro p p_bit
  have hp0 : 0 < p := by dsimp only [p]; linarith
  have hp1 : p < 1 := by dsimp only [p]; linarith
  have hkl_p := klHalf_bounds hp0 hp1
  rw [show 2 * p - 1 = -2 * δ by dsimp only [p]; ring] at hkl_p
  have hdp_le : klHalf p ≤ 4 * δ ^ 2 := by linarith [hkl_p.2]
  have hlog2_gt := half_lt_log_two
  have hp_bit_pos : 0 < p_bit := by
    have : klHalf p ≤ 4 / 10000 := hdp_le.trans (by nlinarith)
    have hb_pos : 0 < binEnt p := by dsimp only [klHalf] at this; linarith
    exact div_pos hb_pos (by linarith)
  have hp_bit_lt : p_bit < 1 := by
    have : binEnt p ≤ Real.log 2 := by dsimp only [klHalf] at hkl_p; linarith [hkl_p.1]
    dsimp only [p_bit]; rw [div_lt_one (by linarith)]; linarith
  have hd_src : p * Real.log (1000 * p) + (1 - p) * Real.log (1000 / 999 * (1 - p)) =
      klHalf p + pcDUnif - δ * Real.log 999 := by
    have hlog999 : Real.log 500 - Real.log (500 / 999) = Real.log 999 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have heq : klHalf p = p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) := by
      dsimp only [klHalf, binEnt]
      rw [Real.log_mul (by norm_num) hp0.ne',
        Real.log_mul (by norm_num) (by linarith : 1 - p ≠ 0)]
      ring
    have h1000p : Real.log (1000 * p) = Real.log 500 + Real.log (2 * p) := by
      rw [show 1000 * p = 500 * (2 * p) by ring, Real.log_mul (by norm_num) (by linarith)]
    have h1000q : Real.log (1000 / 999 * (1 - p)) =
        Real.log (500 / 999) + Real.log (2 * (1 - p)) := by
      rw [show 1000 / 999 * (1 - p) = (500 / 999) * (2 * (1 - p)) by ring,
        Real.log_mul (show (500 / 999 : ℝ) ≠ 0 by norm_num) (by linarith)]
    rw [heq, h1000p, h1000q, ← hlog999]
    rw [pcDUnif_def]; dsimp only [p]
    ring
  let ε : ℝ := 1 / 3 - p_bit
  have hε_eq : ε = klHalf p / (3 * Real.log 2) := by
    dsimp only [ε, p_bit, klHalf]; field_simp [hlog2_gt.ne']
  have hε_le : ε ≤ (8 / 3) * δ ^ 2 := by
    rw [hε_eq, div_le_iff₀ (by linarith)]
    calc klHalf p ≤ 4 * δ ^ 2 := hdp_le
      _ = (8 / 3) * δ ^ 2 * (3 * (1 / 2)) := by ring
      _ ≤ (8 / 3) * δ ^ 2 * (3 * Real.log 2) := by nlinarith [sq_nonneg δ]
  have hd_ch : 3 * (klHalf p_bit - Real.log (32 / 27) / 3) ≤ 5 * δ ^ 2 := by
    have h13 : klHalf (1 / 3) = Real.log (32 / 27) / 3 := by
      dsimp only [klHalf, binEnt]
      rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_one, show (32 : ℝ) = 2 ^ 5 by norm_num,
        show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    have hkl_bit : klHalf p_bit = p_bit * Real.log (2 * p_bit) +
        (1 - p_bit) * Real.log (2 * (1 - p_bit)) := by
      dsimp only [klHalf, binEnt]
      rw [Real.log_mul (by norm_num) hp_bit_pos.ne',
        Real.log_mul (by norm_num) (by linarith : 1 - p_bit ≠ 0)]; ring
    have hsplit : klHalf p_bit - klHalf (1 / 3) =
        p_bit * Real.log (3 * p_bit) + (1 - p_bit) * Real.log (3 / 2 * (1 - p_bit)) +
          ε * Real.log 2 := by
      have h13_val : klHalf (1 / 3) = (5 * Real.log 2 - 3 * Real.log 3) / 3 := by
        rw [h13, Real.log_div (by norm_num) (by norm_num),
          show (32 : ℝ) = 2 ^ 5 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num,
          Real.log_pow, Real.log_pow]
        push_cast; ring
      have h3p : Real.log (3 * p_bit) = Real.log (2 * p_bit) - Real.log 2 + Real.log 3 := by
        rw [show 3 * p_bit = 2 * p_bit / (2 / 3) by ring,
          Real.log_div (by linarith) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
        ring
      have h32p : Real.log (3 / 2 * (1 - p_bit)) =
          Real.log (2 * (1 - p_bit)) - 2 * Real.log 2 + Real.log 3 := by
        rw [show 3 / 2 * (1 - p_bit) = 2 * (1 - p_bit) / (4 / 3) by ring,
          Real.log_div (by linarith) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      rw [hkl_bit, h13_val, h3p, h32p]
      dsimp only [ε]; ring
    have hub_d3 : p_bit * Real.log (3 * p_bit) +
        (1 - p_bit) * Real.log (3 / 2 * (1 - p_bit)) ≤ (9 / 2) * ε ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by linarith : 0 < 3 * p_bit)) hp_bit_pos.le
      have hm2 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by linarith : 0 < 3 / 2 * (1 - p_bit)))
        (by linarith : 0 ≤ 1 - p_bit)
      have hsub : p_bit = 1 / 3 - ε := by dsimp only [ε]; ring
      rw [hsub] at hm1 hm2 ⊢; linarith
    have he_sq : 3 * ((9 / 2) * ε ^ 2) ≤ δ ^ 2 := by
      have hε_nn : 0 ≤ ε := by rw [hε_eq]; exact div_nonneg hkl_p.1 (by linarith)
      have hsq : ε ^ 2 ≤ (64 / 9) * δ ^ 4 := by
        calc ε ^ 2 ≤ ((8 / 3) * δ ^ 2) ^ 2 := pow_le_pow_left₀ hε_nn hε_le 2
          _ = (64 / 9) * δ ^ 4 := by ring
      have h4 : δ ^ 4 ≤ (1 / 10000) * δ ^ 2 := by
        calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
          _ ≤ (1 / 100) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hδ0.le hδ1 2) (sq_nonneg δ)
          _ = (1 / 10000) * δ ^ 2 := by norm_num
      linarith
    have hkl_d : 3 * (ε * Real.log 2) = klHalf p := by
      rw [hε_eq]; field_simp [hlog2_gt.ne']
    rw [← h13, hsplit]; linarith
  have h999 : 6 * δ ≤ δ * Real.log 999 := by nlinarith [six_lt_log_999]
  have h9d : 9 * δ ^ 2 ≤ δ := by
    have : δ ^ 2 ≤ (1 / 100) * δ := by nlinarith
    linarith
  rw [pcETrue_def]; linarith

private lemma erasure_mask_card_bound (N s : ℕ) :
    (Finset.univ.filter fun f : Fin N → Option Bool ↦
      (Finset.univ.filter fun a : Fin N ↦ (f a).isSome).card = s).card ≤
      Nat.choose N s * 2 ^ s := by
  classical
  let F_s := Finset.univ.filter fun f : Fin N → Option Bool ↦
    (Finset.univ.filter fun a : Fin N ↦ (f a).isSome).card = s
  let P_s := Finset.powersetCard s (Finset.univ : Finset (Fin N))
  let fib : Finset (Fin N) → Finset (Fin N → Option Bool) := fun A ↦
    Finset.univ.filter fun f ↦ (Finset.univ.filter fun a : Fin N ↦ (f a).isSome) = A
  have hsub : F_s ⊆ P_s.biUnion fib := fun f hf ↦ by
    rw [Finset.mem_filter] at hf
    refine Finset.mem_biUnion.2 ⟨Finset.univ.filter fun a : Fin N ↦ (f a).isSome,
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hf.2⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hfib_card : ∀ A ∈ P_s, (fib A).card ≤ 2 ^ s := fun A hA ↦ by
    have hAc : A.card = s := (Finset.mem_powersetCard.1 hA).2
    have hcard_eq : (2 ^ s : ℕ) = Fintype.card (↥A → Bool) := by simp [hAc]
    rw [hcard_eq, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun f (a : ↥A) ↦ (f a.1).getD false)
      (fun _ _ ↦ Finset.mem_univ _) fun f₁ hf₁ f₂ hf₂ heq ↦ ?_
    have h1 := (Finset.mem_filter.1 hf₁).2
    have h2 := (Finset.mem_filter.1 hf₂).2
    ext a
    by_cases ha : a ∈ A
    · have hb1 : (f₁ a).isSome = true := by simpa [← h1] using ha
      have hb2 : (f₂ a).isSome = true := by simpa [← h2] using ha
      rcases Option.isSome_iff_exists.1 hb1 with ⟨b₁, hb1'⟩
      rcases Option.isSome_iff_exists.1 hb2 with ⟨b₂, hb2'⟩
      have hget := congrFun heq ⟨a, ha⟩
      dsimp only at hget
      rw [hb1', hb2', Option.getD_some, Option.getD_some] at hget
      rw [hb1', hb2', hget]
    · rcases hf1 : f₁ a with _ | b₁ <;> rcases hf2 : f₂ a with _ | b₂
      · rfl
      · exfalso; apply ha; rw [← h2]; simp [hf2]
      · exfalso; apply ha; rw [← h1]; simp [hf1]
      · exfalso; apply ha; rw [← h1]; simp [hf1]
  calc F_s.card ≤ (P_s.biUnion fib).card := Finset.card_le_card hsub
    _ ≤ ∑ A ∈ P_s, (fib A).card := Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ P_s, 2 ^ s := Finset.sum_le_sum hfib_card
    _ = P_s.card * 2 ^ s := by rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose N s * 2 ^ s := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma erasure_channel_err_lb {n c s : ℕ} (hn : 0 < n) (hc : c ≤ n)
    {Q₀ : PMF (Bool ⊕ (Fin 3 → Bool))} (hsupp : Q₀.support ⊆ (pcQ 0).support)
    (C : JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool)) n n)
    (hC : ∀ v ∈ typeClassFin hn (empType hn (fun j : Fin n ↦ decide (j.1 < c))),
      C.encoder v ∈ typeClassFin hn Q₀)
    (h2s : 2 ^ s ≤ (typeClassFin hn (empType hn (fun j : Fin n ↦ decide (j.1 < c)))).card / 2) :
    (1 / 2 : ℝ) * ((typeClassFin hn (empType hn (fun j : Fin n ↦ decide (j.1 < c)))).card : ℝ) *
      (Nat.choose (3 * n) s : ℝ) * (1 / 8 : ℝ) ^ n *
      ((1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (n - c)) ≤
      jsccAvgErrProb pcPV pcW C := by
  classical
  let S := typeClassFin hn (empType hn (fun j : Fin n ↦ decide (j.1 < c)))
  let N := 3 * n
  let e : Fin n × Fin 3 ≃ Fin N := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 3))
  let P_s := Finset.powersetCard s (Finset.univ : Finset (Fin N))
  let F_s := Finset.univ.filter fun f : Fin N → Option Bool ↦
    (Finset.univ.filter fun a : Fin N ↦ (f a).isSome).card = s
  let toOpt : (Fin N → Option Bool) → (Fin n → Bool ⊕ (Fin 3 → Option Bool)) :=
    fun f l ↦ Sum.inr (fun i ↦ f (e (l, i)))
  let uOf : (Fin n → Bool ⊕ (Fin 3 → Bool)) → Fin n → Fin 3 → Bool :=
    fun x l ↦ match x l with | Sum.inr u => u | Sum.inl _ => fun _ ↦ false
  let mask : (Fin n → Bool) → Finset (Fin N) → (Fin N → Option Bool) := fun v A a ↦
    if a ∈ A then some (uOf (C.encoder v) (e.symm a).1 (e.symm a).2) else none
  have hmask_mem : ∀ v ∈ S, ∀ A ∈ P_s, mask v A ∈ F_s := fun v _ A hA ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hset : (Finset.univ.filter fun a : Fin N ↦ (mask v A a).isSome) = A := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mask]
      by_cases ha : a ∈ A <;> simp [ha]
    rw [hset]; exact (Finset.mem_powersetCard.1 hA).2
  have hmask_supp : ∀ v A a, (mask v A a).isSome = true ↔ a ∈ A := fun v A a ↦ by
    dsimp only [mask]; split_ifs with ha <;> simp [ha]
  let Good := (S ×ˢ P_s).filter fun p ↦ C.decoder (toOpt (mask p.1 p.2)) = p.1
  let Wrong := (S ×ˢ P_s).filter fun p ↦ C.decoder (toOpt (mask p.1 p.2)) ≠ p.1
  have hGood_le : Good.card ≤ Nat.choose N s * (S.card / 2) := by
    have h1 : Good.card ≤ F_s.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ mask p.1 p.2)
        (fun p hp ↦ Finset.mem_coe.2 (hmask_mem p.1 (Finset.mem_product.1
          (Finset.mem_filter.1 hp).1).1 p.2 (Finset.mem_product.1
          (Finset.mem_filter.1 hp).1).2))
        fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
      have hv_eq : p₁.1 = p₂.1 := by
        rw [← (Finset.mem_filter.1 hp₁).2, ← (Finset.mem_filter.1 hp₂).2]
        exact congrArg (C.decoder ∘ toOpt) heq
      have hA_eq : p₁.2 = p₂.2 := by
        ext a
        rw [← hmask_supp p₁.1 p₁.2 a, ← hmask_supp p₂.1 p₂.2 a]
        exact eq_iff_iff.1 (congrArg (fun f ↦ (f a).isSome = true) heq)
      exact Prod.ext hv_eq hA_eq
    exact h1.trans ((erasure_mask_card_bound N s).trans (Nat.mul_le_mul_left _ h2s))
  have hWrong_lb : (1 / 2 : ℝ) * (S.card : ℝ) * (Nat.choose N s : ℝ) ≤ (Wrong.card : ℝ) := by
    have hdisj : Disjoint Good Wrong := Finset.disjoint_left.2 fun p h1 h2 ↦
      (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hunion : Good ∪ Wrong = S ×ˢ P_s := by
      ext p; simp only [Good, Wrong, Finset.mem_union, Finset.mem_filter]
      by_cases h : C.decoder (toOpt (mask p.1 p.2)) = p.1 <;> simp [h]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at hsum
    have hGood_r : (Good.card : ℝ) ≤ (Nat.choose N s : ℝ) * ((S.card : ℝ) / 2) := by
      have hcast : ((S.card / 2 : ℕ) : ℝ) ≤ (S.card : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast Nat.div_mul_le_self S.card 2
      exact (Nat.cast_le.2 hGood_le).trans (by
        push_cast; exact mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _))
    have hsum_r : (Good.card : ℝ) + (Wrong.card : ℝ) = (S.card : ℝ) * (Nat.choose N s : ℝ) := by
      exact_mod_cast hsum.symm
    linarith
  have hprob : ∀ v ∈ S, ∀ A : Finset (Fin N),
      (InformationTheory.dmcExtend n pcW (C.encoder v) (toOpt (mask v A))).toReal =
        (1 / 8 : ℝ) ^ n := fun v hv A ↦ by
    rw [InformationTheory.dmcExtend_apply, PMF.pi_apply]
    have hfac : ∀ l : Fin n, pcW (C.encoder v l) (toOpt (mask v A) l) = (8 : ℝ≥0∞)⁻¹ :=
      fun l ↦ by
        obtain ⟨u, hu⟩ := support_inr_coord hn hsupp (hC v hv) l
        rw [hu, show toOpt (mask v A) l = Sum.inr (fun i ↦ mask v A (e (l, i))) from rfl,
          pcW_inr_inr, ite_eq_left]
        intro i; dsimp only [mask]; split_ifs
        · right; simp [uOf, hu, e.symm_apply_apply]
        · left; rfl
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hcode_v : ∀ v ∈ S,
      ∑ A ∈ P_s, (if C.decoder (toOpt (mask v A)) ≠ v then (1 / 8 : ℝ) ^ n else 0) ≤
        jsccCodewordErrProb pcW C v := fun v hv ↦ by
    have hinj : ∀ A₁ ∈ P_s, ∀ A₂ ∈ P_s, toOpt (mask v A₁) = toOpt (mask v A₂) → A₁ = A₂ :=
      fun A₁ _ A₂ _ heq ↦ by
        ext a
        rw [← hmask_supp v A₁ a, ← hmask_supp v A₂ a]
        have hcon :=
          congrFun (Sum.inr.inj (congrArg (fun y ↦ y (e.symm a).1) heq)) (e.symm a).2
        rw [e.apply_symm_apply] at hcon
        rw [hcon]
    have hrewrite :
        ∑ A ∈ P_s, (if C.decoder (toOpt (mask v A)) ≠ v then (1 / 8 : ℝ) ^ n else 0) =
          ∑ y ∈ P_s.image (fun A ↦ toOpt (mask v A)),
            @ite ℝ (C.decoder y = v) (Classical.propDecidable _) 0
              (InformationTheory.dmcExtend n pcW (C.encoder v) y).toReal := by
      rw [Finset.sum_image (fun A₁ h₁ A₂ h₂ h ↦ hinj A₁ h₁ A₂ h₂ h)]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [hprob v hv A]
      by_cases hd : C.decoder (toOpt (mask v A)) = v
      · simp [hd]
      · simp [hd]
    rw [hrewrite, jsccCodewordErrProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
      split_ifs <;> positivity
  have hsum_wrong : (Wrong.card : ℝ) * (1 / 8 : ℝ) ^ n =
      ∑ v ∈ S, ∑ A ∈ P_s,
        (if C.decoder (toOpt (mask v A)) ≠ v then (1 / 8 : ℝ) ^ n else 0) := by
    have hcard_sum : (Wrong.card : ℝ) =
        ∑ v ∈ S, ∑ A ∈ P_s, (if C.decoder (toOpt (mask v A)) ≠ v then (1 : ℝ) else 0) := by
      dsimp only [Wrong]
      rw [Finset.card_filter, Finset.sum_product]
      push_cast; rfl
    rw [hcard_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs <;> ring
  have havg_ge : (Wrong.card : ℝ) * (1 / 8 : ℝ) ^ n *
      ((1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (n - c)) ≤ jsccAvgErrProb pcPV pcW C := by
    calc (Wrong.card : ℝ) * (1 / 8 : ℝ) ^ n *
          ((1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (n - c))
        = ∑ v ∈ S, ((1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (n - c)) *
            ∑ A ∈ P_s, (if C.decoder (toOpt (mask v A)) ≠ v then (1 / 8 : ℝ) ^ n else 0) := by
          rw [hsum_wrong, mul_comm _ ((1 / 1000 : ℝ) ^ c * _), Finset.mul_sum]
      _ ≤ ∑ v ∈ S, (PMF.iidPMF n pcPV v).toReal * jsccCodewordErrProb pcW C v :=
          Finset.sum_le_sum fun v hv ↦ by
            rw [toReal_iidPMF_pcPV hn hc hv]
            exact mul_le_mul_of_nonneg_left (hcode_v v hv) (by positivity)
      _ ≤ jsccAvgErrProb pcPV pcW C := by
          rw [jsccAvgErrProb_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ by
            refine mul_nonneg ENNReal.toReal_nonneg ?_
            rw [jsccCodewordErrProb_def]
            exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWrong_lb (by positivity))
    (by positivity)).trans havg_ge

private lemma subcase5_contradiction
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < Real.log 2)
    (σ : Equiv.Perm (Fin 2)) (hσ1 : σ 1 = 0)
    (Q_r : ℕ → Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool)))
    (C : ∀ r, JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool)) (r + 1) (r + 1))
    (hQ_supp : ∀ r c, (Q_r r c).support ⊆ (pcQ (σ c)).support)
    (hC_enc : ∀ r v, (C r).encoder v ∈
      typeClassFin (Nat.succ_pos r)
        (Q_r r ((thresholdPartition Bool (r + 1) (r + 1) (Nat.succ_pos r) R₀).assign
          (empType (Nat.succ_pos r) v))))
    (hC_ach : ∀ E' : ℝ, (E' : EReal) < dualPartitionExp pcPV pcW 1 pcQ →
      ∀ᶠ r in Filter.atTop,
        jsccAvgErrProb pcPV pcW (C r) ≤ Real.exp (-((r + 1 : ℕ) : ℝ) * E')) : False := by
  let δ : ℝ := min (1 / 100 : ℝ) (Real.sqrt ((Real.log 2 - R₀) / 8))
  have hδ0 : 0 < δ :=
    lt_min (by norm_num) (Real.sqrt_pos.2 (div_pos (sub_pos.2 hR₀_lt) (by norm_num)))
  have hδ1 : δ ≤ 1 / 100 := min_le_left _ _
  have hδ2 : δ ^ 2 ≤ (Real.log 2 - R₀) / 8 := by
    have hle := min_le_right (1 / 100 : ℝ) (Real.sqrt ((Real.log 2 - R₀) / 8))
    calc δ ^ 2 ≤ (Real.sqrt ((Real.log 2 - R₀) / 8)) ^ 2 := pow_le_pow_left₀ hδ0.le hle 2
      _ = (Real.log 2 - R₀) / 8 := Real.sq_sqrt (by linarith)
  let p : ℝ := 1 / 2 - δ
  have hp0 : 0 < p := by dsimp only [p]; linarith
  have hp1 : p < 1 := by dsimp only [p]; linarith
  let p_bit : ℝ := binEnt p / (3 * Real.log 2)
  have hkl_p := klHalf_bounds hp0 hp1
  rw [show 2 * p - 1 = -2 * δ by dsimp only [p]; ring] at hkl_p
  have hdp_le : klHalf p ≤ 4 * δ ^ 2 := by linarith [hkl_p.2]
  have hbin_gt : R₀ < binEnt p := by dsimp only [klHalf] at hdp_le; linarith [sq_pos_of_pos hδ0]
  have hp_bit_pos : 0 < p_bit := by
    have : klHalf p ≤ 4 / 10000 := hdp_le.trans (by nlinarith)
    have hb_pos : 0 < binEnt p := by dsimp only [klHalf] at this; linarith [half_lt_log_two]
    exact div_pos hb_pos (by linarith [half_lt_log_two])
  have hp_bit_lt : p_bit < 1 := by
    have : binEnt p ≤ Real.log 2 := by dsimp only [klHalf] at hkl_p; linarith [hkl_p.1]
    dsimp only [p_bit]; rw [div_lt_one (by linarith [half_lt_log_two])]; linarith [half_lt_log_two]
  let c : ℕ → ℕ := fun r ↦ Nat.floor (p * ((r + 1 : ℕ) : ℝ))
  let q : ℕ → ℝ := fun r ↦ (c r : ℝ) / ((r + 1 : ℕ) : ℝ)
  have hq_tend : Filter.Tendsto q Filter.atTop (nhds p) := by
    have hdiv : Filter.Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    have h0 : Filter.Tendsto (fun r : ℕ ↦ p - 1 / ((r + 1 : ℕ) : ℝ)) Filter.atTop (nhds p) := by
      simpa using (tendsto_const_nhds (x := p)).sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds
      (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
    · have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hlt := Nat.lt_floor_add_one (p * ((r + 1 : ℕ) : ℝ))
      have hq_lb : p - 1 / ((r + 1 : ℕ) : ℝ) < q r := by
        dsimp only [q, c]
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hr1]
        linarith
      exact hq_lb.le
    · have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      dsimp only [q, c]; rw [div_le_iff₀ hr1]
      exact Nat.floor_le (by positivity)
  have hbin_q_tend : Filter.Tendsto (fun r ↦ binEnt (q r)) Filter.atTop (nhds (binEnt p)) :=
    (binEnt_continuousOn p ⟨hp0, hp1⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hq_tend, hq_tend.eventually (Ioo_mem_nhds hp0 hp1)⟩)
  let S : ∀ r : ℕ, Finset (Fin (r + 1) → Bool) := fun r ↦
    typeClassFin (Nat.succ_pos r)
      (empType (Nat.succ_pos r) (fun j : Fin (r + 1) ↦ decide (j.1 < c r)))
  have hc_le : ∀ r, c r ≤ r + 1 := fun r ↦ by
    by_contra hlt; rw [not_le] at hlt
    have hge : ((r + 1 : ℕ) : ℝ) + 1 ≤ (c r : ℝ) := by exact_mod_cast hlt
    have hfl : (c r : ℝ) ≤ p * ((r + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    linarith [show p * ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by nlinarith]
  have hP_ent : ∀ r, c r > 0 →
      pmfShannonEntropyReal
        (empType (Nat.succ_pos r) (fun j : Fin (r + 1) ↦ decide (j.1 < c r))) =
        binEnt (q r) := fun r _ ↦ by
    let P_r := empType (Nat.succ_pos r) (fun j : Fin (r + 1) ↦ decide (j.1 < c r))
    have ht : (P_r true).toReal = q r := by
      rw [toReal_empType_apply]
      have hcard : (Finset.univ.filter fun j : Fin (r + 1) ↦ decide (j.1 < c r) = true).card =
          c r := by
        refine (Finset.card_bij (fun (t : Fin (c r)) _ ↦
            (⟨t.1, lt_of_lt_of_le t.2 (hc_le r)⟩ : Fin (r + 1)))
          (fun t _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [t.2]⟩)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) h))
          fun j hj ↦ ?_).symm.trans (Finset.card_fin _)
        have hjc : j.1 < c r := by simpa using (Finset.mem_filter.1 hj).2
        exact ⟨⟨j.1, hjc⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hcard]
    have hf : (P_r false).toReal = 1 - q r := by
      have hs := P_r.sum_toReal_eq_one; rw [Fintype.sum_bool, ht] at hs; linarith
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool, ht, hf, Real.negMulLog, Real.negMulLog]
    dsimp only [binEnt]; ring
  have hc_pos_ev : ∀ᶠ r in Filter.atTop, 0 < c r := by
    have hq_pos := hq_tend.eventually (lt_mem_nhds hp0)
    filter_upwards [hq_pos] with r hr
    by_contra h0; rw [not_lt, Nat.le_zero] at h0
    dsimp only [q] at hr; rw [h0, Nat.cast_zero, zero_div] at hr; exact lt_irrefl 0 hr
  have hS_lb_ev : ∀ᶠ r : ℕ in Filter.atTop,
      ((((r : ℝ) + 1) + 1) ^ 2)⁻¹ * Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r)) ≤
        ((S r).card : ℝ) := by
    filter_upwards [hc_pos_ev] with r hcr
    have hmem : empType (Nat.succ_pos r) (fun j : Fin (r + 1) ↦ decide (j.1 < c r)) ∈
        empTypes Bool (r + 1) :=
      (mem_empTypes_iff (Nat.succ_pos r) _).2 ⟨_, rfl⟩
    have hinv := inv_pow_mul_exp_le_card_typeClassFin (Nat.succ_pos r) hmem
    simpa [Fintype.card_bool, hP_ent r hcr] using hinv
  have hS_ub_ev : ∀ᶠ r in Filter.atTop,
      ((S r).card : ℝ) ≤ Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r)) := by
    filter_upwards [hc_pos_ev] with r hcr
    simpa [hP_ent r hcr] using card_typeClassFin_le_exp (Nat.succ_pos r)
      (empType (Nat.succ_pos r) (fun j : Fin (r + 1) ↦ decide (j.1 < c r)))
  have hassign_ev : ∀ᶠ r in Filter.atTop,
      (thresholdPartition Bool (r + 1) (r + 1) (Nat.succ_pos r) R₀).assign
        (empType (Nat.succ_pos r) (fun j : Fin (r + 1) ↦ decide (j.1 < c r))) = 1 ∧
      4 ≤ (S r).card := by
    have hlog_div : Filter.Tendsto (fun r : ℕ ↦ 2 * Real.log (((r : ℝ) + 1) + 1) / ((r : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have ht := (tendsto_log_add_one_div (tendsto_add_atTop_nat 1)).const_mul 2
      simpa [mul_div_assoc] using ht
    have hsub_tend : Filter.Tendsto (fun r : ℕ ↦
        binEnt (q r) - 2 * Real.log (((r : ℝ) + 1) + 1) / ((r : ℝ) + 1)) Filter.atTop
        (nhds (binEnt p)) := by simpa using hbin_q_tend.sub hlog_div
    have hev1 := hsub_tend.eventually (lt_mem_nhds hbin_gt)
    have hrexp : Filter.Tendsto (fun r : ℕ ↦ Real.exp (((r + 1 : ℕ) : ℝ) * R₀))
        Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const
          hR₀_pos)
    have hev4 := hrexp.eventually (eventually_gt_atTop (4 : ℝ))
    filter_upwards [hS_lb_ev, hev1, hev4] with r hlb hbin_r hexp4
    have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hgt_exp : Real.exp (((r + 1 : ℕ) : ℝ) * R₀) < ((S r).card : ℝ) := by
      have hr2_pos : (0 : ℝ) < ((r : ℝ) + 1) + 1 := by positivity
      have hexp_pow : ((((r : ℝ) + 1) + 1) ^ 2)⁻¹ =
          Real.exp (-((r + 1 : ℕ) : ℝ) *
            (2 * Real.log (((r : ℝ) + 1) + 1) / ((r : ℝ) + 1))) := by
        have hr1' : (r : ℝ) + 1 ≠ 0 := by positivity
        rw [neg_mul, Real.exp_neg, inv_inj,
          show ((r + 1 : ℕ) : ℝ) * (2 * Real.log (((r : ℝ) + 1) + 1) / ((r : ℝ) + 1)) =
            Real.log ((((r : ℝ) + 1) + 1) ^ 2) by
            rw [Real.log_pow]; push_cast; field_simp [hr1'],
          Real.exp_log (pow_pos hr2_pos 2)]
      have hstrict : Real.exp (((r + 1 : ℕ) : ℝ) * R₀) <
          Real.exp (((r + 1 : ℕ) : ℝ) *
            (binEnt (q r) - 2 * Real.log (((r : ℝ) + 1) + 1) / ((r : ℝ) + 1))) := by
        rw [Real.exp_lt_exp]
        exact mul_lt_mul_of_pos_left hbin_r hr1
      have hcomb : ((((r : ℝ) + 1) + 1) ^ 2)⁻¹ * Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r)) =
          Real.exp (((r + 1 : ℕ) : ℝ) *
            (binEnt (q r) - 2 * Real.log (((r : ℝ) + 1) + 1) / ((r : ℝ) + 1))) := by
        rw [hexp_pow, ← Real.exp_add]; congr 1; push_cast; ring
      exact (hcomb ▸ hstrict).trans_le hlb
    have h4nat : 4 ≤ (S r).card := by
      have : (4 : ℝ) < ((S r).card : ℝ) := hexp4.trans hgt_exp
      exact_mod_cast this.le
    exact ⟨(thresholdPartition_assign_one_iff Bool (r + 1) (r + 1) (Nat.succ_pos r) R₀ _).2
      hgt_exp, h4nat⟩
  let s : ℕ → ℕ := fun r ↦ Nat.log 2 ((S r).card / 2)
  let u : ℕ → ℝ := fun r ↦ (s r : ℝ) / ((3 * (r + 1) : ℕ) : ℝ)
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds p_bit) := by
    have hlog_div2 : Filter.Tendsto
        (fun r : ℕ ↦ (2 * Real.log (((r : ℝ) + 1) + 1) + 2 * Real.log 2) / ((r : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have h1 := (tendsto_log_add_one_div (tendsto_add_atTop_nat 1)).const_mul 2
      have h2 : Filter.Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hsum := h1.add (h2.const_mul (2 * Real.log 2))
      simp only [mul_zero, add_zero] at hsum
      refine hsum.congr fun r ↦ ?_; push_cast; ring
    have hlow_t : Filter.Tendsto (fun r : ℕ ↦ (binEnt (q r) -
        (2 * Real.log (((r : ℝ) + 1) + 1) + 2 * Real.log 2) / ((r : ℝ) + 1)) / (3 * Real.log 2))
        Filter.atTop (nhds p_bit) := by
      simpa [p_bit] using (hbin_q_tend.sub hlog_div2).div_const (3 * Real.log 2)
    have hupp_t : Filter.Tendsto (fun r : ℕ ↦ binEnt (q r) / (3 * Real.log 2))
        Filter.atTop (nhds p_bit) := by
      simpa [p_bit] using hbin_q_tend.div_const (3 * Real.log 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hupp_t ?_ ?_
    · filter_upwards [hS_lb_ev, hassign_ev] with r hlb ⟨_, h4⟩
      have hlt_pow : (S r).card < 2 ^ (s r + 2) := by
        have hlt1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((S r).card / 2)
        change (S r).card / 2 < 2 ^ (s r + 1) at hlt1
        have hdiv : (S r).card ≤ 2 * ((S r).card / 2) + 1 := by omega
        calc (S r).card ≤ 2 * ((S r).card / 2) + 1 := hdiv
          _ < 2 * (2 ^ (s r + 1)) := by omega
          _ = 2 ^ (s r + 2) := by rw [pow_add, pow_add]; ring
      have hreal_lt : ((((r : ℝ) + 1) + 1) ^ 2)⁻¹ * Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r)) <
          (2 : ℝ) ^ (s r + 2) := hlb.trans_lt (by exact_mod_cast hlt_pow)
      have hr2_pos : (0 : ℝ) < ((r : ℝ) + 1) + 1 := by positivity
      have hlog_lt : ((r + 1 : ℕ) : ℝ) * binEnt (q r) - 2 * Real.log (((r : ℝ) + 1) + 1) -
          2 * Real.log 2 < (s r : ℝ) * Real.log 2 := by
        have h1 := Real.log_lt_log (by positivity) hreal_lt
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_pow,
          Real.log_exp, Real.log_pow] at h1
        push_cast at h1 ⊢; linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp only [u]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
      have heq1 : (binEnt (q r) - (2 * Real.log (((r : ℝ) + 1) + 1) + 2 * Real.log 2) /
          ((r : ℝ) + 1)) * (3 * ((r : ℝ) + 1)) =
          3 * (((r + 1 : ℕ) : ℝ) * binEnt (q r) - 2 * Real.log (((r : ℝ) + 1) + 1) -
            2 * Real.log 2) := by push_cast; field_simp [hr1_ne]; ring
      linarith [heq1, hlog_lt]
    · filter_upwards [hS_ub_ev, hassign_ev] with r hub ⟨_, h4⟩
      have hpow_le : (2 : ℝ) ^ (s r) ≤ ((S r).card : ℝ) / 2 := by
        have h1 : 2 ^ (s r) ≤ (S r).card / 2 :=
          Nat.pow_log_le_self 2 (by omega : (S r).card / 2 ≠ 0)
        have h2 : ((S r).card / 2 : ℕ) * 2 ≤ (S r).card := Nat.div_mul_le_self _ 2
        have h2r : (((S r).card / 2 : ℕ) : ℝ) ≤ ((S r).card : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast h2
        exact (by exact_mod_cast h1 : (2 : ℝ) ^ (s r) ≤ ((S r).card / 2 : ℕ)).trans h2r
      have hreal_lt : (2 : ℝ) ^ (s r) < Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r)) := by
        have : 0 < ((S r).card : ℝ) := by positivity
        linarith
      have hlog_lt := Real.log_lt_log (by positivity) hreal_lt
      rw [Real.log_pow, Real.log_exp] at hlog_lt
      push_cast at hlog_lt
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp only [u]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  let E' : ℝ := pcETrue - 2 * δ
  have hE'_lt : E' < pcETrue := by dsimp only [E']; linarith
  have hach := hC_ach E' ((EReal.coe_lt_coe_iff.2 hE'_lt).trans_le dualPartitionExp_pc_ge)
  let E_seq : ℕ → ℝ := fun r ↦
    (q r * Real.log (1000 * q r) + (1 - q r) * Real.log (1000 / 999 * (1 - q r))) +
      3 * klHalf (u r)
  have hE_lim : Filter.Tendsto E_seq Filter.atTop
      (nhds ((p * Real.log (1000 * p) + (1 - p) * Real.log (1000 / 999 * (1 - p))) +
        3 * klHalf p_bit)) := by
    have hcont_d : ContinuousOn
        (fun x ↦ x * Real.log (1000 * x) + (1 - x) * Real.log (1000 / 999 * (1 - x)))
        (Set.Ioo 0 1) :=
      (continuousOn_id.mul ((continuousOn_const.mul continuousOn_id).log
        fun x hx ↦ by dsimp; linarith [hx.1])).add
        ((continuousOn_const.sub continuousOn_id).mul
          ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).log
            fun x hx ↦ by dsimp; linarith [hx.2]))
    have hcont_k : ContinuousOn klHalf (Set.Ioo 0 1) :=
      continuousOn_const.sub binEnt_continuousOn
    have hq_ioo : Filter.Tendsto q Filter.atTop (nhdsWithin p (Set.Ioo 0 1)) := by
      rw [tendsto_nhdsWithin_iff]; exact ⟨hq_tend, hq_tend.eventually (Ioo_mem_nhds hp0 hp1)⟩
    have hu_ioo : Filter.Tendsto u Filter.atTop (nhdsWithin p_bit (Set.Ioo 0 1)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hu_tend, hu_tend.eventually (Ioo_mem_nhds hp_bit_pos hp_bit_lt)⟩
    exact ((hcont_d p ⟨hp0, hp1⟩).tendsto.comp hq_ioo).add
      (((hcont_k p_bit ⟨hp_bit_pos, hp_bit_lt⟩).tendsto.comp hu_ioo).const_mul 3)
  have hlim_lt : (p * Real.log (1000 * p) + (1 - p) * Real.log (1000 / 999 * (1 - p))) +
      3 * klHalf p_bit < E' := by
    have hgap := subcase5_limit_gap hδ0 hδ1
    dsimp only [p, p_bit] at hgap ⊢
    dsimp only [E']; linarith
  have hev_full : ∀ᶠ r in Filter.atTop,
      E_seq r + (Real.log 2 + 2 * Real.log (((r : ℝ) + 1) + 1) +
        2 * Real.log ((3 * ((r : ℝ) + 1)) + 1)) / ((r : ℝ) + 1) < E' := by
    have hden : Filter.Tendsto (fun r : ℕ ↦ (r : ℝ) + 1) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have ht1 : Filter.Tendsto (fun r : ℕ ↦ Real.log 2 / ((r : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden
    have ht2 : Filter.Tendsto (fun r : ℕ ↦ 2 * Real.log (((r : ℝ) + 1) + 1) / ((r : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      simpa [mul_div_assoc] using (tendsto_log_add_one_div (tendsto_add_atTop_nat 1)).const_mul 2
    have ht3 : Filter.Tendsto
        (fun r : ℕ ↦ 2 * Real.log ((3 * ((r : ℝ) + 1)) + 1) / ((r : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto (fun r : ℕ ↦ 3 * (r + 1)) Filter.atTop Filter.atTop :=
        tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun r hr ↦ by omega⟩
      have ht := (tendsto_log_add_one_div hmul).const_mul 6
      rw [mul_zero] at ht
      refine ht.congr fun r ↦ ?_
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hr1]; ring
    have ht_sum : Filter.Tendsto (fun r : ℕ ↦
        E_seq r + (Real.log 2 + 2 * Real.log (((r : ℝ) + 1) + 1) +
          2 * Real.log ((3 * ((r : ℝ) + 1)) + 1)) / ((r : ℝ) + 1)) Filter.atTop
        (nhds ((p * Real.log (1000 * p) + (1 - p) * Real.log (1000 / 999 * (1 - p))) +
          3 * klHalf p_bit)) := by
      have hzero : Filter.Tendsto (fun r : ℕ ↦ (Real.log 2 + 2 * Real.log (((r : ℝ) + 1) + 1) +
          2 * Real.log ((3 * ((r : ℝ) + 1)) + 1)) / ((r : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa [add_div] using (ht1.add ht2).add ht3
      simpa using hE_lim.add hzero
    exact ht_sum.eventually (gt_mem_nhds hlim_lt)
  have hu_pos : ∀ᶠ r in Filter.atTop, 0 < u r ∧ u r < 1 :=
    hu_tend.eventually (Ioo_mem_nhds hp_bit_pos hp_bit_lt)
  have hq_ioo_ev : ∀ᶠ r in Filter.atTop, 0 < q r ∧ q r < 1 :=
    hq_tend.eventually (Ioo_mem_nhds hp0 hp1)
  obtain ⟨r, hach_r, hS_lb_r, ⟨hassign_r, h4_r⟩, hev_r, ⟨hu0, hu1⟩, ⟨hq0, hq1⟩⟩ :=
    (hach.and (hS_lb_ev.and (hassign_ev.and (hev_full.and (hu_pos.and hq_ioo_ev))))).exists
  have hN_pos : 0 < 3 * (r + 1) := by omega
  have hs_le : s r ≤ 3 * (r + 1) := by
    have : (s r : ℝ) < (3 * (r + 1) : ℕ) := by
      have : u r < 1 := hu1
      dsimp only [u] at this
      exact (div_lt_one (by positivity)).1 this
    exact Nat.le_of_lt (by exact_mod_cast this)
  have h2s : 2 ^ (s r) ≤ (S r).card / 2 :=
    Nat.pow_log_le_self 2 (by omega : (S r).card / 2 ≠ 0)
  have hC_sub : ∀ v ∈ S r, (C r).encoder v ∈ typeClassFin (Nat.succ_pos r) (Q_r r 1) := by
    intro v hv
    have hv' := (mem_typeClassFin_iff (Nat.succ_pos r) _ v).1 hv
    simpa [hv', hassign_r] using hC_enc r v
  have hlb_er := erasure_channel_err_lb (Nat.succ_pos r) (hc_le r)
    (hσ1 ▸ hQ_supp r 1) (C r) hC_sub h2s
  have hchoose_lb : ((((3 * (r + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
      Real.exp (((3 * (r + 1) : ℕ) : ℝ) * binEnt (u r)) ≤
      (Nat.choose (3 * (r + 1)) (s r) : ℝ) := by
    have hmem : empType hN_pos (fun j : Fin (3 * (r + 1)) ↦ decide (j.1 < s r)) ∈
        empTypes Bool (3 * (r + 1)) := (mem_empTypes_iff hN_pos _).2 ⟨_, rfl⟩
    have hinv := inv_pow_mul_exp_le_card_typeClassFin hN_pos hmem
    have hcard_eq : (typeClassFin hN_pos (empType hN_pos
        (fun j : Fin (3 * (r + 1)) ↦ decide (j.1 < s r)))).card =
        Nat.choose (3 * (r + 1)) (s r) := card_typeClassFin_bool_empType hN_pos hs_le
    have hP_u : pmfShannonEntropyReal
        (empType hN_pos (fun j : Fin (3 * (r + 1)) ↦ decide (j.1 < s r))) = binEnt (u r) := by
      let Pu := empType hN_pos (fun j : Fin (3 * (r + 1)) ↦ decide (j.1 < s r))
      have ht : (Pu true).toReal = u r := by
        rw [toReal_empType_apply]
        have hcard :
            (Finset.univ.filter fun j : Fin (3 * (r + 1)) ↦ decide (j.1 < s r) = true).card =
              s r := by
          refine (Finset.card_bij (fun (t : Fin (s r)) _ ↦
              (⟨t.1, lt_of_lt_of_le t.2 hs_le⟩ : Fin (3 * (r + 1))))
            (fun t _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [t.2]⟩)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (3 * (r + 1)) → ℕ) h))
            fun j hj ↦ ?_).symm.trans (Finset.card_fin _)
          have hjc : j.1 < s r := by simpa using (Finset.mem_filter.1 hj).2
          exact ⟨⟨j.1, hjc⟩, Finset.mem_univ _, Fin.ext rfl⟩
        rw [hcard]
      have hf : (Pu false).toReal = 1 - u r := by
        have hs := Pu.sum_toReal_eq_one; rw [Fintype.sum_bool, ht] at hs; linarith
      rw [pmfShannonEntropyReal_def, Fintype.sum_bool, ht, hf, Real.negMulLog, Real.negMulLog]
      dsimp only [binEnt]; ring
    simpa [Fintype.card_bool, hcard_eq, hP_u] using hinv
  have hpv_exp : (1 / 1000 : ℝ) ^ (c r) * (999 / 1000 : ℝ) ^ (r + 1 - c r) =
      Real.exp (-((r + 1 : ℕ) : ℝ) *
        (-(q r * Real.log (1 / 1000) + (1 - q r) * Real.log (999 / 1000)))) := by
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub_eq : ((r + 1 - c r : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (1 - q r) := by
      have hle := hc_le r
      dsimp only [q]; rw [Nat.cast_sub hle]; field_simp [hr1]
    have hc_eq : (c r : ℝ) = ((r + 1 : ℕ) : ℝ) * q r := by
      dsimp only [q]; field_simp [hr1]
    rw [← Real.exp_log (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)),
      Real.log_mul (pow_pos (by norm_num) _).ne' (pow_pos (by norm_num) _).ne',
      Real.log_pow, Real.log_pow, hc_eq, hsub_eq]
    congr 1; ring
  have h8_exp : (1 / 8 : ℝ) ^ (r + 1) = Real.exp (-((3 * (r + 1) : ℕ) : ℝ) * Real.log 2) := by
    rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 1 / 8) _), Real.log_pow,
      show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_zpow]
    congr 1; push_cast; ring
  have hhalf_exp : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hpoly1 : ((((r : ℝ) + 1) + 1) ^ 2)⁻¹ =
      Real.exp (-2 * Real.log (((r : ℝ) + 1) + 1)) := by
    have hpos : 0 < ((r : ℝ) + 1) + 1 := by positivity
    rw [← Real.exp_log (inv_pos.2 (pow_pos hpos 2)), Real.log_inv, Real.log_pow]
    congr 1; push_cast; ring
  have hpoly2 : ((((3 * (r + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹ =
      Real.exp (-2 * Real.log ((3 * ((r : ℝ) + 1)) + 1)) := by
    have hpos : (0 : ℝ) < (3 * ((r : ℝ) + 1)) + 1 := by positivity
    push_cast
    rw [← Real.exp_log (inv_pos.2 (pow_pos hpos 2)), Real.log_inv, Real.log_pow]
    congr 1; push_cast; ring
  have hmid : (1 / 2 : ℝ) * (((((r : ℝ) + 1) + 1) ^ 2)⁻¹ *
        Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r))) *
      (((((3 * (r + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
        Real.exp (((3 * (r + 1) : ℕ) : ℝ) * binEnt (u r))) *
      (1 / 8 : ℝ) ^ (r + 1) *
      ((1 / 1000 : ℝ) ^ (c r) * (999 / 1000 : ℝ) ^ (r + 1 - c r)) ≤
      Real.exp (-((r + 1 : ℕ) : ℝ) * E') := by
    have h12 : (((((r : ℝ) + 1) + 1) ^ 2)⁻¹ *
          Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r))) *
        (((((3 * (r + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
          Real.exp (((3 * (r + 1) : ℕ) : ℝ) * binEnt (u r))) ≤
        ((S r).card : ℝ) * (Nat.choose (3 * (r + 1)) (s r) : ℝ) :=
      mul_le_mul hS_lb_r hchoose_lb (by positivity) (by positivity)
    have h34 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (r + 1) *
        ((1 / 1000 : ℝ) ^ (c r) * (999 / 1000 : ℝ) ^ (r + 1 - c r)) := by positivity
    calc (1 / 2 : ℝ) * (((((r : ℝ) + 1) + 1) ^ 2)⁻¹ *
            Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r))) *
          (((((3 * (r + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
            Real.exp (((3 * (r + 1) : ℕ) : ℝ) * binEnt (u r))) *
          (1 / 8 : ℝ) ^ (r + 1) *
          ((1 / 1000 : ℝ) ^ (c r) * (999 / 1000 : ℝ) ^ (r + 1 - c r))
        = (1 / 2 : ℝ) * ((((((r : ℝ) + 1) + 1) ^ 2)⁻¹ *
              Real.exp (((r + 1 : ℕ) : ℝ) * binEnt (q r))) *
            (((((3 * (r + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
              Real.exp (((3 * (r + 1) : ℕ) : ℝ) * binEnt (u r)))) *
          ((1 / 8 : ℝ) ^ (r + 1) *
            ((1 / 1000 : ℝ) ^ (c r) * (999 / 1000 : ℝ) ^ (r + 1 - c r))) := by ring
      _ ≤ (1 / 2 : ℝ) * (((S r).card : ℝ) * (Nat.choose (3 * (r + 1)) (s r) : ℝ)) *
          ((1 / 8 : ℝ) ^ (r + 1) *
            ((1 / 1000 : ℝ) ^ (c r) * (999 / 1000 : ℝ) ^ (r + 1 - c r))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by norm_num)) h34
      _ = (1 / 2 : ℝ) * ((S r).card : ℝ) * (Nat.choose (3 * (r + 1)) (s r) : ℝ) *
          (1 / 8 : ℝ) ^ (r + 1) *
          ((1 / 1000 : ℝ) ^ (c r) * (999 / 1000 : ℝ) ^ (r + 1 - c r)) := by ring
      _ ≤ jsccAvgErrProb pcPV pcW (C r) := hlb_er
      _ ≤ Real.exp (-((r + 1 : ℕ) : ℝ) * E') := hach_r
  rw [hhalf_exp, hpoly1, hpoly2, h8_exp, hpv_exp] at hmid
  simp only [← Real.exp_add] at hmid
  rw [Real.exp_le_exp] at hmid
  have hd_eq : -(q r * Real.log (1 / 1000) + (1 - q r) * Real.log (999 / 1000)) - binEnt (q r) =
      q r * Real.log (1000 * q r) + (1 - q r) * Real.log (1000 / 999 * (1 - q r)) := by
    dsimp only [binEnt]
    rw [Real.log_mul (by norm_num) hq0.ne',
      Real.log_mul (by norm_num) (by linarith : 1 - q r ≠ 0),
      show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.log_inv,
      show (999 / 1000 : ℝ) = (1000 / 999 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hfinal : E' ≤ E_seq r + (Real.log 2 + 2 * Real.log (((r : ℝ) + 1) + 1) +
      2 * Real.log ((3 * ((r : ℝ) + 1)) + 1)) / ((r : ℝ) + 1) := by
    rw [← mul_le_mul_iff_of_pos_left hr1]
    have hrhs : ((r : ℝ) + 1) * (E_seq r + (Real.log 2 + 2 * Real.log (((r : ℝ) + 1) + 1) +
        2 * Real.log ((3 * ((r : ℝ) + 1)) + 1)) / ((r : ℝ) + 1)) =
        ((r : ℝ) + 1) * E_seq r + (Real.log 2 + 2 * Real.log (((r : ℝ) + 1) + 1) +
          2 * Real.log ((3 * ((r : ℝ) + 1)) + 1)) := by field_simp [hr1.ne']
    rw [hrhs]
    dsimp only [E_seq, klHalf]
    push_cast at hmid
    rw [← hd_eq]
    ring_nf at hmid ⊢
    linarith
  linarith

end Subcase5

section CounterexampleTheorem

/-- Explicit zero-Bhattacharyya counterexample to the fixed-threshold statement of Lemma
`lem-partition` (`ITW-2025_v02.tex`, Sec. III.C, lines 429–438): for `V = Bool`,
`P_V = Bern(1/1000)`, `X = Bool ⊕ (Fin 3 → Bool)`, `Y = Bool ⊕ (Fin 3 → Option Bool)`,
channel `W` combining a noiseless binary link on `Sum.inl` and a 3-bit BEC(1/2) on `Sum.inr`,
rate `t = 1`, and pair `Q 0 = Unif (inr _)`, `Q 1 = Unif (inl _)`:
* `0 < dualPartitionExp P_V W 1 Q < ⊤`;
* no fixed pair `(R₀, σ)` with `0 < R₀` independent of `(k, n)` and target `E'` can achieve
  `dualPartitionExp P_V W 1 Q` via `thresholdPartition` (both in the exact `lem-partition`
  form and even when dropping the `Filter.Tendsto Q_r` convergence requirement). -/
theorem lem_partition_fixed_threshold_zero_bhatt_counterexample :
    let P_V : PMF Bool := PMF.ofFintype
      (fun b ↦ if b then ((1 / 1000 : ℝ≥0) : ℝ≥0∞) else ((999 / 1000 : ℝ≥0) : ℝ≥0∞))
      (by
        rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ← ENNReal.coe_add]
        norm_cast; norm_num)
    let W : DiscreteChannel (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool)) := fun x ↦
      match x with
      | Sum.inl b => PMF.pure (Sum.inl b)
      | Sum.inr u => (PMF.uniformFintype (Fin 3 → Bool)).map
          (fun m ↦ Sum.inr (fun i ↦ if m i then none else some (u i)))
    let Q : Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool)) := fun c ↦
      match c with
      | 0 => (PMF.uniformFintype (Fin 3 → Bool)).map Sum.inr
      | 1 => (PMF.uniformFintype Bool).map Sum.inl
    (0 : EReal) < dualPartitionExp P_V W 1 Q ∧
    dualPartitionExp P_V W 1 Q < ⊤ ∧
    (¬ ∃ (R₀ : ℝ) (σ : Equiv.Perm (Fin 2)), 0 < R₀ ∧
      ∀ (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
        Filter.Tendsto n Filter.atTop Filter.atTop →
        Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds (1 : ℝ)) →
        ∃ (Q_r : ℕ → Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool)))
          (C : ∀ r, JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool))
            (k r) (n r)),
          (∀ r c, Q_r r c ∈ empTypes (Bool ⊕ (Fin 3 → Bool)) (n r)) ∧
          (∀ r c, (Q_r r c).support ⊆ (Q (σ c)).support) ∧
          (∀ r v, (C r).encoder v ∈
            typeClassFin (hn r) (Q_r r ((thresholdPartition Bool (k r) (n r) (hk r) R₀).assign
              (empType (hk r) v)))) ∧
          ∀ E' : ℝ, (E' : EReal) < dualPartitionExp P_V W 1 Q →
            ∀ᶠ r in Filter.atTop,
              jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E')) ∧
    (¬ ∃ (R₀ : ℝ) (σ : Equiv.Perm (Fin 2)), 0 < R₀ ∧
      ∀ (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
        Filter.Tendsto n Filter.atTop Filter.atTop →
        Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds (1 : ℝ)) →
        ∃ (Q_r : ℕ → Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool)))
          (C : ∀ r, JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool))
            (k r) (n r)),
          (∀ r c, Q_r r c ∈ empTypes (Bool ⊕ (Fin 3 → Bool)) (n r)) ∧
          (∀ r c, (Q_r r c).support ⊆ (Q (σ c)).support) ∧
          (∀ c x, Filter.Tendsto (fun r ↦ (Q_r r c x).toReal) Filter.atTop
            (nhds (Q (σ c) x).toReal)) ∧
          (∀ r v, (C r).encoder v ∈
            typeClassFin (hn r) (Q_r r ((thresholdPartition Bool (k r) (n r) (hk r) R₀).assign
              (empType (hk r) v)))) ∧
          ∀ E' : ℝ, (E' : EReal) < dualPartitionExp P_V W 1 Q →
            ∀ᶠ r in Filter.atTop,
              jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E')) := by
  intro P_V W Q
  have hPV : P_V = pcPV := PMF.ext fun b ↦ by cases b <;> rfl
  have hW : W = pcW := funext fun x ↦ by rcases x with b | u <;> rfl
  have hQ : Q = pcQ := funext fun c ↦ by fin_cases c <;> rfl
  rw [hPV, hW, hQ]
  have hstrong : ¬ ∃ (R₀ : ℝ) (σ : Equiv.Perm (Fin 2)), 0 < R₀ ∧
      ∀ (k n : ℕ → ℕ) (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
        Filter.Tendsto n Filter.atTop Filter.atTop →
        Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds (1 : ℝ)) →
        ∃ (Q_r : ℕ → Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool)))
          (C : ∀ r, JSCCCode Bool (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool))
            (k r) (n r)),
          (∀ r c, Q_r r c ∈ empTypes (Bool ⊕ (Fin 3 → Bool)) (n r)) ∧
          (∀ r c, (Q_r r c).support ⊆ (pcQ (σ c)).support) ∧
          (∀ r v, (C r).encoder v ∈
            typeClassFin (hn r) (Q_r r ((thresholdPartition Bool (k r) (n r) (hk r) R₀).assign
              (empType (hk r) v)))) ∧
          ∀ E' : ℝ, (E' : EReal) < dualPartitionExp pcPV pcW 1 pcQ →
            ∀ᶠ r in Filter.atTop,
              jsccAvgErrProb pcPV pcW (C r) ≤ Real.exp (-(n r : ℝ) * E') := by
    rintro ⟨R₀, σ, hR₀_pos, hfor⟩
    rcases lt_or_ge (Real.log 2) R₀ with hgt | hle
    · have hσ0_cases : σ 0 = 0 ∨ σ 0 = 1 := by
        by_cases h : σ 0 = 0
        · exact Or.inl h
        · refine Or.inr (Fin.ext ?_)
          have := (σ 0).2; have h' : (σ 0).1 ≠ 0 := fun h0 ↦ h (Fin.ext h0); omega
      rcases hσ0_cases with hσ0 | hσ0
      · obtain ⟨Q_r, C, _, hQ_supp, hC_enc, hC_ach⟩ := hfor (fun r ↦ r + 1) (fun r ↦ r + 1)
          Nat.succ_pos Nat.succ_pos (tendsto_add_atTop_nat 1)
          (tendsto_const_nhds.congr fun r ↦
            (div_self (Nat.cast_pos.2 (Nat.succ_pos r)).ne').symm)
        exact subcase2_contradiction hgt σ hσ0 Q_r C hQ_supp hC_enc hC_ach
      · obtain ⟨Q_r, C, hQ_mem, hQ_supp, hC_enc, hC_ach⟩ :=
          hfor pcK pcN pcK_pos pcN_pos pcN_tendsto pcK_div_pcN_tendsto
        exact balanced_subcases_contradiction σ (Or.inl ⟨hgt, hσ0⟩)
          Q_r C hQ_mem hQ_supp hC_enc hC_ach
    · have hσ1_cases : σ 1 = 0 ∨ σ 1 = 1 := by
        by_cases h : σ 1 = 0
        · exact Or.inl h
        · refine Or.inr (Fin.ext ?_)
          have := (σ 1).2; have h' : (σ 1).1 ≠ 0 := fun h0 ↦ h (Fin.ext h0); omega
      rcases hσ1_cases with hσ1 | hσ1
      · rcases eq_or_lt_of_le hle with hle' | hlt
        · obtain ⟨Q_r, C, hQ_mem, hQ_supp, hC_enc, hC_ach⟩ :=
            hfor pcK pcN pcK_pos pcN_pos pcN_tendsto pcK_div_pcN_tendsto
          exact balanced_subcases_contradiction σ (Or.inr (Or.inr ⟨hle', hσ1⟩))
            Q_r C hQ_mem hQ_supp hC_enc hC_ach
        · obtain ⟨Q_r, C, _, hQ_supp, hC_enc, hC_ach⟩ := hfor (fun r ↦ r + 1) (fun r ↦ r + 1)
            Nat.succ_pos Nat.succ_pos (tendsto_add_atTop_nat 1)
            (tendsto_const_nhds.congr fun r ↦
              (div_self (Nat.cast_pos.2 (Nat.succ_pos r)).ne').symm)
          exact subcase5_contradiction hR₀_pos hlt σ hσ1 Q_r C hQ_supp hC_enc hC_ach
      · obtain ⟨Q_r, C, hQ_mem, hQ_supp, hC_enc, hC_ach⟩ :=
          hfor pcK pcN pcK_pos pcN_pos pcN_tendsto pcK_div_pcN_tendsto
        exact balanced_subcases_contradiction σ (Or.inr (Or.inl ⟨hle, hσ1⟩))
          Q_r C hQ_mem hQ_supp hC_enc hC_ach
  refine ⟨dualPartitionExp_pc_pos_and_lt_top.1, dualPartitionExp_pc_pos_and_lt_top.2, hstrong, ?_⟩
  rintro ⟨R₀, σ, hR₀_pos, hfor⟩
  exact hstrong ⟨R₀, σ, hR₀_pos, fun k n hk hn hn_top hrate ↦
    let ⟨Q_r, C, h1, h2, _, h4, h5⟩ := hfor k n hk hn hn_top hrate
    ⟨Q_r, C, h1, h2, h4, h5⟩⟩

end CounterexampleTheorem

end Papers.arxiv_2507_03481

end
