module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07135.LocalLemmaBridge

/-!
# MPLE Score Second- and Fourth-Moment Bounds

Formalizes the uniform coordinate-score moment bounds for the first derivative
$\partial_\beta F(\beta; \sigma)$ (`mpleGrad`) of the weighted $k$-SAT log-pseudo-likelihood:

1. **Second-moment bound** (`gkk_first_deriv_second_moment_le`): proves
   $\mathbb{E}_{\Phi,\beta}[(\partial_\beta F(\beta;\sigma))^2] \le k d n$ via coordinate-wise
   score orthogonality for non-adjacent variables (Eq. (10) `eq: GKK bound 1`).
2. **Fourth-moment bound** (`gkk_first_deriv_fourth_moment_le`): proves
   $\mathbb{E}_{\Phi,\beta}[(\partial_\beta F(\beta;\sigma))^4] \le (3(kd)^2 + 4(kd)^3) n^2$
   via four-variable neighborhood isolation, enabling $O(1/n)$ MSE consistency for the exact
   unclamped MPLE (`mpleEst`).

## Main declarations

- `Papers.arxiv_2502_07135.gkk_first_deriv_second_moment_le`
- `Papers.arxiv_2502_07135.gkk_first_deriv_fourth_moment_le`

## Source correspondence

- `arxiv_sub3.tex`: `§2.2` (Eq. (10) `eq: GKK bound 1`, `arxiv_sub3.tex:374–381`).
-/

public section

namespace Papers.arxiv_2502_07135

open Finset BooleanFunction

private noncomputable def coordScore {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    (σ : Fin n → Bool) (i : Fin n) : ℝ :=
  (if σ i = true then 1 else 0) - mpleGradSummand Φ β σ i

private lemma abs_coordScore_le_one {n k : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool}
    (hσ : Φ.Satisfies σ) (β : ℝ) (i : Fin n) : |coordScore Φ β σ i| ≤ 1 := by
  have hm := mpleGradSummand_mem_Icc hσ β i
  have hi : (if σ i = true then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := by
    split_ifs <;> norm_num
  rw [coordScore, abs_le]
  constructor <;> linarith [hm.1, hm.2, hi.1, hi.2]

private lemma coordScore_eq_zero_of_not_isFlippable {n k : ℕ} {Φ : KSATFormula n k}
    {σ : Fin n → Bool} (hσ : Φ.Satisfies σ) {j : Fin n} (hnf : ¬ Φ.IsFlippable σ j)
    (β : ℝ) : coordScore Φ β σ j = 0 := by
  have hself : Φ.Satisfies (Function.update σ j (σ j)) := by
    rwa [Function.update_eq_self]
  have hnflip : ¬ Φ.Satisfies (Function.update σ j (!σ j)) := fun h ↦
    hnf (KSATFormula.isFlippable_iff.mpr ⟨hσ, by rw [flipVar_def]; exact h⟩)
  rw [coordScore, mpleGradSummand_def]
  cases h : σ j
  · rw [h] at hnflip hself
    simp only [Bool.not_false] at hnflip
    have ht0 : coordSatInd Φ σ j true = 0 := by
      rw [coordSatInd_def, ite_eq_right_of_eq_false _ _ (eq_false hnflip)]
    have hf1 : coordSatInd Φ σ j false = 1 := by
      rw [coordSatInd_def, ite_eq_left_of_eq_true _ _ (eq_true hself)]
    rw [ht0, hf1]
    simp
  · rw [h] at hnflip hself
    simp only [Bool.not_true] at hnflip
    have ht1 : coordSatInd Φ σ j true = 1 := by
      rw [coordSatInd_def, ite_eq_left_of_eq_true _ _ (eq_true hself)]
    have hf0 : coordSatInd Φ σ j false = 0 := by
      rw [coordSatInd_def, ite_eq_right_of_eq_false _ _ (eq_false hnflip)]
    have hpos : Real.exp β ≠ 0 := (Real.exp_pos β).ne'
    rw [ht1, hf0, mul_one, add_zero, div_self hpos]
    simp

private lemma coordScore_of_isFlippable {n k : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool}
    {j : Fin n} (hfl : Φ.IsFlippable σ j) (β : ℝ) :
    coordScore Φ β σ j =
      (if σ j = true then 1 else 0) - Real.exp β / (Real.exp β + 1) := by
  have h1 := (KSATFormula.isFlippable_iff.mp hfl).1
  have h2 := (KSATFormula.isFlippable_iff.mp hfl).2
  rw [flipVar_def] at h2
  have ht : Φ.Satisfies (Function.update σ j true) := by
    cases h : σ j
    · rwa [h] at h2
    · rwa [← h, Function.update_eq_self]
  have hf : Φ.Satisfies (Function.update σ j false) := by
    cases h : σ j
    · rwa [← h, Function.update_eq_self]
    · rwa [h] at h2
  rw [coordScore, mpleGradSummand_def, coordSatInd_def, coordSatInd_def,
    ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true hf), mul_one]

private lemma evalClause_eq_of_eqOn {n : ℕ} (c : Finset (Literal n)) {τ₁ τ₂ : Fin n → Bool}
    (h : ∀ v ∈ clauseVars c, τ₁ v = τ₂ v) : evalClause c τ₁ = evalClause c τ₂ := by
  simp only [evalClause_apply]
  congr 1
  exact propext (exists_congr fun l ↦ and_congr_right fun hl ↦ by
    have hv : l.var ∈ clauseVars c := mem_clauseVars_iff.mpr ⟨l, hl, rfl⟩
    simp only [Literal.eval_def, h l.var hv])

private lemma coordScore_flipVar_eq_of_not_adj {n k : ℕ} {Φ : KSATFormula n k}
    {σ : Fin n → Bool} {i j : Fin n} (hji : j ≠ i)
    (hno : ∀ c ∈ Φ.clauses, ¬ (i ∈ clauseVars c ∧ j ∈ clauseVars c))
    (hσ : Φ.Satisfies σ) (hσj : Φ.Satisfies (flipVar σ j)) (β : ℝ) :
    coordScore Φ β (flipVar σ j) i = coordScore Φ β σ i := by
  have hsat : ∀ b : Bool,
      Φ.Satisfies (Function.update (flipVar σ j) i b) ↔
        Φ.Satisfies (Function.update σ i b) := by
    intro b
    simp only [KSATFormula.satisfies_iff]
    refine forall₂_congr fun c hc ↦ ?_
    by_cases hi : i ∈ clauseVars c
    · have hj : j ∉ clauseVars c := fun hj' ↦ hno c hc ⟨hi, hj'⟩
      have heq : evalClause c (Function.update (flipVar σ j) i b) =
          evalClause c (Function.update σ i b) := by
        refine evalClause_eq_of_eqOn c fun v hv ↦ ?_
        by_cases hvi : v = i
        · subst hvi; simp
        · have hvj : v ≠ j := fun h ↦ hj (h ▸ hv)
          rw [Function.update_of_ne hvi, Function.update_of_ne hvi, flipVar_of_ne σ hvj]
      rw [heq]
    · have h1 : evalClause c (Function.update (flipVar σ j) i b) = true := by
        rw [evalClause_eq_of_eqOn c (τ₂ := flipVar σ j) fun v hv ↦
          Function.update_of_ne (fun h : v = i ↦ hi (h ▸ hv)) _ _]
        exact KSATFormula.satisfies_iff.mp hσj c hc
      have h2 : evalClause c (Function.update σ i b) = true := by
        rw [evalClause_eq_of_eqOn c (τ₂ := σ) fun v hv ↦
          Function.update_of_ne (fun h : v = i ↦ hi (h ▸ hv)) _ _]
        exact KSATFormula.satisfies_iff.mp hσ c hc
      simp [h1, h2]
  have hflip_i : (flipVar σ j) i = σ i := flipVar_of_ne σ hji.symm
  have hct : coordSatInd Φ (flipVar σ j) i true = coordSatInd Φ σ i true := by
    rw [coordSatInd_def, coordSatInd_def]
    exact if_congr (hsat true) rfl rfl
  have hcf : coordSatInd Φ (flipVar σ j) i false = coordSatInd Φ σ i false := by
    rw [coordSatInd_def, coordSatInd_def]
    exact if_congr (hsat false) rfl rfl
  rw [coordScore, coordScore, hflip_i, mpleGradSummand_def, mpleGradSummand_def, hct, hcf]

private lemma trueCount_flipVar_of_eq_true {n : ℕ} {σ : Fin n → Bool} {j : Fin n}
    (hj : σ j = true) : trueCount σ = trueCount (flipVar σ j) + 1 := by
  rw [trueCount_def, trueCount_def]
  have hjmem : j ∉ Finset.univ.filter (fun v : Fin n ↦ flipVar σ j v = true) := by
    simp [hj]
  have heq : Finset.univ.filter (fun v : Fin n ↦ σ v = true) =
      insert j (Finset.univ.filter (fun v : Fin n ↦ flipVar σ j v = true)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hv : v = j
    · subst hv; simp [hj]
    · simp [hv]
  rw [heq, Finset.card_insert_of_notMem hjmem]

private lemma gibbsExpectation_mul_coordScore_eq_zero {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    (j : Fin n) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ σ, Φ.Satisfies σ → Φ.Satisfies (flipVar σ j) → f (flipVar σ j) = f σ) :
    gibbsExpectation Φ β (fun σ ↦ f σ * coordScore Φ β σ j) = 0 := by
  let F : (Fin n → Bool) → ℝ := fun σ ↦ gibbsProb Φ β σ * (f σ * coordScore Φ β σ j)
  have hpair : ∀ σ : Fin n → Bool, F σ + F (flipVar σ j) = 0 := by
    intro σ
    by_cases h1 : Φ.Satisfies σ <;> by_cases h2 : Φ.Satisfies (flipVar σ j)
    · have hpair_sat : ∀ τ : Fin n → Bool, Φ.Satisfies τ → Φ.Satisfies (flipVar τ j) →
          τ j = true → F τ + F (flipVar τ j) = 0 := by
        intro τ hτ hτj hτjt
        have hfl1 : Φ.IsFlippable τ j := KSATFormula.isFlippable_iff.mpr ⟨hτ, hτj⟩
        have hfl2 : Φ.IsFlippable (flipVar τ j) j :=
          KSATFormula.isFlippable_iff.mpr ⟨hτj, by rw [flipVar_flipVar]; exact hτ⟩
        have hfi : f (flipVar τ j) = f τ := hf τ hτ hτj
        have hcj1 : coordScore Φ β τ j = 1 / (Real.exp β + 1) := by
          rw [coordScore_of_isFlippable hfl1 β, hτjt]
          simp only [↓reduceIte]
          have hden : Real.exp β + 1 ≠ 0 := by positivity
          field_simp [hden]; ring
        have hcj2 : coordScore Φ β (flipVar τ j) j = -(Real.exp β / (Real.exp β + 1)) := by
          rw [coordScore_of_isFlippable hfl2 β, flipVar_same, hτjt]; simp
        have hwt : gibbsWeight β τ = Real.exp β * gibbsWeight β (flipVar τ j) := by
          rw [gibbsWeight_def, gibbsWeight_def, trueCount_flipVar_of_eq_true hτjt, Nat.cast_add,
            Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm (Real.exp β)]
        have hp : gibbsProb Φ β τ = Real.exp β * gibbsProb Φ β (flipVar τ j) := by
          rw [gibbsProb_of_satisfies hτ, gibbsProb_of_satisfies hτj, hwt, mul_div_assoc]
        dsimp only [F]
        rw [hfi, hp, hcj1, hcj2]
        have hden : Real.exp β + 1 ≠ 0 := by positivity
        field_simp [hden]; ring
      cases hjt : σ j
      · have hτj : (flipVar σ j) j = true := by rw [flipVar_same, hjt]; rfl
        have hsum := hpair_sat (flipVar σ j) h2 (by rw [flipVar_flipVar]; exact h1) hτj
        rw [flipVar_flipVar, add_comm] at hsum
        exact hsum
      · exact hpair_sat σ h1 h2 hjt
    · have hnf : ¬ Φ.IsFlippable σ j := fun h ↦ h2 (KSATFormula.isFlippable_iff.mp h).2
      dsimp only [F]
      rw [coordScore_eq_zero_of_not_isFlippable h1 hnf β, gibbsProb_of_not_satisfies h2]; simp
    · have hnf : ¬ Φ.IsFlippable (flipVar σ j) j := fun h ↦
        h1 (by simpa [flipVar_flipVar] using (KSATFormula.isFlippable_iff.mp h).2)
      dsimp only [F]
      rw [gibbsProb_of_not_satisfies h1, coordScore_eq_zero_of_not_isFlippable h2 hnf β]; simp
    · dsimp only [F]
      rw [gibbsProb_of_not_satisfies h1, gibbsProb_of_not_satisfies h2]; simp
  have heq : ∑ σ : Fin n → Bool, F (flipVar σ j) = ∑ σ : Fin n → Bool, F σ :=
    Finset.sum_equiv
      ⟨fun σ ↦ flipVar σ j, fun σ ↦ flipVar σ j,
        fun σ ↦ flipVar_flipVar σ j, fun σ ↦ flipVar_flipVar σ j⟩
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have htwo : 2 * ∑ σ : Fin n → Bool, F σ = 0 := by
    calc 2 * ∑ σ : Fin n → Bool, F σ
      _ = ∑ σ : Fin n → Bool, F σ + ∑ σ : Fin n → Bool, F (flipVar σ j) := by linarith
      _ = ∑ σ : Fin n → Bool, (F σ + F (flipVar σ j)) := by rw [Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun σ _ ↦ hpair σ
  rw [gibbsExpectation_def]
  change ∑ σ : Fin n → Bool, F σ = 0
  linarith

private lemma gibbsExpectation_coordScore_mul_eq_zero {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    {i j : Fin n} (hji : j ≠ i)
    (hno : ∀ c ∈ Φ.clauses, ¬ (i ∈ clauseVars c ∧ j ∈ clauseVars c)) :
    gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j) = 0 :=
  gibbsExpectation_mul_coordScore_eq_zero Φ β j (fun σ ↦ coordScore Φ β σ i)
    fun _ h1 h2 ↦ coordScore_flipVar_eq_of_not_adj hji hno h1 h2 β

private lemma card_insert_nbrVars_le {n k d : ℕ} {Φ : KSATFormula n k} (hΦ : Φ.InClass d)
    (i : Fin n) : (insert i (nbrVars Φ i)).card ≤ (k - 1) * d + 1 := by
  have hsub : nbrVars Φ i ⊆ (Φ.clauses.filter (fun c ↦ i ∈ clauseVars c)).biUnion
      (fun c ↦ clauseVars c \ {i}) := fun w hw ↦ by
    obtain ⟨hne, c, hc, hv, hw'⟩ := mem_nbrVars_iff.mp hw
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hv⟩,
      Finset.mem_sdiff.mpr ⟨hw', Finset.notMem_singleton.mpr hne⟩⟩
  have hnbr : (nbrVars Φ i).card ≤ d * (k - 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ k - 1) fun c hc ↦ ?_).trans ?_
    · rw [Finset.mem_filter] at hc
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hc.2,
        Φ.card_clauseVars_eq hc.1]
    · rw [Finset.sum_const, smul_eq_mul, ← Φ.varDegree_def]
      exact Nat.mul_le_mul_right _ (KSATFormula.inClass_iff.mp hΦ i)
  have hle : (insert i (nbrVars Φ i)).card ≤ (nbrVars Φ i).card + 1 :=
    Finset.card_insert_le _ _
  rw [mul_comm d (k - 1)] at hnbr
  omega

/-- Uniform linear upper bound on the second moment of the first derivative of the
log-pseudo-likelihood function for any $d, k \ge 1$ and $\beta \in \mathbb{R}$. -/
theorem gkk_first_deriv_second_moment_le {n k d : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {Φ : KSATFormula n k} (hΦ : Φ.InClass d) (β : ℝ) :
    gibbsExpectation Φ β (fun σ ↦ (mpleGrad Φ β σ) ^ 2) ≤ (k : ℝ) * (d : ℝ) * (n : ℝ) := by
  have hsq : ∀ σ : Fin n → Bool,
      (mpleGrad Φ β σ) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, coordScore Φ β σ i * coordScore Φ β σ j := by
    intro σ
    rw [mpleGrad_eq_sum]
    change (∑ i : Fin n, coordScore Φ β σ i) ^ 2 = _
    rw [sq, Finset.sum_mul_sum]
  have hE : gibbsExpectation Φ β (fun σ ↦ (mpleGrad Φ β σ) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j) := by
    simp_rw [gibbsExpectation_def, hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hE]
  have hpair_le : ∀ i j : Fin n,
      gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j) ≤ 1 := by
    intro i j
    by_cases hSat : Φ.IsSatisfiable
    · rw [gibbsExpectation_def, ← sum_gibbsProb_eq_one hSat β]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      by_cases hσ : Φ.Satisfies σ
      · have hmul : coordScore Φ β σ i * coordScore Φ β σ j ≤ 1 := by
          have h1 := abs_coordScore_le_one hσ β i
          have h2 := abs_coordScore_le_one hσ β j
          calc coordScore Φ β σ i * coordScore Φ β σ j
            _ ≤ |coordScore Φ β σ i * coordScore Φ β σ j| := le_abs_self _
            _ = |coordScore Φ β σ i| * |coordScore Φ β σ j| := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul (gibbsProb_nonneg Φ β σ)
      · rw [gibbsProb_of_not_satisfies hσ, zero_mul]
    · have hzero : gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j) = 0 := by
        rw [gibbsExpectation_def]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hns : ¬ Φ.Satisfies σ := fun h ↦ hSat (KSATFormula.isSatisfiable_iff.mpr ⟨σ, h⟩)
        rw [gibbsProb_of_not_satisfies hns, zero_mul]
      linarith
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j)) ≤
        (k : ℝ) * (d : ℝ) := by
    intro i
    have hsplit : (∑ j : Fin n,
          gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j)) =
        ∑ j ∈ insert i (nbrVars Φ i),
          gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun j ↦ j ∈ insert i (nbrVars Φ i))]
      have hzero : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ∈ insert i (nbrVars Φ i)),
          gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_filter, Finset.mem_insert, mem_nbrVars_iff] at hj
        push Not at hj
        have hji : j ≠ i := hj.2.1
        have hno : ∀ c ∈ Φ.clauses, ¬ (i ∈ clauseVars c ∧ j ∈ clauseVars c) :=
          fun c hc ⟨hi, hjc⟩ ↦ hj.2.2 hji c hc hi hjc
        exact gibbsExpectation_coordScore_mul_eq_zero Φ β hji hno
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j ∈ insert i (nbrVars Φ i)) =
          insert i (nbrVars Φ i) := by
        ext j; simp
      rw [hzero, add_zero, hfilt]
    rw [hsplit]
    have hcard : (insert i (nbrVars Φ i)).card ≤ k * d := by
      have hle := card_insert_nbrVars_le hΦ i
      have hkd : (k - 1) * d + 1 ≤ k * d := by
        nth_rw 2 [← Nat.sub_add_cancel hk]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact hle.trans hkd
    calc ∑ j ∈ insert i (nbrVars Φ i),
          gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j)
      _ ≤ ∑ _j ∈ insert i (nbrVars Φ i), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hpair_le i j
      _ = ((insert i (nbrVars Φ i)).card : ℝ) := by simp
      _ ≤ (k : ℝ) * (d : ℝ) := by exact_mod_cast hcard
  calc ∑ i : Fin n, ∑ j : Fin n,
        gibbsExpectation Φ β (fun σ ↦ coordScore Φ β σ i * coordScore Φ β σ j)
    _ ≤ ∑ _i : Fin n, (k : ℝ) * (d : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (k : ℝ) * (d : ℝ) * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma mem_insert_nbrVars_symm {n k : ℕ} {Φ : KSATFormula n k} {i j : Fin n} :
    j ∈ insert i (nbrVars Φ i) ↔ i ∈ insert j (nbrVars Φ j) := by
  simp only [Finset.mem_insert, mem_nbrVars_iff]
  constructor
  · rintro (rfl | ⟨hne, c, hc, hi, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hne.symm, c, hc, hj, hi⟩
  · rintro (rfl | ⟨hne, c, hc, hj, hi⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hne.symm, c, hc, hi, hj⟩

private lemma gibbsExpectation_coordScore_quad_eq_zero {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    {a b c j : Fin n} (ha : j ∉ insert a (nbrVars Φ a))
    (hb : j ∉ insert b (nbrVars Φ b)) (hc : j ∉ insert c (nbrVars Φ c)) :
    gibbsExpectation Φ β
      (fun σ ↦ coordScore Φ β σ a * coordScore Φ β σ b * coordScore Φ β σ c *
        coordScore Φ β σ j) = 0 := by
  have hflip : ∀ x : Fin n, j ∉ insert x (nbrVars Φ x) →
      ∀ σ, Φ.Satisfies σ → Φ.Satisfies (flipVar σ j) →
        coordScore Φ β (flipVar σ j) x = coordScore Φ β σ x := by
    intro x hx σ h1 h2
    simp only [Finset.mem_insert, mem_nbrVars_iff, not_or, not_and, not_exists] at hx
    exact coordScore_flipVar_eq_of_not_adj hx.1 (fun cl hcl ⟨hxc, hjc⟩ ↦ hx.2 hx.1 cl hcl hxc hjc)
      h1 h2 β
  exact gibbsExpectation_mul_coordScore_eq_zero Φ β j
    (fun σ ↦ coordScore Φ β σ a * coordScore Φ β σ b * coordScore Φ β σ c)
    fun σ h1 h2 ↦ by rw [hflip a ha σ h1 h2, hflip b hb σ h1 h2, hflip c hc σ h1 h2]

/-- Uniform $O(n^2)$ fourth-moment bound on the first derivative of the log-pseudo-likelihood
function for any $d, k \ge 1$ and $\beta \in \mathbb{R}$. -/
theorem gkk_first_deriv_fourth_moment_le {n k d : ℕ} (_hd : 1 ≤ d) (hk : 1 ≤ k)
    {Φ : KSATFormula n k} (hΦ : Φ.InClass d) (β : ℝ) :
    gibbsExpectation Φ β (fun σ ↦ (mpleGrad Φ β σ) ^ 4) ≤
      (3 * ((k : ℝ) * d) ^ 2 + 4 * ((k : ℝ) * d) ^ 3) * (n : ℝ) ^ 2 := by
  classical
  have hquad : ∀ σ : Fin n → Bool,
      (mpleGrad Φ β σ) ^ 4 =
        ∑ p : Fin n × Fin n × Fin n × Fin n,
          coordScore Φ β σ p.1 * coordScore Φ β σ p.2.1 *
            coordScore Φ β σ p.2.2.1 * coordScore Φ β σ p.2.2.2 := by
    intro σ
    rw [mpleGrad_eq_sum]
    change (∑ i : Fin n, coordScore Φ β σ i) ^ 4 = _
    simp only [Fintype.sum_prod_type]
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  let N : Fin n → Finset (Fin n) := fun i ↦ insert i (nbrVars Φ i)
  have hN_card : ∀ i : Fin n, (N i).card ≤ k * d := fun i ↦ by
    have hkd : (k - 1) * d + 1 ≤ k * d := by
      nth_rw 2 [← Nat.sub_add_cancel hk]; rw [Nat.add_mul, Nat.one_mul]; omega
    exact (card_insert_nbrVars_le hΦ i).trans hkd
  let pairS : Finset (Fin n × Fin n) := Finset.univ.biUnion fun i ↦ (N i).image (fun j ↦ (i, j))
  have hpair_mem : ∀ {i j : Fin n}, (i, j) ∈ pairS ↔ j ∈ N i := fun {i j} ↦ by
    simp only [pairS, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hw, heq1, heq2⟩ ↦ heq1 ▸ heq2 ▸ hw, fun hj ↦ ⟨i, j, hj, rfl, rfl⟩⟩
  have hpair_card : pairS.card ≤ n * (k * d) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ (Finset.card_image_le.trans (hN_card i))).trans ?_
    simp [Finset.sum_const, smul_eq_mul]
  let starS : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.biUnion fun c ↦
      ((N c) ×ˢ ((N c) ×ˢ (N c))).image fun q ↦ (c, q.1, q.2.1, q.2.2)
  have hstar_mem : ∀ {c a b e : Fin n}, a ∈ N c → b ∈ N c → e ∈ N c → (c, a, b, e) ∈ starS := by
    intro c a b e ha hb he
    simp only [starS, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product]
    exact ⟨c, (a, b, e), ⟨ha, hb, he⟩, rfl⟩
  have hstar_card : starS.card ≤ n * (k * d) ^ 3 := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (k * d) ^ 3) fun c _ ↦
      Finset.card_image_le.trans ?_).trans ?_
    · rw [Finset.card_product, Finset.card_product]
      calc #(N c) * (#(N c) * #(N c)) = #(N c) ^ 3 := by ring
        _ ≤ (k * d) ^ 3 := Nat.pow_le_pow_left (hN_card c) 3
    · simp [Finset.sum_const, smul_eq_mul]
  let M1 := (pairS ×ˢ pairS).image fun q ↦ (q.1.1, q.1.2, q.2.1, q.2.2)
  let M2 := (pairS ×ˢ pairS).image fun q ↦ (q.1.1, q.2.1, q.1.2, q.2.2)
  let M3 := (pairS ×ˢ pairS).image fun q ↦ (q.1.1, q.2.1, q.2.2, q.1.2)
  let T2 := starS.image fun q ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)
  let T3 := starS.image fun q ↦ (q.2.1, q.2.2.1, q.1, q.2.2.2)
  let T4 := starS.image fun q ↦ (q.2.1, q.2.2.1, q.2.2.2, q.1)
  let S4 := M1 ∪ M2 ∪ M3 ∪ starS ∪ T2 ∪ T3 ∪ T4
  have hS4_card : S4.card ≤ 3 * (n * (k * d)) ^ 2 + 4 * (n * (k * d) ^ 3) := by
    have hM : ∀ f : (Fin n × Fin n) × (Fin n × Fin n) → Fin n × Fin n × Fin n × Fin n,
        ((pairS ×ˢ pairS).image f).card ≤ (n * (k * d)) ^ 2 := fun f ↦
      Finset.card_image_le.trans
        (by rw [Finset.card_product, sq]; exact Nat.mul_le_mul hpair_card hpair_card)
    have hT : ∀ f : Fin n × Fin n × Fin n × Fin n → Fin n × Fin n × Fin n × Fin n,
        (starS.image f).card ≤ n * (k * d) ^ 3 := fun f ↦
      Finset.card_image_le.trans hstar_card
    have := Finset.card_union_le (M1 ∪ M2 ∪ M3 ∪ starS ∪ T2 ∪ T3) T4
    have := Finset.card_union_le (M1 ∪ M2 ∪ M3 ∪ starS ∪ T2) T3
    have := Finset.card_union_le (M1 ∪ M2 ∪ M3 ∪ starS) T2
    have := Finset.card_union_le (M1 ∪ M2 ∪ M3) starS
    have := Finset.card_union_le (M1 ∪ M2) M3
    have := Finset.card_union_le M1 M2
    linarith [hM (fun q ↦ (q.1.1, q.1.2, q.2.1, q.2.2)),
      hM (fun q ↦ (q.1.1, q.2.1, q.1.2, q.2.2)),
      hM (fun q ↦ (q.1.1, q.2.1, q.2.2, q.1.2)), hstar_card,
      hT (fun q ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)),
      hT (fun q ↦ (q.2.1, q.2.2.1, q.1, q.2.2.2)),
      hT (fun q ↦ (q.2.1, q.2.2.1, q.2.2.2, q.1))]
  have hE : gibbsExpectation Φ β (fun σ ↦ (mpleGrad Φ β σ) ^ 4) =
      ∑ p : Fin n × Fin n × Fin n × Fin n,
        gibbsExpectation Φ β (fun σ ↦
          coordScore Φ β σ p.1 * coordScore Φ β σ p.2.1 *
            coordScore Φ β σ p.2.2.1 * coordScore Φ β σ p.2.2.2) := by
    simp_rw [gibbsExpectation_def, hquad, Finset.mul_sum]; exact Finset.sum_comm
  have hzero : ∀ p : Fin n × Fin n × Fin n × Fin n, p ∉ S4 →
      gibbsExpectation Φ β (fun σ ↦
        coordScore Φ β σ p.1 * coordScore Φ β σ p.2.1 *
          coordScore Φ β σ p.2.2.1 * coordScore Φ β σ p.2.2.2) = 0 := by
    rintro ⟨a, b, c, e⟩ hp
    have hcases : (a ∉ N b ∧ a ∉ N c ∧ a ∉ N e) ∨ (b ∉ N a ∧ b ∉ N c ∧ b ∉ N e) ∨
        (c ∉ N a ∧ c ∉ N b ∧ c ∉ N e) ∨ (e ∉ N a ∧ e ∉ N b ∧ e ∉ N c) := by
      by_contra hnone
      simp only [not_or, not_and, not_not] at hnone
      rcases hnone with ⟨hA, hB, hC, hE_deg⟩
      have hm1 : ¬ (b ∈ N a ∧ e ∈ N c) := fun ⟨h1, h2⟩ ↦ hp <| by
        simp only [S4, Finset.mem_union, M1, Finset.mem_image, Finset.mem_product, Prod.exists]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl
          ⟨a, b, c, e, ⟨hpair_mem.mpr h1, hpair_mem.mpr h2⟩, rfl⟩
      have hm2 : ¬ (c ∈ N a ∧ e ∈ N b) := fun ⟨h1, h2⟩ ↦ hp <| by
        simp only [S4, Finset.mem_union, M2, Finset.mem_image, Finset.mem_product, Prod.exists]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
          ⟨a, c, b, e, ⟨hpair_mem.mpr h1, hpair_mem.mpr h2⟩, rfl⟩
      have hm3 : ¬ (e ∈ N a ∧ c ∈ N b) := fun ⟨h1, h2⟩ ↦ hp <| by
        simp only [S4, Finset.mem_union, M3, Finset.mem_image, Finset.mem_product, Prod.exists]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
          ⟨a, e, b, c, ⟨hpair_mem.mpr h1, hpair_mem.mpr h2⟩, rfl⟩
      have hs1 : ¬ (b ∈ N a ∧ c ∈ N a ∧ e ∈ N a) := fun ⟨h1, h2, h3⟩ ↦ hp <| by
        simp only [S4, Finset.mem_union]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inr (hstar_mem h1 h2 h3)
      have hs2 : ¬ (a ∈ N b ∧ c ∈ N b ∧ e ∈ N b) := fun ⟨h1, h2, h3⟩ ↦ hp <| by
        simp only [S4, Finset.mem_union, T2, Finset.mem_image]
        exact Or.inl <| Or.inl <| Or.inr ⟨(b, a, c, e), hstar_mem h1 h2 h3, rfl⟩
      have hs3 : ¬ (a ∈ N c ∧ b ∈ N c ∧ e ∈ N c) := fun ⟨h1, h2, h3⟩ ↦ hp <| by
        simp only [S4, Finset.mem_union, T3, Finset.mem_image]
        exact Or.inl <| Or.inr ⟨(c, a, b, e), hstar_mem h1 h2 h3, rfl⟩
      have hs4 : ¬ (a ∈ N e ∧ b ∈ N e ∧ c ∈ N e) := fun ⟨h1, h2, h3⟩ ↦ hp <| by
        simp only [S4, Finset.mem_union, T4, Finset.mem_image]
        exact Or.inr ⟨(e, a, b, c), hstar_mem h1 h2 h3, rfl⟩
      have hsym : ∀ x y : Fin n, x ∈ N y ↔ y ∈ N x := fun _ _ ↦ mem_insert_nbrVars_symm
      by_cases hab : b ∈ N a
      · have hec : e ∉ N c := fun h ↦ hm1 ⟨hab, h⟩
        by_cases hcb : c ∈ N b
        · have hea : e ∉ N a := fun h ↦ hm3 ⟨h, hcb⟩
          have heb : e ∈ N b := by
            by_contra heb'
            have hae : e ∉ N a := hea
            exact hec (hE_deg hae heb')
          have hca : c ∉ N a := fun h ↦ hm2 ⟨h, heb⟩
          exact hs2 ⟨(hsym _ _).mpr hab, hcb, heb⟩
        · have hca : c ∈ N a := by
            by_contra hca'
            exact hec ((hsym c e).mp (hC hca' hcb))
          have heb : e ∉ N b := fun h ↦ hm2 ⟨hca, h⟩
          have hea : e ∈ N a := by
            by_contra hea'
            exact hec (hE_deg hea' heb)
          exact hs1 ⟨hab, hca, hea⟩
      · have hba : a ∉ N b := fun h ↦ hab ((hsym _ _).mp h)
        by_cases hac : c ∈ N a
        · have heb : e ∉ N b := fun h ↦ hm2 ⟨hac, h⟩
          have hcb : c ∈ N b := by
            by_contra hcb'
            exact heb ((hsym b e).mp (hB (fun h ↦ hba ((hsym b a).mp h))
              (fun h ↦ hcb' ((hsym b c).mp h))))
          have hea : e ∉ N a := fun h ↦ hm3 ⟨h, hcb⟩
          have hec : e ∈ N c := by
            by_contra hec'
            exact hec' (hE_deg hea heb)
          exact hs3 ⟨(hsym _ _).mpr hac, (hsym _ _).mpr hcb, hec⟩
        · have hae : a ∈ N e := hA (fun h ↦ hab ((hsym _ _).mp h))
            (fun h ↦ hac ((hsym _ _).mp h))
          have hcb : c ∉ N b := fun h ↦ hm3 ⟨(hsym _ _).mpr hae, h⟩
          have hce : c ∈ N e := by
            by_contra hce'
            exact hce' (hC hac hcb)
          have heb : b ∈ N e := by
            by_contra heb'
            exact heb' (hB (fun h ↦ hba ((hsym b a).mp h))
              (fun h ↦ hcb ((hsym b c).mp h)))
          exact hs4 ⟨hae, heb, hce⟩
    rcases hcases with ⟨ha1, ha2, ha3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨he1, he2, he3⟩
    · have hfn : (fun σ ↦ coordScore Φ β σ a * coordScore Φ β σ b *
          coordScore Φ β σ c * coordScore Φ β σ e) =
          (fun σ ↦ coordScore Φ β σ b * coordScore Φ β σ c *
            coordScore Φ β σ e * coordScore Φ β σ a) := by
        ext σ; ring
      rw [hfn]; exact gibbsExpectation_coordScore_quad_eq_zero Φ β ha1 ha2 ha3
    · have hfn : (fun σ ↦ coordScore Φ β σ a * coordScore Φ β σ b *
          coordScore Φ β σ c * coordScore Φ β σ e) =
          (fun σ ↦ coordScore Φ β σ a * coordScore Φ β σ c *
            coordScore Φ β σ e * coordScore Φ β σ b) := by
        ext σ; ring
      rw [hfn]; exact gibbsExpectation_coordScore_quad_eq_zero Φ β hb1 hb2 hb3
    · have hfn : (fun σ ↦ coordScore Φ β σ a * coordScore Φ β σ b *
          coordScore Φ β σ c * coordScore Φ β σ e) =
          (fun σ ↦ coordScore Φ β σ a * coordScore Φ β σ b *
            coordScore Φ β σ e * coordScore Φ β σ c) := by
        ext σ; ring
      rw [hfn]; exact gibbsExpectation_coordScore_quad_eq_zero Φ β hc1 hc2 hc3
    · exact gibbsExpectation_coordScore_quad_eq_zero Φ β he1 he2 he3
  have hle1 : ∀ p : Fin n × Fin n × Fin n × Fin n,
      gibbsExpectation Φ β (fun σ ↦
        coordScore Φ β σ p.1 * coordScore Φ β σ p.2.1 *
          coordScore Φ β σ p.2.2.1 * coordScore Φ β σ p.2.2.2) ≤ 1 := by
    intro p
    by_cases hSat : Φ.IsSatisfiable
    · rw [gibbsExpectation_def, ← sum_gibbsProb_eq_one hSat β]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      by_cases hσ : Φ.Satisfies σ
      · have hmul : coordScore Φ β σ p.1 * coordScore Φ β σ p.2.1 *
            coordScore Φ β σ p.2.2.1 * coordScore Φ β σ p.2.2.2 ≤ 1 := by
          have h1 := abs_coordScore_le_one hσ β p.1
          have h2 := abs_coordScore_le_one hσ β p.2.1
          have h3 := abs_coordScore_le_one hσ β p.2.2.1
          have h4 := abs_coordScore_le_one hσ β p.2.2.2
          calc _ ≤ |coordScore Φ β σ p.1 * coordScore Φ β σ p.2.1 *
                coordScore Φ β σ p.2.2.1 * coordScore Φ β σ p.2.2.2| := le_abs_self _
            _ = |coordScore Φ β σ p.1| * |coordScore Φ β σ p.2.1| *
                |coordScore Φ β σ p.2.2.1| * |coordScore Φ β σ p.2.2.2| := by
                simp only [abs_mul]
            _ ≤ 1 * 1 * 1 * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
                  h3 (abs_nonneg _) (by norm_num)) h4 (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul (gibbsProb_nonneg Φ β σ)
      · rw [gibbsProb_of_not_satisfies hσ, zero_mul]
    · rw [gibbsExpectation_def]
      refine (Finset.sum_eq_zero fun σ _ ↦ ?_).trans_le zero_le_one
      have hns : ¬ Φ.Satisfies σ := fun h ↦ hSat (KSATFormula.isSatisfiable_iff.mpr ⟨σ, h⟩)
      rw [gibbsProb_of_not_satisfies hns, zero_mul]
  rw [hE, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ p ∈ S4)]
  have hzero_sum : (∑ p ∈ Finset.univ.filter (fun p ↦ p ∉ S4),
      gibbsExpectation Φ β (fun σ ↦
        coordScore Φ β σ p.1 * coordScore Φ β σ p.2.1 *
          coordScore Φ β σ p.2.2.1 * coordScore Φ β σ p.2.2.2)) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ hzero p (Finset.mem_filter.mp hp).2
  rw [hzero_sum, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_le : (∑ p ∈ S4, gibbsExpectation Φ β (fun σ ↦
      coordScore Φ β σ p.1 * coordScore Φ β σ p.2.1 *
        coordScore Φ β σ p.2.2.1 * coordScore Φ β σ p.2.2.2)) ≤ (S4.card : ℝ) := by
    calc _ ≤ ∑ _p ∈ S4, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ hle1 p
      _ = (S4.card : ℝ) := by simp
  refine hsum_le.trans ?_
  have hS4_real : (S4.card : ℝ) ≤
      3 * ((n : ℝ) * ((k : ℝ) * d)) ^ 2 + 4 * ((n : ℝ) * ((k : ℝ) * d) ^ 3) := by
    exact_mod_cast hS4_card
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact le_self_pow₀ (by exact_mod_cast hn) (by decide)
  calc (S4.card : ℝ)
    _ ≤ 3 * ((n : ℝ) * ((k : ℝ) * d)) ^ 2 + 4 * ((n : ℝ) * ((k : ℝ) * d) ^ 3) := hS4_real
    _ = 3 * ((k : ℝ) * d) ^ 2 * (n : ℝ) ^ 2 + 4 * ((k : ℝ) * d) ^ 3 * (n : ℝ) := by ring
    _ ≤ 3 * ((k : ℝ) * d) ^ 2 * (n : ℝ) ^ 2 + 4 * ((k : ℝ) * d) ^ 3 * (n : ℝ) ^ 2 := by
        gcongr
    _ = (3 * ((k : ℝ) * d) ^ 2 + 4 * ((k : ℝ) * d) ^ 3) * (n : ℝ) ^ 2 := by ring

end Papers.arxiv_2502_07135
