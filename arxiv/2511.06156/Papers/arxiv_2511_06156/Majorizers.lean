module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Schaller, Stephen Boyd, "A Note
   on Optimal Product Pricing", arXiv:2511.06156 (v4), https://arxiv.org/abs/2511.06156.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06156.Problem
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.LHopital

/-!
# Convex-Concave Procedure and Quadratic Minorization-Maximization

Formalization of Sections 4.1 and 4.2 of Maximilian Schaller
and Stephen Boyd, *A Note on Optimal Product Pricing* (`arXiv:2511.06156`), covering:

1. **Convex-Concave Procedure**: concavity and continuity of the
   linearized-revenue surrogate `ccpSurrogate` and subproblem objective `ccpSubproblemObj`,
   tangency and global minorization `ccpSurrogate_le_profit`, subproblem maximizer existence
   `exists_isMaxOn_ccpSubproblemObj`, monotone profit ascent `profit_le_of_ccp_step`, and
   iterated sequence existence and convergence `exists_ccp_seq` / `tendsto_profit_of_ccp_seq`.
2. **Quadratic Minorization-Maximization**: sharp quadratic majorizer
   `expQuadMajorizer` of `exp` with coefficient `qmmBeta` (including L'Hôpital continuity
   `tendsto_qmmBeta_zero` / `continuous_qmmBeta` and sharpness at both `δHat < δMax` and
   `δHat = δMax`), concavity and continuity of `qmmSurrogate` and `qmmSubproblemObj`, QP
   maximizer existence `exists_isMaxOn_qmmSubproblemObj`, monotone profit ascent
   `profit_le_of_qmm_step`, and iterated sequence existence and convergence `exists_qmm_seq` /
   `tendsto_profit_of_qmm_seq`.

## Main declarations

- `Papers.arxiv_2511_06156.ccpSurrogate`, `Papers.arxiv_2511_06156.ccpSubproblemObj`,
  `Papers.arxiv_2511_06156.concaveOn_ccpSurrogate`,
  `Papers.arxiv_2511_06156.concaveOn_ccpSubproblemObj`,
  `Papers.arxiv_2511_06156.exists_isMaxOn_ccpSubproblemObj`,
  `Papers.arxiv_2511_06156.profit_le_of_ccp_step`,
  `Papers.arxiv_2511_06156.tendsto_profit_of_ccp_seq`,
  `Papers.arxiv_2511_06156.exists_ccp_seq`.
- `Papers.arxiv_2511_06156.qmmBeta`, `Papers.arxiv_2511_06156.tendsto_qmmBeta_zero`,
  `Papers.arxiv_2511_06156.continuous_qmmBeta`,
  `Papers.arxiv_2511_06156.expQuadMajorizer`, `Papers.arxiv_2511_06156.exp_le_expQuadMajorizer`,
  `Papers.arxiv_2511_06156.expQuadMajorizer_sharp`,
  `Papers.arxiv_2511_06156.expQuadMajorizer_sharp_eq`,
  `Papers.arxiv_2511_06156.qmmSurrogate`, `Papers.arxiv_2511_06156.qmmSubproblemObj`,
  `Papers.arxiv_2511_06156.concaveOn_qmmSubproblemObj`,
  `Papers.arxiv_2511_06156.exists_isMaxOn_qmmSubproblemObj`,
  `Papers.arxiv_2511_06156.profit_le_of_qmm_step`,
  `Papers.arxiv_2511_06156.tendsto_profit_of_qmm_seq`,
  `Papers.arxiv_2511_06156.exists_qmm_seq`.

## Source correspondence

- `pricing.tex`, Sections 4.1 and 4.2
  (`\label{s-ccp}`, lines 635–754).

## Source notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2511_06156

open Matrix Finset Filter

section CCP

variable {n : Type*} [Fintype n]

/-- Linearized-revenue CCP surrogate around `πHat`, retaining the constant
tangent offset so that `ccpSurrogate rNom κNom E πHat πHat = profit rNom κNom E πHat`. -/
noncomputable def ccpSurrogate (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (πHat π : n → ℝ) : ℝ :=
  ∑ i, (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
      (1 + ((E *ᵥ π) i + π i) - ((E *ᵥ πHat) i + πHat i)) -
    κNom i * Real.exp ((E *ᵥ π) i))

/-- CCP subproblem objective obtained from `ccpSurrogate` by dropping the
`π`-independent constant term. -/
noncomputable def ccpSubproblemObj (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (πHat π : n → ℝ) : ℝ :=
  ∑ i, (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) * ((E *ᵥ π) i + π i) -
    κNom i * Real.exp ((E *ᵥ π) i))

/-- `ccpSurrogate` and `ccpSubproblemObj` differ by a constant independent of `π`. -/
theorem ccpSurrogate_sub_ccpSubproblemObj (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (πHat π : n → ℝ) :
    ccpSurrogate rNom κNom E πHat π - ccpSubproblemObj rNom κNom E πHat π =
      ∑ i, rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) * (1 - ((E *ᵥ πHat) i + πHat i)) := by
  simp only [ccpSurrogate, ccpSubproblemObj, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ by ring

/-- At the expansion point `πHat`, `ccpSurrogate` equals the true profit. -/
theorem ccpSurrogate_self (rNom κNom : n → ℝ) (E : Matrix n n ℝ) (πHat : n → ℝ) :
    ccpSurrogate rNom κNom E πHat πHat = profit rNom κNom E πHat := by
  simp [ccpSurrogate, profit_def]

/-- When `rNom ≥ 0`, `ccpSurrogate` globally minorizes the true profit on `n → ℝ`. -/
theorem ccpSurrogate_le_profit {rNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i)
    (κNom : n → ℝ) (E : Matrix n n ℝ) (πHat π : n → ℝ) :
    ccpSurrogate rNom κNom E πHat π ≤ profit rNom κNom E π := by
  simp only [ccpSurrogate, profit_def]
  refine sum_le_sum fun i _ ↦ ?_
  refine sub_le_sub_right ?_ _
  set zHat : ℝ := (E *ᵥ πHat) i + πHat i
  set z : ℝ := (E *ᵥ π) i + π i
  have h1 : 1 + (z - zHat) ≤ Real.exp (z - zHat) := by linarith [Real.add_one_le_exp (z - zHat)]
  have h2 : rNom i * Real.exp zHat * (1 + (z - zHat)) ≤
      rNom i * Real.exp zHat * Real.exp (z - zHat) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg (hr i) (Real.exp_pos zHat).le)
  have hexp : Real.exp zHat * Real.exp (z - zHat) = Real.exp z := by
    rw [← Real.exp_add, add_sub_cancel]
  calc
    rNom i * Real.exp zHat * (1 + z - zHat) = rNom i * Real.exp zHat * (1 + (z - zHat)) := by ring
    _ ≤ rNom i * Real.exp zHat * Real.exp (z - zHat) := h2
    _ = rNom i * (Real.exp zHat * Real.exp (z - zHat)) := by ring
    _ = rNom i * Real.exp z := by rw [hexp]

/-- When `κNom ≥ 0`, `π ↦ ccpSurrogate rNom κNom E πHat π` is concave on `n → ℝ`. -/
theorem concaveOn_ccpSurrogate (rNom : n → ℝ) {κNom : n → ℝ} (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) (πHat : n → ℝ) :
    ConcaveOn ℝ Set.univ (ccpSurrogate rNom κNom E πHat) := by
  have heq : ccpSurrogate rNom κNom E πHat =
      (fun π ↦ ∑ i, rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
        (1 + ((E *ᵥ π) i + π i) - ((E *ᵥ πHat) i + πHat i))) - costTerm κNom E := by
    ext π
    simp [ccpSurrogate, costTerm_def, sum_sub_distrib]
  rw [heq]
  refine ConcaveOn.sub ?_ (convexOn_costTerm hκ E)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hlin : ∑ i, rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
      (1 + ((E *ᵥ (a • x + b • y)) i + (a * x i + b * y i)) - ((E *ᵥ πHat) i + πHat i)) =
      a * ∑ i, rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
        (1 + ((E *ᵥ x) i + x i) - ((E *ᵥ πHat) i + πHat i)) +
      b * ∑ i, rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
        (1 + ((E *ᵥ y) i + y i) - ((E *ᵥ πHat) i + πHat i)) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hE : (E *ᵥ (a • x + b • y)) i = a * (E *ᵥ x) i + b * (E *ᵥ y) i := by
      simp [mulVec_add, mulVec_smul]
    rw [hE]
    calc
      rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
          (1 + (a * (E *ᵥ x) i + b * (E *ᵥ y) i + (a * x i + b * y i)) -
            ((E *ᵥ πHat) i + πHat i)) =
          rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
            ((a + b) * (1 - ((E *ᵥ πHat) i + πHat i)) +
              a * ((E *ᵥ x) i + x i) + b * ((E *ᵥ y) i + y i)) := by
        rw [hab]
        ring
      _ = a * (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
            (1 + ((E *ᵥ x) i + x i) - ((E *ᵥ πHat) i + πHat i))) +
          b * (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
            (1 + ((E *ᵥ y) i + y i) - ((E *ᵥ πHat) i + πHat i))) := by
        ring
  exact hlin.ge

/-- When `κNom ≥ 0`, the CCP subproblem objective `ccpSubproblemObj rNom κNom E πHat` is
concave on `n → ℝ`. -/
theorem concaveOn_ccpSubproblemObj (rNom : n → ℝ) {κNom : n → ℝ} (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) (πHat : n → ℝ) :
    ConcaveOn ℝ Set.univ (ccpSubproblemObj rNom κNom E πHat) := by
  set c : ℝ := ∑ i, rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) * (1 - ((E *ᵥ πHat) i + πHat i))
  have heq : ccpSubproblemObj rNom κNom E πHat =
      ccpSurrogate rNom κNom E πHat + fun _ ↦ -c := by
    ext π
    simp only [Pi.add_apply]
    linarith [ccpSurrogate_sub_ccpSubproblemObj rNom κNom E πHat π]
  rw [heq]
  exact (concaveOn_ccpSurrogate rNom hκ E πHat).add_const (-c)

/-- The CCP subproblem objective `ccpSubproblemObj rNom κNom E πHat` is continuous on `n → ℝ`. -/
theorem continuous_ccpSubproblemObj (rNom κNom : n → ℝ) (E : Matrix n n ℝ) (πHat : n → ℝ) :
    Continuous (ccpSubproblemObj rNom κNom E πHat) := by
  unfold ccpSubproblemObj mulVec dotProduct
  fun_prop

/-- Every nonempty bounded polyhedral price constraint set admits a maximizer of the CCP
subproblem objective. -/
theorem exists_isMaxOn_ccpSubproblemObj (rNom κNom : n → ℝ) (E : Matrix n n ℝ) (πHat : n → ℝ)
    {k l : Type*} {A : Matrix k n ℝ} {b : k → ℝ} {F : Matrix l n ℝ} {g : l → ℝ}
    (hne : (polyhedralPriceSet A b F g).Nonempty)
    (hb : Bornology.IsBounded (polyhedralPriceSet A b F g)) :
    ∃ πNext ∈ polyhedralPriceSet A b F g,
      IsMaxOn (ccpSubproblemObj rNom κNom E πHat) (polyhedralPriceSet A b F g) πNext :=
  (isCompact_polyhedralPriceSet hb).exists_isMaxOn hne
    (continuous_ccpSubproblemObj rNom κNom E πHat).continuousOn

/-- Monotone profit ascent of a CCP step: if `πNext` maximizes `ccpSubproblemObj` over `S`
and `πHat ∈ S`, then `profit rNom κNom E πHat ≤ profit rNom κNom E πNext`. -/
theorem profit_le_of_ccp_step {rNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i)
    (κNom : n → ℝ) (E : Matrix n n ℝ) {S : Set (n → ℝ)} {πHat πNext : n → ℝ}
    (hHat : πHat ∈ S) (hMax : IsMaxOn (ccpSubproblemObj rNom κNom E πHat) S πNext) :
    profit rNom κNom E πHat ≤ profit rNom κNom E πNext := by
  have hSub : ccpSubproblemObj rNom κNom E πHat πHat ≤ ccpSubproblemObj rNom κNom E πHat πNext :=
    hMax hHat
  have hDiff1 := ccpSurrogate_sub_ccpSubproblemObj rNom κNom E πHat πHat
  have hDiff2 := ccpSurrogate_sub_ccpSubproblemObj rNom κNom E πHat πNext
  have hSurr : ccpSurrogate rNom κNom E πHat πHat ≤ ccpSurrogate rNom κNom E πHat πNext := by
    linarith
  calc
    profit rNom κNom E πHat = ccpSurrogate rNom κNom E πHat πHat :=
      (ccpSurrogate_self rNom κNom E πHat).symm
    _ ≤ ccpSurrogate rNom κNom E πHat πNext := hSurr
    _ ≤ profit rNom κNom E πNext := ccpSurrogate_le_profit hr κNom E πHat πNext

/-- Monotonicity and convergence of the profit sequence along CCP iterates on a bounded
polyhedral constraint set. -/
theorem tendsto_profit_of_ccp_seq {rNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i)
    (κNom : n → ℝ) (E : Matrix n n ℝ)
    {k l : Type*} {A : Matrix k n ℝ} {b : k → ℝ} {F : Matrix l n ℝ} {g : l → ℝ}
    (hb : Bornology.IsBounded (polyhedralPriceSet A b F g))
    {πSeq : ℕ → n → ℝ} (hFeas : ∀ t, πSeq t ∈ polyhedralPriceSet A b F g)
    (hStep : ∀ t, IsMaxOn (ccpSubproblemObj rNom κNom E (πSeq t))
      (polyhedralPriceSet A b F g) (πSeq (t + 1))) :
    Monotone (fun t ↦ profit rNom κNom E (πSeq t)) ∧
      Tendsto (fun t ↦ profit rNom κNom E (πSeq t)) atTop
        (nhds (⨆ t, profit rNom κNom E (πSeq t))) := by
  have hMono : Monotone (fun t ↦ profit rNom κNom E (πSeq t)) :=
    monotone_nat_of_le_succ fun t ↦ profit_le_of_ccp_step hr κNom E (hFeas t) (hStep t)
  have hBdd : BddAbove (Set.range (fun t ↦ profit rNom κNom E (πSeq t))) := by
    obtain ⟨M, hM⟩ := ((isCompact_polyhedralPriceSet hb).image
      (continuous_profit rNom κNom E)).bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hM ⟨πSeq t, hFeas t, rfl⟩
  exact ⟨hMono, tendsto_atTop_ciSup hMono hBdd⟩

/-- Existence of a well-defined CCP iterate sequence starting from any feasible `π0` in a bounded
polyhedral constraint set, with monotone convergent profit values. -/
theorem exists_ccp_seq {rNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i)
    (κNom : n → ℝ) (E : Matrix n n ℝ)
    {k l : Type*} {A : Matrix k n ℝ} {b : k → ℝ} {F : Matrix l n ℝ} {g : l → ℝ}
    (hb : Bornology.IsBounded (polyhedralPriceSet A b F g))
    {π0 : n → ℝ} (hπ0 : π0 ∈ polyhedralPriceSet A b F g) :
    ∃ πSeq : ℕ → n → ℝ, πSeq 0 = π0 ∧
      (∀ t, πSeq t ∈ polyhedralPriceSet A b F g) ∧
      (∀ t, IsMaxOn (ccpSubproblemObj rNom κNom E (πSeq t))
        (polyhedralPriceSet A b F g) (πSeq (t + 1))) ∧
      Monotone (fun t ↦ profit rNom κNom E (πSeq t)) ∧
      Tendsto (fun t ↦ profit rNom κNom E (πSeq t)) atTop
        (nhds (⨆ t, profit rNom κNom E (πSeq t))) := by
  let step : (n → ℝ) → (n → ℝ) := fun π ↦
    Classical.choose (exists_isMaxOn_ccpSubproblemObj rNom κNom E π ⟨π0, hπ0⟩ hb)
  have hStepSpec (π : n → ℝ) :
      step π ∈ polyhedralPriceSet A b F g ∧
        IsMaxOn (ccpSubproblemObj rNom κNom E π) (polyhedralPriceSet A b F g) (step π) :=
    Classical.choose_spec (exists_isMaxOn_ccpSubproblemObj rNom κNom E π ⟨π0, hπ0⟩ hb)
  let πSeq : ℕ → n → ℝ := Nat.rec π0 (fun _ prev ↦ step prev)
  have hFeas : ∀ t, πSeq t ∈ polyhedralPriceSet A b F g := by
    intro t
    cases t with
    | zero => exact hπ0
    | succ t => exact (hStepSpec (πSeq t)).1
  have hStep : ∀ t, IsMaxOn (ccpSubproblemObj rNom κNom E (πSeq t))
      (polyhedralPriceSet A b F g) (πSeq (t + 1)) :=
    fun t ↦ (hStepSpec (πSeq t)).2
  obtain ⟨hMono, hTendsto⟩ := tendsto_profit_of_ccp_seq hr κNom E hb hFeas hStep
  exact ⟨πSeq, rfl, hFeas, hStep, hMono, hTendsto⟩

end CCP

section QMM

/-- Quadratic majorizer coefficient `β(b) = (exp b - b - 1) / b^2` for `b ≠ 0` and `1 / 2` at
`b = 0`. -/
noncomputable def qmmBeta (b : ℝ) : ℝ :=
  if b = 0 then 1 / 2 else (Real.exp b - b - 1) / b ^ 2

private theorem one_add_add_half_sq_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  have hmono : MonotoneOn (fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun s _ ↦ by fun_prop) fun s hs ↦ ?_
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    have h1 : HasDerivAt (fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2))
        (Real.exp s - (0 + 1 + (2 * s ^ (2 - 1)) / 2)) s :=
      (Real.hasDerivAt_exp s).sub
        (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2))
    rw [h1.deriv]
    have hexp := Real.add_one_le_exp s
    linarith
  have hval := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, sub_self] at hval
  linarith

private theorem exp_le_one_add_add_half_sq {t : ℝ} (ht : t ≤ 0) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 := by
  have hanti : Antitone (fun s ↦ 1 + s + s ^ 2 / 2 - Real.exp s) := by
    refine antitone_of_deriv_nonpos (fun s ↦ by fun_prop) fun s ↦ ?_
    have h1 : HasDerivAt (fun u ↦ 1 + u + u ^ 2 / 2 - Real.exp u)
        (0 + 1 + (2 * s ^ (2 - 1)) / 2 - Real.exp s) s :=
      (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
        ((hasDerivAt_pow 2 s).div_const 2)).sub (Real.hasDerivAt_exp s)
    rw [h1.deriv]
    have hexp := Real.add_one_le_exp s
    linarith
  have hval := hanti ht
  simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, sub_self] at hval
  linarith

/-- For every `b ≥ 0`, `qmmBeta b ≥ 1 / 2`. -/
theorem half_le_qmmBeta {b : ℝ} (hb : 0 ≤ b) : 1 / 2 ≤ qmmBeta b := by
  dsimp only [qmmBeta]
  split_ifs with h0
  · exact le_rfl
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm h0)
    have hsq_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
    rw [le_div_iff₀ hsq_pos]
    linarith [one_add_add_half_sq_le_exp hb]

/-- For every `b ≥ 0`, `0 < qmmBeta b`. -/
theorem qmmBeta_pos {b : ℝ} (hb : 0 ≤ b) : 0 < qmmBeta b :=
  lt_of_lt_of_le (by norm_num) (half_le_qmmBeta hb)

/-- By L'Hôpital's rule applied twice at `b = 0`, `(exp b - b - 1) / b^2 → 1 / 2` as
`b → 0` (`b ≠ 0`). -/
theorem tendsto_qmmBeta_zero :
    Tendsto (fun b : ℝ ↦ (Real.exp b - b - 1) / b ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
  have h1 : Tendsto (fun b : ℝ ↦ (Real.exp b - 1) / (2 * b))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE
      (Filter.Eventually.of_forall fun b ↦ (Real.hasDerivAt_exp b).sub_const 1)
      (Filter.Eventually.of_forall fun b ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ two_ne_zero)
      ?_ ?_ ?_
    · simpa using (hasDerivAt_id b).const_mul (2 : ℝ)
    · have hcont : Continuous (fun x : ℝ ↦ Real.exp x - 1) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · have hcont : Continuous (fun x : ℝ ↦ (2 : ℝ) * x) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · have hcont : Continuous (fun x : ℝ ↦ Real.exp x / 2) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine HasDerivAt.lhopital_zero_nhdsNE
    (Filter.Eventually.of_forall fun b ↦
      ((Real.hasDerivAt_exp b).sub (hasDerivAt_id b)).sub_const 1)
    (Filter.Eventually.of_forall fun b ↦ ?_)
    (eventually_nhdsWithin_of_forall fun b hb ↦ mul_ne_zero two_ne_zero hb)
    ?_ ?_ h1
  · simpa using hasDerivAt_pow 2 b
  · have hcont : Continuous (fun x : ℝ ↦ Real.exp x - x - 1) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  · have hcont : Continuous (fun x : ℝ ↦ x ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))

/-- The quadratic majorizer coefficient function `qmmBeta` is continuous on `ℝ`. -/
theorem continuous_qmmBeta : Continuous qmmBeta := by
  rw [continuous_iff_continuousAt]
  intro b
  by_cases hb : b = 0
  · subst hb
    rw [continuousAt_iff_punctured_nhds]
    have hval : qmmBeta 0 = 1 / 2 := by simp [qmmBeta]
    rw [hval]
    refine tendsto_qmmBeta_zero.congr' ?_
    exact eventually_nhdsWithin_of_forall fun x hx ↦ by
      simp [qmmBeta, Set.mem_compl_singleton_iff.mp hx]
  · have hev : qmmBeta =ᶠ[nhds b] fun x : ℝ ↦ (Real.exp x - x - 1) / x ^ 2 := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hb] with x hx
      simp [qmmBeta, Set.mem_compl_singleton_iff.mp hx]
    refine ContinuousAt.congr ?_ hev.symm
    have hnum : ContinuousAt (fun x : ℝ ↦ Real.exp x - x - 1) b := by fun_prop
    have hden : ContinuousAt (fun x : ℝ ↦ x ^ 2) b := by fun_prop
    exact hnum.div hden (pow_ne_zero 2 hb)

private theorem qmmBeta_monotoneOn_Ioi :
    MonotoneOn (fun s ↦ (Real.exp s - s - 1) / s ^ 2) (Set.Ioi 0) := by
  have hN1 : MonotoneOn (fun s ↦ (s - 1) * Real.exp s + 1) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun s _ ↦ by fun_prop) ?_
    intro s hs
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    have h1 : HasDerivAt (fun u ↦ (u - 1) * Real.exp u + 1)
        (1 * Real.exp s + (s - 1) * Real.exp s) s :=
      (((hasDerivAt_id s).sub_const 1).mul (Real.hasDerivAt_exp s)).add_const 1
    rw [h1.deriv]
    have hsimp : 1 * Real.exp s + (s - 1) * Real.exp s = s * Real.exp s := by ring
    rw [hsimp]
    exact mul_nonneg hs' (Real.exp_pos s).le
  have hN0 : MonotoneOn (fun s ↦ (s - 2) * Real.exp s + s + 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun s _ ↦ by fun_prop) ?_
    intro s hs
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    have h1 : HasDerivAt (fun u ↦ (u - 2) * Real.exp u + u + 2)
        ((1 * Real.exp s + (s - 2) * Real.exp s) + 1) s :=
      ((((hasDerivAt_id s).sub_const 2).mul (Real.hasDerivAt_exp s)).add
        (hasDerivAt_id s)).add_const 2
    rw [h1.deriv]
    have hsimp : (1 * Real.exp s + (s - 2) * Real.exp s) + 1 = (s - 1) * Real.exp s + 1 := by ring
    rw [hsimp]
    have hval := hN1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs') hs'
    simp only [zero_sub, Real.exp_zero, mul_one, neg_add_cancel] at hval
    exact hval
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    exact pow_ne_zero 2 hs_pos.ne'
  · intro s hs
    have hs_pos : 0 < s := by simpa [interior_Ioi] using hs
    have hdiff_num : DifferentiableAt ℝ (fun u ↦ Real.exp u - u - 1) s := by fun_prop
    have hdiff_den : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ 2) s := by fun_prop
    exact (hdiff_num.div hdiff_den (pow_ne_zero 2 hs_pos.ne')).differentiableWithinAt
  · intro s hs
    have hs_pos : 0 < s := by simpa [interior_Ioi] using hs
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hnum : HasDerivAt (fun u ↦ Real.exp u - u - 1) (Real.exp s - 1) s :=
      ((Real.hasDerivAt_exp s).sub (hasDerivAt_id s)).sub_const 1
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
    have hdiv : HasDerivAt (fun u ↦ (Real.exp u - u - 1) / u ^ 2)
        (((Real.exp s - 1) * s ^ 2 - (Real.exp s - s - 1) * (2 * s ^ (2 - 1))) /
          (s ^ 2) ^ 2) s :=
      hnum.div hden (pow_ne_zero 2 hs_ne)
    rw [hdiv.deriv]
    have hquot : ((Real.exp s - 1) * s ^ 2 - (Real.exp s - s - 1) * (2 * s ^ (2 - 1))) /
        (s ^ 2) ^ 2 = ((s - 2) * Real.exp s + s + 2) / s ^ 3 := by
      field_simp [hs_ne]
      ring
    rw [hquot]
    refine div_nonneg ?_ (pow_nonneg hs_pos.le 3)
    have hval := hN0 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs_pos.le) hs_pos.le
    simp only [zero_sub, Real.exp_zero, mul_one, add_zero, neg_add_cancel] at hval
    exact hval

/-- Quadratic majorizer `q(δ) = exp δHat + exp δHat * (δ - δHat) + β * exp δHat * (δ - δHat)^2`
of `exp δ` around `δHat` on `(-∞, δMax]`. -/
noncomputable def expQuadMajorizer (δHat δMax δ : ℝ) : ℝ :=
  Real.exp δHat + Real.exp δHat * (δ - δHat) +
    qmmBeta (δMax - δHat) * Real.exp δHat * (δ - δHat) ^ 2

/-- Value match `expQuadMajorizer δHat δMax δHat = exp δHat`. -/
theorem expQuadMajorizer_self (δHat δMax : ℝ) :
    expQuadMajorizer δHat δMax δHat = Real.exp δHat := by
  simp [expQuadMajorizer]

/-- Derivative of `expQuadMajorizer δHat δMax` with respect to `δ`. -/
theorem hasDerivAt_expQuadMajorizer (δHat δMax δ : ℝ) :
    HasDerivAt (expQuadMajorizer δHat δMax)
      (Real.exp δHat + 2 * qmmBeta (δMax - δHat) * Real.exp δHat * (δ - δHat)) δ := by
  unfold expQuadMajorizer
  have h1 : HasDerivAt (fun x ↦ Real.exp δHat + Real.exp δHat * (x - δHat))
      (0 + Real.exp δHat * 1) δ :=
    (hasDerivAt_const δ (Real.exp δHat)).add
      (((hasDerivAt_id δ).sub_const δHat).const_mul (Real.exp δHat))
  have h2 : HasDerivAt (fun x ↦ qmmBeta (δMax - δHat) * Real.exp δHat * (x - δHat) ^ 2)
      (qmmBeta (δMax - δHat) * Real.exp δHat * (2 * (δ - δHat) ^ (2 - 1) * 1)) δ :=
    ((hasDerivAt_pow 2 (δ - δHat)).comp δ ((hasDerivAt_id δ).sub_const δHat)).const_mul
      (qmmBeta (δMax - δHat) * Real.exp δHat)
  convert h1.add h2 using 1
  ring

/-- First-derivative match `deriv (expQuadMajorizer δHat δMax) δHat = exp δHat`. -/
theorem deriv_expQuadMajorizer_self (δHat δMax : ℝ) :
    deriv (expQuadMajorizer δHat δMax) δHat = Real.exp δHat := by
  rw [(hasDerivAt_expQuadMajorizer δHat δMax δHat).deriv]
  ring

/-- Right-endpoint intersection `expQuadMajorizer δHat δMax δMax = exp δMax`. -/
theorem expQuadMajorizer_right (δHat δMax : ℝ) :
    expQuadMajorizer δHat δMax δMax = Real.exp δMax := by
  set b : ℝ := δMax - δHat
  unfold expQuadMajorizer qmmBeta
  by_cases hb : b = 0
  · have heq : δMax = δHat := sub_eq_zero.mp hb
    simp [heq]
  · simp only [b, hb, ↓reduceIte]
    have hmul : (Real.exp (δMax - δHat) - (δMax - δHat) - 1) / (δMax - δHat) ^ 2 *
        Real.exp δHat * (δMax - δHat) ^ 2 =
        Real.exp δHat * (Real.exp (δMax - δHat) - (δMax - δHat) - 1) := by
      calc
        (Real.exp (δMax - δHat) - (δMax - δHat) - 1) / (δMax - δHat) ^ 2 *
            Real.exp δHat * (δMax - δHat) ^ 2 =
            Real.exp δHat * ((Real.exp (δMax - δHat) - (δMax - δHat) - 1) *
              ((δMax - δHat) ^ 2 / (δMax - δHat) ^ 2)) := by ring
        _ = Real.exp δHat * (Real.exp (δMax - δHat) - (δMax - δHat) - 1) := by
            rw [div_self (pow_ne_zero 2 hb), mul_one]
    rw [hmul]
    have hexp : Real.exp δHat * Real.exp (δMax - δHat) = Real.exp δMax := by
      rw [← Real.exp_add, add_sub_cancel]
    linarith

/-- `expQuadMajorizer δHat δMax` majorizes `Real.exp` on `(-∞, δMax]` whenever `δHat ≤ δMax`. -/
theorem exp_le_expQuadMajorizer {δHat δMax δ : ℝ} (hHat : δHat ≤ δMax) (hδ : δ ≤ δMax) :
    Real.exp δ ≤ expQuadMajorizer δHat δMax δ := by
  set b : ℝ := δMax - δHat
  set t : ℝ := δ - δHat
  have hb : 0 ≤ b := sub_nonneg.mpr hHat
  have htb : t ≤ b := sub_le_sub_right hδ δHat
  have hexp_split : Real.exp δ = Real.exp δHat * Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split]
  unfold expQuadMajorizer
  have hfactor : Real.exp δHat + Real.exp δHat * t + qmmBeta b * Real.exp δHat * t ^ 2 =
      Real.exp δHat * (1 + t + qmmBeta b * t ^ 2) := by ring
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos δHat).le
  rcases le_or_gt t 0 with ht0 | ht_pos
  · have h1 := exp_le_one_add_add_half_sq ht0
    have h2 : (1 / 2) * t ^ 2 ≤ qmmBeta b * t ^ 2 :=
      mul_le_mul_of_nonneg_right (half_le_qmmBeta hb) (sq_nonneg t)
    linarith
  · have hb_pos : 0 < b := lt_of_lt_of_le ht_pos htb
    have hmono : (Real.exp t - t - 1) / t ^ 2 ≤ (Real.exp b - b - 1) / b ^ 2 :=
      qmmBeta_monotoneOn_Ioi ht_pos hb_pos htb
    have hβ_eq : qmmBeta b = (Real.exp b - b - 1) / b ^ 2 :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hb_pos.ne'
    rw [← hβ_eq, div_le_iff₀ (sq_pos_of_pos ht_pos)] at hmono
    linarith

/-- Minimality (sharpness) of `qmmBeta`: if `δHat < δMax`, no strictly smaller quadratic
coefficient `β' < qmmBeta (δMax - δHat)` majorizes `exp` at `δ = δMax`. -/
theorem expQuadMajorizer_sharp {δHat δMax β' : ℝ} (hlt : δHat < δMax)
    (hβ : β' < qmmBeta (δMax - δHat)) :
    Real.exp δHat + Real.exp δHat * (δMax - δHat) +
      β' * Real.exp δHat * (δMax - δHat) ^ 2 < Real.exp δMax := by
  have hsq : 0 < Real.exp δHat * (δMax - δHat) ^ 2 :=
    mul_pos (Real.exp_pos δHat) (sq_pos_of_pos (sub_pos.mpr hlt))
  have hlt' : β' * (Real.exp δHat * (δMax - δHat) ^ 2) <
      qmmBeta (δMax - δHat) * (Real.exp δHat * (δMax - δHat) ^ 2) :=
    mul_lt_mul_of_pos_right hβ hsq
  have hright := expQuadMajorizer_right δHat δMax
  unfold expQuadMajorizer at hright
  linarith

/-- Minimality (sharpness) of `qmmBeta 0 = 1 / 2` in the boundary case `δHat = δMax`: no
coefficient `β' < 1 / 2` majorizes `exp` on `(-∞, δHat]`. -/
theorem expQuadMajorizer_sharp_eq (δHat : ℝ) {β' : ℝ} (hβ : β' < 1 / 2) :
    ∃ δ < δHat, Real.exp δHat + Real.exp δHat * (δ - δHat) +
      β' * Real.exp δHat * (δ - δHat) ^ 2 < Real.exp δ := by
  have hmem : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, β' < (Real.exp t - t - 1) / t ^ 2 :=
    tendsto_qmmBeta_zero (Ioi_mem_nhds hβ)
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨ε, hε_pos, hball⟩
  set t : ℝ := -(ε / 2)
  have ht_neg : t < 0 := by
    dsimp only [t]
    linarith
  have ht_ne : t ≠ 0 := ht_neg.ne
  have ht_ball : t ∈ Metric.ball (0 : ℝ) ε ∩ ({0}ᶜ : Set ℝ) := by
    refine ⟨?_, ht_ne⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg ht_neg]
    dsimp only [t]
    linarith
  have hquot : β' < (Real.exp t - t - 1) / t ^ 2 := hball ht_ball
  have hsq_pos : 0 < t ^ 2 := sq_pos_of_neg ht_neg
  have hlt_inner : 1 + t + β' * t ^ 2 < Real.exp t := by
    rw [lt_div_iff₀ hsq_pos] at hquot
    linarith
  refine ⟨δHat + t, by linarith, ?_⟩
  have hexp_split : Real.exp (δHat + t) = Real.exp δHat * Real.exp t := Real.exp_add δHat t
  rw [hexp_split]
  have hfactor : Real.exp δHat + Real.exp δHat * (δHat + t - δHat) +
      β' * Real.exp δHat * (δHat + t - δHat) ^ 2 =
      Real.exp δHat * (1 + t + β' * t ^ 2) := by ring
  rw [hfactor]
  exact mul_lt_mul_of_pos_left hlt_inner (Real.exp_pos δHat)

variable {n : Type*} [Fintype n]

/-- QMM concave surrogate around `πHat`, retaining the constant offset so that
`qmmSurrogate rNom κNom E δMax πHat πHat = profit rNom κNom E πHat`. -/
noncomputable def qmmSurrogate (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (δMax πHat π : n → ℝ) : ℝ :=
  ∑ i, (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
      (1 + ((E *ᵥ π) i + π i) - ((E *ᵥ πHat) i + πHat i)) -
    κNom i * expQuadMajorizer ((E *ᵥ πHat) i) (δMax i) ((E *ᵥ π) i))

/-- QMM quadratic subproblem objective obtained from `qmmSurrogate` by
dropping `π`-independent constants. -/
noncomputable def qmmSubproblemObj (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (δMax πHat π : n → ℝ) : ℝ :=
  ∑ i, (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) * ((E *ᵥ π) i + π i) -
    κNom i * Real.exp ((E *ᵥ πHat) i) *
      ((E *ᵥ π) i + qmmBeta (δMax i - (E *ᵥ πHat) i) * ((E *ᵥ π) i - (E *ᵥ πHat) i) ^ 2))

/-- `qmmSurrogate` and `qmmSubproblemObj` differ by a constant independent of `π`. -/
theorem qmmSurrogate_sub_qmmSubproblemObj (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (δMax πHat π : n → ℝ) :
    qmmSurrogate rNom κNom E δMax πHat π - qmmSubproblemObj rNom κNom E δMax πHat π =
      ∑ i, (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) * (1 - ((E *ᵥ πHat) i + πHat i)) -
        κNom i * Real.exp ((E *ᵥ πHat) i) * (1 - (E *ᵥ πHat) i)) := by
  simp only [qmmSurrogate, qmmSubproblemObj, expQuadMajorizer, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ by ring

/-- At `πHat`, `qmmSurrogate` equals the true profit. -/
theorem qmmSurrogate_self (rNom κNom : n → ℝ) (E : Matrix n n ℝ) (δMax πHat : n → ℝ) :
    qmmSurrogate rNom κNom E δMax πHat πHat = profit rNom κNom E πHat := by
  simp [qmmSurrogate, expQuadMajorizer_self, profit_def]

/-- When `rNom, κNom ≥ 0`, `(E *ᵥ πHat) i ≤ δMax i`, and `(E *ᵥ π) i ≤ δMax i`,
`qmmSurrogate` globally minorizes the true profit. -/
theorem qmmSurrogate_le_profit {rNom κNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i) (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) {δMax πHat π : n → ℝ}
    (hHat : ∀ i, (E *ᵥ πHat) i ≤ δMax i) (hπ : ∀ i, (E *ᵥ π) i ≤ δMax i) :
    qmmSurrogate rNom κNom E δMax πHat π ≤ profit rNom κNom E π := by
  simp only [qmmSurrogate, profit_def]
  refine sum_le_sum fun i _ ↦ ?_
  have hrev : rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
      (1 + ((E *ᵥ π) i + π i) - ((E *ᵥ πHat) i + πHat i)) ≤
      rNom i * Real.exp ((E *ᵥ π) i + π i) := by
    set zHat : ℝ := (E *ᵥ πHat) i + πHat i
    set z : ℝ := (E *ᵥ π) i + π i
    have h0 : 1 + (z - zHat) ≤ Real.exp (z - zHat) := by linarith [Real.add_one_le_exp (z - zHat)]
    have h1 : rNom i * Real.exp zHat * (1 + (z - zHat)) ≤
        rNom i * Real.exp zHat * Real.exp (z - zHat) :=
      mul_le_mul_of_nonneg_left h0 (mul_nonneg (hr i) (Real.exp_pos zHat).le)
    have hexp : Real.exp zHat * Real.exp (z - zHat) = Real.exp z := by
      rw [← Real.exp_add, add_sub_cancel]
    calc
      rNom i * Real.exp zHat * (1 + z - zHat) = rNom i * Real.exp zHat * (1 + (z - zHat)) := by ring
      _ ≤ rNom i * Real.exp zHat * Real.exp (z - zHat) := h1
      _ = rNom i * (Real.exp zHat * Real.exp (z - zHat)) := by ring
      _ = rNom i * Real.exp z := by rw [hexp]
  have hcost : κNom i * Real.exp ((E *ᵥ π) i) ≤
      κNom i * expQuadMajorizer ((E *ᵥ πHat) i) (δMax i) ((E *ᵥ π) i) :=
    mul_le_mul_of_nonneg_left (exp_le_expQuadMajorizer (hHat i) (hπ i)) (hκ i)
  linarith

/-- When `κNom ≥ 0` and `(E *ᵥ πHat) i ≤ δMax i`, `π ↦ qmmSurrogate rNom κNom E δMax πHat π`
is concave on `n → ℝ`. -/
theorem concaveOn_qmmSurrogate (rNom : n → ℝ) {κNom : n → ℝ} (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) {δMax πHat : n → ℝ} (hHat : ∀ i, (E *ᵥ πHat) i ≤ δMax i) :
    ConcaveOn ℝ Set.univ (qmmSurrogate rNom κNom E δMax πHat) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [qmmSurrogate, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hExy : (E *ᵥ (a • x + b • y)) i = a * (E *ᵥ x) i + b * (E *ᵥ y) i := by
    simp [mulVec_add, mulVec_smul]
  have hlin : a * (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
      (1 + ((E *ᵥ x) i + x i) - ((E *ᵥ πHat) i + πHat i))) +
      b * (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
        (1 + ((E *ᵥ y) i + y i) - ((E *ᵥ πHat) i + πHat i))) =
      rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
        (1 + ((E *ᵥ (a • x + b • y)) i + (a • x + b • y) i) - ((E *ᵥ πHat) i + πHat i)) := by
    simp only [hExy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
          (1 + ((E *ᵥ x) i + x i) - ((E *ᵥ πHat) i + πHat i))) +
          b * (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
            (1 + ((E *ᵥ y) i + y i) - ((E *ᵥ πHat) i + πHat i))) =
          rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
            ((a + b) * (1 - ((E *ᵥ πHat) i + πHat i)) +
              a * ((E *ᵥ x) i + x i) + b * ((E *ᵥ y) i + y i)) := by ring
      _ = rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) *
            (1 + (a * (E *ᵥ x) i + b * (E *ᵥ y) i + (a * x i + b * y i)) -
              ((E *ᵥ πHat) i + πHat i)) := by rw [hab]; ring
  have hquad : κNom i * expQuadMajorizer ((E *ᵥ πHat) i) (δMax i) ((E *ᵥ (a • x + b • y)) i) ≤
      a * (κNom i * expQuadMajorizer ((E *ᵥ πHat) i) (δMax i) ((E *ᵥ x) i)) +
      b * (κNom i * expQuadMajorizer ((E *ᵥ πHat) i) (δMax i) ((E *ᵥ y) i)) := by
    have hc : 0 ≤ κNom i * qmmBeta (δMax i - (E *ᵥ πHat) i) * Real.exp ((E *ᵥ πHat) i) :=
      mul_nonneg (mul_nonneg (hκ i) (qmmBeta_pos (sub_nonneg.mpr (hHat i))).le)
        (Real.exp_pos _).le
    set dx : ℝ := (E *ᵥ x) i - (E *ᵥ πHat) i
    set dy : ℝ := (E *ᵥ y) i - (E *ᵥ πHat) i
    have hdxy : (E *ᵥ (a • x + b • y)) i - (E *ᵥ πHat) i = a * dx + b * dy := by
      rw [hExy]
      calc
        a * (E *ᵥ x) i + b * (E *ᵥ y) i - (E *ᵥ πHat) i =
            a * (E *ᵥ x) i + b * (E *ᵥ y) i - (a + b) * (E *ᵥ πHat) i := by rw [hab, one_mul]
        _ = a * dx + b * dy := by simp only [dx, dy]; ring
    have hsq : (a * dx + b * dy) ^ 2 ≤ a * dx ^ 2 + b * dy ^ 2 := by
      have hdiff : (a * dx ^ 2 + b * dy ^ 2) - (a * dx + b * dy) ^ 2 =
          a * b * (dx - dy) ^ 2 := by
        calc
          (a * dx ^ 2 + b * dy ^ 2) - (a * dx + b * dy) ^ 2 =
              (a + b) * (a * dx ^ 2 + b * dy ^ 2) - (a * dx + b * dy) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (dx - dy) ^ 2 := by ring
      have hnonneg : 0 ≤ a * b * (dx - dy) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    unfold expQuadMajorizer
    rw [hdxy]
    calc
      κNom i * (Real.exp ((E *ᵥ πHat) i) + Real.exp ((E *ᵥ πHat) i) * (a * dx + b * dy) +
          qmmBeta (δMax i - (E *ᵥ πHat) i) * Real.exp ((E *ᵥ πHat) i) * (a * dx + b * dy) ^ 2) =
          (a + b) * (κNom i * Real.exp ((E *ᵥ πHat) i)) +
            κNom i * Real.exp ((E *ᵥ πHat) i) * (a * dx + b * dy) +
            (κNom i * qmmBeta (δMax i - (E *ᵥ πHat) i) * Real.exp ((E *ᵥ πHat) i)) *
              (a * dx + b * dy) ^ 2 := by
        rw [hab, one_mul]
        ring
      _ ≤ (a + b) * (κNom i * Real.exp ((E *ᵥ πHat) i)) +
            κNom i * Real.exp ((E *ᵥ πHat) i) * (a * dx + b * dy) +
            (κNom i * qmmBeta (δMax i - (E *ᵥ πHat) i) * Real.exp ((E *ᵥ πHat) i)) *
              (a * dx ^ 2 + b * dy ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hsq hc]
      _ = a * (κNom i * (Real.exp ((E *ᵥ πHat) i) + Real.exp ((E *ᵥ πHat) i) * dx +
            qmmBeta (δMax i - (E *ᵥ πHat) i) * Real.exp ((E *ᵥ πHat) i) * dx ^ 2)) +
          b * (κNom i * (Real.exp ((E *ᵥ πHat) i) + Real.exp ((E *ᵥ πHat) i) * dy +
            qmmBeta (δMax i - (E *ᵥ πHat) i) * Real.exp ((E *ᵥ πHat) i) * dy ^ 2)) := by
        ring
  linarith

/-- When `κNom ≥ 0` and `(E *ᵥ πHat) i ≤ δMax i`, the QMM quadratic subproblem objective
`qmmSubproblemObj rNom κNom E δMax πHat` is concave on `n → ℝ`. -/
theorem concaveOn_qmmSubproblemObj (rNom : n → ℝ) {κNom : n → ℝ} (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) {δMax πHat : n → ℝ} (hHat : ∀ i, (E *ᵥ πHat) i ≤ δMax i) :
    ConcaveOn ℝ Set.univ (qmmSubproblemObj rNom κNom E δMax πHat) := by
  set c : ℝ := ∑ i, (rNom i * Real.exp ((E *ᵥ πHat) i + πHat i) * (1 - ((E *ᵥ πHat) i + πHat i)) -
    κNom i * Real.exp ((E *ᵥ πHat) i) * (1 - (E *ᵥ πHat) i))
  have heq : qmmSubproblemObj rNom κNom E δMax πHat =
      qmmSurrogate rNom κNom E δMax πHat + fun _ ↦ -c := by
    ext π
    simp only [Pi.add_apply]
    linarith [qmmSurrogate_sub_qmmSubproblemObj rNom κNom E δMax πHat π]
  rw [heq]
  exact (concaveOn_qmmSurrogate rNom hκ E hHat).add_const (-c)

/-- The QMM quadratic subproblem objective `qmmSubproblemObj rNom κNom E δMax πHat` is
continuous on `n → ℝ`. -/
theorem continuous_qmmSubproblemObj (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (δMax πHat : n → ℝ) :
    Continuous (qmmSubproblemObj rNom κNom E δMax πHat) := by
  unfold qmmSubproblemObj mulVec dotProduct
  fun_prop

/-- Every nonempty bounded polyhedral price constraint set admits a maximizer of the QMM
quadratic subproblem objective. -/
theorem exists_isMaxOn_qmmSubproblemObj (rNom κNom : n → ℝ) (E : Matrix n n ℝ)
    (δMax πHat : n → ℝ)
    {k l : Type*} {A : Matrix k n ℝ} {b : k → ℝ} {F : Matrix l n ℝ} {g : l → ℝ}
    (hne : (polyhedralPriceSet A b F g).Nonempty)
    (hb : Bornology.IsBounded (polyhedralPriceSet A b F g)) :
    ∃ πNext ∈ polyhedralPriceSet A b F g,
      IsMaxOn (qmmSubproblemObj rNom κNom E δMax πHat) (polyhedralPriceSet A b F g) πNext :=
  (isCompact_polyhedralPriceSet hb).exists_isMaxOn hne
    (continuous_qmmSubproblemObj rNom κNom E δMax πHat).continuousOn

/-- Monotone profit ascent of a QMM step. -/
theorem profit_le_of_qmm_step {rNom κNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i) (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) {δMax : n → ℝ} {S : Set (n → ℝ)} {πHat πNext : n → ℝ}
    (hHatMem : πHat ∈ S) (hNextMem : πNext ∈ S)
    (hDom : ∀ π ∈ S, ∀ i, (E *ᵥ π) i ≤ δMax i)
    (hMax : IsMaxOn (qmmSubproblemObj rNom κNom E δMax πHat) S πNext) :
    profit rNom κNom E πHat ≤ profit rNom κNom E πNext := by
  have hSub : qmmSubproblemObj rNom κNom E δMax πHat πHat ≤
      qmmSubproblemObj rNom κNom E δMax πHat πNext :=
    hMax hHatMem
  have hDiff1 := qmmSurrogate_sub_qmmSubproblemObj rNom κNom E δMax πHat πHat
  have hDiff2 := qmmSurrogate_sub_qmmSubproblemObj rNom κNom E δMax πHat πNext
  have hSurr : qmmSurrogate rNom κNom E δMax πHat πHat ≤
      qmmSurrogate rNom κNom E δMax πHat πNext := by
    linarith
  calc
    profit rNom κNom E πHat = qmmSurrogate rNom κNom E δMax πHat πHat :=
      (qmmSurrogate_self rNom κNom E δMax πHat).symm
    _ ≤ qmmSurrogate rNom κNom E δMax πHat πNext := hSurr
    _ ≤ profit rNom κNom E πNext :=
      qmmSurrogate_le_profit hr hκ E (hDom πHat hHatMem) (hDom πNext hNextMem)

/-- Monotonicity and convergence of the profit sequence along QMM iterates on a bounded
polyhedral constraint set. -/
theorem tendsto_profit_of_qmm_seq {rNom κNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i) (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) {δMax : n → ℝ}
    {k l : Type*} {A : Matrix k n ℝ} {b : k → ℝ} {F : Matrix l n ℝ} {g : l → ℝ}
    (hb : Bornology.IsBounded (polyhedralPriceSet A b F g))
    (hDom : ∀ π ∈ polyhedralPriceSet A b F g, ∀ i, (E *ᵥ π) i ≤ δMax i)
    {πSeq : ℕ → n → ℝ} (hFeas : ∀ t, πSeq t ∈ polyhedralPriceSet A b F g)
    (hStep : ∀ t, IsMaxOn (qmmSubproblemObj rNom κNom E δMax (πSeq t))
      (polyhedralPriceSet A b F g) (πSeq (t + 1))) :
    Monotone (fun t ↦ profit rNom κNom E (πSeq t)) ∧
      Tendsto (fun t ↦ profit rNom κNom E (πSeq t)) atTop
        (nhds (⨆ t, profit rNom κNom E (πSeq t))) := by
  have hMono : Monotone (fun t ↦ profit rNom κNom E (πSeq t)) :=
    monotone_nat_of_le_succ fun t ↦
      profit_le_of_qmm_step hr hκ E (hFeas t) (hFeas (t + 1)) hDom (hStep t)
  have hBdd : BddAbove (Set.range (fun t ↦ profit rNom κNom E (πSeq t))) := by
    obtain ⟨M, hM⟩ := ((isCompact_polyhedralPriceSet hb).image
      (continuous_profit rNom κNom E)).bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hM ⟨πSeq t, hFeas t, rfl⟩
  exact ⟨hMono, tendsto_atTop_ciSup hMono hBdd⟩

/-- Existence of a well-defined QMM iterate sequence starting from any feasible `π0` in a bounded
polyhedral constraint set, with monotone convergent profit values. -/
theorem exists_qmm_seq {rNom κNom : n → ℝ} (hr : ∀ i, 0 ≤ rNom i) (hκ : ∀ i, 0 ≤ κNom i)
    (E : Matrix n n ℝ) {δMax : n → ℝ}
    {k l : Type*} {A : Matrix k n ℝ} {b : k → ℝ} {F : Matrix l n ℝ} {g : l → ℝ}
    (hb : Bornology.IsBounded (polyhedralPriceSet A b F g))
    (hDom : ∀ π ∈ polyhedralPriceSet A b F g, ∀ i, (E *ᵥ π) i ≤ δMax i)
    {π0 : n → ℝ} (hπ0 : π0 ∈ polyhedralPriceSet A b F g) :
    ∃ πSeq : ℕ → n → ℝ, πSeq 0 = π0 ∧
      (∀ t, πSeq t ∈ polyhedralPriceSet A b F g) ∧
      (∀ t, IsMaxOn (qmmSubproblemObj rNom κNom E δMax (πSeq t))
        (polyhedralPriceSet A b F g) (πSeq (t + 1))) ∧
      Monotone (fun t ↦ profit rNom κNom E (πSeq t)) ∧
      Tendsto (fun t ↦ profit rNom κNom E (πSeq t)) atTop
        (nhds (⨆ t, profit rNom κNom E (πSeq t))) := by
  let step : (n → ℝ) → (n → ℝ) := fun π ↦
    Classical.choose (exists_isMaxOn_qmmSubproblemObj rNom κNom E δMax π ⟨π0, hπ0⟩ hb)
  have hStepSpec (π : n → ℝ) :
      step π ∈ polyhedralPriceSet A b F g ∧
        IsMaxOn (qmmSubproblemObj rNom κNom E δMax π) (polyhedralPriceSet A b F g) (step π) :=
    Classical.choose_spec (exists_isMaxOn_qmmSubproblemObj rNom κNom E δMax π ⟨π0, hπ0⟩ hb)
  let πSeq : ℕ → n → ℝ := Nat.rec π0 (fun _ prev ↦ step prev)
  have hFeas : ∀ t, πSeq t ∈ polyhedralPriceSet A b F g := by
    intro t
    cases t with
    | zero => exact hπ0
    | succ t => exact (hStepSpec (πSeq t)).1
  have hStep : ∀ t, IsMaxOn (qmmSubproblemObj rNom κNom E δMax (πSeq t))
      (polyhedralPriceSet A b F g) (πSeq (t + 1)) :=
    fun t ↦ (hStepSpec (πSeq t)).2
  obtain ⟨hMono, hTendsto⟩ := tendsto_profit_of_qmm_seq hr hκ E hb hDom hFeas hStep
  exact ⟨πSeq, rfl, hFeas, hStep, hMono, hTendsto⟩

end QMM

end Papers.arxiv_2511_06156
