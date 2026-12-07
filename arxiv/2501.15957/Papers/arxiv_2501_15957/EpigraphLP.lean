module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Yuan Zhang, Joschka Boedecker,
   "Inverse Reinforcement Learning via Convex Optimization", arXiv:2501.15957 (v2),
   https://arxiv.org/abs/2501.15957v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15957.Defs

import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact

/-!
# Convex Inverse Reinforcement Learning: Regularized Epigraph LP Reformulation

Formalizes Section 2.4 of Hao Zhu, Yuan Zhang, and Joschka Boedecker,
*Inverse Reinforcement Learning via Convex Optimization* (`arXiv:2501.15957v2`):

1. **Regularized epigraph linear program `\eqref{prob:reglp}`**: epigraph objective
   `regLPObj lam (r, s) = ∑ i, s i + λ ‖r‖₁`, feasible set `regLPFeasibleSet`, nonpositive-slack
   feasible set `regLPSlackNonposFeasibleSet`, convexity, closedness, compactness under `s ≤ 0`,
   and the `2 * |S| * |A|` inequality constraint count identity.
2. **Canonical epigraph slack and exact equivalence with `\eqref{prob:cirl_sc}`**: optimal slack
   `optSlack P aStar γ r i = -inf_{a ≠ aStar} ((P aStar - P a) *ᵥ (I - γ P aStar)⁻¹ r)_i`,
   objective and feasibility correspondence (`regLPObj_optSlack`,
   `mem_regLPFeasibleSet_optSlack_iff`), minimizer correspondence
   (`isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet`,
   `eq_optSlack_and_isMinOn_of_isMinOn_regLPFeasibleSet`), global minimizer existence, and
   equality of optimal values (`sInf_regLPObj_eq_sInf_cirlObj`).
3. **Nonpositivity of epigraph slack at optimality**: every optimal `(r, s)` satisfies `s ≤ 0`
   (`slack_nonpos_of_isMinOn_regLPFeasibleSet`), so adjoining `s ≤ 0` leaves both minimizers and
   the optimal value unchanged (`isMinOn_regLPFeasibleSet_iff_isMinOn_regLPSlackNonpos`,
   `sInf_regLPSlackNonpos_eq_sInf_regLP`).

## Main declarations

* `Papers.arxiv_2501_15957.regLPObj`, `Papers.arxiv_2501_15957.regLPFeasibleSet`,
  `Papers.arxiv_2501_15957.regLPSlackNonposFeasibleSet`,
  `Papers.arxiv_2501_15957.regLP_constraint_count`.
* `Papers.arxiv_2501_15957.optSlack`,
  `Papers.arxiv_2501_15957.mem_regLPFeasibleSet_optSlack_iff`,
  `Papers.arxiv_2501_15957.regLPObj_optSlack`,
  `Papers.arxiv_2501_15957.optSlack_le_of_mem_regLPFeasibleSet`,
  `Papers.arxiv_2501_15957.isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet`,
  `Papers.arxiv_2501_15957.eq_optSlack_and_isMinOn_of_isMinOn_regLPFeasibleSet`,
  `Papers.arxiv_2501_15957.exists_isMinOn_regLPFeasibleSet`,
  `Papers.arxiv_2501_15957.sInf_regLPObj_eq_sInf_cirlObj`.
* `Papers.arxiv_2501_15957.optSlack_nonpos_of_mem_cirlFeasibleSet`,
  `Papers.arxiv_2501_15957.slack_nonpos_of_isMinOn_regLPFeasibleSet`,
  `Papers.arxiv_2501_15957.isMinOn_regLPFeasibleSet_iff_isMinOn_regLPSlackNonpos`,
  `Papers.arxiv_2501_15957.sInf_regLPSlackNonpos_eq_sInf_regLP`.

## Source correspondence

* `main.tex` (`arXiv:2501.15957v2`):
  *  (lines 146–173), `\eqref{prob:reglp}` (lines 153–167),
    `2mk` inequality constraint count (line 169), nonpositivity of `s` at optimality and
    invariance under `s ≤ 0` (lines 170–171).
* `media/cirl.py` (lines 14–29): `CVXPY` formulation of
  `\eqref{prob:reglp}` with variables `(r, s)` and row-difference matrix `D`.

## Formalization Notes

None for Section 2.4 (`arXiv:2501.15957v2`).
-/

public section

namespace Papers.arxiv_2501_15957

open PaperLib
open scoped BigOperators Matrix

/-! ### 1. Regularized epigraph LP `\eqref{prob:reglp}` -/

section RegLPObjective

variable {S : Type*} [Fintype S]

/-- Objective function `1^T s + λ ‖r‖₁` of the regularized epigraph LP `\eqref{prob:reglp}`
(`main.tex` line 155; `media/cirl.py` line 27). -/
def regLPObj (lam : ℝ) (rs : (S → ℝ) × (S → ℝ)) : ℝ :=
  (∑ i : S, rs.2 i) + lam * Optimization.l1Norm rs.1

/-- Definitional formula for `regLPObj`. -/
theorem regLPObj_def (lam : ℝ) (rs : (S → ℝ) × (S → ℝ)) :
    regLPObj lam rs = (∑ i : S, rs.2 i) + lam * Optimization.l1Norm rs.1 := by
  rfl

/-- `regLPObj` vanishes at `(0, 0)`. -/
@[simp, grind =]
theorem regLPObj_zero (lam : ℝ) : regLPObj lam (0 : (S → ℝ) × (S → ℝ)) = 0 := by
  simp [regLPObj_def]

/-- Positive homogeneity of `regLPObj`: `regLPObj lam (c • rs) = c * regLPObj lam rs` for
`0 ≤ c`. -/
theorem regLPObj_smul_of_nonneg (lam : ℝ) {c : ℝ} (hc : 0 ≤ c) (rs : (S → ℝ) × (S → ℝ)) :
    regLPObj lam (c • rs) = c * regLPObj lam rs := by
  rw [regLPObj_def, regLPObj_def]
  have hsum : (∑ i : S, (c • rs).2 i) = c * ∑ i : S, rs.2 i := by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hl1 : Optimization.l1Norm (c • rs).1 = c * Optimization.l1Norm rs.1 := by
    simp only [Prod.smul_fst, Optimization.l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg hc, ← Finset.mul_sum]
  rw [hsum, hl1]
  ring

/-- Global convexity of `regLPObj lam` on `(S → ℝ) × (S → ℝ)` for `0 ≤ lam`. -/
theorem convexOn_regLPObj {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (regLPObj (S := S) lam) := by
  have heq : regLPObj (S := S) lam =
      fun rs ↦ (∑ i : S, rs.2 i) + lam * Optimization.l1Norm rs.1 :=
    funext (regLPObj_def lam)
  rw [heq]
  have hlin : ConvexOn ℝ Set.univ (fun rs : (S → ℝ) × (S → ℝ) ↦ ∑ i : S, rs.2 i) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  have hnorm : ConvexOn ℝ Set.univ (fun rs : (S → ℝ) × (S → ℝ) ↦ Optimization.l1Norm rs.1) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa only [Prod.fst_add, Prod.smul_fst] using
      convexOn_l1Norm_pi.2 (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
  exact hlin.add (hnorm.smul hlam)

/-- Continuity of `regLPObj lam` on `(S → ℝ) × (S → ℝ)`. -/
theorem continuous_regLPObj (lam : ℝ) : Continuous (regLPObj (S := S) lam) := by
  have heq : regLPObj (S := S) lam =
      fun rs ↦ (∑ i : S, rs.2 i) + lam * Optimization.l1Norm rs.1 :=
    funext (regLPObj_def lam)
  rw [heq]
  have hsum : Continuous fun rs : (S → ℝ) × (S → ℝ) ↦ ∑ i : S, rs.2 i :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_snd
  exact hsum.add (continuous_const.mul (Optimization.continuous_l1Norm.comp continuous_fst))

end RegLPObjective

section RegLPFormulation

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Feasible set of the regularized epigraph LP `\eqref{prob:reglp}` (`main.tex` lines 156–166;
`media/cirl.py` lines 20–25). -/
def regLPFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    Set ((S → ℝ) × (S → ℝ)) :=
  {rs | (∀ i : S, ∀ a : A, a ≠ aStar → 0 ≤ cirlMarginDiff P aStar γ a rs.1 i + rs.2 i) ∧
    (∀ a : A, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ rs.1) ∧
    ∀ s : S, -rMax ≤ rs.1 s ∧ rs.1 s ≤ rMax}

/-- Definitional equality for `regLPFeasibleSet`. -/
theorem regLPFeasibleSet_def (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    regLPFeasibleSet P aStar γ rMax =
      {rs | (∀ i : S, ∀ a : A, a ≠ aStar → 0 ≤ cirlMarginDiff P aStar γ a rs.1 i + rs.2 i) ∧
        (∀ a : A, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ rs.1) ∧
        ∀ s : S, -rMax ≤ rs.1 s ∧ rs.1 s ≤ rMax} := by
  rfl

/-- Membership characterization for `regLPFeasibleSet`. -/
@[simp, grind =]
theorem mem_regLPFeasibleSet_iff {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ}
    {rs : (S → ℝ) × (S → ℝ)} :
    rs ∈ regLPFeasibleSet P aStar γ rMax ↔
      (∀ i : S, ∀ a : A, a ≠ aStar → 0 ≤ cirlMarginDiff P aStar γ a rs.1 i + rs.2 i) ∧
        (∀ a : A, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ rs.1) ∧
        ∀ s : S, -rMax ≤ rs.1 s ∧ rs.1 s ≤ rMax := by
  rfl

/-- `(0, 0)` belongs to `regLPFeasibleSet` whenever `0 ≤ rMax`. -/
theorem zero_mem_regLPFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) :
    (0 : (S → ℝ) × (S → ℝ)) ∈ regLPFeasibleSet P aStar γ rMax := by
  refine ⟨fun i a _ ↦ ?_, fun a _ ↦ ?_, fun _ ↦ ?_⟩
  · simp
  · simp [mdpValue_zero, Matrix.mulVec_zero]
  · simp only [Prod.fst_zero, Pi.zero_apply]; exact ⟨by linarith, hrMax⟩

/-- Convexity of `regLPFeasibleSet`. -/
theorem convex_regLPFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    Convex ℝ (regLPFeasibleSet P aStar γ rMax) := by
  rintro x hx y hy u v hu hv huv
  refine ⟨fun i a ha ↦ ?_, fun a ha s ↦ ?_, fun s ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, cirlMarginDiff_add,
      cirlMarginDiff_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx1 := hx.1 i a ha
    have hy1 := hy.1 i a ha
    nlinarith
  · have hlin : ((P aStar - P a) *ᵥ mdpValue P aStar γ (u • x.1 + v • y.1)) s =
        u * ((P aStar - P a) *ᵥ mdpValue P aStar γ x.1) s +
          v * ((P aStar - P a) *ᵥ mdpValue P aStar γ y.1) s := by
      rw [mdpValue_add, mdpValue_smul, mdpValue_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Prod.fst_add, Prod.smul_fst, Pi.zero_apply, hlin]
    exact add_nonneg (mul_nonneg hu (hx.2.1 a ha s)) (mul_nonneg hv (hy.2.1 a ha s))
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx2 := hx.2.2 s
    have hy2 := hy.2.2 s
    refine ⟨?_, ?_⟩
    · nlinarith [show -rMax = u * (-rMax) + v * (-rMax) by
        rw [← add_mul, huv, one_mul]]
    · nlinarith [show rMax = u * rMax + v * rMax by rw [← add_mul, huv, one_mul]]

/-- Closedness of `regLPFeasibleSet` in the product topology on `(S → ℝ) × (S → ℝ)`. -/
theorem isClosed_regLPFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    IsClosed (regLPFeasibleSet P aStar γ rMax) := by
  have heq : regLPFeasibleSet P aStar γ rMax =
      (⋂ (i : S) (a : A) (_ : a ≠ aStar),
          {rs : (S → ℝ) × (S → ℝ) | 0 ≤ cirlMarginDiff P aStar γ a rs.1 i + rs.2 i}) ∩
        ((⋂ (a : A) (_ : a ≠ aStar) (s : S),
            {rs : (S → ℝ) × (S → ℝ) | 0 ≤ ((P aStar - P a) *ᵥ mdpValue P aStar γ rs.1) s}) ∩
          (⋂ s : S, {rs : (S → ℝ) × (S → ℝ) | -rMax ≤ rs.1 s} ∩
            {rs : (S → ℝ) × (S → ℝ) | rs.1 s ≤ rMax})) := by
    ext rs
    simp [regLPFeasibleSet, Pi.le_def]
  rw [heq]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ ?_
    refine isClosed_le continuous_const ?_
    exact ((continuous_cirlMarginDiff P aStar γ a i).comp continuous_fst).add
      ((continuous_apply i).comp continuous_snd)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦ ?_
    refine isClosed_le continuous_const ?_
    have hmul : Continuous fun v : S → ℝ ↦ ((P aStar - P a) *ᵥ v) s := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact (hmul.comp (continuous_mdpValue P aStar γ)).comp continuous_fst
  · exact isClosed_iInter fun s ↦
      (isClosed_le continuous_const ((continuous_apply s).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply s).comp continuous_fst) continuous_const)

/-- Augmented feasible set of `\eqref{prob:reglp}` obtained by adjoining `s ≤ 0`
(`main.tex` line 171). -/
def regLPSlackNonposFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    Set ((S → ℝ) × (S → ℝ)) :=
  regLPFeasibleSet P aStar γ rMax ∩ {rs | ∀ i : S, rs.2 i ≤ 0}

/-- Definitional equality for `regLPSlackNonposFeasibleSet`. -/
theorem regLPSlackNonposFeasibleSet_def (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    regLPSlackNonposFeasibleSet P aStar γ rMax =
      regLPFeasibleSet P aStar γ rMax ∩ {rs | ∀ i : S, rs.2 i ≤ 0} := by
  rfl

/-- Membership characterization for `regLPSlackNonposFeasibleSet`. -/
@[simp, grind =]
theorem mem_regLPSlackNonposFeasibleSet_iff {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ}
    {rs : (S → ℝ) × (S → ℝ)} :
    rs ∈ regLPSlackNonposFeasibleSet P aStar γ rMax ↔
      rs ∈ regLPFeasibleSet P aStar γ rMax ∧ ∀ i : S, rs.2 i ≤ 0 := by
  rfl

/-- `regLPSlackNonposFeasibleSet` is a subset of `regLPFeasibleSet`. -/
theorem regLPSlackNonposFeasibleSet_subset (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    regLPSlackNonposFeasibleSet P aStar γ rMax ⊆ regLPFeasibleSet P aStar γ rMax :=
  Set.inter_subset_left

/-- `(0, 0)` belongs to `regLPSlackNonposFeasibleSet` whenever `0 ≤ rMax`. -/
theorem zero_mem_regLPSlackNonposFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) :
    (0 : (S → ℝ) × (S → ℝ)) ∈ regLPSlackNonposFeasibleSet P aStar γ rMax :=
  ⟨zero_mem_regLPFeasibleSet P aStar γ hrMax, fun _ ↦ le_rfl⟩

/-- Closedness of `regLPSlackNonposFeasibleSet` in `(S → ℝ) × (S → ℝ)`. -/
theorem isClosed_regLPSlackNonposFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    IsClosed (regLPSlackNonposFeasibleSet P aStar γ rMax) := by
  refine (isClosed_regLPFeasibleSet P aStar γ rMax).inter ?_
  have heq : {rs : (S → ℝ) × (S → ℝ) | ∀ i : S, rs.2 i ≤ 0} =
      ⋂ i : S, {rs : (S → ℝ) × (S → ℝ) | rs.2 i ≤ 0} := by
    ext rs; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le ((continuous_apply i).comp continuous_snd) continuous_const

/-- Compactness of `regLPSlackNonposFeasibleSet` when `[Nontrivial A]`: the box bound on `r`
together with `0 ≤ cirlMarginDiff P aStar γ a r i + s i` (for any `a ≠ aStar`) and `s ≤ 0` traps
`(r, s)` in a compact product of closed intervals. -/
theorem isCompact_regLPSlackNonposFeasibleSet [Nontrivial A] (P : A → Matrix S S ℝ) (aStar : A)
    (γ rMax : ℝ) :
    IsCompact (regLPSlackNonposFeasibleSet P aStar γ rMax) := by
  obtain ⟨a₀, ha₀⟩ := exists_ne aStar
  let K₁ : Set (S → ℝ) := Set.univ.pi (fun _ : S ↦ Set.Icc (-rMax) rMax)
  have hK₁ : IsCompact K₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbdd : ∀ i : S, ∃ b : ℝ, ∀ r ∈ K₁, b ≤ -cirlMarginDiff P aStar γ a₀ r i := by
    intro i
    have himg : IsCompact ((fun r : S → ℝ ↦ -cirlMarginDiff P aStar γ a₀ r i) '' K₁) :=
      hK₁.image (continuous_cirlMarginDiff P aStar γ a₀ i).neg
    obtain ⟨b, hb⟩ := himg.bddBelow
    exact ⟨b, fun r hr ↦ hb ⟨r, hr, rfl⟩⟩
  choose b hb using hbdd
  let K₂ : Set (S → ℝ) := Set.univ.pi (fun i : S ↦ Set.Icc (b i) 0)
  have hK₂ : IsCompact K₂ := isCompact_univ_pi fun i ↦ isCompact_Icc
  refine (hK₁.prod hK₂).of_isClosed_subset
    (isClosed_regLPSlackNonposFeasibleSet P aStar γ rMax) ?_
  rintro ⟨r, s⟩ ⟨hrLP, hsNonpos⟩
  have hrK₁ : r ∈ K₁ := fun s' _ ↦ hrLP.2.2 s'
  refine ⟨hrK₁, fun i _ ↦ ⟨?_, hsNonpos i⟩⟩
  have h1 := hb i r hrK₁
  have h2 := hrLP.1 i a₀ ha₀
  linarith

end RegLPFormulation

section ConstraintCount

/-- Cardinality of `S × (A \ {aStar})`, counting the epigraph inequalities in `\eqref{prob:reglp}`
(`main.tex` line 163). -/
theorem card_state_erase_action (S : Type*) [Fintype S] {A : Type*} [Fintype A] [DecidableEq A]
    (aStar : A) :
    (Finset.univ (α := S) ×ˢ Finset.univ.erase aStar).card =
      Fintype.card S * (Fintype.card A - 1) := by
  rw [Finset.card_product, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ aStar),
    Finset.card_univ]

/-- Inequality constraint count identity for `\eqref{prob:reglp}` (`main.tex` line 169):
`|S|(|A| - 1)` epigraph inequalities, `|S|(|A| - 1)` optimality inequalities, and `2|S|` box
bounds sum to `2 |S| |A|` whenever `A` is nonempty. -/
theorem regLP_constraint_count (S A : Type*) [Fintype S] [Fintype A] [Nonempty A] :
    Fintype.card S * (Fintype.card A - 1) + Fintype.card S * (Fintype.card A - 1) +
        2 * Fintype.card S =
      2 * Fintype.card S * Fintype.card A := by
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  zify [hA]
  ring

end ConstraintCount

/-! ### 2. Canonical epigraph slack and equivalence with `\eqref{prob:cirl_sc}` -/

section EpigraphEquivalence

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Row-wise dot-product form of `cirlMarginDiff`:
`cirlMarginDiff P aStar γ a r i = (P aStar i - P a i) ⬝ᵥ mdpValue P aStar γ r`, matching
`D[i] @ H @ r` in `media/cirl.py` lines 19–21. -/
theorem cirlMarginDiff_eq_row_dot_mdpValue (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (a : A)
    (r : S → ℝ) (i : S) :
    cirlMarginDiff P aStar γ a r i = (P aStar i - P a i) ⬝ᵥ mdpValue P aStar γ r := by
  simp [cirlMarginDiff_def, Matrix.mulVec, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
    dotProduct]

/-- Canonical optimal epigraph slack vector `s*(r)` associated to a reward vector `r`, defined
componentwise by `s*(r)_i = -inf_{a ≠ aStar} ((P aStar - P a) *ᵥ (I - γ P aStar)⁻¹ r)_i`. -/
noncomputable def optSlack [Fintype A] [DecidableEq A] [Nontrivial A] (P : A → Matrix S S ℝ)
    (aStar : A) (γ : ℝ) (r : S → ℝ) (i : S) : ℝ :=
  -(Finset.univ.erase aStar).inf' (erase_univ_nonempty aStar)
    (fun a ↦ cirlMarginDiff P aStar γ a r i)

/-- Definitional formula for `optSlack`. -/
theorem optSlack_def [Fintype A] [DecidableEq A] [Nontrivial A] (P : A → Matrix S S ℝ) (aStar : A)
    (γ : ℝ) (r : S → ℝ) (i : S) :
    optSlack P aStar γ r i =
      -(Finset.univ.erase aStar).inf' (erase_univ_nonempty aStar)
        (fun a ↦ cirlMarginDiff P aStar γ a r i) := by
  rfl

/-- `optSlack` vanishes at `0` reward. -/
@[simp, grind =]
theorem optSlack_zero [Fintype A] [DecidableEq A] [Nontrivial A] (P : A → Matrix S S ℝ)
    (aStar : A) (γ : ℝ) :
    optSlack P aStar γ (0 : S → ℝ) = 0 := by
  ext i
  simp [optSlack_def, Finset.inf'_const]

/-- Summing `optSlack` over all states recovers the CIRL margin objective `J(r)`. -/
theorem sum_optSlack_eq_cirlMarginObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) :
    (∑ i : S, optSlack P aStar γ r i) = cirlMarginObj P aStar γ r := by
  simp [optSlack_def, cirlMarginObj_def, Finset.sum_neg_distrib]

/-- `optSlack P aStar γ r` always satisfies the epigraph constraints of `\eqref{prob:reglp}`
for every `r : S → ℝ`. -/
theorem cirlMarginDiff_add_optSlack_nonneg [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) (i : S) (a : A) (ha : a ≠ aStar) :
    0 ≤ cirlMarginDiff P aStar γ a r i + optSlack P aStar γ r i := by
  have ha' : a ∈ Finset.univ.erase aStar := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
  have hinf := Finset.inf'_le (fun b ↦ cirlMarginDiff P aStar γ b r i) ha'
  rw [optSlack_def]
  linarith

/-- `(r, optSlack P aStar γ r)` is feasible for `\eqref{prob:reglp}` if and only if `r` is
feasible for `\eqref{prob:cirl_sc}`. -/
theorem mem_regLPFeasibleSet_optSlack_iff [Fintype A] [DecidableEq A] [Nontrivial A]
    {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ} {r : S → ℝ} :
    (r, optSlack P aStar γ r) ∈ regLPFeasibleSet P aStar γ rMax ↔
      r ∈ cirlFeasibleSet P aStar γ rMax := by
  simp only [mem_regLPFeasibleSet_iff, mem_cirlFeasibleSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨cirlMarginDiff_add_optSlack_nonneg P aStar γ r, h⟩⟩

/-- Evaluating `regLPObj` at `(r, optSlack P aStar γ r)` recovers `cirlObj P aStar γ lam r`. -/
theorem regLPObj_optSlack [Fintype A] [DecidableEq A] [Nontrivial A] (P : A → Matrix S S ℝ)
    (aStar : A) (γ lam : ℝ) (r : S → ℝ) :
    regLPObj lam (r, optSlack P aStar γ r) = cirlObj P aStar γ lam r := by
  rw [regLPObj_def, cirlObj_def, sum_optSlack_eq_cirlMarginObj]

/-- For every feasible `(r, s)` of `\eqref{prob:reglp}`, `optSlack P aStar γ r ≤ s` entrywise. -/
theorem optSlack_le_of_mem_regLPFeasibleSet [Fintype A] [DecidableEq A] [Nontrivial A]
    {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ} {rs : (S → ℝ) × (S → ℝ)}
    (hrs : rs ∈ regLPFeasibleSet P aStar γ rMax) :
    optSlack P aStar γ rs.1 ≤ rs.2 := by
  intro i
  rw [optSlack_def, neg_le]
  refine Finset.le_inf' (erase_univ_nonempty aStar) _ fun a ha ↦ ?_
  have h := hrs.1 i a (Finset.ne_of_mem_erase ha)
  linarith

/-- Projecting any feasible `(r, s)` of `\eqref{prob:reglp}` onto `r` yields a feasible point of
`\eqref{prob:cirl_sc}`. -/
theorem fst_mem_cirlFeasibleSet_of_mem_regLPFeasibleSet {P : A → Matrix S S ℝ} {aStar : A}
    {γ rMax : ℝ} {rs : (S → ℝ) × (S → ℝ)} (hrs : rs ∈ regLPFeasibleSet P aStar γ rMax) :
    rs.1 ∈ cirlFeasibleSet P aStar γ rMax :=
  mem_cirlFeasibleSet_iff.mpr hrs.2

/-- Lower bound `cirlObj P aStar γ lam rs.1 ≤ regLPObj lam rs` for every feasible `(r, s)` of
`\eqref{prob:reglp}`. -/
theorem cirlObj_fst_le_regLPObj [Fintype A] [DecidableEq A] [Nontrivial A]
    {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ} (lam : ℝ) {rs : (S → ℝ) × (S → ℝ)}
    (hrs : rs ∈ regLPFeasibleSet P aStar γ rMax) :
    cirlObj P aStar γ lam rs.1 ≤ regLPObj lam rs := by
  rw [← regLPObj_optSlack P aStar γ lam rs.1, regLPObj_def, regLPObj_def]
  gcongr
  exact optSlack_le_of_mem_regLPFeasibleSet hrs _

/-- Minimizer equivalence between `\eqref{prob:cirl_sc}` and `\eqref{prob:reglp}` via
`optSlack`. -/
theorem isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet [Fintype A] [DecidableEq A]
    [Nontrivial A] (P : A → Matrix S S ℝ) (aStar : A) (γ rMax lam : ℝ) (r : S → ℝ) :
    IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax) r ↔
      IsMinOn (regLPObj lam) (regLPFeasibleSet P aStar γ rMax) (r, optSlack P aStar γ r) := by
  constructor
  · intro hr rs hrs
    calc
      regLPObj lam (r, optSlack P aStar γ r) = cirlObj P aStar γ lam r :=
        regLPObj_optSlack P aStar γ lam r
      _ ≤ cirlObj P aStar γ lam rs.1 := hr (fst_mem_cirlFeasibleSet_of_mem_regLPFeasibleSet hrs)
      _ ≤ regLPObj lam rs := cirlObj_fst_le_regLPObj lam hrs
  · intro hrs r' hr'
    calc
      cirlObj P aStar γ lam r = regLPObj lam (r, optSlack P aStar γ r) :=
        (regLPObj_optSlack P aStar γ lam r).symm
      _ ≤ regLPObj lam (r', optSlack P aStar γ r') :=
        hrs (mem_regLPFeasibleSet_optSlack_iff.mpr hr')
      _ = cirlObj P aStar γ lam r' := regLPObj_optSlack P aStar γ lam r'

/-- Any feasible minimizer `(r, s)` of `\eqref{prob:reglp}` necessarily satisfies
`s = optSlack P aStar γ r`, and `r` minimizes `\eqref{prob:cirl_sc}`. -/
theorem eq_optSlack_and_isMinOn_of_isMinOn_regLPFeasibleSet [Fintype A] [DecidableEq A]
    [Nontrivial A] {P : A → Matrix S S ℝ} {aStar : A} {γ rMax lam : ℝ}
    {rs : (S → ℝ) × (S → ℝ)} (hrs : rs ∈ regLPFeasibleSet P aStar γ rMax)
    (hmin : IsMinOn (regLPObj lam) (regLPFeasibleSet P aStar γ rMax) rs) :
    rs.2 = optSlack P aStar γ rs.1 ∧
      IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax) rs.1 := by
  have hopt_mem : (rs.1, optSlack P aStar γ rs.1) ∈ regLPFeasibleSet P aStar γ rMax :=
    mem_regLPFeasibleSet_optSlack_iff.mpr (fst_mem_cirlFeasibleSet_of_mem_regLPFeasibleSet hrs)
  have hle : regLPObj lam rs ≤ regLPObj lam (rs.1, optSlack P aStar γ rs.1) := hmin hopt_mem
  rw [regLPObj_def, regLPObj_def] at hle
  have hsum_le : (∑ i : S, rs.2 i) ≤ ∑ i : S, optSlack P aStar γ rs.1 i := by linarith
  have hpt_le : ∀ i ∈ (Finset.univ : Finset S), optSlack P aStar γ rs.1 i ≤ rs.2 i :=
    fun i _ ↦ optSlack_le_of_mem_regLPFeasibleSet hrs i
  have hsum_eq : (∑ i : S, optSlack P aStar γ rs.1 i) = ∑ i : S, rs.2 i :=
    le_antisymm (Finset.sum_le_sum hpt_le) hsum_le
  have hs_eq : rs.2 = optSlack P aStar γ rs.1 := by
    ext i
    exact ((Finset.sum_eq_sum_iff_of_le hpt_le).mp hsum_eq i (Finset.mem_univ i)).symm
  refine ⟨hs_eq, ?_⟩
  have hmin' : IsMinOn (regLPObj lam) (regLPFeasibleSet P aStar γ rMax)
      (rs.1, optSlack P aStar γ rs.1) := by
    rwa [← hs_eq]
  exact (isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet P aStar γ rMax lam rs.1).mpr hmin'

/-- Existence of a global minimizer of `\eqref{prob:reglp}` whenever `0 ≤ rMax`. -/
theorem exists_isMinOn_regLPFeasibleSet [Finite A] [Nontrivial A] (P : A → Matrix S S ℝ)
    (aStar : A) (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    ∃ rs ∈ regLPFeasibleSet P aStar γ rMax,
      IsMinOn (regLPObj lam) (regLPFeasibleSet P aStar γ rMax) rs := by
  cases nonempty_fintype A
  classical
  obtain ⟨r, hr, hmin⟩ := exists_isMinOn_cirlObj P aStar γ hrMax lam
  exact ⟨(r, optSlack P aStar γ r), mem_regLPFeasibleSet_optSlack_iff.mpr hr,
    (isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet P aStar γ rMax lam r).mp hmin⟩

private theorem isMinOn_csInf_eq {α : Type*} {f : α → ℝ} {s : Set α} {x : α} (hx : x ∈ s)
    (hmin : IsMinOn f s x) :
    sInf (f '' s) = f x := by
  refine le_antisymm (csInf_le ⟨f x, ?_⟩ ⟨x, hx, rfl⟩) (le_csInf ⟨f x, ⟨x, hx, rfl⟩⟩ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  · rintro _ ⟨y, hy, rfl⟩
    exact hmin hy

/-- Optimal value equivalence between `\eqref{prob:reglp}` and `\eqref{prob:cirl_sc}` whenever
`0 ≤ rMax`. -/
theorem sInf_regLPObj_eq_sInf_cirlObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    sInf (regLPObj lam '' regLPFeasibleSet P aStar γ rMax) =
      sInf (cirlObj P aStar γ lam '' cirlFeasibleSet P aStar γ rMax) := by
  obtain ⟨r, hr, hmin⟩ := exists_isMinOn_cirlObj P aStar γ hrMax lam
  have hrs : (r, optSlack P aStar γ r) ∈ regLPFeasibleSet P aStar γ rMax :=
    mem_regLPFeasibleSet_optSlack_iff.mpr hr
  have hminLP : IsMinOn (regLPObj lam) (regLPFeasibleSet P aStar γ rMax)
      (r, optSlack P aStar γ r) :=
    (isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet P aStar γ rMax lam r).mp hmin
  rw [isMinOn_csInf_eq hrs hminLP, isMinOn_csInf_eq hr hmin, regLPObj_optSlack]

end EpigraphEquivalence

/-! ### 3. Nonpositivity of epigraph slack at optimality (`main.tex` lines 170–171) -/

section SlackNonpositivity

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- For every feasible `r ∈ cirlFeasibleSet`, the canonical epigraph slack `optSlack P aStar γ r`
is entrywise nonpositive (`main.tex` line 170). -/
theorem optSlack_nonpos_of_mem_cirlFeasibleSet [Fintype A] [DecidableEq A] [Nontrivial A]
    {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ} {r : S → ℝ}
    (hr : r ∈ cirlFeasibleSet P aStar γ rMax) (i : S) :
    optSlack P aStar γ r i ≤ 0 := by
  rw [optSlack_def, neg_nonpos]
  refine Finset.le_inf' (erase_univ_nonempty aStar) _ fun a ha ↦ ?_
  rw [cirlMarginDiff_def]
  exact (mem_cirlFeasibleSet_iff.mp hr).1 a (Finset.ne_of_mem_erase ha) i

/-- `(r, optSlack P aStar γ r)` lies in `regLPSlackNonposFeasibleSet` if and only if
`r ∈ cirlFeasibleSet`. -/
theorem mem_regLPSlackNonposFeasibleSet_optSlack_iff [Fintype A] [DecidableEq A] [Nontrivial A]
    {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ} {r : S → ℝ} :
    (r, optSlack P aStar γ r) ∈ regLPSlackNonposFeasibleSet P aStar γ rMax ↔
      r ∈ cirlFeasibleSet P aStar γ rMax := by
  constructor
  · intro h
    exact mem_regLPFeasibleSet_optSlack_iff.mp h.1
  · intro hr
    exact ⟨mem_regLPFeasibleSet_optSlack_iff.mpr hr, optSlack_nonpos_of_mem_cirlFeasibleSet hr⟩

/-- Any optimal solution `(r, s)` of `\eqref{prob:reglp}` satisfies `s ≤ 0` entrywise
(`main.tex` line 170). -/
theorem slack_nonpos_of_isMinOn_regLPFeasibleSet {P : A → Matrix S S ℝ} {aStar : A}
    {γ rMax lam : ℝ} {rs : (S → ℝ) × (S → ℝ)} (hrs : rs ∈ regLPFeasibleSet P aStar γ rMax)
    (hmin : IsMinOn (regLPObj lam) (regLPFeasibleSet P aStar γ rMax) rs) (i : S) :
    rs.2 i ≤ 0 := by
  by_contra! hpos
  let s' : S → ℝ := Function.update rs.2 i 0
  have hrs' : (rs.1, s') ∈ regLPFeasibleSet P aStar γ rMax := by
    refine ⟨fun j a ha ↦ ?_, hrs.2.1, hrs.2.2⟩
    by_cases hji : j = i
    · subst hji
      have hmarg : 0 ≤ cirlMarginDiff P aStar γ a rs.1 j := by
        rw [cirlMarginDiff_def]
        exact hrs.2.1 a ha j
      simpa [s', Function.update_self] using hmarg
    · simpa [s', Function.update_of_ne hji] using hrs.1 j a ha
  have hle : regLPObj lam rs ≤ regLPObj lam (rs.1, s') := hmin hrs'
  rw [regLPObj_def, regLPObj_def] at hle
  have hsum : (∑ j : S, s' j) = (∑ j : S, rs.2 j) - rs.2 i := by
    simpa [s'] using Finset.sum_update_of_mem (Finset.mem_univ i) rs.2 0
  linarith

/-- Any optimal solution `(r, s)` of `\eqref{prob:reglp}` belongs to
`regLPSlackNonposFeasibleSet`. -/
theorem mem_regLPSlackNonposFeasibleSet_of_isMinOn_regLPFeasibleSet {P : A → Matrix S S ℝ}
    {aStar : A} {γ rMax lam : ℝ} {rs : (S → ℝ) × (S → ℝ)}
    (hrs : rs ∈ regLPFeasibleSet P aStar γ rMax)
    (hmin : IsMinOn (regLPObj lam) (regLPFeasibleSet P aStar γ rMax) rs) :
    rs ∈ regLPSlackNonposFeasibleSet P aStar γ rMax :=
  ⟨hrs, slack_nonpos_of_isMinOn_regLPFeasibleSet hrs hmin⟩

/-- Adjoining `s ≤ 0` to `\eqref{prob:reglp}` leaves the set of global minimizers unchanged
(`main.tex` line 171). -/
theorem isMinOn_regLPFeasibleSet_iff_isMinOn_regLPSlackNonpos {P : A → Matrix S S ℝ} {aStar : A}
    {γ rMax lam : ℝ} {rs : (S → ℝ) × (S → ℝ)} (hrs : rs ∈ regLPFeasibleSet P aStar γ rMax) :
    IsMinOn (regLPObj lam) (regLPFeasibleSet P aStar γ rMax) rs ↔
      rs ∈ regLPSlackNonposFeasibleSet P aStar γ rMax ∧
        IsMinOn (regLPObj lam) (regLPSlackNonposFeasibleSet P aStar γ rMax) rs := by
  constructor
  · intro hmin
    exact ⟨mem_regLPSlackNonposFeasibleSet_of_isMinOn_regLPFeasibleSet hrs hmin,
      fun rs' hrs' ↦ hmin (regLPSlackNonposFeasibleSet_subset P aStar γ rMax hrs')⟩
  · rintro ⟨_, hmin⟩ rs' hrs'
    let s'' : S → ℝ := fun i ↦ min (rs'.2 i) 0
    have hrs'' : (rs'.1, s'') ∈ regLPSlackNonposFeasibleSet P aStar γ rMax := by
      refine ⟨⟨fun i a ha ↦ ?_, hrs'.2.1, hrs'.2.2⟩, fun i ↦ min_le_right _ _⟩
      rcases le_total (rs'.2 i) 0 with hle0 | hge0
      · simpa [s'', min_eq_left hle0] using hrs'.1 i a ha
      · have hmarg : 0 ≤ cirlMarginDiff P aStar γ a rs'.1 i := by
          rw [cirlMarginDiff_def]
          exact hrs'.2.1 a ha i
        simpa [s'', min_eq_right hge0] using hmarg
    have hobj_le : regLPObj lam (rs'.1, s'') ≤ regLPObj lam rs' := by
      rw [regLPObj_def, regLPObj_def]
      gcongr with i _
      exact min_le_left _ _
    exact (hmin hrs'').trans hobj_le

/-- Adjoining `s ≤ 0` to `\eqref{prob:reglp}` leaves the optimal value unchanged whenever
`0 ≤ rMax` (`main.tex` line 171). -/
theorem sInf_regLPSlackNonpos_eq_sInf_regLP [Finite A] [Nontrivial A] (P : A → Matrix S S ℝ)
    (aStar : A) (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    sInf (regLPObj lam '' regLPSlackNonposFeasibleSet P aStar γ rMax) =
      sInf (regLPObj lam '' regLPFeasibleSet P aStar γ rMax) := by
  obtain ⟨rs, hrs, hmin⟩ := exists_isMinOn_regLPFeasibleSet P aStar γ hrMax lam
  obtain ⟨hrs_nonpos, hmin_nonpos⟩ :=
    (isMinOn_regLPFeasibleSet_iff_isMinOn_regLPSlackNonpos hrs).mp hmin
  rw [isMinOn_csInf_eq hrs_nonpos hmin_nonpos, isMinOn_csInf_eq hrs hmin]

end SlackNonpositivity

end Papers.arxiv_2501_15957
