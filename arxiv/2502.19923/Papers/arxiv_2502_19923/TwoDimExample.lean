module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19923.Examples
public import Papers.arxiv_2502_19923.TwoDimDecidability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Two-Dimensional MDP Realization (`\cref{fig:2d}`, `Example \ref{ex:2d}`)

Exact formalization of the four-state two-dimensional MDP $\mathcal{M}_3$ depicted in
`Figure \ref{fig:2d}` (`2d-case.tex:173-199`) and referenced in `Example \ref{ex:2d}`
(`2d-case.tex:251-264`), connecting the concrete MDP to the two-dimensional substochastic product
family `famEx2d` and the decidability framework of `TwoDimDecidability.lean`.

## Main declarations

- `Papers.arxiv_2502_19923.mdpEx2dAct`, `Papers.arxiv_2502_19923.mdpEx2d`,
  `Papers.arxiv_2502_19923.mdpEx2d_hasNoEndComponents`: the four-state 2D MDP $\mathcal{M}_3$
  (`0 = s₁`, `1 = s₂`, `2 = s_- = fail`, `3 = t = target`) and proof that it has no end
  components.
- `Papers.arxiv_2502_19923.uniqueFixedPoint_mdpEx2d_max`,
  `Papers.arxiv_2502_19923.computeUniqueFixedPoint_mdpEx2d_max`,
  `Papers.arxiv_2502_19923.mdpEx2d_all_actions_tight`: verification that
  $\mu\Phi_{\max} = (5/6, 5/6)$ and all actions $\alpha_1, \alpha_2, \beta_1$ are tight.
- `Papers.arxiv_2502_19923.pfrMax2_tightProductFamily2_mdpEx2d_eq_pfrMax_famEx2d`: exact
  identification of the tight-action PFR operator of `mdpEx2d` with `pfrMax famEx2d`.
- `Papers.arxiv_2502_19923.sEx2dRat`, `Papers.arxiv_2502_19923.mdpEx2d_step1`,
  `Papers.arxiv_2502_19923.mdpEx2d_step2`, `Papers.arxiv_2502_19923.isBORYes_mdpEx2d_sEx2d`,
  `Papers.arxiv_2502_19923.isBORYes_mdpEx2d_scaled`: two-step quadrant-crossing reachability of
  `μΦ_max = (5/6, 5/6)` directly on `mdpEx2d`, both at `μΦ_max + (-31/315, 1/6) = (463/630, 1)`
  and at its scaled perturbation inside $U_\delta(\mu\Phi_{\max})$.

## Source correspondence

Corresponds to `2d-case.tex`:
- `2d-case.tex:173-199` (`Figure \ref{fig:2d}`): `mdpEx2dAct`, `mdpEx2d`,
  `mdpEx2d_hasNoEndComponents`, `uniqueFixedPoint_mdpEx2d_max`, `mdpEx2d_all_actions_tight`.
- `2d-case.tex:251-264` (`Example \ref{ex:2d}`):
  `pfrMax2_tightProductFamily2_mdpEx2d_eq_pfrMax_famEx2d`, `sEx2dRat`, `mdpEx2d_step1`,
  `mdpEx2d_step2`, `isBORYes_mdpEx2d_sEx2d`, `isBORYes_mdpEx2d_scaled`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2502_19923

/-! ### Construction of `mdpEx2d` (`\cref{fig:2d}`) -/

/-- Action types for the four-state 2D MDP $\mathcal{M}_3$ (`0 = s₁`, `1 = s₂`, `2 = s_- = fail`,
`3 = t = target`), where `Act 0 = Bool` (`true = α₁`, `false = α₂`), `Act 1 = Unit` (`β₁`), and
sink states have empty action sets (`2d-case.tex:173-199`). -/
@[expose] def mdpEx2dAct : Fin 4 → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => PEmpty
  | 3 => PEmpty

instance instFintypeMdpEx2dAct : ∀ s : Fin 4, Fintype (mdpEx2dAct s)
  | 0 => inferInstanceAs (Fintype Bool)
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype PEmpty)
  | 3 => inferInstanceAs (Fintype PEmpty)

private def mdpEx2dProb : ∀ s : Fin 4, mdpEx2dAct s → Fin 4 → ℚ
  | 0, true, 0 => 1 / 2
  | 0, true, 1 => 1 / 3
  | 0, true, 2 => 1 / 36
  | 0, true, 3 => 5 / 36
  | 0, false, 0 => 1 / 2
  | 0, false, 1 => 1 / 5
  | 0, false, 2 => 1 / 20
  | 0, false, 3 => 1 / 4
  | 1, (), 0 => 1 / 2
  | 1, (), 1 => 1 / 5
  | 1, (), 2 => 1 / 20
  | 1, (), 3 => 1 / 4
  | 2, a, _ => PEmpty.elim a
  | 3, a, _ => PEmpty.elim a

/-- The MDP $\mathcal{M}_3$ of `Figure \ref{fig:2d}` (`2d-case.tex:173-199`). -/
def mdpEx2d : ReachMDP (Fin 4) mdpEx2dAct where
  target := 3
  fail := 2
  target_ne_fail := by decide
  prob := mdpEx2dProb
  prob_nonneg s a s' := by
    fin_cases s <;> cases a <;> fin_cases s' <;> dsimp only <;>
      simp only [mdpEx2dProb] <;>
      norm_num
  prob_sum_one s a := by
    fin_cases s <;> cases a <;> dsimp only <;>
      simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, mdpEx2dProb] <;>
      norm_num
  act_target_empty := inferInstanceAs (IsEmpty PEmpty)
  act_fail_empty := inferInstanceAs (IsEmpty PEmpty)
  act_nonempty s h3 h2 := by
    fin_cases s
    · exact inferInstanceAs (Nonempty Bool)
    · exact inferInstanceAs (Nonempty Unit)
    · exact absurd rfl h2
    · exact absurd rfl h3

private lemma mdpEx2d_target : mdpEx2d.target = 3 := rfl
private lemma mdpEx2d_fail : mdpEx2d.fail = 2 := rfl
private lemma mdpEx2d_prob : mdpEx2d.prob = mdpEx2dProb := rfl

/-- Non-sink state `s₁` (`0`) of `mdpEx2d`. -/
@[expose] def mdpEx2d_s1 : mdpEx2d.NonSink :=
  ⟨0, by decide, by decide⟩

/-- Non-sink state `s₂` (`1`) of `mdpEx2d`. -/
@[expose] def mdpEx2d_s2 : mdpEx2d.NonSink :=
  ⟨1, by decide, by decide⟩

/-- Action `α₁` (`true`) at state `s₁` of `mdpEx2d`. -/
@[expose] def mdpEx2d_alpha1 : mdpEx2dAct mdpEx2d_s1.1 := (true : Bool)

/-- Action `α₂` (`false`) at state `s₁` of `mdpEx2d`. -/
@[expose] def mdpEx2d_alpha2 : mdpEx2dAct mdpEx2d_s1.1 := (false : Bool)

/-- Action `β₁` (`Unit.unit`) at state `s₂` of `mdpEx2d`. -/
@[expose] def mdpEx2d_beta1 : mdpEx2dAct mdpEx2d_s2.1 := Unit.unit

private lemma univ_mdpEx2d_nonSink :
    (Finset.univ : Finset mdpEx2d.NonSink) = {mdpEx2d_s1, mdpEx2d_s2} := by
  ext ⟨s, hs1, hs2⟩
  rw [mdpEx2d_target] at hs1
  rw [mdpEx2d_fail] at hs2
  fin_cases s <;>
    simp only [mdpEx2d_s1, mdpEx2d_s2, Finset.mem_univ, true_iff, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq] at hs1 hs2 ⊢ <;>
    first | exact absurd rfl hs1 | exact absurd rfl hs2 | decide

private lemma mdpEx2d_nonSink_eq (s : mdpEx2d.NonSink) :
    s = mdpEx2d_s1 ∨ s = mdpEx2d_s2 := by
  have hs : s ∈ ({mdpEx2d_s1, mdpEx2d_s2} : Finset mdpEx2d.NonSink) := by
    rw [← univ_mdpEx2d_nonSink]
    exact Finset.mem_univ s
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hs

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma mdpEx2d_s1_act_cases (a : mdpEx2dAct mdpEx2d_s1.1) :
    a = mdpEx2d_alpha1 ∨ a = mdpEx2d_alpha2 := by
  dsimp only [mdpEx2d_s1, mdpEx2dAct] at a
  cases a
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma mdpEx2d_s2_act_eq (a : mdpEx2dAct mdpEx2d_s2.1) :
    a = mdpEx2d_beta1 := by
  dsimp only [mdpEx2d_s2, mdpEx2dAct] at a
  cases a
  rfl

/-- `mdpEx2d` has no end components. -/
theorem mdpEx2d_hasNoEndComponents : HasNoEndComponents mdpEx2d := by
  rw [hasNoEndComponents_iff]
  intro S' Act' hec
  have hns_fn : ∀ {u}, u ∈ S' → u ≠ mdpEx2d.target ∧ u ≠ mdpEx2d.fail :=
    fun hu ↦ hec.subset_nonSink hu
  rw [isEndComponent_iff] at hec
  obtain ⟨_, ⟨s, hs, a, ha⟩, hclosed, _⟩ := hec
  have hns := hns_fn hs
  rw [mdpEx2d_target, mdpEx2d_fail] at hns
  have ht_mem : mdpEx2d.target ∈ S' := by
    refine hclosed s hs a ha mdpEx2d.target ?_
    rw [mdpEx2d_target, mdpEx2d_prob]
    fin_cases s
    · cases a <;> simp only [mdpEx2dProb] <;> norm_num
    · cases a; simp only [mdpEx2dProb]; norm_num
    · exact absurd rfl hns.2
    · exact absurd rfl hns.1
  exact (hns_fn ht_mem).1 rfl

private def mdpEx2dIdx (s : mdpEx2d.NonSink) : Fin 2 :=
  ⟨s.1.1, by
    have h3 : mdpEx2d.target = 3 := rfl
    have h2 : mdpEx2d.fail = 2 := rfl
    have := s.2.1
    have := s.2.2
    omega⟩

private lemma mdpEx2dIdx_s1 : mdpEx2dIdx mdpEx2d_s1 = 0 := rfl
private lemma mdpEx2dIdx_s2 : mdpEx2dIdx mdpEx2d_s2 = 1 := rfl

/-- Canonical state equivalence `mdpEx2d.NonSink ≃ Fin 2` mapping `s₁ ↦ 0` and `s₂ ↦ 1`. -/
def mdpEx2dEquiv : mdpEx2d.NonSink ≃ Fin 2 where
  toFun := mdpEx2dIdx
  invFun i := match i with
    | 0 => mdpEx2d_s1
    | 1 => mdpEx2d_s2
  left_inv s := by
    rcases mdpEx2d_nonSink_eq s with rfl | rfl <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

/-- Embed a 2-coordinate rational vector into `mdpEx2d.NonSink → ℚ` (ordered `s₁, s₂`). -/
def mdpEx2dVecRat (v : Fin 2 → ℚ) (s : mdpEx2d.NonSink) : ℚ :=
  v (mdpEx2dIdx s)

private lemma mdpEx2dVecRat_eq_of_eq {u v : Fin 2 → ℚ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    mdpEx2dVecRat u = mdpEx2dVecRat v := by
  ext s
  rcases mdpEx2d_nonSink_eq s with rfl | rfl
  · convert h0 <;> rfl
  · convert h1 <;> rfl

private lemma actionValRat_mdpEx2d_0_alpha1 (v : Fin 2 → ℚ) :
    actionValRat mdpEx2d mdpEx2d_s1 mdpEx2d_alpha1 (mdpEx2dVecRat v) =
      (1 / 2 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 5 / 36 := by
  rw [actionValRat_def, univ_mdpEx2d_nonSink,
    Finset.sum_pair (by decide : mdpEx2d_s1 ≠ mdpEx2d_s2), mdpEx2d_prob]
  dsimp only [mdpEx2d_s1, mdpEx2d_s2, mdpEx2d_alpha1, mdpEx2dProb, mdpEx2dVecRat, mdpEx2dIdx]
  simp only [mdpEx2d_target]
  norm_num

private lemma actionValRat_mdpEx2d_0_alpha2 (v : Fin 2 → ℚ) :
    actionValRat mdpEx2d mdpEx2d_s1 mdpEx2d_alpha2 (mdpEx2dVecRat v) =
      (1 / 2 : ℚ) * v 0 + (1 / 5 : ℚ) * v 1 + 1 / 4 := by
  rw [actionValRat_def, univ_mdpEx2d_nonSink,
    Finset.sum_pair (by decide : mdpEx2d_s1 ≠ mdpEx2d_s2), mdpEx2d_prob]
  dsimp only [mdpEx2d_s1, mdpEx2d_s2, mdpEx2d_alpha2, mdpEx2dProb, mdpEx2dVecRat, mdpEx2dIdx]
  simp only [mdpEx2d_target]
  norm_num

private lemma actionValRat_mdpEx2d_1 (v : Fin 2 → ℚ) (a : mdpEx2dAct mdpEx2d_s2.1) :
    actionValRat mdpEx2d mdpEx2d_s2 a (mdpEx2dVecRat v) =
      (1 / 2 : ℚ) * v 0 + (1 / 5 : ℚ) * v 1 + 1 / 4 := by
  rw [mdpEx2d_s2_act_eq a, actionValRat_def, univ_mdpEx2d_nonSink,
    Finset.sum_pair (by decide : mdpEx2d_s1 ≠ mdpEx2d_s2), mdpEx2d_prob]
  dsimp only [mdpEx2d_s1, mdpEx2d_s2, mdpEx2d_beta1, mdpEx2dProb, mdpEx2dVecRat, mdpEx2dIdx]
  simp only [mdpEx2d_target]
  norm_num

private lemma maxBellmanOp_mdpEx2d_eval (v : Fin 2 → ℚ) :
    maxBellmanOp mdpEx2d (toRealVec (mdpEx2dVecRat v)) =
      toRealVec (mdpEx2dVecRat
        ![max ((1 / 2 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 5 / 36)
            ((1 / 2 : ℚ) * v 0 + (1 / 5 : ℚ) * v 1 + 1 / 4),
          (1 / 2 : ℚ) * v 0 + (1 / 5 : ℚ) * v 1 + 1 / 4]) := by
  rw [← bellmanOp_max, bellmanOp_toRealVec]
  congr 1
  ext s
  rcases mdpEx2d_nonSink_eq s with rfl | rfl
  · rw [bellmanOpRat_max]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rcases mdpEx2d_s1_act_cases a with rfl | rfl
      · rw [actionValRat_mdpEx2d_0_alpha1]
        simp [mdpEx2dVecRat, mdpEx2dIdx_s1]
      · rw [actionValRat_mdpEx2d_0_alpha2]
        simp [mdpEx2dVecRat, mdpEx2dIdx_s1]
    · have hval :
          mdpEx2dVecRat
            ![max ((1 / 2 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 5 / 36)
                ((1 / 2 : ℚ) * v 0 + (1 / 5 : ℚ) * v 1 + 1 / 4),
              (1 / 2 : ℚ) * v 0 + (1 / 5 : ℚ) * v 1 + 1 / 4]
            mdpEx2d_s1 =
          max ((1 / 2 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 5 / 36)
            ((1 / 2 : ℚ) * v 0 + (1 / 5 : ℚ) * v 1 + 1 / 4) := by
        simp [mdpEx2dVecRat, mdpEx2dIdx_s1]
      rw [hval]
      refine max_le ?_ ?_
      · exact (actionValRat_mdpEx2d_0_alpha1 v).symm.le.trans
          (Finset.le_sup' (fun a ↦ actionValRat mdpEx2d mdpEx2d_s1 a (mdpEx2dVecRat v))
            (Finset.mem_univ mdpEx2d_alpha1))
      · exact (actionValRat_mdpEx2d_0_alpha2 v).symm.le.trans
          (Finset.le_sup' (fun a ↦ actionValRat mdpEx2d mdpEx2d_s1 a (mdpEx2dVecRat v))
            (Finset.mem_univ mdpEx2d_alpha2))
  · rw [bellmanOpRat_max]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · rw [actionValRat_mdpEx2d_1]
      simp [mdpEx2dVecRat, mdpEx2dIdx_s2]
    · refine le_trans ?_ (Finset.le_sup'
        (fun a ↦ actionValRat mdpEx2d mdpEx2d_s2 a (mdpEx2dVecRat v))
        (Finset.mem_univ mdpEx2d_beta1))
      rw [actionValRat_mdpEx2d_1]
      simp [mdpEx2dVecRat, mdpEx2dIdx_s2]

/-! ### Fixed Point, Tight Actions, and Two-Step Trajectory -/

/-- The unique fixed point of `maxBellmanOp mdpEx2d` is `(5/6, 5/6)`. -/
theorem uniqueFixedPoint_mdpEx2d_max :
    uniqueFixedPoint mdpEx2d .max = toRealVec (mdpEx2dVecRat ![5 / 6, 5 / 6]) := by
  refine (eq_uniqueFixedPoint_of_bellmanOp_eq mdpEx2d mdpEx2d_hasNoEndComponents .max ?_).symm
  rw [bellmanOp_max, maxBellmanOp_mdpEx2d_eval]
  congr 1
  refine mdpEx2dVecRat_eq_of_eq ?_ ?_ <;> norm_num

/-- Computable unique fixed point of `mdpEx2d` for `.max` equals `(5/6, 5/6)`. -/
theorem computeUniqueFixedPoint_mdpEx2d_max :
    computeUniqueFixedPoint mdpEx2d .max = mdpEx2dVecRat ![5 / 6, 5 / 6] :=
  toRealVec_inj
    ((computeUniqueFixedPoint_spec mdpEx2d mdpEx2d_hasNoEndComponents .max).trans
      uniqueFixedPoint_mdpEx2d_max)

/-- Every action in every non-sink state of `mdpEx2d` is tight with respect to
`μΦ_max = (5/6, 5/6)`. -/
theorem mdpEx2d_all_actions_tight (s : mdpEx2d.NonSink) (a : mdpEx2dAct s.1) :
    IsTightAction mdpEx2d (uniqueFixedPoint mdpEx2d .max) s a := by
  rw [uniqueFixedPoint_mdpEx2d_max, isTightAction_toRealVec_iff, isTightActionRat_iff]
  rcases mdpEx2d_nonSink_eq s with rfl | rfl
  · rcases mdpEx2d_s1_act_cases a with rfl | rfl
    · rw [actionValRat_mdpEx2d_0_alpha1]
      norm_num [mdpEx2dVecRat, mdpEx2dIdx_s1]
    · rw [actionValRat_mdpEx2d_0_alpha2]
      norm_num [mdpEx2dVecRat, mdpEx2dIdx_s1]
  · rw [actionValRat_mdpEx2d_1]
    norm_num [mdpEx2dVecRat, mdpEx2dIdx_s2]

/-- The two-dimensional PFR operator induced by `tightProductFamily2 mdpEx2d` agrees identically
with `pfrMax famEx2d` from `Example \ref{ex:2d}` (`2d-case.tex:251-264`). -/
theorem pfrMax2_tightProductFamily2_mdpEx2d_eq_pfrMax_famEx2d (v : Fin 2 → ℝ) :
    pfrMax2 (tightProductFamily2 mdpEx2d mdpEx2d_hasNoEndComponents .max mdpEx2dEquiv) v =
      pfrMax famEx2d v := by
  have hrow1 :
      (tightProductFamily2 mdpEx2d mdpEx2d_hasNoEndComponents .max mdpEx2dEquiv).rows1 =
        {(1 / 2, 1 / 3), (1 / 2, 1 / 5)} := by
    ext r
    rw [mem_tightProductFamily2_rows1_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, _, rfl⟩
      let a' : mdpEx2dAct mdpEx2d_s1.1 := a
      rcases mdpEx2d_s1_act_cases a' with ha | ha
      · left
        exact congrArg (fun x ↦ (mdpEx2d.prob mdpEx2d_s1.1 x mdpEx2d_s1.1,
          mdpEx2d.prob mdpEx2d_s1.1 x mdpEx2d_s2.1)) ha
      · right
        exact congrArg (fun x ↦ (mdpEx2d.prob mdpEx2d_s1.1 x mdpEx2d_s1.1,
          mdpEx2d.prob mdpEx2d_s1.1 x mdpEx2d_s2.1)) ha
    · rintro (rfl | rfl)
      · refine ⟨mdpEx2d_alpha1, ?_, rfl⟩
        change IsTightActionRat mdpEx2d (computeUniqueFixedPoint mdpEx2d .max)
          mdpEx2d_s1 mdpEx2d_alpha1
        rw [computeUniqueFixedPoint_mdpEx2d_max, ← isTightAction_toRealVec_iff,
          ← uniqueFixedPoint_mdpEx2d_max]
        exact mdpEx2d_all_actions_tight mdpEx2d_s1 mdpEx2d_alpha1
      · refine ⟨mdpEx2d_alpha2, ?_, rfl⟩
        change IsTightActionRat mdpEx2d (computeUniqueFixedPoint mdpEx2d .max)
          mdpEx2d_s1 mdpEx2d_alpha2
        rw [computeUniqueFixedPoint_mdpEx2d_max, ← isTightAction_toRealVec_iff,
          ← uniqueFixedPoint_mdpEx2d_max]
        exact mdpEx2d_all_actions_tight mdpEx2d_s1 mdpEx2d_alpha2
  have hrow2 :
      (tightProductFamily2 mdpEx2d mdpEx2d_hasNoEndComponents .max mdpEx2dEquiv).rows2 =
        {(1 / 2, 1 / 5)} := by
    ext r
    rw [mem_tightProductFamily2_rows2_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨a, _, rfl⟩
      let a' : mdpEx2dAct mdpEx2d_s2.1 := a
      exact congrArg (fun x ↦ (mdpEx2d.prob mdpEx2d_s2.1 x mdpEx2d_s1.1,
        mdpEx2d.prob mdpEx2d_s2.1 x mdpEx2d_s2.1)) (mdpEx2d_s2_act_eq a')
    · rintro rfl
      refine ⟨mdpEx2d_beta1, ?_, rfl⟩
      change IsTightActionRat mdpEx2d (computeUniqueFixedPoint mdpEx2d .max)
        mdpEx2d_s2 mdpEx2d_beta1
      rw [computeUniqueFixedPoint_mdpEx2d_max, ← isTightAction_toRealVec_iff,
        ← uniqueFixedPoint_mdpEx2d_max]
      exact mdpEx2d_all_actions_tight mdpEx2d_s2 mdpEx2d_beta1
  ext i
  rcases fin2_cases i with rfl | rfl
  · rw [pfrMax2_apply_zero, pfrMax_apply]
    rw [Finset.sup'_congr _ hrow1 (fun _ _ ↦ rfl),
      Finset.sup'_congr _ famEx2d_rows_zero (fun _ _ ↦ rfl)]
    rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton,
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton]
    simp [evalRow2_apply, Fin.sum_univ_two]
  · rw [pfrMax2_apply_one, pfrMax_apply]
    rw [Finset.sup'_congr _ hrow2 (fun _ _ ↦ rfl),
      Finset.sup'_congr _ famEx2d_rows_one (fun _ _ ↦ rfl)]
    rw [Finset.sup'_singleton, Finset.sup'_singleton]
    simp [evalRow2_apply, Fin.sum_univ_two]

/-- Initial vector `s = μΦ_max + epsEx2dRat = (463/630, 1)` on `mdpEx2d` (`2d-case.tex:259`). -/
def sEx2dRat : mdpEx2d.NonSink → ℚ :=
  mdpEx2dVecRat ![463 / 630, 1]

/-- `sEx2dRat` lies in `[0, 1]^{S_d}` and is incomparable with `μΦ_max = (5/6, 5/6)`. -/
theorem sEx2dRat_mem_and_incomparable :
    (∀ s : mdpEx2d.NonSink, sEx2dRat s ∈ Set.Icc (0 : ℚ) 1) ∧
      VecIncomparable sEx2dRat (computeUniqueFixedPoint mdpEx2d .max) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · rcases mdpEx2d_nonSink_eq s with rfl | rfl <;>
      simp only [sEx2dRat, mdpEx2dVecRat, mdpEx2dIdx_s1, mdpEx2dIdx_s2, Set.mem_Icc] <;>
      norm_num
  · rw [computeUniqueFixedPoint_mdpEx2d_max, vecIncomparable_iff, vecComparable_iff]
    rintro (hle | hge)
    · have h1 := hle mdpEx2d_s2
      simp only [sEx2dRat, mdpEx2dVecRat, mdpEx2dIdx_s2] at h1
      norm_num at h1
    · have h0 := hge mdpEx2d_s1
      simp only [sEx2dRat, mdpEx2dVecRat, mdpEx2dIdx_s1] at h0
      norm_num at h0

/-- First step directly on `mdpEx2d`: `Φ_max(463/630, 1) = (529/630, 103/126)`
(corresponding to `F_max(ε) = (2/315, -1/63)` in `Example \ref{ex:2d}`). -/
theorem mdpEx2d_step1 :
    maxBellmanOp mdpEx2d (toRealVec sEx2dRat) =
      toRealVec (mdpEx2dVecRat ![529 / 630, 103 / 126]) := by
  change maxBellmanOp mdpEx2d (toRealVec (mdpEx2dVecRat ![463 / 630, 1])) = _
  rw [maxBellmanOp_mdpEx2d_eval]
  congr 1
  refine mdpEx2dVecRat_eq_of_eq ?_ ?_ <;> norm_num

/-- After one step, `(529/630, 103/126)` remains incomparable with `μΦ_max = (5/6, 5/6)`. -/
theorem mdpEx2d_step1_incomparable :
    VecIncomparable (bellmanOpRat mdpEx2d .max sEx2dRat)
      (computeUniqueFixedPoint mdpEx2d .max) := by
  have h1 : bellmanOpRat mdpEx2d .max sEx2dRat = mdpEx2dVecRat ![529 / 630, 103 / 126] := by
    apply toRealVec_inj
    rw [← bellmanOp_toRealVec, bellmanOp_max, mdpEx2d_step1]
  rw [h1, computeUniqueFixedPoint_mdpEx2d_max, vecIncomparable_iff, vecComparable_iff]
  rintro (hle | hge)
  · have ha := hle mdpEx2d_s1
    simp only [mdpEx2dVecRat, mdpEx2dIdx_s1] at ha
    norm_num at ha
  · have hb := hge mdpEx2d_s2
    simp only [mdpEx2dVecRat, mdpEx2dIdx_s2] at hb
    norm_num at hb

/-- Second step directly on `mdpEx2d`: `Φ_max^2(463/630, 1) = μΦ_max = (5/6, 5/6)`. -/
theorem mdpEx2d_step2 :
    ((maxBellmanOp mdpEx2d)^[2]) (toRealVec sEx2dRat) = uniqueFixedPoint mdpEx2d .max := by
  rw [Function.iterate_succ_apply', Function.iterate_one, mdpEx2d_step1,
    uniqueFixedPoint_mdpEx2d_max, maxBellmanOp_mdpEx2d_eval]
  congr 1
  refine mdpEx2dVecRat_eq_of_eq ?_ ?_ <;> norm_num

/-- `sEx2dRat` reaches `computeUniqueFixedPoint mdpEx2d .max` in two steps (`IsBORYes`). -/
theorem isBORYes_mdpEx2d_sEx2d :
    IsBORYes mdpEx2d .max sEx2dRat (computeUniqueFixedPoint mdpEx2d .max) := by
  rw [isBORYes_iff, computeUniqueFixedPoint_mdpEx2d_max, ← uniqueFixedPoint_mdpEx2d_max]
  refine ⟨2, ?_⟩
  rw [show bellmanOp mdpEx2d .max = maxBellmanOp mdpEx2d from funext (bellmanOp_max mdpEx2d)]
  exact mdpEx2d_step2

/-- Scaled quadrant-crossing initial state inside the tight-action neighborhood `U_δ(μΦ_max)`,
which likewise reaches `μΦ_max` in two steps. -/
def sEx2dScaledRat : mdpEx2d.NonSink → ℚ :=
  mdpEx2dVecRat ![5 / 6 - 31 / 31500000, 5 / 6 + 1 / 600000]

/-- `sEx2dScaledRat` lies inside `[0, 1]^2 ∩ U_δ(μΦ_max)`, is incomparable with `μΦ_max`, and
reaches `μΦ_max` in two steps (`IsBORYes`). -/
theorem isBORYes_mdpEx2d_scaled :
    (∀ s : mdpEx2d.NonSink, sEx2dScaledRat s ∈ Set.Icc (0 : ℚ) 1) ∧
    VecIncomparable sEx2dScaledRat (computeUniqueFixedPoint mdpEx2d .max) ∧
    linfDist (toRealVec sEx2dScaledRat) (uniqueFixedPoint mdpEx2d .max) <
      (tightActionThresholdRat mdpEx2d (computeUniqueFixedPoint mdpEx2d .max) : ℝ) ∧
    IsBORYes mdpEx2d .max sEx2dScaledRat (computeUniqueFixedPoint mdpEx2d .max) := by
  refine ⟨fun s ↦ ?_, ?_, ?_, ?_⟩
  · rcases mdpEx2d_nonSink_eq s with rfl | rfl <;>
      simp only [sEx2dScaledRat, mdpEx2dVecRat, mdpEx2dIdx_s1, mdpEx2dIdx_s2, Set.mem_Icc] <;>
      norm_num
  · rw [computeUniqueFixedPoint_mdpEx2d_max, vecIncomparable_iff, vecComparable_iff]
    rintro (hle | hge)
    · have h1 := hle mdpEx2d_s2
      simp only [sEx2dScaledRat, mdpEx2dVecRat, mdpEx2dIdx_s2] at h1
      norm_num at h1
    · have h0 := hge mdpEx2d_s1
      simp only [sEx2dScaledRat, mdpEx2dVecRat, mdpEx2dIdx_s1] at h0
      norm_num at h0
  · rw [computeUniqueFixedPoint_mdpEx2d_max, uniqueFixedPoint_mdpEx2d_max, linfDist_toRealVec]
    have hthr :
        tightActionThresholdRat mdpEx2d (mdpEx2dVecRat ![5 / 6, 5 / 6]) = 1 / 15552 := by
      rw [tightActionThresholdRat_def, fixedPointGridDenom_def]
      have hp1 : (∏ s : mdpEx2d.NonSink, (mdpEx2dVecRat ![5 / 6, 5 / 6] s).den) = 36 := by
        rw [univ_mdpEx2d_nonSink, Finset.prod_pair (by decide : mdpEx2d_s1 ≠ mdpEx2d_s2)]
        norm_num [mdpEx2dVecRat, mdpEx2dIdx_s1, mdpEx2dIdx_s2]
      have hp2 :
          (∏ sa : Σ s : mdpEx2d.NonSink, mdpEx2dAct s.1,
            (actionValRat mdpEx2d sa.1 sa.2 (mdpEx2dVecRat ![5 / 6, 5 / 6])).den) = 216 := by
        rw [Fintype.prod_sigma, univ_mdpEx2d_nonSink,
          Finset.prod_pair (by decide : mdpEx2d_s1 ≠ mdpEx2d_s2)]
        have ha1 :
            (∏ a : mdpEx2dAct mdpEx2d_s1.1,
              (actionValRat mdpEx2d mdpEx2d_s1 a (mdpEx2dVecRat ![5 / 6, 5 / 6])).den) = 36 := by
          let : DecidableEq (mdpEx2dAct mdpEx2d_s1.1) := inferInstanceAs (DecidableEq Bool)
          have huniv :
              (Finset.univ : Finset (mdpEx2dAct mdpEx2d_s1.1)) =
                {mdpEx2d_alpha1, mdpEx2d_alpha2} := by
            ext a
            rcases mdpEx2d_s1_act_cases a with rfl | rfl <;> simp
          have hne : mdpEx2d_alpha1 ≠ mdpEx2d_alpha2 := fun h ↦ Bool.noConfusion h
          rw [huniv, Finset.prod_pair hne,
            actionValRat_mdpEx2d_0_alpha1, actionValRat_mdpEx2d_0_alpha2]
          norm_num
        have ha2 :
            (∏ a : mdpEx2dAct mdpEx2d_s2.1,
              (actionValRat mdpEx2d mdpEx2d_s2 a (mdpEx2dVecRat ![5 / 6, 5 / 6])).den) = 6 := by
          let : DecidableEq (mdpEx2dAct mdpEx2d_s2.1) := inferInstanceAs (DecidableEq Unit)
          have huniv :
              (Finset.univ : Finset (mdpEx2dAct mdpEx2d_s2.1)) = {mdpEx2d_beta1} := by
            ext a
            rw [mdpEx2d_s2_act_eq a]
            simp
          rw [huniv, Finset.prod_singleton, actionValRat_mdpEx2d_1]
          norm_num
        rw [ha1, ha2]
        norm_num
      rw [hp1, hp2]
      norm_num
    rw [hthr]
    have hle : linfDistRat sEx2dScaledRat (mdpEx2dVecRat ![5 / 6, 5 / 6]) ≤ 1 / 600000 := by
      refine linfDistRat_le_of_forall (by norm_num) fun s ↦ ?_
      rcases mdpEx2d_nonSink_eq s with rfl | rfl <;>
        simp only [sEx2dScaledRat, mdpEx2dVecRat, mdpEx2dIdx_s1, mdpEx2dIdx_s2] <;>
        norm_num
    have hlt : linfDistRat sEx2dScaledRat (mdpEx2dVecRat ![5 / 6, 5 / 6]) < 1 / 15552 :=
      lt_of_le_of_lt hle (by norm_num)
    exact_mod_cast hlt
  · rw [isBORYes_iff, computeUniqueFixedPoint_mdpEx2d_max]
    refine ⟨2, ?_⟩
    have hstep1 :
        bellmanOpRat mdpEx2d .max sEx2dScaledRat =
          mdpEx2dVecRat ![5 / 6 + 2 / 31500000, 5 / 6 - 1 / 6300000] := by
      apply toRealVec_inj
      rw [← bellmanOp_toRealVec, bellmanOp_max]
      change maxBellmanOp mdpEx2d (toRealVec (mdpEx2dVecRat _)) = _
      rw [maxBellmanOp_mdpEx2d_eval]
      congr 1
      refine mdpEx2dVecRat_eq_of_eq ?_ ?_ <;> norm_num
    have hstep2 :
        ((bellmanOpRat mdpEx2d .max)^[2]) sEx2dScaledRat = mdpEx2dVecRat ![5 / 6, 5 / 6] := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hstep1]
      apply toRealVec_inj
      rw [← bellmanOp_toRealVec, bellmanOp_max, maxBellmanOp_mdpEx2d_eval]
      congr 1
      refine mdpEx2dVecRat_eq_of_eq ?_ ?_ <;> norm_num
    rw [iterate_bellmanOp_toRealVec, hstep2]

end Papers.arxiv_2502_19923
