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

public import Papers.arxiv_2502_19923.Contraction
public import Papers.arxiv_2502_19923.MatrixSemigroup
public import Papers.arxiv_2502_19923.TwoDimLines
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Examples of Bellman Operators, Leaking Actions, and Matrix Semigroups

Exact rational formalizations of the concrete MDP and product-family examples in Varonka and
Watanabe (`arXiv:2502.19923v3`), illustrating:
1. the two-state MDP (`Example \ref{ex:intro}` and `Example \ref{ex:mdp}`) and its piecewise
   affine Bellman operators $\Phi_{\max}$ and $\Phi_{\min}$;
2. the three-state MDP (`Example \ref{fig:mdpLeakingAbove}`) where $\Phi_{\max}$ selects a leaking
   action along a trajectory strictly above $\mu\Phi_{\max}$ before reaching $\mu\Phi_{\max}$;
3. the three-state MDP (`Example \ref{ex:3d}`) where $\Phi_{\max}^2(\bm{s}) = \mu\Phi_{\max}$
   while neither positional scheduler reaches $\mu\Phi_{\max}$; and
4. the two-dimensional substochastic product family (`Example \ref{ex:2d}`) whose trajectory
   crosses from $Q_2$ to $Q_4$ before hitting $\bm{0}$ in two steps.

## Main declarations

- `Papers.arxiv_2502_19923.mdpEx1Act`, `Papers.arxiv_2502_19923.mdpEx1`,
  `Papers.arxiv_2502_19923.mdpEx1_hasNoEndComponents`,
  `Papers.arxiv_2502_19923.maxBellmanOp_mdpEx1_s1`,
  `Papers.arxiv_2502_19923.maxBellmanOp_mdpEx1_s2`,
  `Papers.arxiv_2502_19923.maxBellmanOp_mdpEx1_s2_piecewise`,
  `Papers.arxiv_2502_19923.minBellmanOp_mdpEx1_s1`,
  `Papers.arxiv_2502_19923.minBellmanOp_mdpEx1_s2`: running example MDP and its max/min Bellman
  operators (`Example \ref{ex:intro}`, `Example \ref{ex:mdp}`).
- `Papers.arxiv_2502_19923.mdpLeakingAct`, `Papers.arxiv_2502_19923.mdpLeaking`,
  `Papers.arxiv_2502_19923.mdpLeaking_hasNoEndComponents`,
  `Papers.arxiv_2502_19923.uniqueFixedPoint_mdpLeaking_max`,
  `Papers.arxiv_2502_19923.mdpLeaking_alpha_isTight`,
  `Papers.arxiv_2502_19923.mdpLeaking_beta_isLeaking`,
  `Papers.arxiv_2502_19923.mdpLeaking_step1`, `Papers.arxiv_2502_19923.mdpLeaking_step2`,
  `Papers.arxiv_2502_19923.mdpLeaking_step3`: leaking-action trajectory above $\mu\Phi_{\max}$
  (`Example \ref{fig:mdpLeakingAbove}`).
- `Papers.arxiv_2502_19923.mdpNonPosAct`, `Papers.arxiv_2502_19923.mdpNonPos`,
  `Papers.arxiv_2502_19923.mdpNonPos_hasNoEndComponents`,
  `Papers.arxiv_2502_19923.uniqueFixedPoint_mdpNonPos_max`,
  `Papers.arxiv_2502_19923.mdpNonPos_all_actions_tight`,
  `Papers.arxiv_2502_19923.mdpNonPos_step2`,
  `Papers.arxiv_2502_19923.matNonPos1`, `Papers.arxiv_2502_19923.matNonPos2`,
  `Papers.arxiv_2502_19923.matNonPos2_mulVec_matNonPos1_mulVec`,
  `Papers.arxiv_2502_19923.matNonPos1_pow_mulVec_ne_zero`,
  `Papers.arxiv_2502_19923.matNonPos2_pow_mulVec_ne_zero`,
  `Papers.arxiv_2502_19923.mdpNonPos_positional_never_reaches`,
  `Papers.arxiv_2502_19923.ker_matNonPos1_eq_sq`,
  `Papers.arxiv_2502_19923.ker_matNonPos2_mul_matNonPos1_ne`: non-positional reachability and
  semigroup vs. single-matrix non-reachability (`Example \ref{ex:3d}`).
- `Papers.arxiv_2502_19923.famEx2d`, `Papers.arxiv_2502_19923.epsEx2dRat`,
  `Papers.arxiv_2502_19923.epsEx2d_quadrant_Q2`,
  `Papers.arxiv_2502_19923.epsEx2d_incomparable_zero`,
  `Papers.arxiv_2502_19923.ex2d_action_signs_at_eps`,
  `Papers.arxiv_2502_19923.pfrMax_famEx2d_step1`,
  `Papers.arxiv_2502_19923.pfrMax_famEx2d_step1_quadrant_Q4`,
  `Papers.arxiv_2502_19923.pfrMax_famEx2d_step1_incomparable_zero`,
  `Papers.arxiv_2502_19923.ex2d_action_order_at_step1`,
  `Papers.arxiv_2502_19923.pfrMax_famEx2d_step2`: two-dimensional quadrant-crossing PFR
  trajectory (`Example \ref{ex:2d}`).

## Source correspondence

Corresponds to `{intro,main,2d-case}.tex`:
- `intro.tex:18-30` (`Example \ref{ex:intro}`): `maxBellmanOp_mdpEx1_s1`,
  `maxBellmanOp_mdpEx1_s2_piecewise`.
- `main.tex:71-79` and `main.tex:121-135` (`Example \ref{ex:mdp}`): `mdpEx1Act`, `mdpEx1`,
  `mdpEx1_hasNoEndComponents`, `maxBellmanOp_mdpEx1_s1`, `maxBellmanOp_mdpEx1_s2`,
  `minBellmanOp_mdpEx1_s1`, `minBellmanOp_mdpEx1_s2`.
- `main.tex:464-488` and `main.tex:522-536` (`Example \ref{fig:mdpLeakingAbove}`):
  `mdpLeakingAct`, `mdpLeaking`, `mdpLeaking_hasNoEndComponents`,
  `uniqueFixedPoint_mdpLeaking_max`, `mdpLeaking_alpha_isTight`, `mdpLeaking_beta_isLeaking`,
  `mdpLeaking_step1`, `mdpLeaking_step2`, `mdpLeaking_step3`.
- `main.tex:491-519`, `main.tex:684-701`, `main.tex:798-815`, and `main.tex:888-891`
  (`Example \ref{ex:3d}`): `mdpNonPosAct`, `mdpNonPos`, `mdpNonPos_hasNoEndComponents`,
  `uniqueFixedPoint_mdpNonPos_max`, `mdpNonPos_all_actions_tight`, `mdpNonPos_step2`,
  `matNonPos1`, `matNonPos2`, `matNonPos2_mulVec_matNonPos1_mulVec`,
  `matNonPos1_pow_mulVec_ne_zero`, `matNonPos2_pow_mulVec_ne_zero`,
  `mdpNonPos_positional_never_reaches`, `ker_matNonPos1_eq_sq`,
  `ker_matNonPos2_mul_matNonPos1_ne`.
- `2d-case.tex:251-264` (`Example \ref{ex:2d}`): `famEx2d`, `epsEx2dRat`, `epsEx2d_quadrant_Q2`,
  `epsEx2d_incomparable_zero`, `ex2d_action_signs_at_eps`, `pfrMax_famEx2d_step1`,
  `pfrMax_famEx2d_step1_quadrant_Q4`, `pfrMax_famEx2d_step1_incomparable_zero`,
  `ex2d_action_order_at_step1`, `pfrMax_famEx2d_step2`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_19923

/-! ### Private Helpers -/

private lemma hasNoEndComponents_of_forall_prob_target_ne_zero
    {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]
    (M : ReachMDP S Act)
    (ht : ∀ (s : S) (_hs1 : s ≠ M.target) (_hs2 : s ≠ M.fail) (a : Act s),
      M.prob s a M.target ≠ 0) :
    HasNoEndComponents M := by
  rw [hasNoEndComponents_iff]
  intro S' Act' hec
  have hns_fn : ∀ {u}, u ∈ S' → u ≠ M.target ∧ u ≠ M.fail := fun hu ↦ hec.subset_nonSink hu
  rw [isEndComponent_iff] at hec
  obtain ⟨_, ⟨s, hs, a, ha⟩, hclosed, _⟩ := hec
  have hns := hns_fn hs
  have ht_mem : M.target ∈ S' := hclosed s hs a ha M.target (ht s hns.1 hns.2 a)
  exact (hns_fn ht_mem).1 rfl

private lemma sum_triple {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → β) :
    ∑ x ∈ ({a, b, c} : Finset α), f x = f a + (f b + f c) := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]

/-! ### Running Two-State MDP (`Example \ref{ex:intro}` & `Example \ref{ex:mdp}`) -/

/-- Action types for the four-state running example MDP (`0 = s₁`, `1 = s₂`, `2 = s₃ = fail`,
`3 = t = target`), where `Act 0 = Unit` (`α`), `Act 1 = Bool` (`true = β₁`, `false = β₂`), and
sink states have empty action sets. -/
@[expose] def mdpEx1Act : Fin 4 → Type
  | 0 => Unit
  | 1 => Bool
  | 2 => PEmpty
  | 3 => PEmpty

instance instFintypeMdpEx1Act : ∀ s : Fin 4, Fintype (mdpEx1Act s)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype Bool)
  | 2 => inferInstanceAs (Fintype PEmpty)
  | 3 => inferInstanceAs (Fintype PEmpty)

private def mdpEx1Prob : ∀ s : Fin 4, mdpEx1Act s → Fin 4 → ℚ
  | 0, (), 1 => 1 / 2
  | 0, (), 2 => 1 / 6
  | 0, (), 3 => 1 / 3
  | 0, (), _ => 0
  | 1, true, 0 => 1 / 2
  | 1, true, 3 => 1 / 2
  | 1, true, _ => 0
  | 1, false, 0 => 1 / 4
  | 1, false, 1 => 1 / 4
  | 1, false, 3 => 1 / 2
  | 1, false, _ => 0
  | 2, a, _ => PEmpty.elim a
  | 3, a, _ => PEmpty.elim a

/-- The MDP of `Example \ref{ex:mdp}` (`main.tex:71-79`), whose maximum Bellman operator is the
two-dimensional piecewise affine map of `Example \ref{ex:intro}` (`intro.tex:18-30`). -/
def mdpEx1 : ReachMDP (Fin 4) mdpEx1Act where
  target := 3
  fail := 2
  target_ne_fail := by decide
  prob := mdpEx1Prob
  prob_nonneg s a s' := by
    fin_cases s <;> cases a <;> fin_cases s' <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mdpEx1Prob] <;>
      norm_num
  prob_sum_one s a := by
    fin_cases s <;> cases a <;> dsimp only <;>
      simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, mdpEx1Prob] <;>
      norm_num
  act_target_empty := inferInstanceAs (IsEmpty PEmpty)
  act_fail_empty := inferInstanceAs (IsEmpty PEmpty)
  act_nonempty s h3 h2 := by
    fin_cases s
    · exact inferInstanceAs (Nonempty Unit)
    · exact inferInstanceAs (Nonempty Bool)
    · exact absurd rfl h2
    · exact absurd rfl h3

private lemma mdpEx1_target : mdpEx1.target = 3 := rfl
private lemma mdpEx1_fail : mdpEx1.fail = 2 := rfl
private lemma mdpEx1_prob : mdpEx1.prob = mdpEx1Prob := rfl

/-- Non-sink state `s₁` (`0`) of `mdpEx1`. -/
@[expose] def mdpEx1_s1 : mdpEx1.NonSink :=
  ⟨0, by decide, by decide⟩

/-- Non-sink state `s₂` (`1`) of `mdpEx1`. -/
@[expose] def mdpEx1_s2 : mdpEx1.NonSink :=
  ⟨1, by decide, by decide⟩

/-- Action `α` at state `s₁` of `mdpEx1`. -/
@[expose] def mdpEx1_alpha : mdpEx1Act mdpEx1_s1.1 := Unit.unit

/-- Action `β₁` (`true`) at state `s₂` of `mdpEx1`. -/
@[expose] def mdpEx1_beta1 : mdpEx1Act mdpEx1_s2.1 := (true : Bool)

/-- Action `β₂` (`false`) at state `s₂` of `mdpEx1`. -/
@[expose] def mdpEx1_beta2 : mdpEx1Act mdpEx1_s2.1 := (false : Bool)

private lemma univ_mdpEx1_nonSink :
    (Finset.univ : Finset mdpEx1.NonSink) = {mdpEx1_s1, mdpEx1_s2} := by
  ext ⟨s, hs1, hs2⟩
  rw [mdpEx1_target] at hs1
  rw [mdpEx1_fail] at hs2
  fin_cases s <;>
    simp only [mdpEx1_s1, mdpEx1_s2, Finset.mem_univ, true_iff, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq] at hs1 hs2 ⊢ <;>
    first | exact absurd rfl hs1 | exact absurd rfl hs2 | decide

/-- `mdpEx1` has no end components, since every non-sink action transitions directly to `target`
with positive probability (`1/3` or `1/2`). -/
theorem mdpEx1_hasNoEndComponents : HasNoEndComponents mdpEx1 := by
  refine hasNoEndComponents_of_forall_prob_target_ne_zero mdpEx1 fun s hs1 hs2 a ↦ ?_
  rw [mdpEx1_target] at hs1
  rw [mdpEx1_fail] at hs2
  rw [mdpEx1_target, mdpEx1_prob]
  fin_cases s
  · cases a
    simp only [Fin.zero_eta, mdpEx1Prob]
    norm_num
  · cases a <;> simp only [Fin.mk_one, mdpEx1Prob] <;> norm_num
  · exact absurd rfl hs2
  · exact absurd rfl hs1

private lemma actionVal_mdpEx1_s1 (x : mdpEx1.NonSink → ℝ) (a : mdpEx1Act mdpEx1_s1.1) :
    actionVal mdpEx1 mdpEx1_s1 a x = (1 / 2 : ℝ) * x mdpEx1_s2 + 1 / 3 := by
  simp only [actionVal_def, univ_mdpEx1_nonSink, mdpEx1_prob]
  rw [Finset.sum_pair (by decide : mdpEx1_s1 ≠ mdpEx1_s2)]
  dsimp only [mdpEx1_s1, mdpEx1_s2, mdpEx1Act] at a ⊢
  cases a
  dsimp only [mdpEx1Prob]
  simp only [mdpEx1_target]
  norm_num

private lemma mdpEx1_s2_act_cases (a : mdpEx1Act mdpEx1_s2.1) :
    a = mdpEx1_beta1 ∨ a = mdpEx1_beta2 := by
  dsimp only [mdpEx1_s2, mdpEx1Act] at a
  cases a
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma actionVal_mdpEx1_s2_beta1 (x : mdpEx1.NonSink → ℝ) :
    actionVal mdpEx1 mdpEx1_s2 mdpEx1_beta1 x = (1 / 2 : ℝ) * x mdpEx1_s1 + 1 / 2 := by
  simp only [actionVal_def, univ_mdpEx1_nonSink, mdpEx1_prob]
  rw [Finset.sum_pair (by decide : mdpEx1_s1 ≠ mdpEx1_s2)]
  dsimp only [mdpEx1_s1, mdpEx1_s2, mdpEx1_beta1, mdpEx1Prob]
  simp only [mdpEx1_target]
  norm_num

private lemma actionVal_mdpEx1_s2_beta2 (x : mdpEx1.NonSink → ℝ) :
    actionVal mdpEx1 mdpEx1_s2 mdpEx1_beta2 x =
      (1 / 4 : ℝ) * x mdpEx1_s1 + (1 / 4 : ℝ) * x mdpEx1_s2 + 1 / 2 := by
  simp only [actionVal_def, univ_mdpEx1_nonSink, mdpEx1_prob]
  rw [Finset.sum_pair (by decide : mdpEx1_s1 ≠ mdpEx1_s2)]
  dsimp only [mdpEx1_s1, mdpEx1_s2, mdpEx1_beta2, mdpEx1Prob]
  simp only [mdpEx1_target]
  norm_num

/-- First coordinate of `Φ_max` on `mdpEx1` (`intro.tex:22`, `main.tex:124`):
`Φ_max(x)_{s₁} = (1/2) * x_{s₂} + 1/3`. -/
theorem maxBellmanOp_mdpEx1_s1 (x : mdpEx1.NonSink → ℝ) :
    maxBellmanOp mdpEx1 x mdpEx1_s1 = (1 / 2 : ℝ) * x mdpEx1_s2 + 1 / 3 := by
  simp only [maxBellmanOp_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [actionVal_mdpEx1_s1]
  · exact (actionVal_mdpEx1_s1 x mdpEx1_alpha).symm.le.trans
      (Finset.le_sup' (fun a ↦ actionVal mdpEx1 mdpEx1_s1 a x) (Finset.mem_univ mdpEx1_alpha))

/-- Second coordinate of `Φ_max` on `mdpEx1` (`main.tex:125`):
`Φ_max(x)_{s₂} = max ((1/2) * x_{s₁} + 1/2) ((1/4) * x_{s₁} + (1/4) * x_{s₂} + 1/2)`. -/
theorem maxBellmanOp_mdpEx1_s2 (x : mdpEx1.NonSink → ℝ) :
    maxBellmanOp mdpEx1 x mdpEx1_s2 =
      max ((1 / 2 : ℝ) * x mdpEx1_s1 + 1 / 2)
        ((1 / 4 : ℝ) * x mdpEx1_s1 + (1 / 4 : ℝ) * x mdpEx1_s2 + 1 / 2) := by
  simp only [maxBellmanOp_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rcases mdpEx1_s2_act_cases a with rfl | rfl
    · rw [actionVal_mdpEx1_s2_beta1]
      exact le_max_left _ _
    · rw [actionVal_mdpEx1_s2_beta2]
      exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact (actionVal_mdpEx1_s2_beta1 x).symm.le.trans
        (Finset.le_sup' (fun a ↦ actionVal mdpEx1 mdpEx1_s2 a x) (Finset.mem_univ mdpEx1_beta1))
    · exact (actionVal_mdpEx1_s2_beta2 x).symm.le.trans
        (Finset.le_sup' (fun a ↦ actionVal mdpEx1 mdpEx1_s2 a x) (Finset.mem_univ mdpEx1_beta2))

/-- Piecewise affine form of `Φ_max(x)_{s₂}` on `mdpEx1` matching `Example \ref{ex:intro}`
(`intro.tex:23-26`). -/
theorem maxBellmanOp_mdpEx1_s2_piecewise (x : mdpEx1.NonSink → ℝ) :
    maxBellmanOp mdpEx1 x mdpEx1_s2 =
      if x mdpEx1_s2 ≤ x mdpEx1_s1 then
        (1 / 2 : ℝ) * x mdpEx1_s1 + 1 / 2
      else
        (1 / 4 : ℝ) * x mdpEx1_s1 + (1 / 4 : ℝ) * x mdpEx1_s2 + 1 / 2 := by
  rw [maxBellmanOp_mdpEx1_s2]
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- First coordinate of `Φ_min` on `mdpEx1` (`main.tex:131`):
`Φ_min(x)_{s₁} = (1/2) * x_{s₂} + 1/3`. -/
theorem minBellmanOp_mdpEx1_s1 (x : mdpEx1.NonSink → ℝ) :
    minBellmanOp mdpEx1 x mdpEx1_s1 = (1 / 2 : ℝ) * x mdpEx1_s2 + 1 / 3 := by
  simp only [minBellmanOp_apply]
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (fun a ↦ actionVal mdpEx1 mdpEx1_s1 a x)
      (Finset.mem_univ mdpEx1_alpha)).trans (actionVal_mdpEx1_s1 x mdpEx1_alpha).le
  · refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [actionVal_mdpEx1_s1]

/-- Second coordinate of `Φ_min` on `mdpEx1` (`main.tex:132`):
`Φ_min(x)_{s₂} = min ((1/2) * x_{s₁} + 1/2) ((1/4) * x_{s₁} + (1 / 4) * x_{s₂} + 1/2)`. -/
theorem minBellmanOp_mdpEx1_s2 (x : mdpEx1.NonSink → ℝ) :
    minBellmanOp mdpEx1 x mdpEx1_s2 =
      min ((1 / 2 : ℝ) * x mdpEx1_s1 + 1 / 2)
        ((1 / 4 : ℝ) * x mdpEx1_s1 + (1 / 4 : ℝ) * x mdpEx1_s2 + 1 / 2) := by
  simp only [minBellmanOp_apply]
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · exact (Finset.inf'_le (fun a ↦ actionVal mdpEx1 mdpEx1_s2 a x)
        (Finset.mem_univ mdpEx1_beta1)).trans (actionVal_mdpEx1_s2_beta1 x).le
    · exact (Finset.inf'_le (fun a ↦ actionVal mdpEx1 mdpEx1_s2 a x)
        (Finset.mem_univ mdpEx1_beta2)).trans (actionVal_mdpEx1_s2_beta2 x).le
  · refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
    rcases mdpEx1_s2_act_cases a with rfl | rfl
    · rw [actionVal_mdpEx1_s2_beta1]
      exact min_le_left _ _
    · rw [actionVal_mdpEx1_s2_beta2]
      exact min_le_right _ _

/-! ### Leaking Action Chosen Above $\mu\Phi_{\max}$ (`Example \ref{fig:mdpLeakingAbove}`) -/

/-- Action types for the five-state MDP $\mathcal{M}_1$ (`0 = s₁`, `1 = s₂`, `2 = s₃`,
`3 = s_- = fail`, `4 = t = target`), where `Act 0 = Bool` (`true = α`, `false = β`),
`Act 1 = Unit`, `Act 2 = Unit`, and sink states have empty action sets. -/
@[expose] def mdpLeakingAct : Fin 5 → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => Unit
  | 3 => PEmpty
  | 4 => PEmpty

instance instFintypeMdpLeakingAct : ∀ s : Fin 5, Fintype (mdpLeakingAct s)
  | 0 => inferInstanceAs (Fintype Bool)
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype Unit)
  | 3 => inferInstanceAs (Fintype PEmpty)
  | 4 => inferInstanceAs (Fintype PEmpty)

private def mdpLeakingProb : ∀ s : Fin 5, mdpLeakingAct s → Fin 5 → ℚ
  | 0, true, 2 => 1 / 3
  | 0, true, 3 => 1 / 6
  | 0, true, 4 => 1 / 2
  | 0, true, _ => 0
  | 0, false, 1 => 1 / 2
  | 0, false, 3 => 1 / 12
  | 0, false, 4 => 5 / 12
  | 0, false, _ => 0
  | 1, (), 2 => 1
  | 1, (), _ => 0
  | 2, (), 3 => 3 / 4
  | 2, (), 4 => 1 / 4
  | 2, (), _ => 0
  | 3, a, _ => PEmpty.elim a
  | 4, a, _ => PEmpty.elim a

/-- The MDP $\mathcal{M}_1$ of `Example \ref{fig:mdpLeakingAbove}` (`main.tex:464-488`,
`main.tex:522-536`). -/
def mdpLeaking : ReachMDP (Fin 5) mdpLeakingAct where
  target := 4
  fail := 3
  target_ne_fail := by decide
  prob := mdpLeakingProb
  prob_nonneg s a s' := by
    fin_cases s <;> cases a <;> fin_cases s' <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mdpLeakingProb] <;>
      norm_num
  prob_sum_one s a := by
    fin_cases s <;> cases a <;> dsimp only <;>
      simp only [Fin.sum_univ_five, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mdpLeakingProb] <;>
      norm_num
  act_target_empty := inferInstanceAs (IsEmpty PEmpty)
  act_fail_empty := inferInstanceAs (IsEmpty PEmpty)
  act_nonempty s h4 h3 := by
    fin_cases s
    · exact inferInstanceAs (Nonempty Bool)
    · exact inferInstanceAs (Nonempty Unit)
    · exact inferInstanceAs (Nonempty Unit)
    · exact absurd rfl h3
    · exact absurd rfl h4

private lemma mdpLeaking_target : mdpLeaking.target = 4 := rfl
private lemma mdpLeaking_fail : mdpLeaking.fail = 3 := rfl
private lemma mdpLeaking_prob : mdpLeaking.prob = mdpLeakingProb := rfl

/-- Non-sink state `s₁` (`0`) of `mdpLeaking`. -/
@[expose] def mdpLeaking_s1 : mdpLeaking.NonSink :=
  ⟨0, by decide, by decide⟩

/-- Non-sink state `s₂` (`1`) of `mdpLeaking`. -/
@[expose] def mdpLeaking_s2 : mdpLeaking.NonSink :=
  ⟨1, by decide, by decide⟩

/-- Non-sink state `s₃` (`2`) of `mdpLeaking`. -/
@[expose] def mdpLeaking_s3 : mdpLeaking.NonSink :=
  ⟨2, by decide, by decide⟩

/-- Action `α` (`true`) at state `s₁` of `mdpLeaking`. -/
@[expose] def mdpLeaking_alpha : mdpLeakingAct mdpLeaking_s1.1 := (true : Bool)

/-- Action `β` (`false`) at state `s₁` of `mdpLeaking`. -/
@[expose] def mdpLeaking_beta : mdpLeakingAct mdpLeaking_s1.1 := (false : Bool)

private def mdpLeaking_s2_act : mdpLeakingAct mdpLeaking_s2.1 := Unit.unit

private def mdpLeaking_s3_act : mdpLeakingAct mdpLeaking_s3.1 := Unit.unit

private lemma univ_mdpLeaking_nonSink :
    (Finset.univ : Finset mdpLeaking.NonSink) =
      {mdpLeaking_s1, mdpLeaking_s2, mdpLeaking_s3} := by
  ext ⟨s, hs1, hs2⟩
  rw [mdpLeaking_target] at hs1
  rw [mdpLeaking_fail] at hs2
  fin_cases s <;>
    simp only [mdpLeaking_s1, mdpLeaking_s2, mdpLeaking_s3, Finset.mem_univ, true_iff,
      Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hs1 hs2 ⊢ <;>
    first | exact absurd rfl hs1 | exact absurd rfl hs2 | decide

private lemma mdpLeaking_nonSink_eq (s : mdpLeaking.NonSink) :
    s = mdpLeaking_s1 ∨ s = mdpLeaking_s2 ∨ s = mdpLeaking_s3 := by
  have hs : s ∈ ({mdpLeaking_s1, mdpLeaking_s2, mdpLeaking_s3} : Finset mdpLeaking.NonSink) := by
    rw [← univ_mdpLeaking_nonSink]
    exact Finset.mem_univ s
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hs

private lemma sum_mdpLeaking_nonSink {β : Type*} [AddCommMonoid β]
    (f : mdpLeaking.NonSink → β) :
    ∑ s : mdpLeaking.NonSink, f s =
      f mdpLeaking_s1 + (f mdpLeaking_s2 + f mdpLeaking_s3) := by
  rw [univ_mdpLeaking_nonSink]
  exact sum_triple (by decide) (by decide) (by decide) f

/-- Embed a 3-coordinate rational vector into `mdpLeaking.NonSink → ℚ` (ordered `s₁, s₂, s₃`). -/
def mdpLeakingVecRat (v : Fin 3 → ℚ) (s : mdpLeaking.NonSink) : ℚ :=
  v ⟨s.1.1, by
    have h4 : mdpLeaking.target = 4 := rfl
    have h3 : mdpLeaking.fail = 3 := rfl
    have := s.2.1
    have := s.2.2
    omega⟩

private lemma mdpLeakingVecRat_eq_of_eq {u v : Fin 3 → ℚ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    mdpLeakingVecRat u = mdpLeakingVecRat v := by
  ext s
  rcases mdpLeaking_nonSink_eq s with rfl | rfl | rfl
  · convert h0 <;> rfl
  · convert h1 <;> rfl
  · convert h2 <;> rfl

/-- `mdpLeaking` has no end components. -/
theorem mdpLeaking_hasNoEndComponents : HasNoEndComponents mdpLeaking := by
  rw [hasNoEndComponents_iff]
  intro S' Act' hec
  have hns_fn : ∀ {u}, u ∈ S' → u ≠ mdpLeaking.target ∧ u ≠ mdpLeaking.fail :=
    fun hu ↦ hec.subset_nonSink hu
  rw [isEndComponent_iff] at hec
  obtain ⟨_, ⟨s, hs, a, ha⟩, hclosed, hsc⟩ := hec
  have hns := hns_fn hs
  rw [mdpLeaking_target, mdpLeaking_fail] at hns
  fin_cases s
  · have ht_mem : mdpLeaking.target ∈ S' := by
      refine hclosed 0 hs a ha 4 ?_
      rw [mdpLeaking_prob]
      cases a <;> dsimp only [mdpLeakingProb] <;> norm_num
    exact (hns_fn ht_mem).1 rfl
  · have h2_mem : (2 : Fin 5) ∈ S' := by
      refine hclosed 1 hs () ha 2 ?_
      rw [mdpLeaking_prob]
      dsimp only [mdpLeakingProb]
      norm_num
    rcases Relation.ReflTransGen.cases_head (hsc 2 h2_mem 1 hs) with h21 | ⟨y, ⟨_, a₂, ha₂, _⟩, _⟩
    · cases h21
    · have ht_mem : mdpLeaking.target ∈ S' := by
        refine hclosed 2 h2_mem a₂ ha₂ 4 ?_
        rw [mdpLeaking_prob]
        cases a₂
        dsimp only [mdpLeakingProb]
        norm_num
      exact (hns_fn ht_mem).1 rfl
  · have ht_mem : mdpLeaking.target ∈ S' := by
      refine hclosed 2 hs () ha 4 ?_
      rw [mdpLeaking_prob]
      dsimp only [mdpLeakingProb]
      norm_num
    exact (hns_fn ht_mem).1 rfl
  · exact absurd rfl hns.2
  · exact absurd rfl hns.1

private lemma mdpLeaking_s1_act_cases (a : mdpLeakingAct mdpLeaking_s1.1) :
    a = mdpLeaking_alpha ∨ a = mdpLeaking_beta := by
  dsimp only [mdpLeaking_s1, mdpLeakingAct] at a
  cases a
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma mdpLeaking_s2_act_eq (a : mdpLeakingAct mdpLeaking_s2.1) :
    a = mdpLeaking_s2_act := by
  dsimp only [mdpLeaking_s2, mdpLeakingAct] at a
  cases a
  rfl

private lemma mdpLeaking_s3_act_eq (a : mdpLeakingAct mdpLeaking_s3.1) :
    a = mdpLeaking_s3_act := by
  dsimp only [mdpLeaking_s3, mdpLeakingAct] at a
  cases a
  rfl

private lemma actionValRat_mdpLeaking_0_alpha (v : Fin 3 → ℚ) :
    actionValRat mdpLeaking mdpLeaking_s1 mdpLeaking_alpha (mdpLeakingVecRat v) =
      (1 / 3 : ℚ) * v 2 + 1 / 2 := by
  rw [actionValRat_def, sum_mdpLeaking_nonSink, mdpLeaking_prob]
  dsimp only [mdpLeaking_s1, mdpLeaking_s2, mdpLeaking_s3, mdpLeaking_alpha, mdpLeakingProb,
    mdpLeakingVecRat]
  simp only [mdpLeaking_target]
  norm_num

private lemma actionValRat_mdpLeaking_0_beta (v : Fin 3 → ℚ) :
    actionValRat mdpLeaking mdpLeaking_s1 mdpLeaking_beta (mdpLeakingVecRat v) =
      (1 / 2 : ℚ) * v 1 + 5 / 12 := by
  rw [actionValRat_def, sum_mdpLeaking_nonSink, mdpLeaking_prob]
  dsimp only [mdpLeaking_s1, mdpLeaking_s2, mdpLeaking_s3, mdpLeaking_beta, mdpLeakingProb,
    mdpLeakingVecRat]
  simp only [mdpLeaking_target]
  norm_num

private lemma actionValRat_mdpLeaking_1 (v : Fin 3 → ℚ) (a : mdpLeakingAct mdpLeaking_s2.1) :
    actionValRat mdpLeaking mdpLeaking_s2 a (mdpLeakingVecRat v) = v 2 := by
  rw [mdpLeaking_s2_act_eq a, actionValRat_def, sum_mdpLeaking_nonSink, mdpLeaking_prob]
  dsimp only [mdpLeaking_s1, mdpLeaking_s2, mdpLeaking_s3, mdpLeaking_s2_act, mdpLeakingProb,
    mdpLeakingVecRat]
  simp only [mdpLeaking_target]
  norm_num

private lemma actionValRat_mdpLeaking_2 (v : Fin 3 → ℚ) (a : mdpLeakingAct mdpLeaking_s3.1) :
    actionValRat mdpLeaking mdpLeaking_s3 a (mdpLeakingVecRat v) = 1 / 4 := by
  rw [mdpLeaking_s3_act_eq a, actionValRat_def, sum_mdpLeaking_nonSink, mdpLeaking_prob]
  dsimp only [mdpLeaking_s1, mdpLeaking_s2, mdpLeaking_s3, mdpLeaking_s3_act, mdpLeakingProb,
    mdpLeakingVecRat]
  simp only [mdpLeaking_target]
  norm_num

private lemma maxBellmanOp_mdpLeaking_eval (v : Fin 3 → ℚ) :
    maxBellmanOp mdpLeaking (toRealVec (mdpLeakingVecRat v)) =
      toRealVec (mdpLeakingVecRat
        ![max ((1 / 3 : ℚ) * v 2 + 1 / 2) ((1 / 2 : ℚ) * v 1 + 5 / 12),
          v 2,
          1 / 4]) := by
  rw [← bellmanOp_max, bellmanOp_toRealVec]
  congr 1
  ext s
  rcases mdpLeaking_nonSink_eq s with rfl | rfl | rfl
  · rw [bellmanOpRat_max]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rcases mdpLeaking_s1_act_cases a with rfl | rfl
      · rw [actionValRat_mdpLeaking_0_alpha]
        simp [mdpLeakingVecRat, mdpLeaking_s1]
      · rw [actionValRat_mdpLeaking_0_beta]
        simp [mdpLeakingVecRat, mdpLeaking_s1]
    · have hval :
          mdpLeakingVecRat
            ![max ((1 / 3 : ℚ) * v 2 + 1 / 2) ((1 / 2 : ℚ) * v 1 + 5 / 12), v 2, 1 / 4]
            mdpLeaking_s1 =
          max ((1 / 3 : ℚ) * v 2 + 1 / 2) ((1 / 2 : ℚ) * v 1 + 5 / 12) := by
        simp [mdpLeakingVecRat, mdpLeaking_s1]
      rw [hval]
      refine max_le ?_ ?_
      · exact (actionValRat_mdpLeaking_0_alpha v).symm.le.trans
          (Finset.le_sup' (fun a ↦ actionValRat mdpLeaking mdpLeaking_s1 a (mdpLeakingVecRat v))
            (Finset.mem_univ mdpLeaking_alpha))
      · exact (actionValRat_mdpLeaking_0_beta v).symm.le.trans
          (Finset.le_sup' (fun a ↦ actionValRat mdpLeaking mdpLeaking_s1 a (mdpLeakingVecRat v))
            (Finset.mem_univ mdpLeaking_beta))
  · rw [bellmanOpRat_max]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · rw [actionValRat_mdpLeaking_1]
      simp [mdpLeakingVecRat, mdpLeaking_s2]
    · refine le_trans ?_ (Finset.le_sup'
        (fun a ↦ actionValRat mdpLeaking mdpLeaking_s2 a (mdpLeakingVecRat v))
        (Finset.mem_univ mdpLeaking_s2_act))
      rw [actionValRat_mdpLeaking_1]
      simp [mdpLeakingVecRat, mdpLeaking_s2]
  · rw [bellmanOpRat_max]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · rw [actionValRat_mdpLeaking_2]
      simp [mdpLeakingVecRat, mdpLeaking_s3]
    · refine le_trans ?_ (Finset.le_sup'
        (fun a ↦ actionValRat mdpLeaking mdpLeaking_s3 a (mdpLeakingVecRat v))
        (Finset.mem_univ mdpLeaking_s3_act))
      rw [actionValRat_mdpLeaking_2]
      simp [mdpLeakingVecRat, mdpLeaking_s3]

private lemma maxBellmanOp_mdpLeaking_fixed :
    maxBellmanOp mdpLeaking (toRealVec (mdpLeakingVecRat ![7 / 12, 1 / 4, 1 / 4])) =
      toRealVec (mdpLeakingVecRat ![7 / 12, 1 / 4, 1 / 4]) := by
  rw [maxBellmanOp_mdpLeaking_eval]
  congr 1
  refine mdpLeakingVecRat_eq_of_eq ?_ ?_ ?_ <;> norm_num

/-- The unique fixed point of `maxBellmanOp mdpLeaking` is `(7/12, 1/4, 1/4)` (`main.tex:531`). -/
theorem uniqueFixedPoint_mdpLeaking_max :
    uniqueFixedPoint mdpLeaking .max =
      toRealVec (mdpLeakingVecRat ![7 / 12, 1 / 4, 1 / 4]) :=
  (eq_uniqueFixedPoint_of_bellmanOp_eq mdpLeaking mdpLeaking_hasNoEndComponents .max
    ((bellmanOp_max mdpLeaking _).trans maxBellmanOp_mdpLeaking_fixed)).symm

/-- Action `α` (`true`) at `s₁` in `mdpLeaking` is tight (`L_α(μΦ_max) = 7/12`). -/
theorem mdpLeaking_alpha_isTight :
    IsTightAction mdpLeaking (uniqueFixedPoint mdpLeaking .max) mdpLeaking_s1 mdpLeaking_alpha := by
  rw [uniqueFixedPoint_mdpLeaking_max, isTightAction_toRealVec_iff, isTightActionRat_iff,
    actionValRat_mdpLeaking_0_alpha]
  norm_num [mdpLeakingVecRat, mdpLeaking_s1]

/-- Action `β` (`false`) at `s₁` in `mdpLeaking` is leaking (`L_β(μΦ_max) = 13/24 ≠ 7/12`). -/
theorem mdpLeaking_beta_isLeaking :
    IsLeakingAction mdpLeaking (uniqueFixedPoint mdpLeaking .max)
      mdpLeaking_s1 mdpLeaking_beta := by
  rw [isLeakingAction_iff, uniqueFixedPoint_mdpLeaking_max, isTightAction_toRealVec_iff,
    isTightActionRat_iff, actionValRat_mdpLeaking_0_beta]
  norm_num [mdpLeakingVecRat, mdpLeaking_s1]

/-- First iteration from `s₀ = (1, 1/3, 2/3)` in `mdpLeaking` (`main.tex:532`):
`Φ_max(1, 1/3, 2/3) = (13/18, 2/3, 1/4)`. -/
theorem mdpLeaking_step1 :
    maxBellmanOp mdpLeaking (toRealVec (mdpLeakingVecRat ![1, 1 / 3, 2 / 3])) =
      toRealVec (mdpLeakingVecRat ![13 / 18, 2 / 3, 1 / 4]) := by
  rw [maxBellmanOp_mdpLeaking_eval]
  congr 1
  refine mdpLeakingVecRat_eq_of_eq ?_ ?_ ?_ <;> norm_num

/-- At `Φ_max(s₀) = (13/18, 2/3, 1/4)`, tight action `α` gives `7/12 = (μΦ_max)_{s₁}` whereas
leaking action `β` gives `9/12 > (μΦ_max)_{s₁}` (`main.tex:533`). -/
theorem mdpLeaking_step2_leaking_exceeds_fixedPoint :
    let x₁ := maxBellmanOp mdpLeaking (toRealVec (mdpLeakingVecRat ![1, 1 / 3, 2 / 3]))
    actionVal mdpLeaking mdpLeaking_s1 mdpLeaking_alpha x₁ =
        uniqueFixedPoint mdpLeaking .max mdpLeaking_s1 ∧
      uniqueFixedPoint mdpLeaking .max mdpLeaking_s1 <
        actionVal mdpLeaking mdpLeaking_s1 mdpLeaking_beta x₁ := by
  dsimp only
  rw [mdpLeaking_step1, uniqueFixedPoint_mdpLeaking_max, actionVal_toRealVec,
    actionVal_toRealVec, toRealVec_apply, actionValRat_mdpLeaking_0_alpha,
    actionValRat_mdpLeaking_0_beta]
  norm_num [mdpLeakingVecRat, mdpLeaking_s1]

/-- Second iteration from `s₀ = (1, 1/3, 2/3)` in `mdpLeaking` (`main.tex:534`): choosing leaking
action `β` yields `Φ_max^2(1, 1/3, 2/3) = (9/12, 1/4, 1/4)`. -/
theorem mdpLeaking_step2 :
    ((maxBellmanOp mdpLeaking)^[2]) (toRealVec (mdpLeakingVecRat ![1, 1 / 3, 2 / 3])) =
      toRealVec (mdpLeakingVecRat ![9 / 12, 1 / 4, 1 / 4]) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, mdpLeaking_step1,
    maxBellmanOp_mdpLeaking_eval]
  congr 1
  refine mdpLeakingVecRat_eq_of_eq ?_ ?_ ?_ <;> norm_num

/-- Third iteration from `s₀ = (1, 1/3, 2/3)` in `mdpLeaking` (`main.tex:535`):
`Φ_max^3(1, 1/3, 2/3) = μΦ_max`. -/
theorem mdpLeaking_step3 :
    ((maxBellmanOp mdpLeaking)^[3]) (toRealVec (mdpLeakingVecRat ![1, 1 / 3, 2 / 3])) =
      uniqueFixedPoint mdpLeaking .max := by
  rw [Function.iterate_succ_apply', mdpLeaking_step2, uniqueFixedPoint_mdpLeaking_max,
    maxBellmanOp_mdpLeaking_eval]
  congr 1
  refine mdpLeakingVecRat_eq_of_eq ?_ ?_ ?_ <;> norm_num

/-! ### Non-Positionality and Matrix Semigroup Reachability (`Example \ref{ex:3d}`) -/

/-- Action types for the five-state MDP $\mathcal{M}_2$ (`0 = s₁`, `1 = s₂`, `2 = s₃`,
`3 = s_- = fail`, `4 = t = target`), where `Act 0 = Bool` (`true = α₁`, `false = α₂`),
`Act 1 = Unit` (`β`), `Act 2 = Unit` (`γ`), and sink states have empty action sets. -/
@[expose] def mdpNonPosAct : Fin 5 → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => Unit
  | 3 => PEmpty
  | 4 => PEmpty

instance instFintypeMdpNonPosAct : ∀ s : Fin 5, Fintype (mdpNonPosAct s)
  | 0 => inferInstanceAs (Fintype Bool)
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype Unit)
  | 3 => inferInstanceAs (Fintype PEmpty)
  | 4 => inferInstanceAs (Fintype PEmpty)

private def mdpNonPosProb : ∀ s : Fin 5, mdpNonPosAct s → Fin 5 → ℚ
  | 0, true, 0 => 1 / 3
  | 0, true, 1 => 1 / 3
  | 0, true, 2 => 1 / 3
  | 0, true, _ => 0
  | 0, false, 0 => 1 / 2
  | 0, false, 1 => 1 / 4
  | 0, false, 2 => 1 / 4
  | 0, false, _ => 0
  | 1, (), 0 => 1 / 3
  | 1, (), 1 => 1 / 3
  | 1, (), 3 => 1 / 6
  | 1, (), 4 => 1 / 6
  | 1, (), _ => 0
  | 2, (), 0 => 1 / 3
  | 2, (), 2 => 1 / 3
  | 2, (), 3 => 1 / 6
  | 2, (), 4 => 1 / 6
  | 2, (), _ => 0
  | 3, a, _ => PEmpty.elim a
  | 4, a, _ => PEmpty.elim a

/-- The MDP $\mathcal{M}_2$ of `Example \ref{ex:3d}` (`main.tex:491-519`, `main.tex:684-701`). -/
def mdpNonPos : ReachMDP (Fin 5) mdpNonPosAct where
  target := 4
  fail := 3
  target_ne_fail := by decide
  prob := mdpNonPosProb
  prob_nonneg s a s' := by
    fin_cases s <;> cases a <;> fin_cases s' <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mdpNonPosProb] <;>
      norm_num
  prob_sum_one s a := by
    fin_cases s <;> cases a <;> dsimp only <;>
      simp only [Fin.sum_univ_five, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mdpNonPosProb] <;>
      norm_num
  act_target_empty := inferInstanceAs (IsEmpty PEmpty)
  act_fail_empty := inferInstanceAs (IsEmpty PEmpty)
  act_nonempty s h4 h3 := by
    fin_cases s
    · exact inferInstanceAs (Nonempty Bool)
    · exact inferInstanceAs (Nonempty Unit)
    · exact inferInstanceAs (Nonempty Unit)
    · exact absurd rfl h3
    · exact absurd rfl h4

private lemma mdpNonPos_target : mdpNonPos.target = 4 := rfl
private lemma mdpNonPos_fail : mdpNonPos.fail = 3 := rfl
private lemma mdpNonPos_prob : mdpNonPos.prob = mdpNonPosProb := rfl

/-- Non-sink state `s₁` (`0`) of `mdpNonPos`. -/
@[expose] def mdpNonPos_s1 : mdpNonPos.NonSink :=
  ⟨0, by decide, by decide⟩

/-- Non-sink state `s₂` (`1`) of `mdpNonPos`. -/
@[expose] def mdpNonPos_s2 : mdpNonPos.NonSink :=
  ⟨1, by decide, by decide⟩

/-- Non-sink state `s₃` (`2`) of `mdpNonPos`. -/
@[expose] def mdpNonPos_s3 : mdpNonPos.NonSink :=
  ⟨2, by decide, by decide⟩

/-- Action `α₁` (`true`) at state `s₁` of `mdpNonPos`. -/
@[expose] def mdpNonPos_alpha1 : mdpNonPosAct mdpNonPos_s1.1 := (true : Bool)

/-- Action `α₂` (`false`) at state `s₁` of `mdpNonPos`. -/
@[expose] def mdpNonPos_alpha2 : mdpNonPosAct mdpNonPos_s1.1 := (false : Bool)

private def mdpNonPos_s2_act : mdpNonPosAct mdpNonPos_s2.1 := Unit.unit

private def mdpNonPos_s3_act : mdpNonPosAct mdpNonPos_s3.1 := Unit.unit

private lemma univ_mdpNonPos_nonSink :
    (Finset.univ : Finset mdpNonPos.NonSink) =
      {mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3} := by
  ext ⟨s, hs1, hs2⟩
  rw [mdpNonPos_target] at hs1
  rw [mdpNonPos_fail] at hs2
  fin_cases s <;>
    simp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, Finset.mem_univ, true_iff,
      Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hs1 hs2 ⊢ <;>
    first | exact absurd rfl hs1 | exact absurd rfl hs2 | decide

private lemma mdpNonPos_nonSink_eq (s : mdpNonPos.NonSink) :
    s = mdpNonPos_s1 ∨ s = mdpNonPos_s2 ∨ s = mdpNonPos_s3 := by
  have hs : s ∈ ({mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3} : Finset mdpNonPos.NonSink) := by
    rw [← univ_mdpNonPos_nonSink]
    exact Finset.mem_univ s
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hs

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma sum_mdpNonPos_nonSink {β : Type*} [AddCommMonoid β]
    (f : mdpNonPos.NonSink → β) :
    ∑ s : mdpNonPos.NonSink, f s =
      f mdpNonPos_s1 + (f mdpNonPos_s2 + f mdpNonPos_s3) := by
  rw [univ_mdpNonPos_nonSink]
  exact sum_triple (by decide) (by decide) (by decide) f

private def mdpNonPosIdx (s : mdpNonPos.NonSink) : Fin 3 :=
  ⟨s.1.1, by
    have h4 : mdpNonPos.target = 4 := rfl
    have h3 : mdpNonPos.fail = 3 := rfl
    have := s.2.1
    have := s.2.2
    omega⟩

private lemma mdpNonPosIdx_s1 : mdpNonPosIdx mdpNonPos_s1 = 0 := rfl
private lemma mdpNonPosIdx_s2 : mdpNonPosIdx mdpNonPos_s2 = 1 := rfl
private lemma mdpNonPosIdx_s3 : mdpNonPosIdx mdpNonPos_s3 = 2 := rfl

/-- Embed a 3-coordinate rational vector into `mdpNonPos.NonSink → ℚ` (ordered `s₁, s₂, s₃`). -/
def mdpNonPosVecRat (v : Fin 3 → ℚ) (s : mdpNonPos.NonSink) : ℚ :=
  v (mdpNonPosIdx s)

private def mdpNonPosVecReal (v : Fin 3 → ℝ) (s : mdpNonPos.NonSink) : ℝ :=
  v (mdpNonPosIdx s)

private lemma toRealVec_mdpNonPosVecRat (v : Fin 3 → ℚ) :
    toRealVec (mdpNonPosVecRat v) = mdpNonPosVecReal (toRealVec v) := by
  ext s
  simp only [toRealVec_apply, mdpNonPosVecRat, mdpNonPosVecReal]

private lemma mdpNonPosVecRat_eq_of_eq {u v : Fin 3 → ℚ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    mdpNonPosVecRat u = mdpNonPosVecRat v := by
  ext s
  rcases mdpNonPos_nonSink_eq s with rfl | rfl | rfl
  · convert h0 <;> rfl
  · convert h1 <;> rfl
  · convert h2 <;> rfl

/-- `mdpNonPos` has no end components. -/
theorem mdpNonPos_hasNoEndComponents : HasNoEndComponents mdpNonPos := by
  rw [hasNoEndComponents_iff]
  intro S' Act' hec
  have hns_fn : ∀ {u}, u ∈ S' → u ≠ mdpNonPos.target ∧ u ≠ mdpNonPos.fail :=
    fun hu ↦ hec.subset_nonSink hu
  rw [isEndComponent_iff] at hec
  obtain ⟨_, ⟨s, hs, a, ha⟩, hclosed, hsc⟩ := hec
  have hns := hns_fn hs
  rw [mdpNonPos_target, mdpNonPos_fail] at hns
  fin_cases s
  · have h1_mem : (1 : Fin 5) ∈ S' := by
      refine hclosed 0 hs a ha 1 ?_
      rw [mdpNonPos_prob]
      cases a <;> dsimp only [mdpNonPosProb] <;> norm_num
    rcases Relation.ReflTransGen.cases_head (hsc 1 h1_mem 0 hs) with h10 | ⟨y, ⟨_, a₁, ha₁, _⟩, _⟩
    · cases h10
    · have ht_mem : mdpNonPos.target ∈ S' := by
        refine hclosed 1 h1_mem a₁ ha₁ 4 ?_
        rw [mdpNonPos_prob]
        cases a₁
        dsimp only [mdpNonPosProb]
        norm_num
      exact (hns_fn ht_mem).1 rfl
  · have ht_mem : mdpNonPos.target ∈ S' := by
      refine hclosed 1 hs () ha 4 ?_
      rw [mdpNonPos_prob]
      dsimp only [mdpNonPosProb]
      norm_num
    exact (hns_fn ht_mem).1 rfl
  · have ht_mem : mdpNonPos.target ∈ S' := by
      refine hclosed 2 hs () ha 4 ?_
      rw [mdpNonPos_prob]
      dsimp only [mdpNonPosProb]
      norm_num
    exact (hns_fn ht_mem).1 rfl
  · exact absurd rfl hns.2
  · exact absurd rfl hns.1

private lemma mdpNonPos_s1_act_cases (a : mdpNonPosAct mdpNonPos_s1.1) :
    a = mdpNonPos_alpha1 ∨ a = mdpNonPos_alpha2 := by
  dsimp only [mdpNonPos_s1, mdpNonPosAct] at a
  cases a
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma mdpNonPos_s2_act_eq (a : mdpNonPosAct mdpNonPos_s2.1) :
    a = mdpNonPos_s2_act := by
  dsimp only [mdpNonPos_s2, mdpNonPosAct] at a
  cases a
  rfl

private lemma mdpNonPos_s3_act_eq (a : mdpNonPosAct mdpNonPos_s3.1) :
    a = mdpNonPos_s3_act := by
  dsimp only [mdpNonPos_s3, mdpNonPosAct] at a
  cases a
  rfl

private def mdpNonPosIsAlpha1 (a : mdpNonPosAct mdpNonPos_s1.1) : Bool := by
  dsimp only [mdpNonPos_s1, mdpNonPosAct] at a
  exact a

private lemma mdpNonPosIsAlpha1_alpha1 : mdpNonPosIsAlpha1 mdpNonPos_alpha1 = true := rfl
private lemma mdpNonPosIsAlpha1_alpha2 : mdpNonPosIsAlpha1 mdpNonPos_alpha2 = false := rfl

private lemma actionValRat_mdpNonPos_0_alpha1 (v : Fin 3 → ℚ) :
    actionValRat mdpNonPos mdpNonPos_s1 mdpNonPos_alpha1 (mdpNonPosVecRat v) =
      (1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + (1 / 3 : ℚ) * v 2 := by
  rw [actionValRat_def, sum_mdpNonPos_nonSink, mdpNonPos_prob]
  dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_alpha1, mdpNonPosProb,
    mdpNonPosVecRat, mdpNonPosIdx]
  simp only [mdpNonPos_target]
  norm_num
  ring

private lemma actionValRat_mdpNonPos_0_alpha2 (v : Fin 3 → ℚ) :
    actionValRat mdpNonPos mdpNonPos_s1 mdpNonPos_alpha2 (mdpNonPosVecRat v) =
      (1 / 2 : ℚ) * v 0 + (1 / 4 : ℚ) * v 1 + (1 / 4 : ℚ) * v 2 := by
  rw [actionValRat_def, sum_mdpNonPos_nonSink, mdpNonPos_prob]
  dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_alpha2, mdpNonPosProb,
    mdpNonPosVecRat, mdpNonPosIdx]
  simp only [mdpNonPos_target]
  norm_num
  ring

private lemma actionValRat_mdpNonPos_1 (v : Fin 3 → ℚ) (a : mdpNonPosAct mdpNonPos_s2.1) :
    actionValRat mdpNonPos mdpNonPos_s2 a (mdpNonPosVecRat v) =
      (1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 1 / 6 := by
  rw [mdpNonPos_s2_act_eq a, actionValRat_def, sum_mdpNonPos_nonSink, mdpNonPos_prob]
  dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_s2_act, mdpNonPosProb,
    mdpNonPosVecRat, mdpNonPosIdx]
  simp only [mdpNonPos_target]
  norm_num

private lemma actionValRat_mdpNonPos_2 (v : Fin 3 → ℚ) (a : mdpNonPosAct mdpNonPos_s3.1) :
    actionValRat mdpNonPos mdpNonPos_s3 a (mdpNonPosVecRat v) =
      (1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 2 + 1 / 6 := by
  rw [mdpNonPos_s3_act_eq a, actionValRat_def, sum_mdpNonPos_nonSink, mdpNonPos_prob]
  dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_s3_act, mdpNonPosProb,
    mdpNonPosVecRat, mdpNonPosIdx]
  simp only [mdpNonPos_target]
  norm_num

private lemma maxBellmanOp_mdpNonPos_eval (v : Fin 3 → ℚ) :
    maxBellmanOp mdpNonPos (toRealVec (mdpNonPosVecRat v)) =
      toRealVec (mdpNonPosVecRat
        ![max ((1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + (1 / 3 : ℚ) * v 2)
            ((1 / 2 : ℚ) * v 0 + (1 / 4 : ℚ) * v 1 + (1 / 4 : ℚ) * v 2),
          (1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 1 / 6,
          (1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 2 + 1 / 6]) := by
  rw [← bellmanOp_max, bellmanOp_toRealVec]
  congr 1
  ext s
  rcases mdpNonPos_nonSink_eq s with rfl | rfl | rfl
  · rw [bellmanOpRat_max]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rcases mdpNonPos_s1_act_cases a with rfl | rfl
      · rw [actionValRat_mdpNonPos_0_alpha1]
        simp [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s1]
      · rw [actionValRat_mdpNonPos_0_alpha2]
        simp [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s1]
    · have hval :
          mdpNonPosVecRat
            ![max ((1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + (1 / 3 : ℚ) * v 2)
                ((1 / 2 : ℚ) * v 0 + (1 / 4 : ℚ) * v 1 + (1 / 4 : ℚ) * v 2),
              (1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 1 / 6,
              (1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 2 + 1 / 6]
            mdpNonPos_s1 =
          max ((1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + (1 / 3 : ℚ) * v 2)
            ((1 / 2 : ℚ) * v 0 + (1 / 4 : ℚ) * v 1 + (1 / 4 : ℚ) * v 2) := by
        simp [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s1]
      rw [hval]
      refine max_le ?_ ?_
      · exact (actionValRat_mdpNonPos_0_alpha1 v).symm.le.trans
          (Finset.le_sup' (fun a ↦ actionValRat mdpNonPos mdpNonPos_s1 a (mdpNonPosVecRat v))
            (Finset.mem_univ mdpNonPos_alpha1))
      · exact (actionValRat_mdpNonPos_0_alpha2 v).symm.le.trans
          (Finset.le_sup' (fun a ↦ actionValRat mdpNonPos mdpNonPos_s1 a (mdpNonPosVecRat v))
            (Finset.mem_univ mdpNonPos_alpha2))
  · rw [bellmanOpRat_max]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · rw [actionValRat_mdpNonPos_1]
      simp [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s2]
    · refine le_trans ?_ (Finset.le_sup'
        (fun a ↦ actionValRat mdpNonPos mdpNonPos_s2 a (mdpNonPosVecRat v))
        (Finset.mem_univ mdpNonPos_s2_act))
      rw [actionValRat_mdpNonPos_1]
      simp [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s2]
  · rw [bellmanOpRat_max]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · rw [actionValRat_mdpNonPos_2]
      simp [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s3]
    · refine le_trans ?_ (Finset.le_sup'
        (fun a ↦ actionValRat mdpNonPos mdpNonPos_s3 a (mdpNonPosVecRat v))
        (Finset.mem_univ mdpNonPos_s3_act))
      rw [actionValRat_mdpNonPos_2]
      simp [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s3]

private lemma maxBellmanOp_mdpNonPos_fixed :
    maxBellmanOp mdpNonPos (toRealVec (mdpNonPosVecRat ![1 / 2, 1 / 2, 1 / 2])) =
      toRealVec (mdpNonPosVecRat ![1 / 2, 1 / 2, 1 / 2]) := by
  rw [maxBellmanOp_mdpNonPos_eval]
  congr 1
  refine mdpNonPosVecRat_eq_of_eq ?_ ?_ ?_ <;> norm_num

/-- The unique fixed point of `maxBellmanOp mdpNonPos` is `(1/2, 1/2, 1/2)` (`main.tex:689`). -/
theorem uniqueFixedPoint_mdpNonPos_max :
    uniqueFixedPoint mdpNonPos .max =
      toRealVec (mdpNonPosVecRat ![1 / 2, 1 / 2, 1 / 2]) :=
  (eq_uniqueFixedPoint_of_bellmanOp_eq mdpNonPos mdpNonPos_hasNoEndComponents .max
    ((bellmanOp_max mdpNonPos _).trans maxBellmanOp_mdpNonPos_fixed)).symm

/-- Every action in every non-sink state of `mdpNonPos` is tight with respect to `μΦ_max`
(`main.tex:689`). -/
theorem mdpNonPos_all_actions_tight (s : mdpNonPos.NonSink) (a : mdpNonPosAct s.1) :
    IsTightAction mdpNonPos (uniqueFixedPoint mdpNonPos .max) s a := by
  rw [uniqueFixedPoint_mdpNonPos_max, isTightAction_toRealVec_iff, isTightActionRat_iff]
  rcases mdpNonPos_nonSink_eq s with rfl | rfl | rfl
  · rcases mdpNonPos_s1_act_cases a with rfl | rfl
    · rw [actionValRat_mdpNonPos_0_alpha1]
      norm_num [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s1]
    · rw [actionValRat_mdpNonPos_0_alpha2]
      norm_num [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s1]
  · rw [actionValRat_mdpNonPos_1]
    norm_num [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s2]
  · rw [actionValRat_mdpNonPos_2]
    norm_num [mdpNonPosVecRat, mdpNonPosIdx, mdpNonPos_s3]

/-- First iteration from `s = (0, 5/6, 5/6)` in `mdpNonPos` (`main.tex:693`):
`Φ_max(0, 5/6, 5/6) = (5/9, 4/9, 4/9)`. -/
theorem mdpNonPos_step1 :
    maxBellmanOp mdpNonPos (toRealVec (mdpNonPosVecRat ![0, 5 / 6, 5 / 6])) =
      toRealVec (mdpNonPosVecRat ![5 / 9, 4 / 9, 4 / 9]) := by
  rw [maxBellmanOp_mdpNonPos_eval]
  congr 1
  refine mdpNonPosVecRat_eq_of_eq ?_ ?_ ?_ <;> norm_num

/-- Second iteration from `s = (0, 5/6, 5/6)` in `mdpNonPos` (`main.tex:694-696`):
`Φ_max^2(0, 5/6, 5/6) = μΦ_max`. -/
theorem mdpNonPos_step2 :
    ((maxBellmanOp mdpNonPos)^[2]) (toRealVec (mdpNonPosVecRat ![0, 5 / 6, 5 / 6])) =
      uniqueFixedPoint mdpNonPos .max := by
  rw [Function.iterate_succ_apply', Function.iterate_one, mdpNonPos_step1,
    uniqueFixedPoint_mdpNonPos_max, maxBellmanOp_mdpNonPos_eval]
  congr 1
  refine mdpNonPosVecRat_eq_of_eq ?_ ?_ ?_ <;> norm_num

/-- Rational transition matrix `M₁` corresponding to action tuple `(α₁, β, γ)` (`main.tex:799-803`).
-/
def matNonPos1Rat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 3
    | 0, 1 => 1 / 3
    | 0, 2 => 1 / 3
    | 1, 0 => 1 / 3
    | 1, 1 => 1 / 3
    | 1, 2 => 0
    | 2, 0 => 1 / 3
    | 2, 1 => 0
    | 2, 2 => 1 / 3

/-- Rational transition matrix `M₂` corresponding to action tuple `(α₂, β, γ)` (`main.tex:805-809`).
-/
def matNonPos2Rat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 4
    | 0, 2 => 1 / 4
    | 1, 0 => 1 / 3
    | 1, 1 => 1 / 3
    | 1, 2 => 0
    | 2, 0 => 1 / 3
    | 2, 1 => 0
    | 2, 2 => 1 / 3

/-- Real transition matrix `M₁` for the positional scheduler choosing `α₁` at `s₁`. -/
def matNonPos1 : Matrix (Fin 3) (Fin 3) ℝ :=
  matNonPos1Rat.map (Rat.cast : ℚ → ℝ)

/-- Real transition matrix `M₂` for the positional scheduler choosing `α₂` at `s₁`. -/
def matNonPos2 : Matrix (Fin 3) (Fin 3) ℝ :=
  matNonPos2Rat.map (Rat.cast : ℚ → ℝ)

/-- Centered difference vector `ε = s - μΦ_max = (-1/2, 1/3, 1/3)` (`main.tex:811`). -/
def epsNonPosRat : Fin 3 → ℚ :=
  ![-1 / 2, 1 / 3, 1 / 3]

/-- Switching policies reaches `0` in two steps: `M₂ (M₁ ε) = 0` (`main.tex:812`). -/
theorem matNonPos2_mulVec_matNonPos1_mulVec :
    matNonPos2 *ᵥ (matNonPos1 *ᵥ toRealVec epsNonPosRat) = 0 := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1, matNonPos2,
      matNonPos1Rat, matNonPos2Rat, epsNonPosRat, Matrix.map_apply, Matrix.of_apply,
      toRealVec_apply] <;>
    norm_num

private lemma matNonPos1_pow_succ_mulVec_neg (k : ℕ) :
    ∀ i : Fin 3, (matNonPos1 ^ (k + 3) *ᵥ toRealVec epsNonPosRat) i < 0 := by
  induction k with
  | zero =>
    have h3 : (matNonPos1 ^ 3) = matNonPos1 * (matNonPos1 * matNonPos1) := by
      rw [pow_succ', pow_succ', pow_one]
    intro i
    rw [h3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1, matNonPos1Rat,
        epsNonPosRat, Matrix.map_apply, Matrix.of_apply, toRealVec_apply] <;>
      norm_num
  | succ k ih =>
    have hsplit : k + 1 + 3 = (k + 3) + 1 := by omega
    rw [hsplit, pow_succ', ← Matrix.mulVec_mulVec]
    set v := matNonPos1 ^ (k + 3) *ᵥ toRealVec epsNonPosRat
    have h0 : v 0 < 0 := ih 0
    have h1 : v 1 < 0 := ih 1
    have h2 : v 2 < 0 := ih 2
    intro i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1, matNonPos1Rat,
        Matrix.map_apply, Matrix.of_apply] <;>
      norm_num <;>
      linarith

/-- Positional policy `M₁` never reaches `0`: `M₁ ^ n *ᵥ ε ≠ 0` for all `n : ℕ`
(`main.tex:698-700`, `main.tex:815`). -/
theorem matNonPos1_pow_mulVec_ne_zero (n : ℕ) :
    matNonPos1 ^ n *ᵥ toRealVec epsNonPosRat ≠ 0 := by
  rcases n with _ | _ | _ | k
  · intro h
    have h0 := congrFun h 0
    simp only [pow_zero, Matrix.one_mulVec, toRealVec_apply, epsNonPosRat, Pi.zero_apply,
      Matrix.cons_val_zero] at h0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    rw [pow_one] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1, matNonPos1Rat,
      epsNonPosRat, Matrix.map_apply, Matrix.of_apply, toRealVec_apply, Pi.zero_apply] at h0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    have h2 : (matNonPos1 ^ 2) = matNonPos1 * matNonPos1 := sq matNonPos1
    rw [h2, ← Matrix.mulVec_mulVec] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1, matNonPos1Rat,
      epsNonPosRat, Matrix.map_apply, Matrix.of_apply, toRealVec_apply, Pi.zero_apply] at h0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    simp only [Pi.zero_apply] at h0
    exact ne_of_lt (matNonPos1_pow_succ_mulVec_neg k 0) h0

private lemma matNonPos2_pow_succ_mulVec_formula (k : ℕ) :
    matNonPos2 ^ (k + 1) *ᵥ toRealVec epsNonPosRat =
      ((-1 / 6 : ℝ) * (5 / 6 : ℝ) ^ k) • toRealVec (![1 / 2, 1 / 3, 1 / 3] : Fin 3 → ℚ) := by
  induction k with
  | zero =>
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [zero_add, pow_one, pow_zero, mul_one, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos2, matNonPos2Rat, epsNonPosRat,
        Matrix.map_apply, Matrix.of_apply, toRealVec_apply] <;>
      norm_num
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        matNonPos2, matNonPos2Rat, Matrix.map_apply, toRealVec_apply, Matrix.of_apply] <;>
      norm_num <;>
      ring

/-- Positional policy `M₂` never reaches `0`: `M₂ ^ n *ᵥ ε ≠ 0` for all `n : ℕ`
(`main.tex:698-700`, `main.tex:815`). -/
theorem matNonPos2_pow_mulVec_ne_zero (n : ℕ) :
    matNonPos2 ^ n *ᵥ toRealVec epsNonPosRat ≠ 0 := by
  cases n with
  | zero =>
    intro h
    have h0 := congrFun h 0
    simp only [pow_zero, Matrix.one_mulVec, toRealVec_apply, epsNonPosRat, Pi.zero_apply,
      Matrix.cons_val_zero] at h0
    norm_num at h0
  | succ k =>
    intro h
    have h0 := congrFun h 0
    rw [matNonPos2_pow_succ_mulVec_formula] at h0
    simp only [Pi.smul_apply, smul_eq_mul, toRealVec_apply, Matrix.cons_val_zero,
      Pi.zero_apply, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h0
    have hne : ((-1 / 6 : ℝ) * (5 / 6 : ℝ) ^ k) * (1 / 2 : ℝ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num))) (by norm_num)
    exact hne h0

private lemma actionVal_mdpNonPos_shift (π : PositionalScheduler mdpNonPos) (v : Fin 3 → ℝ)
    (s : mdpNonPos.NonSink) :
    actionVal mdpNonPos s (π s) (mdpNonPosVecReal (fun i ↦ v i + 1 / 2)) =
      ((if mdpNonPosIsAlpha1 (π mdpNonPos_s1) then matNonPos1 else matNonPos2) *ᵥ v)
        (mdpNonPosIdx s) + 1 / 2 := by
  rcases mdpNonPos_nonSink_eq s with rfl | rfl | rfl
  · rcases mdpNonPos_s1_act_cases (π mdpNonPos_s1) with hpi | hpi
    · rw [hpi, mdpNonPosIsAlpha1_alpha1, actionVal_def, sum_mdpNonPos_nonSink, mdpNonPos_prob]
      simp only [↓reduceIte]
      dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_alpha1, mdpNonPosProb,
        mdpNonPosVecReal, mdpNonPosIdx]
      simp only [mdpNonPos_target, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1,
        matNonPos1Rat, Matrix.map_apply, Matrix.of_apply]
      norm_num
      ring
    · rw [hpi, mdpNonPosIsAlpha1_alpha2, actionVal_def, sum_mdpNonPos_nonSink, mdpNonPos_prob]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_alpha2, mdpNonPosProb,
        mdpNonPosVecReal, mdpNonPosIdx]
      simp only [mdpNonPos_target, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos2,
        matNonPos2Rat, Matrix.map_apply, Matrix.of_apply]
      norm_num
      ring
  · rw [mdpNonPos_s2_act_eq (π mdpNonPos_s2), actionVal_def, sum_mdpNonPos_nonSink, mdpNonPos_prob]
    rcases mdpNonPos_s1_act_cases (π mdpNonPos_s1) with hpi | hpi
    · rw [hpi, mdpNonPosIsAlpha1_alpha1]
      simp only [↓reduceIte]
      dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_s2_act, mdpNonPosProb,
        mdpNonPosVecReal, mdpNonPosIdx]
      simp only [mdpNonPos_target, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1,
        matNonPos1Rat, Matrix.map_apply, Matrix.of_apply]
      norm_num
      ring
    · rw [hpi, mdpNonPosIsAlpha1_alpha2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_s2_act, mdpNonPosProb,
        mdpNonPosVecReal, mdpNonPosIdx]
      simp only [mdpNonPos_target, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos2,
        matNonPos2Rat, Matrix.map_apply, Matrix.of_apply]
      norm_num
      ring
  · rw [mdpNonPos_s3_act_eq (π mdpNonPos_s3), actionVal_def, sum_mdpNonPos_nonSink, mdpNonPos_prob]
    rcases mdpNonPos_s1_act_cases (π mdpNonPos_s1) with hpi | hpi
    · rw [hpi, mdpNonPosIsAlpha1_alpha1]
      simp only [↓reduceIte]
      dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_s3_act, mdpNonPosProb,
        mdpNonPosVecReal, mdpNonPosIdx]
      simp only [mdpNonPos_target, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1,
        matNonPos1Rat, Matrix.map_apply, Matrix.of_apply]
      norm_num
      ring
    · rw [hpi, mdpNonPosIsAlpha1_alpha2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [mdpNonPos_s1, mdpNonPos_s2, mdpNonPos_s3, mdpNonPos_s3_act, mdpNonPosProb,
        mdpNonPosVecReal, mdpNonPosIdx]
      simp only [mdpNonPos_target, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos2,
        matNonPos2Rat, Matrix.map_apply, Matrix.of_apply]
      norm_num
      ring

/-- Directly on `mdpNonPos`, neither of the two positional schedulers reaches `μΦ_max` from
`s = (0, 5/6, 5/6)` in finitely many steps (`main.tex:698-700`). -/
theorem mdpNonPos_positional_never_reaches (π : PositionalScheduler mdpNonPos) (n : ℕ) :
    ((fun x s ↦ actionVal mdpNonPos s (π s) x)^[n])
        (toRealVec (mdpNonPosVecRat ![0, 5 / 6, 5 / 6])) ≠
      uniqueFixedPoint mdpNonPos .max := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    if mdpNonPosIsAlpha1 (π mdpNonPos_s1) then matNonPos1 else matNonPos2
  have hinit :
      toRealVec (mdpNonPosVecRat ![0, 5 / 6, 5 / 6]) =
        mdpNonPosVecReal (fun i ↦ toRealVec epsNonPosRat i + 1 / 2) := by
    ext s
    rcases mdpNonPos_nonSink_eq s with rfl | rfl | rfl <;>
      simp [mdpNonPosVecRat, mdpNonPosVecReal, mdpNonPosIdx, mdpNonPos_s1, mdpNonPos_s2,
        mdpNonPos_s3, epsNonPosRat] <;>
      norm_num
  have htraj : ∀ k : ℕ,
      ((fun x s ↦ actionVal mdpNonPos s (π s) x)^[k])
          (mdpNonPosVecReal (fun i ↦ toRealVec epsNonPosRat i + 1 / 2)) =
        mdpNonPosVecReal (fun i ↦ (A ^ k *ᵥ toRealVec epsNonPosRat) i + 1 / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', ← Matrix.mulVec_mulVec]
      ext s
      exact actionVal_mdpNonPos_shift π _ s
  rw [hinit, htraj n, uniqueFixedPoint_mdpNonPos_max]
  intro h
  have hzero : A ^ n *ᵥ toRealVec epsNonPosRat = 0 := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · have hi := congrFun h mdpNonPos_s1
      simp only [mdpNonPosVecReal, mdpNonPosVecRat, mdpNonPosIdx_s1, toRealVec_apply] at hi
      norm_num at hi
      exact hi
    · have hi := congrFun h mdpNonPos_s2
      simp only [mdpNonPosVecReal, mdpNonPosVecRat, mdpNonPosIdx_s2, toRealVec_apply] at hi
      norm_num at hi
      exact hi
    · have hi := congrFun h mdpNonPos_s3
      simp only [mdpNonPosVecReal, mdpNonPosVecRat, mdpNonPosIdx_s3, toRealVec_apply] at hi
      norm_num at hi
      exact hi
  dsimp only [A] at hzero
  split_ifs at hzero
  · exact matNonPos1_pow_mulVec_ne_zero n hzero
  · exact matNonPos2_pow_mulVec_ne_zero n hzero

/-- `ker M₁ = ker (M₁ ^ 2)` (both trivial `⊥`) (`main.tex:888-891`). -/
theorem ker_matNonPos1_eq_sq :
    LinearMap.ker (Matrix.mulVecLin matNonPos1Rat) =
      LinearMap.ker (Matrix.mulVecLin (matNonPos1Rat ^ 2)) := by
  have hker1 : ∀ v : Fin 3 → ℚ, matNonPos1Rat *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h0 : (matNonPos1Rat *ᵥ v) 0 = 0 := congrFun hv 0
    have h1 : (matNonPos1Rat *ᵥ v) 1 = 0 := congrFun hv 1
    have h2 : (matNonPos1Rat *ᵥ v) 2 = 0 := congrFun hv 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1Rat,
      Matrix.of_apply] at h0 h1 h2
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, sq, ← Matrix.mulVec_mulVec]
  exact ⟨fun hv ↦ by rw [hv, Matrix.mulVec_zero], fun hv ↦ hker1 (matNonPos1Rat *ᵥ v) hv⟩

/-- However, `ker (M₂ * M₁) ≠ ker (M₂ * M₁ ^ 2)` (`main.tex:891`), since `epsNonPosRat` lies in
`ker (M₂ * M₁)` but not in `ker (M₂ * M₁ ^ 2)`. -/
theorem ker_matNonPos2_mul_matNonPos1_ne :
    LinearMap.ker (Matrix.mulVecLin (matNonPos2Rat * matNonPos1Rat)) ≠
      LinearMap.ker (Matrix.mulVecLin (matNonPos2Rat * matNonPos1Rat ^ 2)) := by
  intro heq
  have hmem1 : epsNonPosRat ∈ LinearMap.ker (Matrix.mulVecLin (matNonPos2Rat * matNonPos1Rat)) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1Rat,
        matNonPos2Rat, epsNonPosRat, Pi.zero_apply, Matrix.of_apply] <;>
      norm_num
  rw [heq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem1
  have h0 := congrFun hmem1 0
  rw [sq, ← Matrix.mul_assoc] at h0
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, matNonPos1Rat,
    matNonPos2Rat, epsNonPosRat, Pi.zero_apply, Matrix.of_apply] at h0
  norm_num at h0

/-! ### Two-Dimensional Quadrant-Crossing Trajectory (`Example \ref{ex:2d}`) -/

/-- The two-dimensional substochastic product family $\mathcal{M}_3$ of `Example \ref{ex:2d}`
(`2d-case.tex:251-264`), with first-state rows `{(1/2, 1/3), (1/2, 1/5)}` and second-state row
`{(1/2, 1/5)}`. -/
def famEx2d : ProductFamily (Fin 2) where
  rows i := match i with
    | 0 => {![1 / 2, 1 / 3], ![1 / 2, 1 / 5]}
    | 1 => {![1 / 2, 1 / 5]}
  rows_nonempty i := by
    fin_cases i
    · exact ⟨![1 / 2, 1 / 3], by simp⟩
    · exact ⟨![1 / 2, 1 / 5], by simp⟩
  rows_substoch i r hr := by
    fin_cases i
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · refine ⟨fun j ↦ by fin_cases j <;> dsimp only <;> norm_num,
          by norm_num [Fin.sum_univ_two]⟩
      · refine ⟨fun j ↦ by fin_cases j <;> dsimp only <;> norm_num,
          by norm_num [Fin.sum_univ_two]⟩
    · simp only [Finset.mem_singleton] at hr
      subst hr
      refine ⟨fun j ↦ by fin_cases j <;> dsimp only <;> norm_num,
        by norm_num [Fin.sum_univ_two]⟩

/-- First-state action rows of `famEx2d`. -/
@[simp, grind =]
lemma famEx2d_rows_zero :
    famEx2d.rows 0 = {![1 / 2, 1 / 3], ![1 / 2, 1 / 5]} := by rfl

/-- Second-state action row of `famEx2d`. -/
@[simp, grind =]
lemma famEx2d_rows_one :
    famEx2d.rows 1 = {![1 / 2, 1 / 5]} := by rfl

/-- Initial vector `ε = (-31/315, 1/6)` in `Example \ref{ex:2d}` (`2d-case.tex:259`). -/
def epsEx2dRat : Fin 2 → ℚ :=
  ![-31 / 315, 1 / 6]

/-- `ε = (-31/315, 1/6)` lies in the second quadrant `Q₂ = {v | v 0 ≤ 0 ∧ 0 ≤ v 1}`
(`2d-case.tex:259`). -/
theorem epsEx2d_quadrant_Q2 :
    (toRealVec epsEx2dRat) 0 ≤ 0 ∧ 0 ≤ (toRealVec epsEx2dRat) 1 := by
  refine ⟨?_, ?_⟩ <;> simp only [toRealVec_apply, epsEx2dRat] <;> norm_num

/-- `ε = (-31/315, 1/6)` is incomparable with `0` (`2d-case.tex:253`). -/
theorem epsEx2d_incomparable_zero : VecIncomparable 0 (toRealVec epsEx2dRat) := by
  rw [vecIncomparable_iff, vecComparable_iff]
  rintro (hle | hge)
  · have h0 := hle 0
    simp only [Pi.zero_apply, toRealVec_apply, epsEx2dRat, Matrix.cons_val_zero] at h0
    norm_num at h0
  · have h1 := hge 1
    simp only [Pi.zero_apply, toRealVec_apply, epsEx2dRat, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    norm_num at h1

/-- Action sign separation `β₁(ε) = α₂(ε) < 0 < α₁(ε)` at `ε = (-31/315, 1/6)`
(`2d-case.tex:261`), which witnesses `measuredangle α₂ < measuredangle α₁`. -/
theorem ex2d_action_signs_at_eps :
    evalRow2 (1 / 2, 1 / 5) (toRealVec epsEx2dRat) < 0 ∧
      0 < evalRow2 (1 / 2, 1 / 3) (toRealVec epsEx2dRat) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [evalRow2_apply, toRealVec_apply, epsEx2dRat] <;>
    norm_num

/-- First step of `pfrMax famEx2d` on `ε = (-31/315, 1/6)` yields `(2/315, -1/63)`
(`2d-case.tex:262`). -/
theorem pfrMax_famEx2d_step1 :
    pfrMax famEx2d (toRealVec epsEx2dRat) = toRealVec ![2 / 315, -1 / 63] := by
  ext i
  fin_cases i
  · simp only [pfrMax_apply, famEx2d]
    rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton]
    simp only [Fin.sum_univ_two, toRealVec_apply, epsEx2dRat]
    norm_num
  · simp only [pfrMax_apply, famEx2d]
    rw [Finset.sup'_singleton]
    simp only [Fin.sum_univ_two, toRealVec_apply, epsEx2dRat]
    norm_num

/-- `F_max(ε) = (2/315, -1/63)` lies in the fourth quadrant `Q₄ = {v | 0 ≤ v 0 ∧ v 1 ≤ 0}`
(`2d-case.tex:262`). -/
theorem pfrMax_famEx2d_step1_quadrant_Q4 :
    0 ≤ pfrMax famEx2d (toRealVec epsEx2dRat) 0 ∧
      pfrMax famEx2d (toRealVec epsEx2dRat) 1 ≤ 0 := by
  rw [pfrMax_famEx2d_step1]
  refine ⟨?_, ?_⟩ <;> simp only [toRealVec_apply] <;> norm_num

/-- `F_max(ε) = (2/315, -1/63)` is incomparable with `0` (`2d-case.tex:253`). -/
theorem pfrMax_famEx2d_step1_incomparable_zero :
    VecIncomparable 0 (pfrMax famEx2d (toRealVec epsEx2dRat)) := by
  rw [pfrMax_famEx2d_step1, vecIncomparable_iff, vecComparable_iff]
  rintro (hle | hge)
  · have h1 := hle 1
    simp only [Pi.zero_apply, toRealVec_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    norm_num at h1
  · have h0 := hge 0
    simp only [Pi.zero_apply, toRealVec_apply, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- At `F_max(ε) = (2/315, -1/63)`, `α₁(F_max(ε)) < α₂(F_max(ε))` and `β₁(F_max(ε)) = 0`
(`2d-case.tex:263`). -/
theorem ex2d_action_order_at_step1 :
    evalRow2 (1 / 2, 1 / 3) (pfrMax famEx2d (toRealVec epsEx2dRat)) <
        evalRow2 (1 / 2, 1 / 5) (pfrMax famEx2d (toRealVec epsEx2dRat)) ∧
      evalRow2 (1 / 2, 1 / 5) (pfrMax famEx2d (toRealVec epsEx2dRat)) = 0 := by
  rw [pfrMax_famEx2d_step1]
  refine ⟨?_, ?_⟩ <;>
    simp only [evalRow2_apply, toRealVec_apply] <;>
    norm_num

/-- Second step of `pfrMax famEx2d` on `ε = (-31/315, 1/6)` reaches `0` (`2d-case.tex:263`). -/
theorem pfrMax_famEx2d_step2 :
    ((pfrMax famEx2d)^[2]) (toRealVec epsEx2dRat) = 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, pfrMax_famEx2d_step1]
  ext i
  fin_cases i
  · simp only [pfrMax_apply, famEx2d]
    rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton]
    simp only [Fin.sum_univ_two, toRealVec_apply, Pi.zero_apply]
    norm_num
  · simp only [pfrMax_apply, famEx2d]
    rw [Finset.sup'_singleton]
    simp only [Fin.sum_univ_two, toRealVec_apply, Pi.zero_apply]
    norm_num

end Papers.arxiv_2502_19923
