module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yu Lin, "Graded Courrent PDL",
   arXiv:2501.09285, https://arxiv.org/abs/2501.09285. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09285.MVChain
public import Papers.arxiv_2501_09285.ProofSystems
public import Papers.arxiv_2501_09285.Semantics
public import Papers.arxiv_2501_09285.Syntax

import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.FinCases

/-!
# Counterexamples, Canonical Model, Filtration, and Refutation of Lemma 3 & Theorem 3

This module formalizes Sections 5 and 6 (`main.tex:260-324`) of *On Graded Concurrent PDL*
(`arXiv:2501.09285`):
* Concrete finite `𝐋_n`-model counterexamples refuting the ten unsound axioms of `𝐃𝐋_n`:
  `(D4)`, `(D5)`, and literal `(D7)` for every `n ≥ 2`; and `(D9)`, `(D11)`, `(D13)`, `(D14)`,
  `(D15)`, `(D16)`, and `(D17)` for every `n ≥ 3`.
* Unconditional refutation of **Theorem 3** (Soundness and Completeness of `𝐃𝐋_n`,
  `main.tex:319-324`) for every `n ≥ 2` across all variants (`DLDerivable`,
  `DLDerivableWithMono`, `DLDerivableSplit`, and `DLDerivableSplitRepairedD7`).
* The canonical model `CanonicalState` / `canonicalRelOn` (`main.tex:262-263`), proof that the
  canonical state space `S^n` is empty for every `n ≥ 2` (`canonicalState_empty`) and remains
  empty for every `n ≥ 3` even after repairing `(D7)` (`canonicalStateRepairedD7_empty`),
  and refutation of **Lemma 3** (`main.tex:298-303`).
* Generic filtration construction (`equivMod`, `QuotState`, `filtrationRel`, `filtrationVal`,
  `main.tex:280-286`) with well-definedness on quotient classes and finiteness of `QuotState`
  for every finite `Γ` (`quotState_finite`).
* Direct counterexamples to Lemma 2(2) (`main.tex:294`) and Lemma 4(3) (`main.tex:309`) on
  nonempty sound Kripke valuation spaces.
* An unconditional non-degenerate joint-hypothesis witness (`standing_hypotheses_nonvacuous`)
  on `n = 3` and a non-Boolean 2-state model.
-/

namespace Papers.arxiv_2501_09285

universe u v w

public section

section AxiomCounterexamples

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}

private theorem iInf_singleton_eq {S : Type w} (s : S) (f : S → LukChain n) :
    (⨅ t : ({s} : Set S), f t.1) = f s := by
  apply le_antisymm
  · exact iInf_le (fun t : ({s} : Set S) ↦ f t.1) ⟨s, rfl⟩
  · exact le_iInf fun t ↦ by rw [Set.mem_singleton_iff.mp t.2]

private theorem odot_one_one_eq_bot (hn : 3 ≤ n) :
    (⟨⟨1, by omega⟩⟩ : LukChain n).odot ⟨⟨1, by omega⟩⟩ = ⊥ := by
  rw [LukChain.eq_iff_val, LukChain.val_odot, LukChain.val_bot]
  change 1 + 1 - (n - 1) = 0
  omega

private theorem one_ne_bot (hn : 2 ≤ n) :
    (⟨⟨1, by omega⟩⟩ : LukChain n) ≠ ⊥ := by
  intro h
  have hv := congrArg (fun x : LukChain n ↦ x.toFin.val) h
  rw [LukChain.val_bot] at hv
  exact Nat.one_ne_zero hv

/-- **Axiom `(D4)` is unsound for every `n ≥ 2`** (`main.tex:242`): on a 2-state model with a
concurrent transition `false ↦ {false, true}` where `p` holds at `false` and fails at `true`,
`[a](p → 0̄)` evaluates to `⊥` while `⟨a⟩p → 0̄` evaluates to `⊤`. -/
theorem axiom_d4_not_valid (hn : 2 ≤ n) (a : ProgVar) (p : PropVar) :
    ¬ Valid.{0} n
      ((Formula.box (.atomic a) ((Formula.var p).imp (.const ⊥))).iff
        ((Formula.dia (.atomic a) (.var p)).imp (.const ⊥))) ∧
    ¬ Valid.{0} n
      (((Formula.dia (.atomic a) (.var p)).imp (.const ⊥)).imp
        (.box (.atomic a) ((Formula.var p).imp (.const ⊥)))) := by
  classical
  let M : Model n ProgVar PropVar Bool :=
    { nonempty := ⟨false⟩
      rel := fun _ _ T ↦ if T = Set.univ then ⊤ else ⊥
      val := fun _ b ↦ if b then ⊥ else ⊤ }
  have hbox : evalFormula M (.box (.atomic a) ((Formula.var p).imp (.const ⊥))) false = ⊥ := by
    rw [evalFormula_box]
    apply le_antisymm _ bot_le
    refine le_trans (iInf_le _ Set.univ) ?_
    rw [evalProg_atomic]
    have hrel : M.rel a false Set.univ = ⊤ := by simp [M]
    rw [hrel, LukChain.top_imp]
    refine le_trans (iInf_le _ ⟨false, trivial⟩) ?_
    simp [M]
  have hdia : evalFormula M (.dia (.atomic a) (.var p)) false = ⊥ := by
    rw [evalFormula_dia]
    apply le_antisymm _ bot_le
    refine iSup_le fun T ↦ ?_
    rw [evalProg_atomic]
    by_cases hT : T = Set.univ
    · subst hT
      have hrel : M.rel a false Set.univ = ⊤ := by simp [M]
      rw [hrel, LukChain.top_odot]
      refine le_trans (iInf_le _ ⟨true, trivial⟩) ?_
      simp [M]
    · have hrel : M.rel a false T = ⊥ := by dsimp only [M]; simp only [hT, ↓reduceIte]
      rw [hrel, LukChain.bot_odot]
  constructor
  · intro hvalid
    have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) Bool M) false
    rw [evalFormula_iff, LukChain.bimp_eq_top_iff, hbox, evalFormula_imp, hdia,
      evalFormula_const, LukChain.bot_imp] at h
    exact LukChain.bot_ne_top hn h
  · intro hvalid
    have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) Bool M) false
    rw [evalFormula_imp, evalFormula_imp, hdia, evalFormula_const, LukChain.bot_imp,
      hbox, LukChain.top_imp] at h
    exact LukChain.bot_ne_top hn h

/-- **Axiom `(D5)` is unsound for every `n ≥ 2`** (`main.tex:243`): on a 2-state model where `a`
transitions concurrently to `{false, true}` and `p` holds at `false` but fails at `true`,
`[a ; p?]0̄` evaluates to `⊤` while `[a][p?]0̄` evaluates to `⊥`. -/
theorem axiom_d5_not_valid (hn : 2 ≤ n) (a : ProgVar) (p : PropVar) :
    ¬ Valid.{0} n
      ((Formula.box (.seq (.atomic a) (.test (.var p))) (.const ⊥)).iff
        (.box (.atomic a) (.box (.test (.var p)) (.const ⊥)))) := by
  classical
  let M : Model n ProgVar PropVar Bool :=
    { nonempty := ⟨false⟩
      rel := fun _ _ T ↦ if T = Set.univ then ⊤ else ⊥
      val := fun _ b ↦ if b then ⊥ else ⊤ }
  have hcomp_bot : ∀ T : Set Bool,
      evalProg M (.seq (.atomic a) (.test (.var p))) false T = ⊥ := by
    intro T
    rw [evalProg_seq, relComp_apply]
    apply le_antisymm _ bot_le
    refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun _ ↦ ?_
    by_cases hU : U = Set.univ
    · subst hU
      have htrue : evalProg M (.test (.var p)) true (F ⟨true, trivial⟩) = ⊥ := by
        by_cases hF : F ⟨true, trivial⟩ = {true}
        · rw [hF, evalProg_test_singleton]; simp [M]
        · exact evalProg_test_of_ne M (.var p) hF
      have htp : LukChain.tProd (fun u : (Set.univ : Set Bool) ↦
          evalProg M (.test (.var p)) u.1 (F u)) = ⊥ := by
        apply le_antisymm _ bot_le
        calc LukChain.tProd (fun u : (Set.univ : Set Bool) ↦
              evalProg M (.test (.var p)) u.1 (F u))
            ≤ evalProg M (.test (.var p)) true (F ⟨true, trivial⟩) :=
              LukChain.tProd_le_apply _ (⟨true, trivial⟩ : (Set.univ : Set Bool))
          _ = ⊥ := htrue
      rw [htp, LukChain.odot_bot]
    · have hrel : evalProg M (.atomic a) false U = ⊥ := by
        rw [evalProg_atomic]; dsimp only [M]; simp only [hU, ↓reduceIte]
      rw [hrel, LukChain.bot_odot]
  have hlhs : evalFormula M (.box (.seq (.atomic a) (.test (.var p))) (.const ⊥)) false = ⊤ := by
    rw [evalFormula_box]
    refine eq_top_iff.mpr (le_iInf fun T ↦ ?_)
    rw [hcomp_bot T, LukChain.bot_imp]
  have hrhs : evalFormula M (.box (.atomic a) (.box (.test (.var p)) (.const ⊥))) false = ⊥ := by
    rw [evalFormula_box]
    apply le_antisymm _ bot_le
    refine le_trans (iInf_le _ Set.univ) ?_
    have hrel : evalProg M (.atomic a) false Set.univ = ⊤ := by simp [M]
    rw [hrel, LukChain.top_imp]
    refine le_trans (iInf_le _ ⟨false, trivial⟩) ?_
    rw [evalFormula_box]
    refine le_trans (iInf_le _ {false}) ?_
    rw [evalProg_test_singleton, iInf_singleton_eq]
    simp [M]
  intro hvalid
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) Bool M) false
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, hlhs, hrhs] at h
  exact LukChain.bot_ne_top hn h.symm

/-- **Literal Axiom `(D7)` is unsound for every `n ≥ 2`** (`main.tex:245`): taking
`π₀ = 0̄?`, `π₁ = 1̄?`, and `φ = 0̄` on a 1-state model makes `[0̄? ∩ 1̄?]0̄ = ⊤` while the literal
RHS `(⟨0̄?⟩1̄ → [1̄?]0̄) ∧ (⟨1̄?⟩1̄ → [1̄?]0̄)` equals `⊥`. -/
theorem axiom_d7_not_valid (hn : 2 ≤ n) :
    ¬ Valid.{0} n (ProgVar := ProgVar) (PropVar := PropVar)
      ((Formula.box (.inter (.test (.const ⊥)) (.test (.const ⊤))) (.const ⊥)).iff
        (((Formula.dia (.test (.const ⊥)) (.const ⊤)).imp (.box (.test (.const ⊤)) (.const ⊥))).and
          ((Formula.dia (.test (.const ⊤)) (.const ⊤)).imp
            (.box (.test (.const ⊤)) (.const ⊥))))) := by
  let M : Model n ProgVar PropVar Unit :=
    { nonempty := ⟨()⟩
      rel := fun _ _ _ ↦ ⊥
      val := fun _ _ ↦ ⊥ }
  have hlhs : evalFormula M
      (.box (.inter (.test (.const ⊥)) (.test (.const ⊤))) (.const ⊥)) () = ⊤ := by
    rw [evalFormula_box]
    refine eq_top_iff.mpr (le_iInf fun X ↦ ?_)
    have hpar : evalProg M (.inter (.test (.const ⊥)) (.test (.const ⊤))) () X = ⊥ := by
      rw [evalProg_inter, relPar_apply]
      apply le_antisymm _ bot_le
      refine iSup_le fun T ↦ iSup_le fun W ↦ iSup_le fun _ ↦ ?_
      have h0 : evalProg M (.test (.const ⊥)) () T = ⊥ := by
        by_cases hT : T = {()}
        · rw [hT, evalProg_test_singleton, evalFormula_const]
        · exact evalProg_test_of_ne M (.const ⊥) hT
      rw [h0, LukChain.bot_odot]
    rw [hpar, LukChain.bot_imp]
  have hdia1 : evalFormula M (.dia (.test (.const ⊤)) (.const ⊤)) () = ⊤ := by
    rw [evalFormula_dia]
    refine eq_top_iff.mpr (le_trans ?_ (le_iSup _ {()}))
    rw [evalProg_test_singleton, evalFormula_const, iInf_singleton_eq, evalFormula_const,
      LukChain.odot_top]
  have hbox1 : evalFormula M (.box (.test (.const ⊤)) (.const ⊥)) () = ⊥ := by
    rw [evalFormula_box]
    apply le_antisymm _ bot_le
    refine le_trans (iInf_le _ {()}) ?_
    rw [evalProg_test_singleton, evalFormula_const, iInf_singleton_eq, evalFormula_const,
      LukChain.top_imp]
  intro hvalid
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) Unit M) ()
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, hlhs, evalFormula_and, evalFormula_imp,
    evalFormula_imp, hdia1, hbox1, LukChain.top_imp, inf_bot_eq] at h
  exact LukChain.bot_ne_top hn h.symm

/-- **Axiom `(D9)` (Segerberg box induction) is unsound for every `n ≥ 3`** (`main.tex:247`):
along a 3-state chain `0 → 1 → 2` with `V(p) = (1, 1/(n-1), 0)`, `[a*](p → [a]p)` evaluates to
`1/(n-1) > 0` at `0`, while `p → [a*]p` evaluates to `0` at `0`. -/
theorem axiom_d9_not_valid (hn : 3 ≤ n) (a : ProgVar) (p : PropVar) :
    ¬ Valid.{0} n
      ((Formula.box (.star (.atomic a)) ((Formula.var p).imp (.box (.atomic a) (.var p)))).imp
        ((Formula.var p).imp (.box (.star (.atomic a)) (.var p)))) := by
  classical
  let c : LukChain n := ⟨⟨1, by omega⟩⟩
  let M : Model n ProgVar PropVar (Fin 3) :=
    { nonempty := ⟨0⟩
      rel := fun _ s T ↦
        if s = 0 ∧ T = {1} then ⊤
        else if s = 1 ∧ T = {2} then ⊤
        else ⊥
      val := fun _ s ↦
        if s = 0 then ⊤
        else if s = 1 then c
        else ⊥ }
  have hstep : ∀ s : Fin 3,
      c ≤ evalFormula M ((Formula.var p).imp (.box (.atomic a) (.var p))) s := by
    intro s
    fin_cases s
    · change c ≤ evalFormula M ((Formula.var p).imp (.box (.atomic a) (.var p))) 0
      rw [evalFormula_imp, evalFormula_box]
      have hv0 : evalFormula M (.var p) (0 : Fin 3) = ⊤ := by simp [M]
      rw [hv0, LukChain.top_imp]
      refine le_iInf fun T ↦ ?_
      by_cases hT : T = {1}
      · subst hT
        have hrel : evalProg M (.atomic a) (0 : Fin 3) {1} = ⊤ := by simp [M]
        rw [hrel, LukChain.top_imp, iInf_singleton_eq]
        simp [M]
      · have hrel : evalProg M (.atomic a) (0 : Fin 3) T = ⊥ := by simp [M, hT]
        rw [hrel, LukChain.bot_imp]; exact le_top
    · change c ≤ evalFormula M ((Formula.var p).imp (.box (.atomic a) (.var p))) 1
      rw [evalFormula_imp, evalFormula_box]
      have hv1 : evalFormula M (.var p) (1 : Fin 3) = c := by simp [M]
      rw [hv1]
      have hneg : c ≤ c.neg := by
        rw [LukChain.le_iff_val, LukChain.val_neg]
        change 1 ≤ n - 1 - 1
        omega
      refine le_trans hneg ?_
      rw [← LukChain.imp_bot]
      exact LukChain.imp_mono le_rfl bot_le
    · change c ≤ evalFormula M ((Formula.var p).imp (.box (.atomic a) (.var p))) 2
      rw [evalFormula_imp, evalFormula_box]
      have hv2 : evalFormula M (.var p) (2 : Fin 3) = ⊥ := by simp [M]
      rw [hv2, LukChain.bot_imp]
      exact le_top
  have hlhs_ge : c ≤ evalFormula M
      (.box (.star (.atomic a)) ((Formula.var p).imp (.box (.atomic a) (.var p)))) 0 := by
    rw [evalFormula_box]
    refine le_iInf fun T ↦ ?_
    refine le_trans ?_ (LukChain.imp_mono le_top le_rfl)
    rw [LukChain.top_imp]
    exact le_iInf fun t ↦ hstep t.1
  have hreach2 : evalProg M (.star (.atomic a)) 0 {2} = ⊤ := by
    rw [evalProg_star]
    refine eq_top_iff.mpr (le_trans ?_ (relIter_le_relStar (evalProg M (.atomic a)) 2 0 {2}))
    rw [relIter_succ, relUnion_apply]
    refine le_trans ?_ le_sup_right
    rw [relComp_apply]
    let F₁ : ({1} : Set (Fin 3)) → Set (Fin 3) := fun _ ↦ {2}
    have hU₁ : (⋃ u : ({1} : Set (Fin 3)), F₁ u) = {2} :=
      Set.ext fun x ↦ by simp [F₁]
    refine le_trans ?_ (le_iSup_of_le ({1} : Set (Fin 3))
      (le_iSup_of_le F₁ (le_iSup_of_le hU₁ le_rfl)))
    have h01 : evalProg M (.atomic a) (0 : Fin 3) {1} = ⊤ := by simp [M]
    have h12 : relIter (evalProg M (.atomic a)) 1 (1 : Fin 3) {2} = ⊤ := by
      refine eq_top_iff.mpr ?_
      rw [relIter_succ, relUnion_apply]
      refine le_trans ?_ le_sup_right
      rw [relComp_apply]
      let F₂ : ({2} : Set (Fin 3)) → Set (Fin 3) := fun _ ↦ {2}
      have hU₂ : (⋃ u : ({2} : Set (Fin 3)), F₂ u) = {2} :=
        Set.ext fun x ↦ by simp [F₂]
      refine le_trans ?_ (le_iSup_of_le ({2} : Set (Fin 3))
        (le_iSup_of_le F₂ (le_iSup_of_le hU₂ le_rfl)))
      have ha12 : evalProg M (.atomic a) (1 : Fin 3) {2} = ⊤ := by simp [M]
      have hid2 : LukChain.tProd (fun u : ({2} : Set (Fin 3)) ↦
          relIter (evalProg M (.atomic a)) 0 u.1 (F₂ u)) = ⊤ :=
        (LukChain.tProd_eq_top_iff _).mpr fun u ↦ by
          have hu : u.1 = 2 := Set.mem_singleton_iff.mp u.2
          rw [relIter_zero, hu]; exact relId_singleton 2
      rw [ha12, hid2, LukChain.odot_top]
    have htp : LukChain.tProd (fun u : ({1} : Set (Fin 3)) ↦
        relIter (evalProg M (.atomic a)) 1 u.1 (F₁ u)) = ⊤ :=
      (LukChain.tProd_eq_top_iff _).mpr fun u ↦ by
        have hu : u.1 = 1 := Set.mem_singleton_iff.mp u.2
        rw [hu]; exact h12
    rw [h01, htp, LukChain.odot_top]
  have hrhs_bot :
      evalFormula M ((Formula.var p).imp (.box (.star (.atomic a)) (.var p))) 0 = ⊥ := by
    rw [evalFormula_imp]
    have hv0 : evalFormula M (.var p) (0 : Fin 3) = ⊤ := by simp [M]
    rw [hv0, LukChain.top_imp, evalFormula_box]
    apply le_antisymm _ bot_le
    refine le_trans (iInf_le _ {2}) ?_
    rw [hreach2, LukChain.top_imp, iInf_singleton_eq]
    simp [M]
  intro hvalid
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) (Fin 3) M) 0
  rw [evalFormula_imp, LukChain.imp_eq_top_iff, hrhs_bot] at h
  exact one_ne_bot (by omega) (le_antisymm (le_trans hlhs_ge h) bot_le)

/-- **Axiom `(D11)` is unsound for every `n ≥ 3`** (`main.tex:249`): on a 3-state model where
`a` transitions concurrently from `0` to `{1, 2}` and `p` has value `1/(n-1)` at both `1` and
`2`, `⟨a ; p?⟩1̄` evaluates to `⊥` (since `(1/(n-1)) ⊙ (1/(n-1)) = 0`), while `⟨a⟩⟨p?⟩1̄`
evaluates to `1/(n-1) ≠ ⊥`. -/
theorem axiom_d11_not_valid (hn : 3 ≤ n) (a : ProgVar) (p : PropVar) :
    ¬ Valid.{0} n
      ((Formula.dia (.seq (.atomic a) (.test (.var p))) (.const ⊤)).iff
        (.dia (.atomic a) (.dia (.test (.var p)) (.const ⊤)))) := by
  classical
  let c : LukChain n := ⟨⟨1, by omega⟩⟩
  let M : Model n ProgVar PropVar (Fin 3) :=
    { nonempty := ⟨0⟩
      rel := fun _ s T ↦ if s = 0 ∧ T = ({1, 2} : Set (Fin 3)) then ⊤ else ⊥
      val := fun _ _ ↦ c }
  have hlhs : evalFormula M (.dia (.seq (.atomic a) (.test (.var p))) (.const ⊤)) 0 = ⊥ := by
    rw [evalFormula_dia]
    apply le_antisymm _ bot_le
    refine iSup_le fun T ↦ ?_
    refine le_trans (LukChain.odot_le_left _ _) ?_
    rw [evalProg_seq, relComp_apply]
    refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun _ ↦ ?_
    by_cases hU : U = ({1, 2} : Set (Fin 3))
    · subst hU
      have h1 : evalProg M (.test (.var p)) (1 : Fin 3) (F ⟨1, Or.inl rfl⟩) ≤ c := by
        by_cases hF : F ⟨1, Or.inl rfl⟩ = {1}
        · rw [hF, evalProg_test_singleton]; simp [M]
        · rw [evalProg_test_of_ne M (.var p) hF]; exact bot_le
      have h2 : evalProg M (.test (.var p)) (2 : Fin 3) (F ⟨2, Or.inr rfl⟩) ≤ c := by
        by_cases hF : F ⟨2, Or.inr rfl⟩ = {2}
        · rw [hF, evalProg_test_singleton]; simp [M]
        · rw [evalProg_test_of_ne M (.var p) hF]; exact bot_le
      have hne : (⟨1, Or.inl rfl⟩ : ({1, 2} : Set (Fin 3))) ≠ ⟨2, Or.inr rfl⟩ := by
        intro h; have := congrArg Subtype.val h; exact absurd this (by decide)
      have hle_prod : LukChain.tProd (fun u : ({1, 2} : Set (Fin 3)) ↦
          evalProg M (.test (.var p)) u.1 (F u)) ≤ c.odot c := by
        have hpair := LukChain.tProd_le_finset (fun u : ({1, 2} : Set (Fin 3)) ↦
          evalProg M (.test (.var p)) u.1 (F u)) {⟨1, Or.inl rfl⟩, ⟨2, Or.inr rfl⟩}
        rw [Finset.fold_insert (by simp [hne]), Finset.fold_singleton, LukChain.odot_top] at hpair
        exact le_trans hpair (LukChain.odot_mono h1 h2)
      calc (evalProg M (.atomic a) 0 {1, 2}).odot _
          ≤ LukChain.tProd (fun u : ({1, 2} : Set (Fin 3)) ↦
              evalProg M (.test (.var p)) u.1 (F u)) := LukChain.odot_le_right _ _
        _ ≤ c.odot c := hle_prod
        _ = ⊥ := odot_one_one_eq_bot hn
    · have hrel : evalProg M (.atomic a) (0 : Fin 3) U = ⊥ := by simp [M, hU]
      rw [hrel, LukChain.bot_odot]
  have hrhs_ge : c ≤ evalFormula M (.dia (.atomic a) (.dia (.test (.var p)) (.const ⊤))) 0 := by
    rw [evalFormula_dia]
    refine le_trans ?_ (le_iSup _ ({1, 2} : Set (Fin 3)))
    have hrel : evalProg M (.atomic a) (0 : Fin 3) ({1, 2} : Set (Fin 3)) = ⊤ := by simp [M]
    rw [hrel, LukChain.top_odot]
    refine le_iInf fun u ↦ ?_
    rw [evalFormula_dia]
    refine le_trans ?_ (le_iSup _ {u.1})
    rw [evalProg_test_singleton, iInf_singleton_eq, evalFormula_const, LukChain.odot_top]
    simp [M]
  intro hvalid
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) (Fin 3) M) 0
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, hlhs] at h
  exact one_ne_bot (by omega) (le_antisymm (h ▸ hrhs_ge) bot_le)

/-- **Axiom `(D13)` is unsound for every `n ≥ 3`** (`main.tex:251`): on a 1-state model with
`c = 1/(n-1)`, `⟨c̄? ∩ c̄?⟩1̄ = c ⊙ c = ⊥` whereas `⟨c̄?⟩1̄ ∧ ⟨c̄?⟩1̄ = c ≠ ⊥`. -/
theorem axiom_d13_not_valid (hn : 3 ≤ n) :
    let c : LukChain n := ⟨⟨1, by omega⟩⟩
    ¬ Valid.{0} n (ProgVar := ProgVar) (PropVar := PropVar)
      ((Formula.dia (.inter (.test (.const c)) (.test (.const c))) (.const ⊤)).iff
        ((Formula.dia (.test (.const c)) (.const ⊤)).and
          (.dia (.test (.const c)) (.const ⊤)))) := by
  intro c hvalid
  let M : Model n ProgVar PropVar Unit :=
    { nonempty := ⟨()⟩
      rel := fun _ _ _ ↦ ⊥
      val := fun _ _ ↦ ⊥ }
  have hlhs : evalFormula M
      (.dia (.inter (.test (.const c)) (.test (.const c))) (.const ⊤)) () = ⊥ := by
    rw [evalFormula_dia]
    apply le_antisymm _ bot_le
    refine iSup_le fun X ↦ ?_
    refine le_trans (LukChain.odot_le_left _ _) ?_
    rw [evalProg_inter, relPar_apply]
    refine iSup_le fun T ↦ iSup_le fun W ↦ iSup_le fun _ ↦ ?_
    have hT : evalProg M (.test (.const c)) () T ≤ c := by
      by_cases h : T = {()}
      · rw [h, evalProg_test_singleton, evalFormula_const]
      · rw [evalProg_test_of_ne M (.const c) h]; exact bot_le
    have hW : evalProg M (.test (.const c)) () W ≤ c := by
      by_cases h : W = {()}
      · rw [h, evalProg_test_singleton, evalFormula_const]
      · rw [evalProg_test_of_ne M (.const c) h]; exact bot_le
    exact le_trans (LukChain.odot_mono hT hW) (le_of_eq (odot_one_one_eq_bot hn))
  have hrhs_ge : c ≤ evalFormula M
      ((Formula.dia (.test (.const c)) (.const ⊤)).and
        (.dia (.test (.const c)) (.const ⊤))) () := by
    rw [evalFormula_and, inf_idem, evalFormula_dia]
    refine le_trans ?_ (le_iSup _ {()})
    rw [evalProg_test_singleton, evalFormula_const, iInf_singleton_eq, evalFormula_const,
      LukChain.odot_top]
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) Unit M) ()
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, hlhs] at h
  exact one_ne_bot (by omega) (le_antisymm (h ▸ hrhs_ge) bot_le)

/-- **Axiom `(D14)` is unsound for every `n ≥ 3`** (`main.tex:252`): on a 4-state model where
`0 ↦ {1, 2}` has weight `⊤`, `1 ↦ {3}` and `2 ↦ {3}` each have weight `1/(n-1)`, and `p` holds
only at `3`, `⟨a⟩⟨a*⟩p` evaluates to `1/(n-1)` at `0` whereas `⟨a*⟩p` evaluates to `⊥` at `0`. -/
theorem axiom_d14_not_valid (hn : 3 ≤ n) (a : ProgVar) (p : PropVar) :
    ¬ Valid.{0} n
      (((Formula.var p).or (.dia (.atomic a) (.dia (.star (.atomic a)) (.var p)))).imp
        (.dia (.star (.atomic a)) (.var p))) := by
  classical
  let c : LukChain n := ⟨⟨1, by omega⟩⟩
  let M : Model n ProgVar PropVar (Fin 4) :=
    { nonempty := ⟨0⟩
      rel := fun _ s T ↦
        if s = 0 ∧ T = ({1, 2} : Set (Fin 4)) then ⊤
        else if s = 1 ∧ T = ({3} : Set (Fin 4)) then c
        else if s = 2 ∧ T = ({3} : Set (Fin 4)) then c
        else ⊥
      val := fun _ s ↦ if s = 3 then ⊤ else ⊥ }
  have hiter_sub : ∀ k : ℕ,
      (∀ T : Set (Fin 4), T ⊆ {3} → relIter (evalProg M (.atomic a)) k 1 T ≤ c) ∧
      (∀ T : Set (Fin 4), T ⊆ {3} → relIter (evalProg M (.atomic a)) k 2 T ≤ c) ∧
      (∀ T : Set (Fin 4), T ⊆ {3} → relIter (evalProg M (.atomic a)) k 0 T = ⊥) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro T hT
        have hne : T ≠ {1} := fun h ↦ by
          have : (1 : Fin 4) ∈ ({3} : Set (Fin 4)) := hT (h ▸ rfl)
          exact absurd (Set.mem_singleton_iff.mp this) (by decide)
        rw [relIter_zero, relId_of_ne hne]; exact bot_le
      · intro T hT
        have hne : T ≠ {2} := fun h ↦ by
          have : (2 : Fin 4) ∈ ({3} : Set (Fin 4)) := hT (h ▸ rfl)
          exact absurd (Set.mem_singleton_iff.mp this) (by decide)
        rw [relIter_zero, relId_of_ne hne]; exact bot_le
      · intro T hT
        have hne : T ≠ {0} := fun h ↦ by
          have : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) := hT (h ▸ rfl)
          exact absurd (Set.mem_singleton_iff.mp this) (by decide)
        rw [relIter_zero, relId_of_ne hne]
    | succ k ih =>
      obtain ⟨ih1, ih2, _⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro T hT
        rw [relIter_succ, relUnion_apply]
        have hne : T ≠ {1} := fun h ↦ by
          have : (1 : Fin 4) ∈ ({3} : Set (Fin 4)) := hT (h ▸ rfl)
          exact absurd (Set.mem_singleton_iff.mp this) (by decide)
        rw [relId_of_ne hne, bot_sup_eq, relComp_apply]
        refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun _ ↦ ?_
        refine le_trans (LukChain.odot_le_left _ _) ?_
        by_cases hU : U = {3}
        · simp [M, hU]
        · simp [M, hU]
      · intro T hT
        rw [relIter_succ, relUnion_apply]
        have hne : T ≠ {2} := fun h ↦ by
          have : (2 : Fin 4) ∈ ({3} : Set (Fin 4)) := hT (h ▸ rfl)
          exact absurd (Set.mem_singleton_iff.mp this) (by decide)
        rw [relId_of_ne hne, bot_sup_eq, relComp_apply]
        refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun _ ↦ ?_
        refine le_trans (LukChain.odot_le_left _ _) ?_
        by_cases hU : U = {3}
        · simp [M, hU]
        · simp [M, hU]
      · intro T hT
        rw [relIter_succ, relUnion_apply]
        have hne : T ≠ {0} := fun h ↦ by
          have : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) := hT (h ▸ rfl)
          exact absurd (Set.mem_singleton_iff.mp this) (by decide)
        rw [relId_of_ne hne, bot_sup_eq, relComp_apply]
        apply le_antisymm _ bot_le
        refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun hUeq ↦ ?_
        by_cases hU : U = ({1, 2} : Set (Fin 4))
        · subst hU
          have hsub1 : F ⟨1, Or.inl rfl⟩ ⊆ {3} := by
            intro x hx
            exact hT (hUeq ▸ Set.mem_iUnion.mpr ⟨⟨1, Or.inl rfl⟩, hx⟩)
          have hsub2 : F ⟨2, Or.inr rfl⟩ ⊆ {3} := by
            intro x hx
            exact hT (hUeq ▸ Set.mem_iUnion.mpr ⟨⟨2, Or.inr rfl⟩, hx⟩)
          have h12ne : (⟨1, Or.inl rfl⟩ : ({1, 2} : Set (Fin 4))) ≠ ⟨2, Or.inr rfl⟩ := by
            intro h; have := congrArg Subtype.val h; exact absurd this (by decide)
          have htp := LukChain.tProd_le_finset
            (fun u : ({1, 2} : Set (Fin 4)) ↦ relIter (evalProg M (.atomic a)) k u.1 (F u))
            {⟨1, Or.inl rfl⟩, ⟨2, Or.inr rfl⟩}
          rw [Finset.fold_insert (by simp [h12ne]), Finset.fold_singleton, LukChain.odot_top] at htp
          calc (evalProg M (.atomic a) 0 {1, 2}).odot _
              ≤ LukChain.tProd (fun u : ({1, 2} : Set (Fin 4)) ↦
                  relIter (evalProg M (.atomic a)) k u.1 (F u)) := LukChain.odot_le_right _ _
            _ ≤ (relIter (evalProg M (.atomic a)) k 1 (F ⟨1, Or.inl rfl⟩)).odot
                  (relIter (evalProg M (.atomic a)) k 2 (F ⟨2, Or.inr rfl⟩)) := htp
            _ ≤ c.odot c := LukChain.odot_mono (ih1 _ hsub1) (ih2 _ hsub2)
            _ = ⊥ := odot_one_one_eq_bot hn
        · have hrel : evalProg M (.atomic a) (0 : Fin 4) U = ⊥ := by simp [M, hU]
          rw [hrel, LukChain.bot_odot]
  have hrhs_bot : evalFormula M (.dia (.star (.atomic a)) (.var p)) 0 = ⊥ := by
    rw [evalFormula_dia]
    apply le_antisymm _ bot_le
    refine iSup_le fun T ↦ ?_
    by_cases hT : T ⊆ {3}
    · have hstar : evalProg M (.star (.atomic a)) 0 T = ⊥ := by
        rw [evalProg_star, relStar_apply]
        apply le_antisymm _ bot_le
        exact iSup_le fun k ↦ le_of_eq ((hiter_sub k).2.2 T hT)
      rw [hstar, LukChain.bot_odot]
    · rw [Set.not_subset] at hT
      obtain ⟨t, htT, ht3⟩ := hT
      have hne3 : t ≠ 3 := fun h ↦ ht3 (Set.mem_singleton_iff.mpr h)
      have hinf : (⨅ x : T, evalFormula M (.var p) x.1) = ⊥ := by
        apply le_antisymm _ bot_le
        refine le_trans (iInf_le _ ⟨t, htT⟩) ?_
        simp [M, hne3]
      rw [hinf, LukChain.odot_bot]
  have hstar_13 : c ≤ evalProg M (.star (.atomic a)) 1 {3} := by
    rw [evalProg_star]
    refine le_trans ?_ (relIter_le_relStar (evalProg M (.atomic a)) 1 1 {3})
    rw [relIter_succ, relUnion_apply]
    refine le_trans ?_ le_sup_right
    rw [relComp_apply]
    let F : ({3} : Set (Fin 4)) → Set (Fin 4) := fun _ ↦ {3}
    have hU : (⋃ u : ({3} : Set (Fin 4)), F u) = {3} :=
      Set.ext fun x ↦ by simp [F]
    refine le_trans ?_ (le_iSup_of_le ({3} : Set (Fin 4))
      (le_iSup_of_le F (le_iSup_of_le hU le_rfl)))
    have ha : evalProg M (.atomic a) (1 : Fin 4) {3} = c := by simp [M]
    have htp : LukChain.tProd (fun u : ({3} : Set (Fin 4)) ↦
        relIter (evalProg M (.atomic a)) 0 u.1 (F u)) = ⊤ :=
      (LukChain.tProd_eq_top_iff _).mpr fun u ↦ by
        have hu : u.1 = 3 := Set.mem_singleton_iff.mp u.2
        rw [relIter_zero, hu]; exact relId_singleton 3
    rw [ha, htp, LukChain.odot_top]
  have hstar_23 : c ≤ evalProg M (.star (.atomic a)) 2 {3} := by
    rw [evalProg_star]
    refine le_trans ?_ (relIter_le_relStar (evalProg M (.atomic a)) 1 2 {3})
    rw [relIter_succ, relUnion_apply]
    refine le_trans ?_ le_sup_right
    rw [relComp_apply]
    let F : ({3} : Set (Fin 4)) → Set (Fin 4) := fun _ ↦ {3}
    have hU : (⋃ u : ({3} : Set (Fin 4)), F u) = {3} :=
      Set.ext fun x ↦ by simp [F]
    refine le_trans ?_ (le_iSup_of_le ({3} : Set (Fin 4))
      (le_iSup_of_le F (le_iSup_of_le hU le_rfl)))
    have ha : evalProg M (.atomic a) (2 : Fin 4) {3} = c := by simp [M]
    have htp : LukChain.tProd (fun u : ({3} : Set (Fin 4)) ↦
        relIter (evalProg M (.atomic a)) 0 u.1 (F u)) = ⊤ :=
      (LukChain.tProd_eq_top_iff _).mpr fun u ↦ by
        have hu : u.1 = 3 := Set.mem_singleton_iff.mp u.2
        rw [relIter_zero, hu]; exact relId_singleton 3
    rw [ha, htp, LukChain.odot_top]
  have hlhs_ge : c ≤ evalFormula M
      ((Formula.var p).or (.dia (.atomic a) (.dia (.star (.atomic a)) (.var p)))) 0 := by
    rw [evalFormula_or]
    refine le_trans ?_ le_sup_right
    rw [evalFormula_dia]
    refine le_trans ?_ (le_iSup _ ({1, 2} : Set (Fin 4)))
    have hrel : evalProg M (.atomic a) (0 : Fin 4) ({1, 2} : Set (Fin 4)) = ⊤ := by simp [M]
    rw [hrel, LukChain.top_odot]
    refine le_iInf fun u ↦ ?_
    rw [evalFormula_dia]
    refine le_trans ?_ (le_iSup _ {3})
    rw [iInf_singleton_eq]
    have hv3 : evalFormula M (.var p) (3 : Fin 4) = ⊤ := by simp [M]
    rw [hv3, LukChain.odot_top]
    rcases u.2 with hu | hu
    · rw [hu]; exact hstar_13
    · rw [Set.mem_singleton_iff.mp hu]; exact hstar_23
  intro hvalid
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) (Fin 4) M) 0
  rw [evalFormula_imp, LukChain.imp_eq_top_iff, hrhs_bot] at h
  exact one_ne_bot (by omega) (le_antisymm (le_trans hlhs_ge h) bot_le)

/-- **Axiom `(D15)` (Segerberg diamond induction) is unsound for every `n ≥ 3`** (`main.tex:253`):
along a 3-state chain `0 → 1 → 2` with `V(p) = (0, 1/(n-1), 1)`, `[a*](⟨a⟩p → p)` is at least
`1/(n-1) > 0` at `0`, while `⟨a*⟩p → p` evaluates to `0` at `0`. -/
theorem axiom_d15_not_valid (hn : 3 ≤ n) (a : ProgVar) (p : PropVar) :
    ¬ Valid.{0} n
      ((Formula.box (.star (.atomic a)) ((Formula.dia (.atomic a) (.var p)).imp (.var p))).imp
        ((Formula.dia (.star (.atomic a)) (.var p)).imp (.var p))) := by
  classical
  let c : LukChain n := ⟨⟨1, by omega⟩⟩
  let M : Model n ProgVar PropVar (Fin 3) :=
    { nonempty := ⟨0⟩
      rel := fun _ s T ↦
        if s = 0 ∧ T = {1} then ⊤
        else if s = 1 ∧ T = {2} then ⊤
        else ⊥
      val := fun _ s ↦
        if s = 0 then ⊥
        else if s = 1 then c
        else ⊤ }
  have hstep : ∀ s : Fin 3,
      c ≤ evalFormula M ((Formula.dia (.atomic a) (.var p)).imp (.var p)) s := by
    intro s
    rw [evalFormula_imp]
    fin_cases s
    · have hdia0 : evalFormula M (.dia (.atomic a) (.var p)) (0 : Fin 3) ≤ c := by
        rw [evalFormula_dia]
        refine iSup_le fun T ↦ ?_
        by_cases hT : T = {1}
        · subst hT
          rw [iInf_singleton_eq]
          exact le_trans (LukChain.odot_le_right _ _) (by simp [M])
        · have hrel : evalProg M (.atomic a) (0 : Fin 3) T = ⊥ := by simp [M, hT]
          rw [hrel, LukChain.bot_odot]; exact bot_le
      have hneg : c ≤ c.neg := by
        rw [LukChain.le_iff_val, LukChain.val_neg]
        change 1 ≤ n - 1 - 1
        omega
      calc c ≤ c.neg := hneg
        _ = c.imp ⊥ := (LukChain.imp_bot c).symm
        _ ≤ (evalFormula M (.dia (.atomic a) (.var p)) 0).imp (evalFormula M (.var p) 0) :=
            LukChain.imp_mono hdia0 bot_le
    · change c ≤ (evalFormula M (.dia (.atomic a) (.var p)) (1 : Fin 3)).imp
        (evalFormula M (.var p) (1 : Fin 3))
      have hv1 : evalFormula M (.var p) (1 : Fin 3) = c := by simp [M]
      rw [hv1]
      exact le_trans (le_of_eq (LukChain.top_imp c).symm) (LukChain.imp_mono le_top le_rfl)
    · change c ≤ (evalFormula M (.dia (.atomic a) (.var p)) (2 : Fin 3)).imp
        (evalFormula M (.var p) (2 : Fin 3))
      have hv2 : evalFormula M (.var p) (2 : Fin 3) = ⊤ := by simp [M]
      rw [hv2, LukChain.imp_top]
      exact le_top
  have hlhs_ge : c ≤ evalFormula M
      (.box (.star (.atomic a)) ((Formula.dia (.atomic a) (.var p)).imp (.var p))) 0 := by
    rw [evalFormula_box]
    refine le_iInf fun T ↦ ?_
    refine le_trans ?_ (LukChain.imp_mono le_top le_rfl)
    rw [LukChain.top_imp]
    exact le_iInf fun t ↦ hstep t.1
  have hreach2 : evalProg M (.star (.atomic a)) 0 {2} = ⊤ := by
    rw [evalProg_star]
    refine eq_top_iff.mpr (le_trans ?_ (relIter_le_relStar (evalProg M (.atomic a)) 2 0 {2}))
    rw [relIter_succ, relUnion_apply]
    refine le_trans ?_ le_sup_right
    rw [relComp_apply]
    let F₁ : ({1} : Set (Fin 3)) → Set (Fin 3) := fun _ ↦ {2}
    have hU₁ : (⋃ u : ({1} : Set (Fin 3)), F₁ u) = {2} :=
      Set.ext fun x ↦ by simp [F₁]
    refine le_trans ?_ (le_iSup_of_le ({1} : Set (Fin 3))
      (le_iSup_of_le F₁ (le_iSup_of_le hU₁ le_rfl)))
    have h01 : evalProg M (.atomic a) (0 : Fin 3) {1} = ⊤ := by simp [M]
    have h12 : relIter (evalProg M (.atomic a)) 1 (1 : Fin 3) {2} = ⊤ := by
      refine eq_top_iff.mpr ?_
      rw [relIter_succ, relUnion_apply]
      refine le_trans ?_ le_sup_right
      rw [relComp_apply]
      let F₂ : ({2} : Set (Fin 3)) → Set (Fin 3) := fun _ ↦ {2}
      have hU₂ : (⋃ u : ({2} : Set (Fin 3)), F₂ u) = {2} :=
        Set.ext fun x ↦ by simp [F₂]
      refine le_trans ?_ (le_iSup_of_le ({2} : Set (Fin 3))
        (le_iSup_of_le F₂ (le_iSup_of_le hU₂ le_rfl)))
      have ha12 : evalProg M (.atomic a) (1 : Fin 3) {2} = ⊤ := by simp [M]
      have hid2 : LukChain.tProd (fun u : ({2} : Set (Fin 3)) ↦
          relIter (evalProg M (.atomic a)) 0 u.1 (F₂ u)) = ⊤ :=
        (LukChain.tProd_eq_top_iff _).mpr fun u ↦ by
          have hu : u.1 = 2 := Set.mem_singleton_iff.mp u.2
          rw [relIter_zero, hu]; exact relId_singleton 2
      rw [ha12, hid2, LukChain.odot_top]
    have htp : LukChain.tProd (fun u : ({1} : Set (Fin 3)) ↦
        relIter (evalProg M (.atomic a)) 1 u.1 (F₁ u)) = ⊤ :=
      (LukChain.tProd_eq_top_iff _).mpr fun u ↦ by
        have hu : u.1 = 1 := Set.mem_singleton_iff.mp u.2
        rw [hu]; exact h12
    rw [h01, htp, LukChain.odot_top]
  have hdia_top : evalFormula M (.dia (.star (.atomic a)) (.var p)) 0 = ⊤ := by
    rw [evalFormula_dia]
    refine eq_top_iff.mpr (le_trans ?_ (le_iSup _ {2}))
    rw [hreach2, iInf_singleton_eq, LukChain.top_odot]
    simp [M]
  have hrhs_bot :
      evalFormula M ((Formula.dia (.star (.atomic a)) (.var p)).imp (.var p)) 0 = ⊥ := by
    rw [evalFormula_imp, hdia_top, LukChain.top_imp]
    simp [M]
  intro hvalid
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) (Fin 3) M) 0
  rw [evalFormula_imp, LukChain.imp_eq_top_iff, hrhs_bot] at h
  exact one_ne_bot (by omega) (le_antisymm (le_trans hlhs_ge h) bot_le)

/-- **Axiom `(D16)` is unsound for every `n ≥ 3`** (`main.tex:254`): with `c = 1/(n-1)`,
`⟨c̄?⟩c̄` evaluates to `c ⊙ c = ⊥` while `c̄ ∧ c̄` evaluates to `c ≠ ⊥`. -/
theorem axiom_d16_not_valid (hn : 3 ≤ n) :
    let c : LukChain n := ⟨⟨1, by omega⟩⟩
    ¬ Valid.{0} n (ProgVar := ProgVar) (PropVar := PropVar)
      ((Formula.dia (.test (.const c)) (.const c)).iff ((Formula.const c).and (.const c))) := by
  intro c hvalid
  let M : Model n ProgVar PropVar Unit :=
    { nonempty := ⟨()⟩
      rel := fun _ _ _ ↦ ⊥
      val := fun _ _ ↦ ⊥ }
  have hlhs : evalFormula M (.dia (.test (.const c)) (.const c)) () = ⊥ := by
    rw [evalFormula_dia]
    apply le_antisymm _ bot_le
    refine iSup_le fun T ↦ ?_
    by_cases hT : T = {()}
    · subst hT
      rw [evalProg_test_singleton, evalFormula_const, iInf_singleton_eq, evalFormula_const]
      exact le_of_eq (odot_one_one_eq_bot hn)
    · rw [evalProg_test_of_ne M (.const c) hT, LukChain.bot_odot]
  have hrhs : evalFormula M ((Formula.const c).and (.const c)) () = c := by
    rw [evalFormula_and, evalFormula_const, inf_idem]
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) Unit M) ()
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, hlhs, hrhs] at h
  exact one_ne_bot (by omega) h.symm

/-- **Axiom `(D17)` is unsound for every `n ≥ 3`** (`main.tex:255`): on a 1-state model where
`R(a)((), {()}) = 1/(n-1)` (and `⊥` elsewhere), `[a]0̄ = (n-2)/(n-1) < 1` and
`⟨a⟩1̄ = 1/(n-1) < 1`, so `[a]0̄ ∨ ⟨a⟩1̄ < 1`. -/
theorem axiom_d17_not_valid (hn : 3 ≤ n) (a : ProgVar) :
    ¬ Valid.{0} n (PropVar := PropVar)
      ((Formula.box (.atomic a) (.const ⊥)).or (.dia (.atomic a) (.const ⊤))) := by
  classical
  let c : LukChain n := ⟨⟨1, by omega⟩⟩
  let M : Model n ProgVar PropVar Unit :=
    { nonempty := ⟨()⟩
      rel := fun _ _ T ↦ if T = {()} then c else ⊥
      val := fun _ _ ↦ ⊥ }
  have hbox_le : evalFormula M (.box (.atomic a) (.const ⊥)) () ≤ c.neg := by
    rw [evalFormula_box]
    refine le_trans (iInf_le _ {()}) ?_
    have hrel : evalProg M (.atomic a) () {()} = c := by simp [M]
    rw [hrel, iInf_singleton_eq, evalFormula_const, LukChain.imp_bot]
  have hdia_le : evalFormula M (.dia (.atomic a) (.const ⊤)) () ≤ c := by
    rw [evalFormula_dia]
    refine iSup_le fun T ↦ ?_
    refine le_trans (LukChain.odot_le_left _ _) ?_
    by_cases hT : T = {()}
    · simp [M, hT]
    · simp [M, hT]
  intro hvalid
  have h := (validInModel_iff M _).mp ((valid_iff.mp hvalid) Unit M) ()
  rw [evalFormula_or] at h
  have hle : (⊤ : LukChain n) ≤ c.neg ⊔ c := h ▸ sup_le_sup hbox_le hdia_le
  rw [LukChain.le_iff_val, LukChain.val_top, LukChain.val_sup, LukChain.val_neg] at hle
  change n - 1 ≤ max (n - 1 - 1) 1 at hle
  omega

private theorem theorem3_refuted_of_derives_d4 (hn : 2 ≤ n)
    [Nonempty ProgVar] [Nonempty PropVar]
    (P : Formula n ProgVar PropVar → Prop)
    (hd4 : ∀ (a : ProgVar) (p : PropVar),
      P ((Formula.box (.atomic a) ((Formula.var p).imp (.const ⊥))).iff
        ((Formula.dia (.atomic a) (.var p)).imp (.const ⊥)))) :
    ¬ (∀ φ : Formula n ProgVar PropVar, Valid.{0} n φ ↔ P φ) := by
  intro hall
  obtain ⟨a⟩ := ‹Nonempty ProgVar›
  obtain ⟨p⟩ := ‹Nonempty PropVar›
  let φ : Formula n ProgVar PropVar :=
    (Formula.box (.atomic a) ((Formula.var p).imp (.const ⊥))).iff
      ((Formula.dia (.atomic a) (.var p)).imp (.const ⊥))
  exact (axiom_d4_not_valid hn a p).1 ((hall φ).mpr (hd4 a p))

/-- **Refutation of Theorem 3 (Soundness and Completeness of `𝐃𝐋_n`)** (`main.tex:319-324`):
for every `n ≥ 2` and nonempty sets of atomic programs and propositional variables,
`⊩_{𝐋_n} φ ↔ ⊢_{𝐃𝐋_n} φ` is false, because Axiom `(D4)` is provable in `𝐃𝐋_n` yet invalid in
2-state `𝐋_n`-models. -/
theorem theorem3_refuted (hn : 2 ≤ n) [Nonempty ProgVar] [Nonempty PropVar] :
    ¬ (∀ φ : Formula n ProgVar PropVar,
      Valid.{0} n φ ↔ DLDerivable (∅ : Set (Formula n ProgVar PropVar)) φ) :=
  theorem3_refuted_of_derives_d4 hn _ fun a p ↦
    DLDerivable.ax (DLAxiom.d4 (.atomic a) ⊥ (.var p))

/-- **Refutation of Theorem 3 with monotonicity rules** (`main.tex:258, 319-324`). -/
theorem theorem3_refuted_withMono (hn : 2 ≤ n) [Nonempty ProgVar] [Nonempty PropVar] :
    ¬ (∀ φ : Formula n ProgVar PropVar,
      Valid.{0} n φ ↔ DLDerivableWithMono (∅ : Set (Formula n ProgVar PropVar)) φ) :=
  theorem3_refuted_of_derives_d4 hn _ fun a p ↦
    DLDerivableWithMono.ax (DLAxiom.d4 (.atomic a) ⊥ (.var p))

/-- **Refutation of Theorem 3 under split-`↔` rules** (`main.tex:319-324`). -/
theorem theorem3_refuted_split (hn : 2 ≤ n) [Nonempty ProgVar] [Nonempty PropVar] :
    ¬ (∀ φ : Formula n ProgVar PropVar,
      Valid.{0} n φ ↔ DLDerivableSplit (∅ : Set (Formula n ProgVar PropVar)) φ) :=
  theorem3_refuted_of_derives_d4 hn _ fun a p ↦
    DLDerivableSplit.ax (DLAxiom.d4 (.atomic a) ⊥ (.var p))

/-- **Refutation of Theorem 3 even after repairing the typo in Axiom `(D7)`**
(`main.tex:245, 319-324`). -/
theorem theorem3_refuted_repairedD7 (hn : 2 ≤ n) [Nonempty ProgVar] [Nonempty PropVar] :
    ¬ (∀ φ : Formula n ProgVar PropVar,
      Valid.{0} n φ ↔ DLDerivableSplitRepairedD7 (∅ : Set (Formula n ProgVar PropVar)) φ) :=
  theorem3_refuted_of_derives_d4 hn _ fun a p ↦
    DLDerivableSplitRepairedD7.ax (DLAxiomRepairedD7.d4 (.atomic a) ⊥ (.var p))

end AxiomCounterexamples

section CanonicalAndFiltration

/-- State of the canonical model `S^n = { s : Φ_n → 𝐋_n | s[Thm_n] = {1} }` (`main.tex:262`). -/
@[ext]
structure CanonicalState (n : ℕ) [NeZero n] (ProgVar : Type u) (PropVar : Type v) where
  /-- Underlying `𝐋_n`-valuation. -/
  val : Valuation n ProgVar PropVar
  /-- Every theorem of `𝐃𝐋_n` evaluates to `1`. -/
  valid_thm : ∀ φ ∈ Thm n ProgVar PropVar, val φ = ⊤

/-- Variant of `CanonicalState` validating `DLAxiomRepairedD7` (repairing the typo in `(D7)`). -/
@[ext]
structure CanonicalStateRepairedD7 (n : ℕ) [NeZero n] (ProgVar : Type u) (PropVar : Type v) where
  /-- Underlying `𝐋_n`-valuation. -/
  val : Valuation n ProgVar PropVar
  /-- Every axiom of `DLAxiomRepairedD7` evaluates to `1`. -/
  valid_ax : ∀ φ, DLAxiomRepairedD7 n ProgVar PropVar φ → val φ = ⊤

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v}

/-- Canonical accessibility relation `ℐ^n(π, s, T)` defined on any set of `𝐋_n`-valuations
(`main.tex:263`). -/
noncomputable def canonicalRelOn {S : Type w} (eval : S → Valuation n ProgVar PropVar)
    (π : Prog n ProgVar PropVar) (s : S) (T : Set S) : LukChain n :=
  ⨅ φ : Formula n ProgVar PropVar,
    ((eval s (.box π φ)).imp (⨅ t : T, eval t.1 φ)) ⊓
    ((⨅ t : T, eval t.1 φ).imp (eval s (.dia π φ)))

/-- **Emptiness of the canonical state space `S^n` for every `n ≥ 2`** (`main.tex:262`):
combining literal `(D7)`, `(D4)`, `(D10)`, `(D13)`, and `(D16)` on `π₀ = 0̄?`, `π₁ = 1̄?` forces
`⊥ = ⊤` in every `s ∈ S^n`. -/
theorem canonicalState_empty (hn : 2 ≤ n) :
    IsEmpty (CanonicalState n ProgVar PropVar) := by
  refine ⟨fun s ↦ ?_⟩
  let π₀ : Prog n ProgVar PropVar := .test (.const ⊥)
  let π₁ : Prog n ProgVar PropVar := .test (.const ⊤)
  let ψ : Formula n ProgVar PropVar := (Formula.const ⊤).imp (.const ⊥)
  have hd10 : s.val (.box π₁ ψ) = ⊥ := by
    have h := s.valid_thm _ (mem_thm_iff.mpr (DLDerivable.ax (DLAxiom.d10 (.const ⊤) ψ)))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_imp, Valuation.apply_const, Valuation.apply_imp,
      Valuation.apply_const, Valuation.apply_const, LukChain.top_imp, LukChain.top_imp]
  have hd16_0 : s.val (.dia π₀ (.const ⊤)) = ⊥ := by
    have h := s.valid_thm _ (mem_thm_iff.mpr (DLDerivable.ax (DLAxiom.d16 (.const ⊥) (.const ⊤))))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_and, Valuation.apply_const, Valuation.apply_const, bot_inf_eq]
  have hd16_1 : s.val (.dia π₁ (.const ⊤)) = ⊤ := by
    have h := s.valid_thm _ (mem_thm_iff.mpr (DLDerivable.ax (DLAxiom.d16 (.const ⊤) (.const ⊤))))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_and, Valuation.apply_const, inf_idem]
  have hd7 : s.val (.box (.inter π₀ π₁) ψ) = ⊥ := by
    have h := s.valid_thm _ (mem_thm_iff.mpr (DLDerivable.ax (DLAxiom.d7 π₀ π₁ ψ)))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_and, Valuation.apply_imp, Valuation.apply_imp,
      hd16_0, hd16_1, hd10, LukChain.bot_imp, LukChain.top_imp, top_inf_eq]
  have hd13 : s.val (.dia (.inter π₀ π₁) (.const ⊤)) = ⊥ := by
    have h := s.valid_thm _ (mem_thm_iff.mpr (DLDerivable.ax (DLAxiom.d13 π₀ π₁ (.const ⊤))))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_and, hd16_0, hd16_1, bot_inf_eq]
  have hd4 : s.val (.box (.inter π₀ π₁) ψ) = ⊤ := by
    have h := s.valid_thm _ (mem_thm_iff.mpr
      (DLDerivable.ax (DLAxiom.d4 (.inter π₀ π₁) ⊥ (.const ⊤))))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_imp, hd13, Valuation.apply_const, LukChain.bot_imp]
  exact LukChain.bot_ne_top hn (hd7.symm.trans hd4)

/-- **Emptiness of the canonical state space for every `n ≥ 3` even after repairing `(D7)`**:
using only `(D4)`, `(D10)`, and `(D16)` on `c̄?` with `c = 1/(n-1)` forces `⊤ = c.neg < ⊤`. -/
theorem canonicalStateRepairedD7_empty (hn : 3 ≤ n) :
    IsEmpty (CanonicalStateRepairedD7 n ProgVar PropVar) := by
  refine ⟨fun s ↦ ?_⟩
  let c : LukChain n := ⟨⟨1, by omega⟩⟩
  let π : Prog n ProgVar PropVar := .test (.const c)
  have hcc : c.imp (c.imp ⊥) = ⊤ := by
    rw [LukChain.imp_eq_top_iff, LukChain.imp_bot, LukChain.le_iff_val, LukChain.val_neg]
    change 1 ≤ n - 1 - 1
    omega
  have hd10 : s.val (.box π ((Formula.const c).imp (.const ⊥))) = ⊤ := by
    have h := s.valid_ax _ (DLAxiomRepairedD7.d10 (.const c) ((Formula.const c).imp (.const ⊥)))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_imp, Valuation.apply_imp, Valuation.apply_const,
      Valuation.apply_const, hcc]
  have hd16 : s.val (.dia π (.const c)) = c := by
    have h := s.valid_ax _ (DLAxiomRepairedD7.d16 (.const c) (.const c))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_and, Valuation.apply_const, inf_idem]
  have hd4 : s.val (.box π ((Formula.const c).imp (.const ⊥))) = c.neg := by
    have h := s.valid_ax _ (DLAxiomRepairedD7.d4 π ⊥ (.const c))
    rw [Valuation.apply_iff_eq_top_iff] at h
    rw [h, Valuation.apply_imp, hd16, Valuation.apply_const, LukChain.imp_bot]
  have heq : (⊤ : LukChain n) = c.neg := hd10.symm.trans hd4
  have hv := congrArg (fun x : LukChain n ↦ x.toFin.val) heq
  rw [LukChain.val_top, LukChain.val_neg] at hv
  change n - 1 = n - 1 - 1 at hv
  omega

/-- **Refutation of Lemma 3** (`main.tex:298-303`): for every `n ≥ 2`,
`s(φ) = 1` for all `s ∈ S^n` holds vacuously for `φ = 0̄` (since `S^n = ∅`), yet `0̄ ∉ Thm_n`. -/
theorem lemma3_refuted (hn : 2 ≤ n) :
    ¬ (∀ φ : Formula n ProgVar PropVar,
      (∀ s : CanonicalState n ProgVar PropVar, s.val φ = ⊤) ↔
        φ ∈ Thm n ProgVar PropVar) := by
  intro hall
  have hEmpty := canonicalState_empty (n := n) (ProgVar := ProgVar) (PropVar := PropVar) hn
  have hvac : ∀ s : CanonicalState n ProgVar PropVar, s.val (.const ⊥) = ⊤ :=
    fun s ↦ hEmpty.elim s
  exact dl_not_derivable_bot hn (mem_thm_iff.mp ((hall (.const ⊥)).mp hvac))

/-- Equivalence relation `s ∼_Γ t` modulo a formula set `Γ` (`main.tex:280`). -/
def equivMod (Γ : Set (Formula n ProgVar PropVar))
    (s t : Valuation n ProgVar PropVar) : Prop :=
  ∀ φ ∈ Γ, s φ = t φ

/-- Setoid induced by `equivMod Γ` on any state type `S` equipped with `eval : S → Valuation`. -/
def filtrationSetoid {S : Type w} (eval : S → Valuation n ProgVar PropVar)
    (Γ : Set (Formula n ProgVar PropVar)) : Setoid S where
  r s t := equivMod Γ (eval s) (eval t)
  iseqv :=
    { refl := fun _ _ _ ↦ rfl
      symm := fun h φ hφ ↦ (h φ hφ).symm
      trans := fun h₁ h₂ φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ) }

/-- Quotient state space `S_Γ = { |s|_Γ | s ∈ S }` of a filtration through `Γ`
(`main.tex:282`). -/
abbrev QuotState {S : Type w} (eval : S → Valuation n ProgVar PropVar)
    (Γ : Set (Formula n ProgVar PropVar)) : Type w :=
  Quotient (filtrationSetoid eval Γ)

/-- For any finite set `Γ`, the filtrated quotient state space `QuotState eval Γ` is finite
(`main.tex:281-286`). -/
theorem quotState_finite {S : Type w} (eval : S → Valuation n ProgVar PropVar)
    {Γ : Set (Formula n ProgVar PropVar)} (hΓ : Γ.Finite) :
    Finite (QuotState eval Γ) := by
  have : Finite Γ := hΓ.to_subtype
  let f : QuotState eval Γ → (Γ → LukChain n) :=
    Quotient.lift (fun s φ ↦ eval s φ.1) (fun _ _ h ↦ funext fun φ ↦ h φ.1 φ.2)
  have hfin : Function.Injective f := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h s₁ =>
      induction q₂ using Quotient.inductionOn with
      | h s₂ =>
        apply Quotient.sound
        intro φ hφ
        exact congrFun h ⟨φ, hφ⟩
  exact Finite.of_injective f hfin

/-- Filtrated accessibility relation `E_Γ(π)(|s|_Γ, U)` on `QuotState eval Γ` (`main.tex:282`),
well-defined whenever `Γ` is Fischer–Ladner closed (hence closed under subformulas). -/
noncomputable def filtrationRel {S : Type w} (eval : S → Valuation n ProgVar PropVar)
    (Γ : Set (Formula n ProgVar PropVar)) (_hΓ : IsFLClosed Γ)
    (π : Prog n ProgVar PropVar) :
    QuotState eval Γ → Set (QuotState eval Γ) → LukChain n :=
  fun q U ↦
    Quotient.liftOn q
      (fun s ↦
        ⨅ (φ : Formula n ProgVar PropVar)
          (_ : Formula.box π φ ∈ Γ ∧ Formula.dia π φ ∈ Γ),
          ((eval s (.box π φ)).imp
              (⨅ t : { x : S // Quotient.mk (filtrationSetoid eval Γ) x ∈ U }, eval t.1 φ)) ⊓
          ((⨅ t : { x : S // Quotient.mk (filtrationSetoid eval Γ) x ∈ U }, eval t.1 φ).imp
              (eval s (.dia π φ))))
      (fun s₁ s₂ hs ↦ by
        refine iInf_congr fun φ ↦ iInf_congr fun hmem ↦ ?_
        rw [hs (.box π φ) hmem.1, hs (.dia π φ) hmem.2])

/-- Representative-independence of `filtrationRel` on quotient image sets `|T|_Γ`
(`main.tex:282`). -/
theorem filtrationRel_mk_image {S : Type w} (eval : S → Valuation n ProgVar PropVar)
    (Γ : Set (Formula n ProgVar PropVar)) (hΓ : IsFLClosed Γ)
    (π : Prog n ProgVar PropVar) (s : S) (T : Set S) :
    filtrationRel eval Γ hΓ π
      (Quotient.mk (filtrationSetoid eval Γ) s)
      ((Quotient.mk (filtrationSetoid eval Γ)) '' T) =
    ⨅ (φ : Formula n ProgVar PropVar)
      (_ : Formula.box π φ ∈ Γ ∧ Formula.dia π φ ∈ Γ),
      ((eval s (.box π φ)).imp (⨅ t : T, eval t.1 φ)) ⊓
      ((⨅ t : T, eval t.1 φ).imp (eval s (.dia π φ))) := by
  unfold filtrationRel
  change (⨅ (φ : Formula n ProgVar PropVar)
      (_ : Formula.box π φ ∈ Γ ∧ Formula.dia π φ ∈ Γ), _) = _
  refine iInf_congr fun φ ↦ iInf_congr fun hmem ↦ ?_
  have hφΓ : φ ∈ Γ := hΓ.box_sub hmem.1
  let U : Set (QuotState eval Γ) := (Quotient.mk (filtrationSetoid eval Γ)) '' T
  have hinf :
      (⨅ t : { x : S // Quotient.mk (filtrationSetoid eval Γ) x ∈ U }, eval t.1 φ) =
      (⨅ t : T, eval t.1 φ) := by
    apply le_antisymm
    · refine le_iInf fun t ↦ ?_
      exact iInf_le (fun x : { x : S // Quotient.mk (filtrationSetoid eval Γ) x ∈ U } ↦ eval x.1 φ)
        ⟨t.1, Set.mem_image_of_mem _ t.2⟩
    · refine le_iInf fun t ↦ ?_
      obtain ⟨t', ht'T, heq⟩ := t.2
      have hsim : equivMod Γ (eval t') (eval t.1) := Quotient.exact heq
      rw [← hsim φ hφΓ]
      exact iInf_le (fun x : T ↦ eval x.1 φ) ⟨t', ht'T⟩
  rw [hinf]

/-- Filtrated valuation `V_Γ(p)(|s|_Γ)` (`main.tex:282-285`), well-defined on `QuotState`. -/
noncomputable def filtrationVal {S : Type w} (eval : S → Valuation n ProgVar PropVar)
    (Γ : Set (Formula n ProgVar PropVar)) (p : PropVar) :
    QuotState eval Γ → LukChain n := by
  classical
  exact fun q ↦
    if hp : Formula.var p ∈ Γ then
      Quotient.liftOn q (fun s ↦ eval s (.var p)) (fun _ _ hs ↦ hs (.var p) hp)
    else ⊥

/-- **Counterexample to Lemma 2, Part 2** (`main.tex:294`) on a nonempty sound Kripke valuation
space: when `R(a) = ⊥` on a 1-state model, `ℐ(a, s, {s}) = ⊥` (witnessed by `φ = 1̄`), while
`⋀ { t(ψ) | s([a]ψ) = ⊤ ∧ s(⟨a⟩ψ) = ⊤ } = ⊤` because no formula satisfies `s(⟨a⟩ψ) = ⊤`. -/
theorem lemma2_part2_counterexample (hn : 2 ≤ n) (a : ProgVar) :
    let M : Model n ProgVar PropVar Unit :=
      { nonempty := ⟨()⟩, rel := fun _ _ _ ↦ ⊥, val := fun _ _ ↦ ⊥ }
    let eval : Unit → Valuation n ProgVar PropVar := fun u ↦ M.valAt u
    canonicalRelOn eval (.atomic a) () {()} ≠
      ⨅ (ψ : Formula n ProgVar PropVar)
        (_ : eval () (.box (.atomic a) ψ) = ⊤ ∧ eval () (.dia (.atomic a) ψ) = ⊤),
        ⨅ t : ({()} : Set Unit), eval t.1 ψ := by
  intro M eval heq
  have hlhs : canonicalRelOn eval (.atomic a) () {()} = ⊥ := by
    apply le_antisymm _ bot_le
    refine le_trans (iInf_le _ (.const ⊤)) (le_trans inf_le_right ?_)
    have hinf : (⨅ t : ({()} : Set Unit), eval t.1 (.const ⊤)) = ⊤ :=
      eq_top_iff.mpr (le_iInf fun t ↦ by rw [Valuation.apply_const])
    have hdia : eval () (.dia (.atomic a) (.const ⊤)) = ⊥ := by
      simp only [eval, Model.valAt_apply, evalFormula_dia]
      apply le_antisymm _ bot_le
      refine iSup_le fun T ↦ ?_
      have hrel : evalProg M (.atomic a) () T = ⊥ := by rw [evalProg_atomic]
      rw [hrel, LukChain.bot_odot]
    rw [hinf, hdia, LukChain.top_imp]
  have hrhs : (⨅ (ψ : Formula n ProgVar PropVar)
      (_ : eval () (.box (.atomic a) ψ) = ⊤ ∧ eval () (.dia (.atomic a) ψ) = ⊤),
      ⨅ t : ({()} : Set Unit), eval t.1 ψ) = ⊤ := by
    refine eq_top_iff.mpr (le_iInf fun ψ ↦ le_iInf fun hψ ↦ ?_)
    have hdia : eval () (.dia (.atomic a) ψ) = ⊥ := by
      simp only [eval, Model.valAt_apply, evalFormula_dia]
      apply le_antisymm _ bot_le
      refine iSup_le fun T ↦ ?_
      have hrel : evalProg M (.atomic a) () T = ⊥ := by rw [evalProg_atomic]
      rw [hrel, LukChain.bot_odot]
    exact False.elim (LukChain.bot_ne_top hn (hdia.symm.trans hψ.2))
  rw [hlhs, hrhs] at heq
  exact LukChain.bot_ne_top hn heq

/-- **Counterexample to Lemma 4, Part 3** (`main.tex:309`) on a nonempty sound 2-state Kripke
valuation space: with `Γ = flClosure {⟨a⟩p}`, `s_false(⟨a⟩p) = ⊤`, yet for `T = {true}`,
`E_Γ(a, |false|_Γ, |T|_Γ) ⊙ ⋀_{t ∈ T} t(p) = ⊥ < ⊤`. -/
theorem lemma4_part3_counterexample (hn : 2 ≤ n) (a : ProgVar) (p : PropVar) :
    let M : Model n ProgVar PropVar Bool :=
      { nonempty := ⟨false⟩
        rel := fun _ s T ↦ by
          classical
          exact if s = false ∧ T = {false} then ⊤ else ⊥
        val := fun _ b ↦ if b then ⊥ else ⊤ }
    let eval : Bool → Valuation n ProgVar PropVar := fun b ↦ M.valAt b
    let Γ : Set (Formula n ProgVar PropVar) := flClosure {Formula.dia (.atomic a) (.var p)}
    ¬ (eval false (.dia (.atomic a) (.var p)) ≤
        (filtrationRel eval Γ (flClosure_isFLClosed _) (.atomic a)
          (Quotient.mk (filtrationSetoid eval Γ) false)
          ((Quotient.mk (filtrationSetoid eval Γ)) '' ({true} : Set Bool))).odot
          (⨅ t : ({true} : Set Bool), eval t.1 (.var p))) := by
  intro M eval Γ hle
  have hdia : eval false (.dia (.atomic a) (.var p)) = ⊤ := by
    simp only [eval, Model.valAt_apply, evalFormula_dia]
    refine eq_top_iff.mpr (le_trans ?_ (le_iSup _ {false}))
    have hrel : evalProg M (.atomic a) false {false} = ⊤ := by
      classical
      simp [M]
    rw [hrel, iInf_singleton_eq, LukChain.top_odot]
    simp [M]
  have hinf : (⨅ t : ({true} : Set Bool), eval t.1 (.var p)) = ⊥ := by
    rw [iInf_singleton_eq (f := fun b ↦ eval b (.var p))]
    simp [eval, Model.valAt_apply, M]
  rw [hdia, hinf, LukChain.odot_bot] at hle
  exact LukChain.bot_ne_top hn (le_antisymm bot_le hle)

end CanonicalAndFiltration

section NonVacuity

/-- **Unconditional non-degenerate joint-hypothesis witness**: simultaneously inhabits the
nontrivial 3-element MV-chain `𝐋_3` (`⊥ < 1/2 < ⊤`), a non-Boolean 2-state `𝐋_3`-model with
intermediate transition degree `1/2`, a finite Fischer–Ladner closed set `Γ` inducing at least
two distinct filtrated quotient classes, and sound theorems of both `𝐏𝐋_3` and `𝐃𝐋_3`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (c : LukChain 3) (M : Model 3 Unit Unit Bool)
      (Γ : Set (Formula 3 Unit Unit)),
      (⊥ < c ∧ c < ⊤) ∧
      (evalProg M (.atomic ()) false {false, true} = c) ∧
      (IsFLClosed Γ ∧ Γ.Finite) ∧
      (Quotient.mk (filtrationSetoid (fun b ↦ M.valAt b) Γ) false ≠
        Quotient.mk (filtrationSetoid (fun b ↦ M.valAt b) Γ) true) ∧
      (PLDerivable (∅ : Set (Formula 3 Unit Unit))
        ((Formula.var ()).imp ((Formula.var ()).imp (.var ())))) ∧
      (DLDerivable (∅ : Set (Formula 3 Unit Unit)) (.box (.atomic ()) (.const ⊤))) := by
  classical
  let c : LukChain 3 := ⟨⟨1, by omega⟩⟩
  let M : Model 3 Unit Unit Bool :=
    { nonempty := ⟨false⟩
      rel := fun _ _ T ↦ if T = {false, true} then c else ⊥
      val := fun _ b ↦ if b then ⊥ else ⊤ }
  let Γ : Set (Formula 3 Unit Unit) := flClosure {Formula.box (.star (.atomic ())) (.var ())}
  have hc1 : (⊥ : LukChain 3) < c := by
    rw [LukChain.lt_iff_val, LukChain.val_bot]
    change 0 < 1
    omega
  have hc2 : c < ⊤ := by
    rw [LukChain.lt_iff_val, LukChain.val_top]
    change 1 < 3 - 1
    omega
  refine ⟨c, M, Γ, ⟨hc1, hc2⟩, by simp [M],
    ⟨flClosure_isFLClosed _, flClosure_singleton_finite _⟩, ?_,
    PLDerivable.ax (PLAxiom.luk1 _ _), DLDerivable.ax (DLAxiom.d1 (.atomic ()))⟩
  intro heq
  have hsim : equivMod Γ (M.valAt false) (M.valAt true) := Quotient.exact heq
  have hmem : Formula.var () ∈ Γ :=
    (flClosure_isFLClosed _).box_sub (subset_flClosure _ rfl)
  have hval := hsim (.var ()) hmem
  have h1 : M.valAt false (.var ()) = ⊤ := by simp [Model.valAt_apply, M]
  have h2 : M.valAt true (.var ()) = ⊥ := by simp [Model.valAt_apply, M]
  rw [h1, h2] at hval
  exact LukChain.bot_ne_top (by omega : 2 ≤ 3) hval.symm

end NonVacuity

end

end Papers.arxiv_2501_09285
