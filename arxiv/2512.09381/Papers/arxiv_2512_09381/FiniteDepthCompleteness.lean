module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames
public import Papers.arxiv_2512_09381.Semantics
public import Papers.arxiv_2512_09381.CanonicalModel
public import Mathlib.Data.Nat.Find

import PaperLib.Logic.ProofTheory.HilbertCompleteness

/-!
# Canonical Completeness and Finite-Depth Syntactic Equivalences (`arXiv:2512.09381`)

Canonical model Truth Lemma, canonicity of the finite-depth formula $bd_n$, syntactic equivalence
$\mathbf{GL}[n] = \mathbf{K4} + \neg\Diamond^n\top$, pointwise and cluster-minimum depth
functions (`worldDepth`, `clusterMinDepth`), and canonicity / Kripke completeness of all six
finite-depth monadic modal logics ($\mathbf{MGrz}[n]$, $\mathbf{MGrzB}[n]$,
$\mathbf{M}^+\mathbf{Grz}[n]$, $\mathbf{M}^+\mathbf{GrzB}[n]$, $\mathbf{MGL}[n]$,
$\mathbf{MGLB}[n]$) for $n \ge 1$.

## Main declarations

- `satisfies_canonicalModel_iff`, `canonicalFrame_depthLe_of_bd`: canonical model Truth Lemma and
  canonicity of $bd_n$.
- `unimodalDerives_uAxGL_of_k4_negDiaIterTop`, `unimodalDerives_unimodalBd_of_k4_negDiaIterTop`,
  `unimodalDerives_negDiaIterTop_of_gl_bd`, `unimodalLogic_gl_withDepth_eq`,
  `normalLogic_mgl_withDepth_eq`, `normalLogic_mglb_withDepth_eq`: syntactic equivalence
  $\mathbf{GL}[n] = \mathbf{K4} + \neg\Diamond^n\top$ and monadic liftings.
- `worldDepthPred`, `worldDepth`, `worldDepth_spec`, `worldDepth_lt_of_strict`,
  `worldDepth_le_of_rel`, `clusterMinDepth`, `clusterMinDepth_spec`, `clusterMinDepth_eq_of_E`,
  `clusterMinDepth_lt_of_Q_not_E`: pointwise and cluster-minimum depth API on bounded-depth frames.
- `canonicalFrame_isMGLFrame_of_bd`, `canonicalFrame_isMGLBFrame_of_bd`,
  `canonicalFrame_isMGrzFrame_of_bd`, `canonicalFrame_isMGrzBFrame_of_bd`,
  `canonicalFrame_hasCleanClusters_of_mplusgrz_bd`, `canonicalFrame_isMPlusGrzFrame_of_bd`,
  `canonicalFrame_isMPlusGrzBFrame_of_bd`: canonicity of finite-depth monadic logics.
- `complete_mgrz_depthLe`, `complete_mgrzb_depthLe`, `complete_mplusgrz_depthLe`,
  `complete_mplusgrzb_depthLe`, `complete_mgl_depthLe`, `complete_mglb_depthLe`: Kripke
  completeness for all six finite-depth monadic logics.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`
(`arXiv:2512.09381v4`):

- Section 3 (`\label{sec3}`, lines 570–588): syntactic equivalence
  $\mathbf{GL}[n] = \mathbf{K4} + \neg\Diamond^n\top$ (`unimodalLogic_gl_withDepth_eq`).
- Section 3 (`\label{locally_finite}`, lines 730–740): canonical completeness and depth analysis
  supporting local tabularity of $\mathbf{MGrz}[n]$ and $\mathbf{MGL}[n]$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

universe u

/-! ### Canonical Model Truth Lemma and Canonicity of $bd_n$ -/

section CanonicalTruthAndBd

/-- Canonical Model Truth Lemma: a formula holds at a world `x` of the canonical 2-frame under the
canonical valuation iff it belongs to `x.carrier`. -/
theorem satisfies_canonicalModel_iff {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (x : MaxConsistent A) (φ : Formula ℕ) :
    φ.Satisfies (canonicalFrame A hS5) (canonicalVal A) x ↔ φ ∈ x.carrier := by
  induction φ generalizing x with
  | var p => rfl
  | bot => exact ⟨False.elim, x.bot_notMem⟩
  | imp φ ψ ihφ ihψ =>
    exact (imp_congr (ihφ x) (ihψ x)).trans (MaxConsistent.imp_mem_iff x φ ψ).symm
  | box φ ih =>
    exact (forall₂_congr fun y _ ↦ ih y).trans (box_mem_iff_forall_canonicalR x φ).symm
  | all φ ih =>
    exact (forall₂_congr fun y _ ↦ ih y).trans (all_mem_iff_forall_canonicalE x φ).symm

private lemma exists_sep_of_not_canonicalR {A : Set (Formula ℕ)} {x y : MaxConsistent A}
    (h : ¬ canonicalR A x y) : ∃ α : Formula ℕ, α.box ∈ x.carrier ∧ α ∉ y.carrier := by
  rw [canonicalR_iff] at h
  push Not at h
  exact h

private lemma not_mem_subst_bd_of_strictChain {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {n : ℕ} (c : Fin (n + 1) → MaxConsistent A) (hc : (canonicalFrame A hS5).IsStrictChain c) :
    ∃ σ : ℕ → Formula ℕ, ∀ m : ℕ, 1 ≤ m → ∀ hm : m ≤ n,
      (bd m).subst σ ∉ (c ⟨n - m, by omega⟩).carrier := by
  have hsep : ∀ i : Fin n, ∃ α : Formula ℕ,
      α.box ∈ (c ⟨i.1 + 1, by omega⟩).carrier ∧ α ∉ (c ⟨i.1, by omega⟩).carrier := fun i ↦
    exists_sep_of_not_canonicalR (hc i.1 (by omega)).2
  let α : Fin n → Formula ℕ := fun i ↦ (hsep i).choose
  have hα : ∀ i : Fin n,
      (α i).box ∈ (c ⟨i.1 + 1, by omega⟩).carrier ∧ α i ∉ (c ⟨i.1, by omega⟩).carrier :=
    fun i ↦ (hsep i).choose_spec
  let σ : ℕ → Formula ℕ := fun k ↦
    if h : 1 ≤ k ∧ k ≤ n then α ⟨n - k, by omega⟩ else .bot
  refine ⟨σ, fun m hm1 hmn ↦ ?_⟩
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      have hσ1 : σ 1 = α ⟨n - 1, by omega⟩ := by simp [σ, hmn]
      have hstep : canonicalR A (c ⟨n - 1, by omega⟩) (c ⟨n, by omega⟩) := by
        have h' : canonicalR A (c ⟨n - 1, by omega⟩) (c ⟨n - 1 + 1, by omega⟩) :=
          (hc (n - 1) (by omega)).1
        simpa [Nat.sub_add_cancel hmn] using h'
      have hbox : (α ⟨n - 1, by omega⟩).box ∈ (c ⟨n, by omega⟩).carrier := by
        simpa [Nat.sub_add_cancel hmn] using (hα ⟨n - 1, by omega⟩).1
      have hdia : (α ⟨n - 1, by omega⟩).box.dia ∈ (c ⟨n - 1, by omega⟩).carrier :=
        (dia_mem_iff_exists_canonicalR _ _).mpr ⟨c ⟨n, by omega⟩, hstep, hbox⟩
      intro hmem
      rw [bd_one, Formula.subst_imp, Formula.subst_dia, Formula.subst_box,
        Formula.subst_var, hσ1, MaxConsistent.imp_mem_iff] at hmem
      exact (hα ⟨n - 1, by omega⟩).2 (hmem hdia)
    | succ k =>
      have hih : (bd (k + 1)).subst σ ∉ (c ⟨n - (k + 1), by omega⟩).carrier :=
        ih (Nat.succ_pos k) (by omega)
      have hσ : σ (k + 2) = α ⟨n - (k + 2), by omega⟩ := by simp [σ, hmn]
      have hidx : n - (k + 2) + 1 = n - (k + 1) := by omega
      have hstep : canonicalR A (c ⟨n - (k + 2), by omega⟩) (c ⟨n - (k + 1), by omega⟩) := by
        have h' : canonicalR A (c ⟨n - (k + 2), by omega⟩) (c ⟨n - (k + 2) + 1, by omega⟩) :=
          (hc (n - (k + 2)) (by omega)).1
        simpa [hidx] using h'
      have hbox : (α ⟨n - (k + 2), by omega⟩).box ∈ (c ⟨n - (k + 1), by omega⟩).carrier := by
        simpa [hidx] using (hα ⟨n - (k + 2), by omega⟩).1
      have hdia : ((α ⟨n - (k + 2), by omega⟩).box.and ((bd (k + 1)).subst σ).neg).dia ∈
          (c ⟨n - (k + 2), by omega⟩).carrier := by
        refine (dia_mem_iff_exists_canonicalR _ _).mpr ⟨c ⟨n - (k + 1), by omega⟩, hstep, ?_⟩
        rw [MaxConsistent.and_mem_iff, MaxConsistent.neg_mem_iff]
        exact ⟨hbox, hih⟩
      intro hmem
      simp only [bd_add_two, Formula.subst_imp, Formula.subst_dia, Formula.subst_and,
        Formula.subst_box, Formula.subst_neg, Formula.subst_var, hσ,
        MaxConsistent.imp_mem_iff] at hmem
      exact (hα ⟨n - (k + 2), by omega⟩).2 (hmem hdia)

private lemma exists_strictChain_of_not_mem_subst_bd {A : Set (Formula ℕ)}
    (hS5 : S5AllAxioms ⊆ A) (σ : ℕ → Formula ℕ) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {z : MaxConsistent A},
      (bd m).subst σ ∉ z.carrier →
      ∃ c : Fin (m + 1) → MaxConsistent A,
        c 0 = z ∧ (canonicalFrame A hS5).IsStrictChain c
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, z, hnot => by
    simp only [bd_one, Formula.subst_imp, Formula.subst_dia, Formula.subst_box,
      Formula.subst_var, MaxConsistent.imp_mem_iff, not_imp] at hnot
    obtain ⟨hdia, hnot1⟩ := hnot
    obtain ⟨y, hzy, hybox⟩ := (dia_mem_iff_exists_canonicalR z _).mp hdia
    have hnyz : ¬ canonicalR A y z := fun hyz ↦ hnot1 (hyz _ hybox)
    refine ⟨fun i ↦ if i.1 = 0 then z else y, rfl, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨hzy, hnyz⟩
  | m + 2, _, z, hnot => by
    simp only [bd_add_two, Formula.subst_imp, Formula.subst_dia, Formula.subst_and,
      Formula.subst_box, Formula.subst_neg, Formula.subst_var,
      MaxConsistent.imp_mem_iff, not_imp] at hnot
    obtain ⟨hdia, hnot2⟩ := hnot
    obtain ⟨y, hzy, hyand⟩ := (dia_mem_iff_exists_canonicalR z _).mp hdia
    rw [MaxConsistent.and_mem_iff, MaxConsistent.neg_mem_iff] at hyand
    obtain ⟨hybox, hynotbd⟩ := hyand
    have hnyz : ¬ canonicalR A y z := fun hyz ↦ hnot2 (hyz _ hybox)
    obtain ⟨c', hc'0, hc'⟩ :=
      exists_strictChain_of_not_mem_subst_bd hS5 σ (Nat.succ_pos m) hynotbd
    let c : Fin (m + 3) → MaxConsistent A :=
      fun i ↦ if h : i.1 = 0 then z else c' ⟨i.1 - 1, by omega⟩
    refine ⟨c, rfl, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      have hc0 : c ⟨0, Nat.lt_of_succ_lt hi⟩ = z := rfl
      have hc1 : c ⟨1, hi⟩ = y := by simpa [c] using hc'0
      rw [hc0, hc1]
      exact ⟨hzy, hnyz⟩
    | succ j =>
      have hij : j + 1 < m + 2 := Nat.lt_of_succ_lt_succ hi
      have hcL : c ⟨j + 1, Nat.lt_of_succ_lt hi⟩ = c' ⟨j, Nat.lt_of_succ_lt hij⟩ := by simp [c]
      have hcR : c ⟨j + 2, hi⟩ = c' ⟨j + 1, hij⟩ := by simp [c]
      rw [hcL, hcR]
      exact hc' j hij

/-- Canonicity of $bd_n$: for any axiom set `A ⊇ S5AllAxioms` deriving `bd n` ($n \ge 1$), the
canonical 2-frame has depth at most $n$. -/
theorem canonicalFrame_depthLe_of_bd {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) {n : ℕ}
    (hn : 1 ≤ n) (hbd : Derives A (bd n)) : (canonicalFrame A hS5).DepthLe n := by
  intro k c hc
  by_contra hgt
  have hnk : n + 1 ≤ k := by omega
  let c' : Fin (n + 1) → MaxConsistent A := fun i ↦ c ⟨i.1, Nat.lt_of_lt_of_le i.2 hnk⟩
  have hc' : (canonicalFrame A hS5).IsStrictChain c' :=
    fun i hi ↦ hc i (Nat.lt_of_lt_of_le hi hnk)
  obtain ⟨σ, hσ⟩ := not_mem_subst_bd_of_strictChain hS5 c' hc'
  exact hσ n hn le_rfl ((c' ⟨n - n, by omega⟩).mem_of_derives (Derives.subst σ hbd))

end CanonicalTruthAndBd

/-! ### Syntactic Equivalence $\mathbf{GL}[n] = \mathbf{K4} + \neg\Diamond^n\top$ -/

section GLFiniteDepthEquivalence

private def upv {α : Type*} (a : α) : PropForm α := .var a
private def uenv2 {α : Type*} (x y : α) : Fin 2 → α | 0 => x | 1 => y
private def uenv3 {α : Type*} (x y z : α) : Fin 3 → α | 0 => x | 1 => y | 2 => z
private def propToUni {α : Type*} (env : α → UnimodalFormula ℕ) :
    PropForm α → UnimodalFormula ℕ
  | .var a => env a | .bot => .bot
  | .imp φ ψ => (propToUni env φ).imp (propToUni env ψ)

private lemma propToUni_neg {α : Type*} (env : α → UnimodalFormula ℕ) (φ : PropForm α) :
    propToUni env φ.neg = (propToUni env φ).neg := by
  rw [PropForm.neg_def, UnimodalFormula.neg_def]; rfl
private lemma propToUni_and {α : Type*} (env : α → UnimodalFormula ℕ) (φ ψ : PropForm α) :
    propToUni env (φ.and ψ) = (propToUni env φ).and (propToUni env ψ) := by
  rw [PropForm.and_def, UnimodalFormula.and_def, UnimodalFormula.neg_def,
    UnimodalFormula.neg_def]; rfl

private lemma uni_of_hilbert {A : Set (UnimodalFormula ℕ)} {α : Type*}
    (env : α → UnimodalFormula ℕ) {p : PropForm α} (d : HilbertDeriv ∅ p) :
    UnimodalDerives A (propToUni env p) := by
  induction d with
  | ax h => exact False.elim h | k _ _ => exact .k _ _ | s _ _ _ => exact .s _ _ _
  | dne _ => exact .dne _ | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma utaut1 {A : Set (UnimodalFormula ℕ)} (φ : UnimodalFormula ℕ) (p : PropForm (Fin 1))
    (h : ∀ a : Bool, p.eval (fun _ ↦ a) = true) : UnimodalDerives A (propToUni (fun _ ↦ φ) p) := by
  obtain ⟨d⟩ := (PropForm.hilbertProves_iff_semanticEntails ∅ p).mpr
    (PropForm.semanticEntails_iff.mpr fun v _ ↦ by
      rw [show v = fun _ ↦ v 0 from funext fun | 0 => rfl]; exact h (v 0))
  exact uni_of_hilbert _ d

private lemma utaut2 {A : Set (UnimodalFormula ℕ)} (φ ψ : UnimodalFormula ℕ)
    (p : PropForm (Fin 2)) (h : ∀ a b : Bool, p.eval (uenv2 a b) = true) :
    UnimodalDerives A (propToUni (uenv2 φ ψ) p) := by
  obtain ⟨d⟩ := (PropForm.hilbertProves_iff_semanticEntails ∅ p).mpr
    (PropForm.semanticEntails_iff.mpr fun v _ ↦ by
      rw [show v = uenv2 (v 0) (v 1) from funext fun | 0 => rfl | 1 => rfl]; exact h (v 0) (v 1))
  exact uni_of_hilbert _ d

private lemma utaut3 {A : Set (UnimodalFormula ℕ)} (φ ψ χ : UnimodalFormula ℕ)
    (p : PropForm (Fin 3)) (h : ∀ a b c : Bool, p.eval (uenv3 a b c) = true) :
    UnimodalDerives A (propToUni (uenv3 φ ψ χ) p) := by
  obtain ⟨d⟩ := (PropForm.hilbertProves_iff_semanticEntails ∅ p).mpr
    (PropForm.semanticEntails_iff.mpr fun v _ ↦ by
      rw [show v = uenv3 (v 0) (v 1) (v 2) from funext fun | 0 => rfl | 1 => rfl | 2 => rfl]
      exact h (v 0) (v 1) (v 2))
  exact uni_of_hilbert _ d

private lemma ucontrapose {A : Set (UnimodalFormula ℕ)} {φ ψ : UnimodalFormula ℕ}
    (h : UnimodalDerives A (φ.imp ψ)) : UnimodalDerives A (ψ.neg.imp φ.neg) :=
  .mp (by
    simpa [uenv2, upv, propToUni, propToUni_neg] using
      utaut2 (A := A) φ ψ (((upv 0).imp (upv 1)).imp ((upv 1).neg.imp (upv 0).neg)) (by decide)) h
private lemma udiamond_mono {A : Set (UnimodalFormula ℕ)} {φ ψ : UnimodalFormula ℕ}
    (h : UnimodalDerives A (φ.imp ψ)) : UnimodalDerives A (φ.diamond.imp ψ.diamond) := by
  rw [UnimodalFormula.diamond_def, UnimodalFormula.diamond_def]
  exact ucontrapose (UnimodalDerives.box_mono (ucontrapose h))
private lemma unn_imp {A : Set (UnimodalFormula ℕ)} (φ : UnimodalFormula ℕ) :
    UnimodalDerives A (φ.imp φ.neg.neg) := by
  simpa [upv, propToUni, propToUni_neg] using
    utaut1 (A := A) φ ((upv 0).imp (upv 0).neg.neg) (by decide)
private lemma uimp_neg_imp {A : Set (UnimodalFormula ℕ)} (φ ψ : UnimodalFormula ℕ) :
    UnimodalDerives A (φ.imp (φ.neg.imp ψ)) := by
  simpa [uenv2, upv, propToUni, propToUni_neg] using
    utaut2 (A := A) φ ψ ((upv 0).imp ((upv 0).neg.imp (upv 1))) (by decide)
private lemma uimp_and {A : Set (UnimodalFormula ℕ)} {χ φ ψ : UnimodalFormula ℕ}
    (h₁ : UnimodalDerives A (χ.imp φ)) (h₂ : UnimodalDerives A (χ.imp ψ)) :
    UnimodalDerives A (χ.imp (φ.and ψ)) :=
  .mp (.mp (by
    simpa [uenv3, upv, propToUni, propToUni_and] using utaut3 (A := A) χ φ ψ
      (((upv 0).imp (upv 1)).imp (((upv 0).imp (upv 2)).imp ((upv 0).imp ((upv 1).and (upv 2)))))
      (by decide)) h₁) h₂
private lemma uand_left {A : Set (UnimodalFormula ℕ)} (φ ψ : UnimodalFormula ℕ) :
    UnimodalDerives A ((φ.and ψ).imp φ) := by
  simpa [uenv2, upv, propToUni, propToUni_and] using
    utaut2 (A := A) φ ψ (((upv 0).and (upv 1)).imp (upv 0)) (by decide)
private lemma uand_right {A : Set (UnimodalFormula ℕ)} (φ ψ : UnimodalFormula ℕ) :
    UnimodalDerives A ((φ.and ψ).imp ψ) := by
  simpa [uenv2, upv, propToUni, propToUni_and] using
    utaut2 (A := A) φ ψ (((upv 0).and (upv 1)).imp (upv 1)) (by decide)

private lemma unimodalDerives_negDiaIterTop_imp_boxIterBot (A : Set (UnimodalFormula ℕ)) :
    ∀ k : ℕ, UnimodalDerives A
      ((UnimodalFormula.diamondIter k .top).neg.imp (UnimodalFormula.boxIter k .bot))
  | 0 => by
    rw [UnimodalFormula.diamondIter_zero, UnimodalFormula.boxIter_zero, UnimodalFormula.top_def]
    simpa [propToUni, propToUni_neg] using
      utaut1 (A := A) .bot (PropForm.bot.neg.neg.imp .bot) (by decide)
  | k + 1 => by
    rw [UnimodalFormula.diamondIter_succ, UnimodalFormula.diamond_def, UnimodalFormula.boxIter_succ]
    exact UnimodalDerives.imp_trans (.dne _)
      (UnimodalDerives.box_mono (unimodalDerives_negDiaIterTop_imp_boxIterBot A k))

private lemma unimodalDerives_boxIterBot_imp_negDiaIterTop (A : Set (UnimodalFormula ℕ)) :
    ∀ k : ℕ, UnimodalDerives A
      ((UnimodalFormula.boxIter k .bot).imp (UnimodalFormula.diamondIter k .top).neg)
  | 0 => by
    rw [UnimodalFormula.diamondIter_zero, UnimodalFormula.boxIter_zero, UnimodalFormula.top_def]
    simpa [propToUni, propToUni_neg] using
      utaut1 (A := A) .bot (PropForm.bot.imp PropForm.bot.neg.neg) (by decide)
  | k + 1 => by
    rw [UnimodalFormula.diamondIter_succ, UnimodalFormula.diamond_def, UnimodalFormula.boxIter_succ]
    exact UnimodalDerives.imp_trans
      (UnimodalDerives.box_mono (unimodalDerives_boxIterBot_imp_negDiaIterTop A k)) (unn_imp _)

private lemma unimodalDerives_k4_loeb_step {A : Set (UnimodalFormula ℕ)}
    (h4 : UnimodalDerives A (uAx4 0)) (p : UnimodalFormula ℕ) :
    ∀ k : ℕ, UnimodalDerives A
      (((p.box.imp p).box).imp ((UnimodalFormula.boxIter k .bot).imp p.box))
  | 0 => by
    rw [UnimodalFormula.boxIter_zero]
    simpa [uenv2, upv, propToUni] using
      utaut2 (A := A) (p.box.imp p).box p.box ((upv 0).imp (PropForm.bot.imp (upv 1))) (by decide)
  | k + 1 => by
    let H : UnimodalFormula ℕ := (p.box.imp p).box
    let B : UnimodalFormula ℕ := UnimodalFormula.boxIter k .bot
    have hH4 : UnimodalDerives A (H.imp H.box) := by
      simpa [uAx4_def, H] using UnimodalDerives.subst (fun _ ↦ p.box.imp p) h4
    have hTrans : UnimodalDerives A ((B.imp p.box).imp ((p.box.imp p).imp (B.imp p))) := by
      simpa [uenv3, upv, propToUni] using utaut3 (A := A) B p.box p
        (((upv 0).imp (upv 1)).imp (((upv 1).imp (upv 2)).imp ((upv 0).imp (upv 2)))) (by decide)
    have hH_box : UnimodalDerives A (H.imp (B.imp p).box) :=
      .mp (by
        simpa [uenv2, upv, propToUni] using utaut2 (A := A) H (B.imp p).box
          (((upv 0).imp ((upv 0).imp (upv 1))).imp ((upv 0).imp (upv 1))) (by decide))
        (UnimodalDerives.imp_trans (UnimodalDerives.imp_trans hH4
          (UnimodalDerives.box_mono (unimodalDerives_k4_loeb_step h4 p k)))
          (UnimodalDerives.imp_trans (UnimodalDerives.box_mono hTrans)
            (.boxK (p.box.imp p) (B.imp p))))
    rw [UnimodalFormula.boxIter_succ]; exact UnimodalDerives.imp_trans hH_box (.boxK B p)

/-- In $\mathbf{K4} + \neg\Diamond^n\top$, the Gödel–Löb axiom $\mathrm{GL}$ is derivable. -/
theorem unimodalDerives_uAxGL_of_k4_negDiaIterTop (n : ℕ) :
    UnimodalDerives (K4Axioms ∪ {unimodalNegDiaIterTop n}) (uAxGL 0) := by
  have h4 : UnimodalDerives (K4Axioms ∪ {unimodalNegDiaIterTop n}) (uAx4 0) :=
    .ax (Or.inl (by simp [K4Axioms_def]))
  have hboxBot : UnimodalDerives (K4Axioms ∪ {unimodalNegDiaIterTop n})
      (UnimodalFormula.boxIter n .bot) :=
    .mp (unimodalDerives_negDiaIterTop_imp_boxIterBot _ n)
      (by simpa [unimodalNegDiaIterTop_def] using
        (UnimodalDerives.ax (Or.inr rfl) :
          UnimodalDerives (K4Axioms ∪ {unimodalNegDiaIterTop n}) (unimodalNegDiaIterTop n)))
  rw [uAxGL_eq]
  exact .mp (.mp (by
    simpa [uenv3, upv, propToUni] using
      utaut3 (A := K4Axioms ∪ {unimodalNegDiaIterTop n})
        ((UnimodalFormula.box (.var 0)).imp (.var 0)).box
        (UnimodalFormula.boxIter n .bot) (UnimodalFormula.box (.var 0))
        (((upv 0).imp ((upv 1).imp (upv 2))).imp ((upv 1).imp ((upv 0).imp (upv 2))))
        (by decide)) (unimodalDerives_k4_loeb_step h4 (.var 0) n)) hboxBot

private lemma unimodalDerives_boxIterBot_imp_unimodalBd (A : Set (UnimodalFormula ℕ)) :
    ∀ {n : ℕ}, 1 ≤ n → UnimodalDerives A ((UnimodalFormula.boxIter n .bot).imp (unimodalBd n))
  | 0, hn => absurd hn (by omega)
  | 1, _ => by
    rw [UnimodalFormula.boxIter_succ, UnimodalFormula.boxIter_zero, unimodalBd_one,
      UnimodalFormula.diamond_def]
    have hbot : UnimodalDerives A
        ((.bot : UnimodalFormula ℕ).imp (UnimodalFormula.box (.var 1)).neg) := by
      simpa [upv, propToUni, propToUni_neg] using
        utaut1 (A := A) (UnimodalFormula.box (.var 1)) (PropForm.bot.imp (upv 0).neg) (by decide)
    exact UnimodalDerives.imp_trans (UnimodalDerives.box_mono hbot) (uimp_neg_imp _ _)
  | m + 2, _ => by
    have hstep : UnimodalDerives A ((unimodalBd (m + 1)).imp
        ((UnimodalFormula.box (.var (m + 2))).and (unimodalBd (m + 1)).neg).neg) := by
      simpa [uenv2, upv, propToUni, propToUni_neg, propToUni_and] using
        utaut2 (A := A) (unimodalBd (m + 1)) (UnimodalFormula.box (.var (m + 2)))
          ((upv 0).imp ((upv 1).and (upv 0).neg).neg) (by decide)
    have h1 := UnimodalDerives.imp_trans
      (unimodalDerives_boxIterBot_imp_unimodalBd A (Nat.succ_pos m)) hstep
    rw [UnimodalFormula.boxIter_succ, unimodalBd_add_two, UnimodalFormula.diamond_def]
    exact UnimodalDerives.imp_trans (UnimodalDerives.box_mono h1) (uimp_neg_imp _ _)

/-- For every $n \ge 1$, the bounded-depth formula `unimodalBd n` is derivable in
$\mathbf{K4} + \neg\Diamond^n\top$. -/
theorem unimodalDerives_unimodalBd_of_k4_negDiaIterTop {n : ℕ} (hn : 1 ≤ n) :
    UnimodalDerives (K4Axioms ∪ {unimodalNegDiaIterTop n}) (unimodalBd n) :=
  .mp (unimodalDerives_boxIterBot_imp_unimodalBd _ hn)
    (.mp (unimodalDerives_negDiaIterTop_imp_boxIterBot _ n)
      (by simpa [unimodalNegDiaIterTop_def] using
        (UnimodalDerives.ax (Or.inr rfl) :
          UnimodalDerives (K4Axioms ∪ {unimodalNegDiaIterTop n}) (unimodalNegDiaIterTop n))))

private lemma unimodalDerives_gl_dia_and_box_neg {A : Set (UnimodalFormula ℕ)}
    (hGL : UnimodalDerives A (uAxGL 0)) (φ : UnimodalFormula ℕ) :
    UnimodalDerives A (φ.diamond.imp (φ.and φ.neg.box).diamond) := by
  have hsub : UnimodalDerives A ((φ.neg.box.imp φ.neg).box.imp φ.neg.box) := by
    simpa [uAxGL_eq] using UnimodalDerives.subst (fun _ ↦ φ.neg) hGL
  have htaut : UnimodalDerives A ((φ.and φ.neg.box).neg.imp (φ.neg.box.imp φ.neg)) := by
    simpa [uenv2, upv, propToUni, propToUni_neg, propToUni_and] using
      utaut2 (A := A) φ φ.neg.box (((upv 0).and (upv 1)).neg.imp ((upv 1).imp (upv 0).neg))
        (by decide)
  rw [UnimodalFormula.diamond_def, UnimodalFormula.diamond_def]
  exact ucontrapose (UnimodalDerives.imp_trans (UnimodalDerives.box_mono htaut) hsub)

private lemma unimodalDerives_dia_dia_imp_dia_of_uAx4 {A : Set (UnimodalFormula ℕ)}
    (h4 : UnimodalDerives A (uAx4 0)) (φ : UnimodalFormula ℕ) :
    UnimodalDerives A (φ.diamond.diamond.imp φ.diamond) := by
  have h4' : UnimodalDerives A (φ.neg.box.imp φ.neg.box.box) := by
    simpa [uAx4_def] using UnimodalDerives.subst (fun _ ↦ φ.neg) h4
  rw [UnimodalFormula.diamond_def, UnimodalFormula.diamond_def]
  exact ucontrapose (UnimodalDerives.imp_trans h4' (UnimodalDerives.box_mono (unn_imp _)))

private lemma unimodalDerives_gl_diaIterTop_imp_neg_subst_bd {A : Set (UnimodalFormula ℕ)}
    (hGL : UnimodalDerives A (uAxGL 0)) :
    ∀ {m : ℕ}, 1 ≤ m →
      UnimodalDerives A ((UnimodalFormula.diamondIter m .top).imp
        (unimodalSubst (fun k ↦ UnimodalFormula.boxIter (k - 1) .bot) (unimodalBd m)).neg)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    rw [UnimodalFormula.diamondIter_succ, UnimodalFormula.diamondIter_zero, unimodalBd_one,
      unimodalSubst_imp, unimodalSubst_diamond, unimodalSubst_box, unimodalSubst_var]
    simp only [Nat.sub_self, UnimodalFormula.boxIter_zero]
    have h1 : UnimodalDerives A (((UnimodalFormula.top : UnimodalFormula ℕ).neg).imp .bot) := by
      rw [UnimodalFormula.top_def]
      simpa [propToUni, propToUni_neg] using
        utaut1 (A := A) .bot (PropForm.bot.neg.neg.imp .bot) (by decide)
    have htail : UnimodalDerives A
        ((UnimodalFormula.box .bot).diamond.imp
          ((UnimodalFormula.box .bot).diamond.imp .bot).neg) := by
      simpa [upv, propToUni, propToUni_neg] using
        utaut1 (A := A) (UnimodalFormula.box .bot).diamond
          ((upv 0).imp ((upv 0).imp .bot).neg) (by decide)
    exact UnimodalDerives.imp_trans (unimodalDerives_gl_dia_and_box_neg hGL .top)
      (UnimodalDerives.imp_trans (udiamond_mono
        (UnimodalDerives.imp_trans (uand_right _ _) (UnimodalDerives.box_mono h1))) htail)
  | m + 2, _ => by
    let σ : ℕ → UnimodalFormula ℕ := fun k ↦ UnimodalFormula.boxIter (k - 1) .bot
    have h4 : UnimodalDerives A (uAx4 0) :=
      UnimodalDerives.of_ax_derives (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hGL)
        unimodalDerives_uAx4_of_gl
    have hinner := uimp_and
      (UnimodalDerives.imp_trans (uand_right _ _)
        (UnimodalDerives.box_mono (unimodalDerives_negDiaIterTop_imp_boxIterBot A (m + 1))))
      (UnimodalDerives.imp_trans (uand_left _ _)
        (unimodalDerives_gl_diaIterTop_imp_neg_subst_bd hGL (Nat.succ_pos m)))
    have hprem : UnimodalDerives A ((UnimodalFormula.diamondIter (m + 2) .top).imp
        ((UnimodalFormula.boxIter (m + 1) .bot).box.and
          (unimodalSubst σ (unimodalBd (m + 1))).neg).diamond) := by
      rw [UnimodalFormula.diamondIter_succ]
      exact UnimodalDerives.imp_trans (unimodalDerives_gl_dia_and_box_neg hGL _)
        (udiamond_mono hinner)
    have hnotconcl : UnimodalDerives A ((UnimodalFormula.diamondIter (m + 2) .top).imp
        (UnimodalFormula.boxIter (m + 1) .bot).neg) := by
      have hdrop : UnimodalDerives A ((UnimodalFormula.diamondIter (m + 2) .top).imp
          (UnimodalFormula.diamondIter (m + 1) .top)) := by
        rw [UnimodalFormula.diamondIter_succ, UnimodalFormula.diamondIter_succ]
        exact unimodalDerives_dia_dia_imp_dia_of_uAx4 h4 _
      exact UnimodalDerives.imp_trans hdrop
        (UnimodalDerives.imp_trans (unn_imp _)
          (ucontrapose (unimodalDerives_boxIterBot_imp_negDiaIterTop A (m + 1))))
    have hmerge : UnimodalDerives A ((UnimodalFormula.diamondIter (m + 2) .top).imp
        (((UnimodalFormula.boxIter (m + 1) .bot).box.and
          (unimodalSubst σ (unimodalBd (m + 1))).neg).diamond.imp
          (UnimodalFormula.boxIter (m + 1) .bot)).neg) :=
      .mp (.mp (by
        simpa [uenv3, upv, propToUni, propToUni_neg] using
          utaut3 (A := A) (UnimodalFormula.diamondIter (m + 2) .top)
            ((UnimodalFormula.boxIter (m + 1) .bot).box.and
              (unimodalSubst σ (unimodalBd (m + 1))).neg).diamond
            (UnimodalFormula.boxIter (m + 1) .bot)
            (((upv 0).imp (upv 1)).imp
              (((upv 0).imp (upv 2).neg).imp ((upv 0).imp ((upv 1).imp (upv 2)).neg)))
            (by decide)) hprem) hnotconcl
    simpa [σ, unimodalBd_add_two, unimodalSubst_imp, unimodalSubst_diamond, unimodalSubst_and,
      unimodalSubst_box, unimodalSubst_neg, unimodalSubst_var] using hmerge

/-- For every $n \ge 1$, $\neg\Diamond^n\top$ is derivable in $\mathbf{GL}[n]$. -/
theorem unimodalDerives_negDiaIterTop_of_gl_bd {n : ℕ} (hn : 1 ≤ n) :
    UnimodalDerives (unimodalWithDepth GLAxioms n) (unimodalNegDiaIterTop n) := by
  have hGL : UnimodalDerives (unimodalWithDepth GLAxioms n) (uAxGL 0) :=
    .ax (Or.inl (by simp [GLAxioms_def]))
  let σ : ℕ → UnimodalFormula ℕ := fun k ↦ UnimodalFormula.boxIter (k - 1) .bot
  rw [unimodalNegDiaIterTop_def]
  exact .mp (ucontrapose (unimodalDerives_gl_diaIterTop_imp_neg_subst_bd hGL hn))
    (.mp (unn_imp _) (.subst σ (.ax (Or.inr rfl))))

/-- Syntactic equivalence $\mathbf{GL}[n] = \mathbf{K4} + \neg\Diamond^n\top$ for every $n \ge 1$.
-/
theorem unimodalLogic_gl_withDepth_eq {n : ℕ} (hn : 1 ≤ n) :
    UnimodalLogic (unimodalWithDepth GLAxioms n) =
      UnimodalLogic (K4Axioms ∪ {unimodalNegDiaIterTop n}) := by
  refine Set.Subset.antisymm (fun _ hφ ↦ UnimodalDerives.of_ax_derives (fun ψ hψ ↦ ?_) hφ)
    (fun _ hφ ↦ UnimodalDerives.of_ax_derives (fun ψ hψ ↦ ?_) hφ)
  · rw [unimodalWithDepth_def, GLAxioms_def] at hψ
    rcases hψ with rfl | rfl
    exacts [unimodalDerives_uAxGL_of_k4_negDiaIterTop n,
      unimodalDerives_unimodalBd_of_k4_negDiaIterTop hn]
  · rw [K4Axioms_def] at hψ
    rcases hψ with rfl | rfl
    exacts [unimodalDerives_uAx4_of_gl.mono Set.subset_union_left,
      unimodalDerives_negDiaIterTop_of_gl_bd hn]

/-- Monadic lift: $\mathbf{MGL}[n] = \mathbf{MK} + \{4, \neg\Diamond^n\top\}$ for $n \ge 1$. -/
theorem normalLogic_mgl_withDepth_eq {n : ℕ} (hn : 1 ≤ n) :
    NormalLogic (withDepth MGLAxioms n) =
      NormalLogic (MKAxioms ∪ {ax4 0, negDiaIterTop n}) := by
  rw [← monadicExt_gl_withDepth n, unimodalLogic_gl_withDepth_eq hn, monadicExt_unimodalLogic,
    K4Axioms_def, Set.image_union, Set.image_singleton, Set.image_singleton, toMonadicBox_uAx4,
    toMonadicBox_unimodalNegDiaIterTop, Set.union_comm]; rfl

/-- Monadic Barcan lift: $\mathbf{MGLB}[n] = \mathbf{MKB} + \{4, \neg\Diamond^n\top\}$ for
$n \ge 1$. -/
theorem normalLogic_mglb_withDepth_eq {n : ℕ} (hn : 1 ≤ n) :
    NormalLogic (withDepth MGLBAxioms n) =
      NormalLogic (MKBAxioms ∪ {ax4 0, negDiaIterTop n}) := by
  rw [← monadicBarcanExt_gl_withDepth n, unimodalLogic_gl_withDepth_eq hn,
    monadicBarcanExt_unimodalLogic, K4Axioms_def, Set.image_union, Set.image_singleton,
    Set.image_singleton, toMonadicBox_uAx4, toMonadicBox_unimodalNegDiaIterTop, Set.union_comm]; rfl

end GLFiniteDepthEquivalence

/-! ### Canonicity and Kripke Completeness of Finite-Depth Monadic Logics -/

section FiniteDepthCanonicity

private lemma mkAxioms_subset_mgl : MKAxioms ⊆ MGLAxioms := by
  rw [MGLAxioms_def]; exact Set.subset_union_right
private lemma mkbAxioms_subset_mglb : MKBAxioms ⊆ MGLBAxioms := by
  rw [MGLBAxioms_def]; exact Set.subset_union_right
private lemma mkAxioms_subset_mgrz : MKAxioms ⊆ MGrzAxioms := by
  rw [MGrzAxioms_def]; exact Set.subset_union_right
private lemma mkbAxioms_subset_mgrzb : MKBAxioms ⊆ MGrzBAxioms := by
  rw [MGrzBAxioms_def]; exact Set.subset_union_right
/-- Inclusion `MGrzAxioms ⊆ MPlusGrzAxioms`. -/
lemma mgrzAxioms_subset_mplusgrz : MGrzAxioms ⊆ MPlusGrzAxioms := by
  rw [MPlusGrzAxioms_def]; exact Set.subset_union_right
/-- Inclusion `MGrzBAxioms ⊆ MPlusGrzBAxioms`. -/
lemma mgrzbAxioms_subset_mplusgrzb : MGrzBAxioms ⊆ MPlusGrzBAxioms := by
  rw [MPlusGrzBAxioms_def]; exact Set.subset_union_right
private lemma subset_withDepth (A : Set (Formula ℕ)) (n : ℕ) : A ⊆ withDepth A n := by
  rw [withDepth_def]; exact Set.subset_union_left

private lemma s5_of_mgl {A : Set (Formula ℕ)} {n : ℕ} (h : withDepth MGLAxioms n ⊆ A) :
    S5AllAxioms ⊆ A :=
  s5AllAxioms_subset_of_mk (mkAxioms_subset_mgl.trans ((subset_withDepth _ n).trans h))
private lemma s5_of_mglb {A : Set (Formula ℕ)} {n : ℕ} (h : withDepth MGLBAxioms n ⊆ A) :
    S5AllAxioms ⊆ A :=
  s5AllAxioms_subset_of_mk (mkAxioms_subset_of_mkb
    (mkbAxioms_subset_mglb.trans ((subset_withDepth _ n).trans h)))
private lemma s5_of_mgrz {A : Set (Formula ℕ)} (h : MGrzAxioms ⊆ A) : S5AllAxioms ⊆ A :=
  s5AllAxioms_subset_of_mk (mkAxioms_subset_mgrz.trans h)
private lemma s5_of_mgrzb {A : Set (Formula ℕ)} (h : MGrzBAxioms ⊆ A) : S5AllAxioms ⊆ A :=
  s5AllAxioms_subset_of_mk (mkAxioms_subset_of_mkb (mkbAxioms_subset_mgrzb.trans h))
private lemma s5_of_mplusgrz {A : Set (Formula ℕ)} (h : MPlusGrzAxioms ⊆ A) : S5AllAxioms ⊆ A :=
  s5_of_mgrz (mgrzAxioms_subset_mplusgrz.trans h)
private lemma s5_of_mplusgrzb {A : Set (Formula ℕ)} (h : MPlusGrzBAxioms ⊆ A) : S5AllAxioms ⊆ A :=
  s5_of_mgrzb (mgrzbAxioms_subset_mplusgrzb.trans h)

/-- Upper-bound predicate on strict-chain lengths starting at `x`. -/
def worldDepthPred (F : KripkeFrame.{u}) (x : F.World) (m : ℕ) : Prop :=
  ∀ (k : ℕ) (c : Fin k → F.World) (h : 0 < k), c ⟨0, h⟩ = x → F.IsStrictChain c → k ≤ m

/-- Every world in a depth-`≤ n` frame has a finite upper bound on strict-chain lengths. -/
lemma exists_worldDepthPred {F : KripkeFrame.{u}} {n : ℕ} (hD : F.DepthLe n) (x : F.World) :
    ∃ m : ℕ, worldDepthPred F x m :=
  ⟨n, fun k c _ _ hc ↦ hD k c hc⟩

/-- Pointwise depth `worldDepth hD x` of a world `x` in a frame of depth at most `n` (maximum
strict-chain length starting at `x`, minus `1`, so `0 ≤ worldDepth hD x < n`). -/
noncomputable def worldDepth {F : KripkeFrame.{u}} {n : ℕ} (hD : F.DepthLe n)
    (x : F.World) : ℕ := by
  classical
  exact Nat.find (exists_worldDepthPred hD x) - 1

/-- Specification of `worldDepth hD x`: bound, witnessing strict chain, and `< n`. -/
lemma worldDepth_spec {F : KripkeFrame.{u}} {n : ℕ} (hD : F.DepthLe n) (x : F.World) :
    worldDepthPred F x (worldDepth hD x + 1) ∧
    (∃ c : Fin (worldDepth hD x + 1) → F.World, c 0 = x ∧ F.IsStrictChain c) ∧
    worldDepth hD x < n := by
  classical
  let hex := exists_worldDepthPred hD x
  let m := Nat.find hex
  have hwd : worldDepth hD x = m - 1 := by simp only [worldDepth, m]
  have hm_spec : worldDepthPred F x m := Nat.find_spec hex
  have hm_le : m ≤ n := Nat.find_min' hex (fun k c _ _ hc ↦ hD k c hc)
  have hm_pos : 1 ≤ m := hm_spec 1 (fun _ ↦ x) Nat.zero_lt_one rfl
    (fun _ hi ↦ False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)))
  have hwd_add : worldDepth hD x + 1 = m := by omega
  refine ⟨hwd_add.symm ▸ hm_spec, ?_, by omega⟩
  have hnot : ¬ worldDepthPred F x (m - 1) := Nat.find_min hex (by omega)
  simp only [worldDepthPred] at hnot
  push Not at hnot
  obtain ⟨k, c, h0, hc0, hc, hk⟩ := hnot
  have hmk : worldDepth hD x + 1 ≤ k := by omega
  refine ⟨fun i ↦ c ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩, ?_,
    fun i hi ↦ hc i (Nat.lt_of_lt_of_le hi hmk)⟩
  simpa using hc0

/-- Strict accessibility strictly decreases `worldDepth`. -/
lemma worldDepth_lt_of_strict {F : KripkeFrame.{u}} {n : ℕ}
    (hD : F.DepthLe n) {x y : F.World} (hxy : F.rel x y) (hnyx : ¬ F.rel y x) :
    worldDepth hD y < worldDepth hD x := by
  obtain ⟨_, ⟨c', hc'0, hc'⟩, _⟩ := worldDepth_spec hD y
  let m := worldDepth hD y + 1
  let c : Fin (m + 1) → F.World := fun i ↦
    if h : i.1 = 0 then x else c' ⟨i.1 - 1, by omega⟩
  have hc : F.IsStrictChain c := fun i hi ↦ by
    cases i with
    | zero =>
      have h0 : c ⟨0, Nat.lt_of_succ_lt hi⟩ = x := rfl
      have h1 : c ⟨1, hi⟩ = y := by
        change c' ⟨0, _⟩ = y
        exact hc'0
      rw [h0, h1]
      exact ⟨hxy, hnyx⟩
    | succ j =>
      have hij : j + 1 < m := Nat.lt_of_succ_lt_succ hi
      have hL : c ⟨j + 1, Nat.lt_of_succ_lt hi⟩ = c' ⟨j, Nat.lt_of_succ_lt hij⟩ := by simp [c]
      have hR : c ⟨j + 2, hi⟩ = c' ⟨j + 1, hij⟩ := by simp [c]
      rw [hL, hR]
      exact hc' j hij
  have hle := (worldDepth_spec hD x).1 (m + 1) c (Nat.succ_pos m) rfl hc
  omega

/-- Transitive accessibility weakly decreases `worldDepth`. -/
lemma worldDepth_le_of_rel {F : KripkeFrame.{u}} (hT : F.IsTrans) {n : ℕ}
    (hD : F.DepthLe n) {x y : F.World} (hxy : F.rel x y) :
    worldDepth hD y ≤ worldDepth hD x := by
  by_cases hyx : F.rel y x
  · obtain ⟨_, ⟨c', hc'0, hc'⟩, _⟩ := worldDepth_spec hD y
    let m := worldDepth hD y + 1
    let c : Fin m → F.World := fun i ↦ if i.1 = 0 then x else c' i
    have hc : F.IsStrictChain c := fun i hi ↦ by
      cases i with
      | zero =>
        have h0 : c ⟨0, Nat.lt_of_succ_lt hi⟩ = x := rfl
        have h1 : c ⟨1, hi⟩ = c' ⟨1, hi⟩ := by simp [c]
        rw [h0, h1]
        have hstep := hc' 0 hi
        have hc'0' : c' ⟨0, Nat.lt_of_succ_lt hi⟩ = y := hc'0
        rw [hc'0'] at hstep
        exact ⟨hT.trans hxy hstep.1, fun h1x ↦ hstep.2 (hT.trans h1x hxy)⟩
      | succ j =>
        have hL : c ⟨j + 1, Nat.lt_of_succ_lt hi⟩ = c' ⟨j + 1, Nat.lt_of_succ_lt hi⟩ := by simp [c]
        have hR : c ⟨j + 2, hi⟩ = c' ⟨j + 2, hi⟩ := by simp [c]
        rw [hL, hR]
        exact hc' (j + 1) hi
    have hle := (worldDepth_spec hD x).1 m c (Nat.succ_pos _) rfl hc
    omega
  · exact Nat.le_of_lt (worldDepth_lt_of_strict hD hxy hyx)

private lemma exists_depth_guard {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) {n : ℕ}
    (hD : (canonicalFrame A hS5).DepthLe n) (x : MaxConsistent A) :
    ∃ θ : Formula ℕ, θ ∈ x.carrier ∧
      ∀ z : MaxConsistent A, worldDepth hD z < worldDepth hD x → θ ∉ z.carrier := by
  have hD' : (canonicalFrame A hS5).toKripkeFrame.DepthLe n := hD
  obtain ⟨_, ⟨c, hc0, hc⟩, _⟩ := worldDepth_spec hD' x
  generalize hd : worldDepth hD' x = w at c hc0 hc ⊢
  cases w with
  | zero => exact ⟨Formula.top, x.top_mem, fun _ hz ↦ absurd hz (Nat.not_lt_zero _)⟩
  | succ d =>
    obtain ⟨σ, hσ⟩ := not_mem_subst_bd_of_strictChain hS5 c hc
    have hnot : (bd (d + 1)).subst σ ∉ x.carrier := by
      have h' := hσ (d + 1) (Nat.succ_pos d) le_rfl
      have h0 : (⟨d + 1 - (d + 1), by omega⟩ : Fin (d + 2)) = 0 := Fin.ext (by simp)
      rw [h0, hc0] at h'
      exact h'
    refine ⟨((bd (d + 1)).subst σ).neg, (x.neg_mem_iff _).mpr hnot, fun z hz hθz ↦ ?_⟩
    have hznot : (bd (d + 1)).subst σ ∉ z.carrier := (z.neg_mem_iff _).mp hθz
    obtain ⟨cz, hcz0, hcz⟩ :=
      exists_strictChain_of_not_mem_subst_bd hS5 σ (Nat.succ_pos d) hznot
    have hle := (worldDepth_spec hD' z).1 (d + 2) cz (Nat.succ_pos _) hcz0 hcz
    omega

/-- Canonicity of $\mathbf{MGL}[n]$ ($n \ge 1$): if `withDepth MGLAxioms n ⊆ A`, then the canonical
2-frame is an $\mathbf{MGL}$-frame of depth at most $n$. -/
theorem canonicalFrame_isMGLFrame_of_bd {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) {n : ℕ}
    (hn : 1 ≤ n) (hA : withDepth MGLAxioms n ⊆ A) :
    (canonicalFrame A hS5).IsMGLFrame ∧ (canonicalFrame A hS5).DepthLe n := by
  have hMK : MKAxioms ⊆ A := mkAxioms_subset_mgl.trans ((subset_withDepth _ n).trans hA)
  have hGL : Derives A (axGL 0) :=
    .ax (hA (by rw [withDepth_def, MGLAxioms_def]; left; left; rfl))
  have h4 : Derives A (ax4 0) := Derives.ax4_of_axGL hGL
  have hTrans : (canonicalFrame A hS5).toKripkeFrame.IsTrans := canonicalFrame_isTrans hS5 h4
  have hnegIter : Derives A (negDiaIterTop n) := by
    have hmem : negDiaIterTop n ∈ NormalLogic (withDepth MGLAxioms n) := by
      rw [normalLogic_mgl_withDepth_eq hn]
      exact Derives.ax (Or.inr (Or.inr rfl))
    exact hmem.mono hA
  have hEmpty : ∀ x y : MaxConsistent A, ¬ (canonicalFrame A hS5).toKripkeFrame.relIter n x y := by
    intro x y hxy
    have hx : negDiaIterTop n ∈ x.carrier := x.mem_of_derives hnegIter
    have hsat : (negDiaIterTop n).Satisfies (canonicalFrame A hS5) (canonicalVal A) x :=
      (satisfies_canonicalModel_iff hS5 x (negDiaIterTop n)).mpr hx
    let x' : (canonicalFrame A hS5).World := x
    let v : ℕ → Set (canonicalFrame A hS5).World := canonicalVal A
    have hsat' : (Formula.diaIter n Formula.top).neg.Satisfies (canonicalFrame A hS5) v x' := hsat
    rw [Formula.satisfies_neg, Formula.satisfies_diaIter] at hsat'
    exact hsat' ⟨y, hxy, Formula.satisfies_top _ _ _⟩
  obtain ⟨hIrrefl, hDepth⟩ :=
    ((canonicalFrame A hS5).toKripkeFrame.isIrrefl_and_depthLe_iff_relIter_empty hTrans n).mpr
      hEmpty
  exact ⟨⟨canonicalFrame_leftComm hS5 (derives_comL_of_mk hMK),
    KripkeFrame.isGLFrame_of_trans_irrefl_depthLe ⟨hTrans, hIrrefl, hDepth⟩⟩, hDepth⟩

/-- Canonicity of $\mathbf{MGLB}[n]$ ($n \ge 1$): if `withDepth MGLBAxioms n ⊆ A`, then the
canonical 2-frame is an $\mathbf{MGLB}$-frame of depth at most $n$. -/
theorem canonicalFrame_isMGLBFrame_of_bd {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) {n : ℕ}
    (hn : 1 ≤ n) (hA : withDepth MGLBAxioms n ⊆ A) :
    (canonicalFrame A hS5).IsMGLBFrame ∧ (canonicalFrame A hS5).DepthLe n := by
  have hMGL : withDepth MGLAxioms n ⊆ A := by
    intro φ hφ
    apply hA
    rw [withDepth_def, MGLAxioms_def] at hφ
    rw [withDepth_def, MGLBAxioms_def, MKBAxioms_def]
    rcases hφ with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h2))
    · exact Or.inr h3
  have hMKB : MKBAxioms ⊆ A := mkbAxioms_subset_mglb.trans ((subset_withDepth _ n).trans hA)
  obtain ⟨hMGLF, hDepth⟩ := canonicalFrame_isMGLFrame_of_bd hS5 hn hMGL
  exact ⟨⟨⟨hMGLF.1, canonicalFrame_rightComm hS5 (derives_comR_of_mkb hMKB)⟩, hMGLF.2⟩, hDepth⟩

/-- Canonicity of $\mathbf{MGrz}[n]$ ($n \ge 1$): if `MGrzAxioms ⊆ A` and `Derives A (bd n)`, then
the canonical 2-frame is an $\mathbf{MGrz}$-frame of depth at most $n$. -/
theorem canonicalFrame_isMGrzFrame_of_bd {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) {n : ℕ}
    (hn : 1 ≤ n) (hMGrz : MGrzAxioms ⊆ A) (hbd : Derives A (bd n)) :
    (canonicalFrame A hS5).IsMGrzFrame ∧ (canonicalFrame A hS5).DepthLe n := by
  have hMK : MKAxioms ⊆ A := mkAxioms_subset_mgrz.trans hMGrz
  have hGrz : Derives A (axGrz 0) := .ax (hMGrz (by rw [MGrzAxioms_def]; left; rfl))
  have hRefl : (canonicalFrame A hS5).toKripkeFrame.IsRefl :=
    canonicalFrame_isRefl hS5 (Derives.axT_of_axGrz hGrz)
  have hTrans : (canonicalFrame A hS5).toKripkeFrame.IsTrans :=
    canonicalFrame_isTrans hS5 (Derives.ax4_of_axGrz hGrz)
  have hDepth : (canonicalFrame A hS5).DepthLe n := canonicalFrame_depthLe_of_bd hS5 hn hbd
  have hAntisymm : (canonicalFrame A hS5).toKripkeFrame.IsAntisymm := by
    intro x y hxy hyx
    by_contra hne
    obtain ⟨θ, hθx, hθlt⟩ := exists_depth_guard hS5 hDepth x
    obtain ⟨α, hαx, hαy⟩ := MaxConsistent.exists_mem_not_mem_of_ne hne
    let φ : Formula ℕ := θ.and α
    have hφx : φ ∈ x.carrier := (x.and_mem_iff θ α).mpr ⟨hθx, hαx⟩
    have hdia := x.mem_of_localDerives
      (.mp (.thm (Derives.grz_dia_and_passive hGrz φ)) (.hyp hφx))
    obtain ⟨w, hxw, hwand⟩ := (dia_mem_iff_exists_canonicalR x _).mp hdia
    obtain ⟨hφw, hpassw⟩ := (w.and_mem_iff _ _).mp hwand
    have hθw : θ ∈ w.carrier := ((w.and_mem_iff θ α).mp hφw).1
    have hwx : canonicalR A w x := by
      by_contra hnwx
      exact hθlt w (worldDepth_lt_of_strict hDepth hxw hnwx) hθw
    have hwy : canonicalR A w y := hTrans.trans hwx hxy
    have hyw : canonicalR A y w := hTrans.trans hyx hxw
    have hφy : φ ∉ y.carrier := fun h ↦ hαy ((y.and_mem_iff θ α).mp h).2
    have hboxnegy : φ.neg.box ∈ y.carrier :=
      (y.imp_mem_iff _ _).mp (hwy _ hpassw) ((y.neg_mem_iff φ).mpr hφy)
    exact ((w.neg_mem_iff φ).mp (hyw φ.neg hboxnegy)) hφw
  exact ⟨⟨canonicalFrame_leftComm hS5 (derives_comL_of_mk hMK),
    KripkeFrame.isGrzFrame_of_poset_depthLe ⟨hRefl, hTrans, hAntisymm, hDepth⟩⟩, hDepth⟩

/-- Canonicity of $\mathbf{MGrzB}[n]$ ($n \ge 1$): if `MGrzBAxioms ⊆ A` and `Derives A (bd n)`,
then the canonical 2-frame is an $\mathbf{MGrzB}$-frame of depth at most $n$. -/
theorem canonicalFrame_isMGrzBFrame_of_bd {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) {n : ℕ}
    (hn : 1 ≤ n) (hMGrzB : MGrzBAxioms ⊆ A) (hbd : Derives A (bd n)) :
    (canonicalFrame A hS5).IsMGrzBFrame ∧ (canonicalFrame A hS5).DepthLe n := by
  have hMGrz : MGrzAxioms ⊆ A := by
    intro φ hφ
    apply hMGrzB
    rw [MGrzAxioms_def] at hφ
    rw [MGrzBAxioms_def, MKBAxioms_def]
    exact hφ.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  have hMKB : MKBAxioms ⊆ A := mkbAxioms_subset_mgrzb.trans hMGrzB
  obtain ⟨hF, hDepth⟩ := canonicalFrame_isMGrzFrame_of_bd hS5 hn hMGrz hbd
  exact ⟨⟨⟨hF.1, canonicalFrame_rightComm hS5 (derives_comR_of_mkb hMKB)⟩, hF.2⟩, hDepth⟩

/-- Predicate asserting that some world in the `E`-cluster of `x` has `worldDepth` equal to `d`. -/
def clusterMinDepthPred {F : TwoFrame.{u}} {n : ℕ} (hD : F.DepthLe n) (x : F.World)
    (d : ℕ) : Prop :=
  ∃ u : F.World, F.E x u ∧ worldDepth hD u = d

/-- Every `E`-cluster in a depth-`≤ n` frame realizes some `worldDepth`. -/
lemma exists_clusterMinDepthPred {F : TwoFrame.{u}} {n : ℕ} (hD : F.DepthLe n)
    (x : F.World) : ∃ d : ℕ, clusterMinDepthPred hD x d :=
  ⟨worldDepth hD x, x, F.E_refl x, rfl⟩

/-- Minimum pointwise depth `clusterMinDepth hD x` among worlds in the $E$-cluster of `x`. -/
noncomputable def clusterMinDepth {F : TwoFrame.{u}} {n : ℕ} (hD : F.DepthLe n)
    (x : F.World) : ℕ := by
  classical
  exact Nat.find (exists_clusterMinDepthPred hD x)

/-- Specification of `clusterMinDepth hD x`: achieving world, minimality, and `< n`. -/
lemma clusterMinDepth_spec {F : TwoFrame.{u}} {n : ℕ} (hD : F.DepthLe n) (x : F.World) :
    (∃ u : F.World, F.E x u ∧ worldDepth hD u = clusterMinDepth hD x) ∧
    (∀ u : F.World, F.E x u → clusterMinDepth hD x ≤ worldDepth hD u) ∧
    clusterMinDepth hD x < n := by
  classical
  have hsp : clusterMinDepthPred hD x (clusterMinDepth hD x) :=
    Nat.find_spec (exists_clusterMinDepthPred hD x)
  have hmin : ∀ u : F.World, F.E x u → clusterMinDepth hD x ≤ worldDepth hD u :=
    fun u hxu ↦ Nat.find_min' (exists_clusterMinDepthPred hD x) ⟨u, hxu, rfl⟩
  have hlt : clusterMinDepth hD x < n :=
    Nat.lt_of_le_of_lt (hmin x (F.E_refl x)) (worldDepth_spec hD x).2.2
  exact ⟨hsp, hmin, hlt⟩

/-- `clusterMinDepth` is invariant across an `E`-cluster. -/
lemma clusterMinDepth_eq_of_E {F : TwoFrame.{u}} {n : ℕ} (hD : F.DepthLe n)
    {x y : F.World} (hxy : F.E x y) : clusterMinDepth hD x = clusterMinDepth hD y := by
  have hx := clusterMinDepth_spec hD x
  have hy := clusterMinDepth_spec hD y
  obtain ⟨ux, huxE, huxd⟩ := hx.1
  obtain ⟨uy, huyE, huyd⟩ := hy.1
  have h1 : clusterMinDepth hD y ≤ clusterMinDepth hD x :=
    huxd ▸ hy.2.1 ux (F.E_trans (F.E_symm hxy) huxE)
  have h2 : clusterMinDepth hD x ≤ clusterMinDepth hD y :=
    huyd ▸ hx.2.1 uy (F.E_trans hxy huyE)
  omega

/-- Proper `Q`-steps outside an `E`-cluster strictly decrease `clusterMinDepth`. -/
lemma clusterMinDepth_lt_of_Q_not_E {F : TwoFrame.{u}} (hLC : F.LeftComm)
    (hA : F.toKripkeFrame.IsAntisymm) {n : ℕ}
    (hD : F.DepthLe n) {x y : F.World} (hxy : F.Q x y) (hnE : ¬ F.E x y) :
    clusterMinDepth hD y < clusterMinDepth hD x := by
  obtain ⟨ux, huxE, huxd⟩ := (clusterMinDepth_spec hD x).1
  obtain ⟨z, hxz, hzy⟩ := hxy
  obtain ⟨w, huxw, hwz⟩ := hLC ux x z (F.E_symm huxE) hxz
  have hwy : F.E w y := F.E_trans hwz hzy
  have hne : ux ≠ w := fun heq ↦ hnE (F.E_trans huxE (heq ▸ hwy))
  have hnwu : ¬ F.R w ux := fun hwu ↦ hne (hA.antisymm huxw hwu)
  calc clusterMinDepth hD y ≤ worldDepth hD w :=
        (clusterMinDepth_spec hD y).2.1 w (F.E_symm hwy)
    _ < worldDepth hD ux := worldDepth_lt_of_strict hD huxw hnwu
    _ = clusterMinDepth hD x := huxd

private lemma worldDepth_eq_clusterMinDepth_of_clean_below {F : TwoFrame.{u}} (hLC : F.LeftComm)
    (hA : F.toKripkeFrame.IsAntisymm) {n : ℕ}
    (hD : F.DepthLe n) (c : ℕ)
    (hclean : ∀ u v : F.World, clusterMinDepth hD u < c → F.E u v → F.R u v → u = v) :
    ∀ d : ℕ, d < c → ∀ x : F.World, clusterMinDepth hD x = d → worldDepth hD x = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdc x hxd
    have hge : d ≤ worldDepth hD x := hxd ▸ (clusterMinDepth_spec hD x).2.1 x (F.E_refl x)
    have hle : worldDepth hD x ≤ d := by
      have hD' : F.toKripkeFrame.DepthLe n := hD
      obtain ⟨_, ⟨ch, hch0, hch⟩, _⟩ := worldDepth_spec hD' x
      generalize hwd : worldDepth hD' x = w at ch hch0 hch ⊢
      cases w with
      | zero => omega
      | succ k =>
        have hstep : F.R x (ch 1) ∧ ¬ F.R (ch 1) x := by
          have h0 := hch 0 (by omega)
          have h0eq : ch ⟨0, by omega⟩ = x := hch0
          rw [h0eq] at h0
          exact h0
        have hne : x ≠ ch 1 := fun heq ↦ hstep.2 (heq ▸ hstep.1)
        have hnE : ¬ F.E x (ch 1) := fun hE ↦
          hne (hclean x (ch 1) (hxd ▸ hdc) hE hstep.1)
        have hlt_c : clusterMinDepth hD (ch 1) < d :=
          hxd ▸ clusterMinDepth_lt_of_Q_not_E hLC hA hD (TwoFrame.Q_of_R hstep.1) hnE
        have hwd1 : worldDepth hD (ch 1) = clusterMinDepth hD (ch 1) :=
          ih (clusterMinDepth hD (ch 1)) hlt_c (Nat.lt_trans hlt_c hdc) (ch 1) rfl
        have htail : F.IsStrictChain (fun i : Fin (k + 1) ↦ ch ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :=
          fun i hi ↦ hch (i + 1) (Nat.succ_lt_succ hi)
        have hle1 := (worldDepth_spec hD' (ch 1)).1 (k + 1)
          (fun i ↦ ch ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (Nat.succ_pos k) rfl htail
        omega
    omega

/-- Canonicity of clean clusters for $\mathbf{M}^+\mathbf{Grz}[n]$ ($n \ge 1$): if
`MPlusGrzAxioms ⊆ A` and `Derives A (bd n)`, then the canonical 2-frame has clean $E$-clusters. -/
theorem canonicalFrame_hasCleanClusters_of_mplusgrz_bd {A : Set (Formula ℕ)}
    (hS5 : S5AllAxioms ⊆ A) {n : ℕ} (hn : 1 ≤ n) (hA : MPlusGrzAxioms ⊆ A)
    (hbd : Derives A (bd n)) : (canonicalFrame A hS5).HasCleanClusters := by
  have hMGrz : MGrzAxioms ⊆ A := mgrzAxioms_subset_mplusgrz.trans hA
  have hMK : MKAxioms ⊆ A := mkAxioms_subset_mgrz.trans hMGrz
  have hL : Derives A (comL 0) := derives_comL_of_mk hMK
  have hGrz : Derives A (axGrz 0) := .ax (hMGrz (by rw [MGrzAxioms_def]; left; rfl))
  have hCas : Derives A (casariFormula 0) :=
    .ax (hA (by rw [MPlusGrzAxioms_def]; left; rfl))
  obtain ⟨hMGrzF, hDepth⟩ := canonicalFrame_isMGrzFrame_of_bd hS5 hn hMGrz hbd
  have hLC : (canonicalFrame A hS5).LeftComm := hMGrzF.1
  have hT : (canonicalFrame A hS5).toKripkeFrame.IsTrans := hMGrzF.2.2.1
  have hAnti : (canonicalFrame A hS5).toKripkeFrame.IsAntisymm := hMGrzF.2.2.2.1
  classical
  by_contra hNotClean
  rw [TwoFrame.hasCleanClusters_iff] at hNotClean
  push Not at hNotClean
  let Dirty : ℕ → Prop := fun c ↦
    ∃ x z : MaxConsistent A, clusterMinDepth hDepth x = c ∧
      canonicalE A x z ∧ canonicalR A x z ∧ x ≠ z
  have hDirtyEx : ∃ c : ℕ, Dirty c := by
    obtain ⟨x, z, hE, hR, hne⟩ := hNotClean
    exact ⟨clusterMinDepth hDepth x, x, z, rfl, hE, hR, hne⟩
  let c := Nat.find hDirtyEx
  obtain ⟨x, z₀, hxc, hxz₀E, hxz₀R, hxz₀ne⟩ := Nat.find_spec hDirtyEx
  have hcleanBelow : ∀ u v : MaxConsistent A, clusterMinDepth hDepth u < c →
      canonicalE A u v → canonicalR A u v → u = v := by
    intro u v hu hE hR
    by_contra hne
    exact Nat.find_min hDirtyEx hu ⟨u, v, rfl, hE, hR, hne⟩
  obtain ⟨u, hxuE, hud⟩ := (clusterMinDepth_spec hDepth x).1
  rw [hxc] at hud
  obtain ⟨θ, hθu, hθlt⟩ := exists_depth_guard hS5 hDepth u
  let V : Set (MaxConsistent A) := canonicalEImage A (canonicalTruthSet A θ)
  have hVdef : IsDefinable A V := (isDefinable_canonicalTruthSet A θ).canonicalEImage hS5
  let Z : ℕ → Prop := fun d ↦
    ∃ z : MaxConsistent A, canonicalE A x z ∧ canonicalR A x z ∧ x ≠ z ∧ worldDepth hDepth z = d
  have hZex : ∃ d : ℕ, Z d := ⟨worldDepth hDepth z₀, z₀, hxz₀E, hxz₀R, hxz₀ne, rfl⟩
  obtain ⟨z, hxzE, hxzR, hxzne, hzd⟩ := Nat.find_spec hZex
  have hzV : z ∈ V := ⟨u, hθu, (equivalence_canonicalE hS5).trans
    ((equivalence_canonicalE hS5).symm hxuE) hxzE⟩
  have hzSmax : z ∈ smaxSet A V := by
    rw [smaxSet_canonicalEImage_eq_maxSet hS5]
    refine ⟨hzV, fun w hwV hzwR ↦ ?_⟩
    by_contra hzwne
    by_cases hzwE : canonicalE A z w
    · have hxwE : canonicalE A x w := (equivalence_canonicalE hS5).trans hxzE hzwE
      have hxwR : canonicalR A x w := hT.trans hxzR hzwR
      have hxwne : x ≠ w := fun heq ↦ hzwne (hAnti.antisymm hzwR (heq ▸ hxzR))
      have hlt : worldDepth hDepth w < worldDepth hDepth z :=
        worldDepth_lt_of_strict hDepth hzwR fun hwz ↦ hzwne (hAnti.antisymm hzwR hwz)
      exact Nat.find_min hZex (hzd ▸ hlt) ⟨w, hxwE, hxwR, hxwne, rfl⟩
    · obtain ⟨w', hw'θ, hw'wE⟩ := hwV
      have hxwQ : (canonicalFrame A hS5).Q x w :=
        TwoFrame.E_comp_Q hLC hxzE (TwoFrame.Q_of_R hzwR)
      have hxwNotE : ¬ canonicalE A x w := fun hE ↦
        hzwE ((equivalence_canonicalE hS5).trans ((equivalence_canonicalE hS5).symm hxzE) hE)
      have hcw_lt : clusterMinDepth hDepth w < c := by
        have hlt := clusterMinDepth_lt_of_Q_not_E hLC hAnti hDepth hxwQ hxwNotE
        omega
      have hcw'_eq : clusterMinDepth hDepth w' = clusterMinDepth hDepth w :=
        clusterMinDepth_eq_of_E hDepth hw'wE
      have hwdw' : worldDepth hDepth w' = clusterMinDepth hDepth w' :=
        worldDepth_eq_clusterMinDepth_of_clean_below hLC hAnti hDepth c hcleanBelow
          (clusterMinDepth hDepth w') (hcw'_eq ▸ hcw_lt) w' rfl
      exact hθlt w' (by omega) hw'θ
  exact hxzne (eq_of_canonicalE_of_canonicalR_of_smaxSet hS5 hL hGrz hCas hVdef hzSmax hxzE hxzR)

/-- Canonicity of $\mathbf{M}^+\mathbf{Grz}[n]$ ($n \ge 1$): if `MPlusGrzAxioms ⊆ A` and
`Derives A (bd n)`, then the canonical 2-frame is an $\mathbf{M}^+\mathbf{Grz}$-frame of depth at
most $n$. -/
theorem canonicalFrame_isMPlusGrzFrame_of_bd {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) {n : ℕ}
    (hn : 1 ≤ n) (hA : MPlusGrzAxioms ⊆ A) (hbd : Derives A (bd n)) :
    (canonicalFrame A hS5).IsMPlusGrzFrame ∧ (canonicalFrame A hS5).DepthLe n := by
  have hMGrz : MGrzAxioms ⊆ A := mgrzAxioms_subset_mplusgrz.trans hA
  obtain ⟨hF, hDepth⟩ := canonicalFrame_isMGrzFrame_of_bd hS5 hn hMGrz hbd
  exact ⟨⟨hF, canonicalFrame_hasCleanClusters_of_mplusgrz_bd hS5 hn hA hbd⟩, hDepth⟩

/-- Canonicity of $\mathbf{M}^+\mathbf{GrzB}[n]$ ($n \ge 1$): if `MPlusGrzBAxioms ⊆ A` and
`Derives A (bd n)`, then the canonical 2-frame is an $\mathbf{M}^+\mathbf{GrzB}$-frame of depth at
most $n$. -/
theorem canonicalFrame_isMPlusGrzBFrame_of_bd {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) {n : ℕ}
    (hn : 1 ≤ n) (hA : MPlusGrzBAxioms ⊆ A) (hbd : Derives A (bd n)) :
    (canonicalFrame A hS5).IsMPlusGrzBFrame ∧ (canonicalFrame A hS5).DepthLe n := by
  have hMGrzB : MGrzBAxioms ⊆ A := mgrzbAxioms_subset_mplusgrzb.trans hA
  have hMPlusGrz : MPlusGrzAxioms ⊆ A := by
    intro φ hφ
    apply hA
    rw [MPlusGrzAxioms_def, MGrzAxioms_def] at hφ
    rw [MPlusGrzBAxioms_def, MGrzBAxioms_def, MKBAxioms_def]
    rcases hφ with h1 | (h2 | h3)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
  obtain ⟨hF, hDepth⟩ := canonicalFrame_isMGrzBFrame_of_bd hS5 hn hMGrzB hbd
  exact ⟨⟨hF, canonicalFrame_hasCleanClusters_of_mplusgrz_bd hS5 hn hMPlusGrz hbd⟩, hDepth⟩

/-- Kripke completeness of $\mathbf{MGrz}[n]$ ($n \ge 1$). -/
theorem complete_mgrz_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MGrzAxioms n) φ) :
    ∃ F : TwoFrame.{0}, F.IsMGrzFrame ∧ F.DepthLe n ∧ ¬ φ.ValidOnFrame F := by
  have hMGrz : MGrzAxioms ⊆ withDepth MGrzAxioms n := subset_withDepth _ n
  have hS5 : S5AllAxioms ⊆ withDepth MGrzAxioms n := s5_of_mgrz hMGrz
  have hbd : Derives (withDepth MGrzAxioms n) (bd n) := .ax (Or.inr rfl)
  obtain ⟨hF, hD⟩ := canonicalFrame_isMGrzFrame_of_bd hS5 hn hMGrz hbd
  obtain ⟨x, hx⟩ := exists_maxConsistent_not_mem h
  refine ⟨canonicalFrame (withDepth MGrzAxioms n) hS5, hF, hD, fun hval ↦ hx ?_⟩
  exact (satisfies_canonicalModel_iff hS5 x φ).mp (hval (canonicalVal _) x)

/-- Kripke completeness of $\mathbf{MGrzB}[n]$ ($n \ge 1$). -/
theorem complete_mgrzb_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MGrzBAxioms n) φ) :
    ∃ F : TwoFrame.{0}, F.IsMGrzBFrame ∧ F.DepthLe n ∧ ¬ φ.ValidOnFrame F := by
  have hMGrzB : MGrzBAxioms ⊆ withDepth MGrzBAxioms n := subset_withDepth _ n
  have hS5 : S5AllAxioms ⊆ withDepth MGrzBAxioms n := s5_of_mgrzb hMGrzB
  have hbd : Derives (withDepth MGrzBAxioms n) (bd n) := .ax (Or.inr rfl)
  obtain ⟨hF, hD⟩ := canonicalFrame_isMGrzBFrame_of_bd hS5 hn hMGrzB hbd
  obtain ⟨x, hx⟩ := exists_maxConsistent_not_mem h
  refine ⟨canonicalFrame (withDepth MGrzBAxioms n) hS5, hF, hD, fun hval ↦ hx ?_⟩
  exact (satisfies_canonicalModel_iff hS5 x φ).mp (hval (canonicalVal _) x)

/-- Kripke completeness of $\mathbf{M}^+\mathbf{Grz}[n]$ ($n \ge 1$). -/
theorem complete_mplusgrz_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MPlusGrzAxioms n) φ) :
    ∃ F : TwoFrame.{0}, F.IsMPlusGrzFrame ∧ F.DepthLe n ∧ ¬ φ.ValidOnFrame F := by
  have hA : MPlusGrzAxioms ⊆ withDepth MPlusGrzAxioms n := subset_withDepth _ n
  have hS5 : S5AllAxioms ⊆ withDepth MPlusGrzAxioms n := s5_of_mplusgrz hA
  have hbd : Derives (withDepth MPlusGrzAxioms n) (bd n) := .ax (Or.inr rfl)
  obtain ⟨hF, hD⟩ := canonicalFrame_isMPlusGrzFrame_of_bd hS5 hn hA hbd
  obtain ⟨x, hx⟩ := exists_maxConsistent_not_mem h
  refine ⟨canonicalFrame (withDepth MPlusGrzAxioms n) hS5, hF, hD, fun hval ↦ hx ?_⟩
  exact (satisfies_canonicalModel_iff hS5 x φ).mp (hval (canonicalVal _) x)

/-- Kripke completeness of $\mathbf{M}^+\mathbf{GrzB}[n]$ ($n \ge 1$). -/
theorem complete_mplusgrzb_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MPlusGrzBAxioms n) φ) :
    ∃ F : TwoFrame.{0}, F.IsMPlusGrzBFrame ∧ F.DepthLe n ∧ ¬ φ.ValidOnFrame F := by
  have hA : MPlusGrzBAxioms ⊆ withDepth MPlusGrzBAxioms n := subset_withDepth _ n
  have hS5 : S5AllAxioms ⊆ withDepth MPlusGrzBAxioms n := s5_of_mplusgrzb hA
  have hbd : Derives (withDepth MPlusGrzBAxioms n) (bd n) := .ax (Or.inr rfl)
  obtain ⟨hF, hD⟩ := canonicalFrame_isMPlusGrzBFrame_of_bd hS5 hn hA hbd
  obtain ⟨x, hx⟩ := exists_maxConsistent_not_mem h
  refine ⟨canonicalFrame (withDepth MPlusGrzBAxioms n) hS5, hF, hD, fun hval ↦ hx ?_⟩
  exact (satisfies_canonicalModel_iff hS5 x φ).mp (hval (canonicalVal _) x)

/-- Kripke completeness of $\mathbf{MGL}[n]$ ($n \ge 1$). -/
theorem complete_mgl_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MGLAxioms n) φ) :
    ∃ F : TwoFrame.{0}, F.IsMGLFrame ∧ F.DepthLe n ∧ ¬ φ.ValidOnFrame F := by
  have hS5 : S5AllAxioms ⊆ withDepth MGLAxioms n := s5_of_mgl Set.Subset.rfl
  obtain ⟨hF, hD⟩ := canonicalFrame_isMGLFrame_of_bd hS5 hn Set.Subset.rfl
  obtain ⟨x, hx⟩ := exists_maxConsistent_not_mem h
  refine ⟨canonicalFrame (withDepth MGLAxioms n) hS5, hF, hD, fun hval ↦ hx ?_⟩
  exact (satisfies_canonicalModel_iff hS5 x φ).mp (hval (canonicalVal _) x)

/-- Kripke completeness of $\mathbf{MGLB}[n]$ ($n \ge 1$). -/
theorem complete_mglb_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MGLBAxioms n) φ) :
    ∃ F : TwoFrame.{0}, F.IsMGLBFrame ∧ F.DepthLe n ∧ ¬ φ.ValidOnFrame F := by
  have hS5 : S5AllAxioms ⊆ withDepth MGLBAxioms n := s5_of_mglb Set.Subset.rfl
  obtain ⟨hF, hD⟩ := canonicalFrame_isMGLBFrame_of_bd hS5 hn Set.Subset.rfl
  obtain ⟨x, hx⟩ := exists_maxConsistent_not_mem h
  refine ⟨canonicalFrame (withDepth MGLBAxioms n) hS5, hF, hD, fun hval ↦ hx ?_⟩
  exact (satisfies_canonicalModel_iff hS5 x φ).mp (hval (canonicalVal _) x)

end FiniteDepthCanonicity

end Papers.arxiv_2512_09381
