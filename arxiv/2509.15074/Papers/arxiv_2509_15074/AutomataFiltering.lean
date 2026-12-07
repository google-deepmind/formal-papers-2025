module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15074.AutomataConstructions
public import Papers.arxiv_2509_15074.Guards
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Product Automata, Guard Filtering (Lemma 4), and Decrement Automata (Definitions 6–7)

This module formalizes Sections 4.5 and 4.6 (`main.tex:950-1044`) of Geißler & Winkler
(`arXiv:2509.15074`):

* Definition 6 (`prodNFA`, `prodDFA`, `main.tex:957-968`): weighted product `𝒜 × ℬ` of an
  `ℝ₊V`-automaton with an NFA or DFA over alphabet `V`.
* Lemma 4 (`thm:filter`, `main.tex:973-986`): for normalized `𝒜` and permutation-closed DFA `ℬ`,
  `‖𝒜 × ℬ‖(σ)` equals `‖𝒜‖(σ)` if `ℬ` accepts some `w` with `Ψ(w) = σ`, and `0` otherwise.
* Definition 7 (`decrAut`, `def:decr`, `main.tex:1001-1006`): monus-decrement automaton `𝒜^{X--}`,
  proved via the block upper-triangular identity `X · ‖decrPos 𝒜 X‖ = ‖𝒜 × ℬ_{X>0}‖`.

## Main results

* `Papers.arxiv_2509_15074.FinLinAut.prodDFA_coeff_behavior`: Lemma 4 (`thm:filter`).
* `Papers.arxiv_2509_15074.FinLinAut.prodDFA_guard_coeff_behavior`: guard filtering corollary.
* `Papers.arxiv_2509_15074.FinLinAut.decrAut_coeff_behavior` and
  `Papers.arxiv_2509_15074.FinLinAut.decrAut_mass`: exact monus-decrement semantics and mass
  preservation.
-/

public section

namespace Papers.arxiv_2509_15074

open scoped ENNReal NNReal BigOperators Matrix

/-! ### Finite NFAs and Definition 6: Product Automaton `𝒜 × ℬ` -/

/-- A concrete finite NFA with nonempty state set `Fin numStates`. -/
structure FinNFA (V : Type) where
  /-- Number of states `|Q| > 0`. -/
  numStates : ℕ
  /-- Nonemptiness witness. -/
  numStates_pos : 0 < numStates
  /-- Underlying Mathlib NFA on `Fin numStates`. -/
  nfa : NFA V (Fin numStates)

/-- View a `FinDFA V` as a `FinNFA V`. -/
@[expose] def FinDFA.toFinNFA {V : Type} (B : FinDFA V) : FinNFA V where
  numStates := B.numStates
  numStates_pos := B.numStates_pos
  nfa := B.dfa.toNFA

namespace FinLinAut

variable {V : Type}

/-- Definition 6 (`main.tex:957-968`): product `𝒜 × ℬ` of a `FinLinAut V` with a finite NFA `ℬ`. -/
@[expose] noncomputable def prodNFA (A : FinLinAut V) (B : FinNFA V) : FinLinAut V where
  numStates := A.numStates * B.numStates
  numStates_pos := Nat.mul_pos A.numStates_pos B.numStates_pos
  trans u v := by
    classical
    let qs := finProdFinEquiv.symm u
    let rt := finProdFinEquiv.symm v
    exact match (A.trans qs.1 rt.1).var with
      | none => if rt.2 = qs.2 then A.trans qs.1 rt.1 else LinEntry.zero
      | some X => if rt.2 ∈ B.nfa.step qs.2 X then A.trans qs.1 rt.1 else LinEntry.zero
  init u := by
    classical
    let qs := finProdFinEquiv.symm u
    exact if qs.2 ∈ B.nfa.start then A.init qs.1 else LinEntry.zero
  final u := by
    classical
    let qs := finProdFinEquiv.symm u
    exact if qs.2 ∈ B.nfa.accept then A.final qs.1 else LinEntry.zero

/-- Definition 6 specialized to a finite DFA `ℬ` (`main.tex:957-975`). -/
@[expose] noncomputable def prodDFA (A : FinLinAut V) (B : FinDFA V) : FinLinAut V where
  numStates := A.numStates * B.numStates
  numStates_pos := Nat.mul_pos A.numStates_pos B.numStates_pos
  trans u v :=
    let qs := finProdFinEquiv.symm u
    let rt := finProdFinEquiv.symm v
    match (A.trans qs.1 rt.1).var with
    | none => if rt.2 = qs.2 then A.trans qs.1 rt.1 else LinEntry.zero
    | some X => if rt.2 = B.dfa.step qs.2 X then A.trans qs.1 rt.1 else LinEntry.zero
  init u :=
    let qs := finProdFinEquiv.symm u
    if qs.2 = B.dfa.start then A.init qs.1 else LinEntry.zero
  final u := by
    classical
    let qs := finProdFinEquiv.symm u
    exact if qs.2 ∈ B.dfa.accept then A.final qs.1 else LinEntry.zero

theorem prodDFA_eq_prodNFA (A : FinLinAut V) (B : FinDFA V) :
    A.prodDFA B = A.prodNFA B.toFinNFA := by
  classical
  cases A with
  | mk m hm tr ini fin =>
  cases B with
  | mk n hn dfa =>
  simp only [prodDFA, prodNFA, FinDFA.toFinNFA, DFA.toNFA]
  congr 1
  · funext u v
    cases (tr (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1).var with
    | none => rfl
    | some X =>
      dsimp only
      split_ifs with h1 h2 h2
      · simp only [h2, ite_true]; rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · simp only [h2, ite_false]
  · funext u
    split_ifs with h1 h2 h2
    · simp only [h2, ite_true]; rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp only [h2, ite_false]

theorem prodDFA_isNormalized {A : FinLinAut V} (hA : A.IsNormalized) (B : FinDFA V) :
    (A.prodDFA B).IsNormalized := by
  classical
  constructor
  · intro u
    simp only [prodDFA]
    by_cases h : (finProdFinEquiv.symm u).2 = B.dfa.start
    · simp only [h, ↓reduceIte]; exact hA.1 _
    · simp only [h, ↓reduceIte]; exact Or.inl rfl
  · intro u
    simp only [prodDFA]
    by_cases h : (finProdFinEquiv.symm u).2 ∈ B.dfa.accept
    · simp only [h, ↓reduceIte]; exact hA.2 _
    · simp only [h, ↓reduceIte]; exact Or.inl rfl

@[simp] theorem prodDFA_numStates (A : FinLinAut V) (B : FinDFA V) :
    (A.prodDFA B).numStates = A.numStates * B.numStates := rfl

theorem prodDFA_trans_apply (A : FinLinAut V) (B : FinDFA V)
    (q r : Fin A.numStates) (s t : Fin B.numStates) :
    (A.prodDFA B).trans (finProdFinEquiv (q, s)) (finProdFinEquiv (r, t)) =
      match (A.trans q r).var with
      | none => if t = s then A.trans q r else LinEntry.zero
      | some X => if t = B.dfa.step s X then A.trans q r else LinEntry.zero := by
  change _ = match (A.trans q r).var with
    | none => if t = s then A.trans q r else LinEntry.zero
    | some X => if t = B.dfa.step s X then A.trans q r else LinEntry.zero
  dsimp only [prodDFA]
  rw [Equiv.symm_apply_apply finProdFinEquiv (q, s),
    Equiv.symm_apply_apply finProdFinEquiv (r, t)]

theorem prodDFA_size_le (A : FinLinAut V) (B : FinDFA V) :
    (A.prodDFA B).size ≤ A.size * B.numStates := by
  classical
  let e := Equiv.prodCongr (finProdFinEquiv (m := A.numStates) (n := B.numStates))
    (finProdFinEquiv (m := A.numStates) (n := B.numStates))
  unfold size
  change (Finset.univ.filter fun p : Fin (A.numStates * B.numStates) ×
      Fin (A.numStates * B.numStates) => ((A.prodDFA B).trans p.1 p.2).weight ≠ 0).card ≤ _
  have hcard :
      (Finset.univ.filter fun p : Fin (A.numStates * B.numStates) ×
          Fin (A.numStates * B.numStates) => ((A.prodDFA B).trans p.1 p.2).weight ≠ 0).card =
      (Finset.univ.filter fun p : (Fin A.numStates × Fin B.numStates) ×
          (Fin A.numStates × Fin B.numStates) =>
        ((A.prodDFA B).trans (finProdFinEquiv p.1) (finProdFinEquiv p.2)).weight ≠ 0).card := by
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h1 : finProdFinEquiv (e.symm p).1 = p.1 := finProdFinEquiv.apply_symm_apply p.1
      have h2 : finProdFinEquiv (e.symm p).2 = p.2 := finProdFinEquiv.apply_symm_apply p.2
      rw [h1, h2]
      exact hp
    · intro p₁ _ p₂ _ h; exact e.symm.injective h
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hcard]
  let f : (Fin A.numStates × Fin A.numStates) × Fin B.numStates →
      (Fin A.numStates × Fin B.numStates) × (Fin A.numStates × Fin B.numStates) :=
    fun ⟨⟨q, r⟩, s⟩ =>
    match (A.trans q r).var with
    | none => ((q, s), (r, s))
    | some X => ((q, s), (r, B.dfa.step s X))
  let dom : Finset ((Fin A.numStates × Fin A.numStates) × Fin B.numStates) :=
    (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
      (A.trans p.1 p.2).weight ≠ 0) ×ˢ (Finset.univ : Finset (Fin B.numStates))
  have hsub : (Finset.univ.filter fun p : (Fin A.numStates × Fin B.numStates) ×
      (Fin A.numStates × Fin B.numStates) =>
        ((A.prodDFA B).trans (finProdFinEquiv p.1) (finProdFinEquiv p.2)).weight ≠ 0) ⊆
      dom.image f := by
    intro ⟨⟨q, s⟩, ⟨r, t⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prodDFA,
      Equiv.symm_apply_apply] at hp
    refine Finset.mem_image.mpr ⟨((q, r), s), ?_, ?_⟩
    · simp only [dom, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      cases hv : (A.trans q r).var with
      | none =>
        rw [hv] at hp; dsimp only at hp
        split_ifs at hp with h
        · exact hp
        · simp at hp
      | some X =>
        rw [hv] at hp; dsimp only at hp
        split_ifs at hp with h
        · exact hp
        · simp at hp
    · cases hv : (A.trans q r).var with
      | none =>
        rw [hv] at hp; dsimp only at hp
        have hts : t = s := by
          by_contra hne; simp [hne] at hp
        subst hts; simp [f, hv]
      | some X =>
        rw [hv] at hp; dsimp only at hp
        have hts : t = B.dfa.step s X := by
          by_contra hne; simp [hne] at hp
        subst hts; simp [f, hv]
  calc _ ≤ (dom.image f).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
          (A.trans p.1 p.2).weight ≠ 0).card * B.numStates := by
        simp [dom, Finset.card_product]

/-! ### Word-Level Product Invariant and Lemma 4 (`thm:filter`) -/

private theorem entryWordSeries_prodDFA_coeff (A : FinLinAut V) (B : FinDFA V)
    (q r : Fin A.numStates) (s t : Fin B.numStates) (w : List V) :
    (entryWordSeries ((A.prodDFA B).trans (finProdFinEquiv (q, s)) (finProdFinEquiv (r, t)))).coeff
        (FreeMonoid.ofList w) =
      if B.dfa.evalFrom s w = t then (entryWordSeries (A.trans q r)).coeff (FreeMonoid.ofList w)
      else 0 := by
  classical
  simp only [prodDFA, Equiv.symm_apply_apply]
  cases hv : (A.trans q r).var with
  | none =>
    by_cases hts : t = s
    · subst hts
      simp only [ite_true]
      rw [coeff_entryWordSeries_of_var_none hv]
      by_cases hw : w = []
      · subst hw; simp
      · have hne : FreeMonoid.ofList w ≠ 1 :=
          fun h => hw (by simpa using congrArg FreeMonoid.toList h)
        simp [hne]
    · simp only [hts, ite_false]
      rw [entryWordSeries_zero, FPS.coeff_zero, coeff_entryWordSeries_of_var_none hv]
      by_cases hw : w = []
      · subst hw; simp [Ne.symm hts]
      · have hne : FreeMonoid.ofList w ≠ 1 :=
          fun h => hw (by simpa using congrArg FreeMonoid.toList h)
        simp [hne]
  | some X =>
    by_cases hts : t = B.dfa.step s X
    · subst hts
      simp only [ite_true]
      rw [coeff_entryWordSeries_of_var_some hv]
      by_cases hw : w = [X]
      · subst hw; simp
      · have hne : FreeMonoid.ofList w ≠ FreeMonoid.of X :=
          fun h => hw (by simpa using congrArg FreeMonoid.toList h)
        simp [hne]
    · simp only [hts, ite_false]
      rw [entryWordSeries_zero, FPS.coeff_zero, coeff_entryWordSeries_of_var_some hv]
      by_cases hw : w = [X]
      · subst hw; simp [Ne.symm hts]
      · have hne : FreeMonoid.ofList w ≠ FreeMonoid.of X :=
          fun h => hw (by simpa using congrArg FreeMonoid.toList h)
        simp [hne]

private theorem fps_coeff_finsetSum {ι : Type*} (s : Finset ι)
    (f : ι → FPS ℝ≥0∞ (FreeMonoid V)) (x : FreeMonoid V) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FPS.coeff_add, ih]

/-- Word-level matrix power identity for `A.prodDFA B`: every `n`-step path from `(q, s)` to
`(r, t)` reading word `w` exists iff `B.dfa.evalFrom s w = t`, with the exact same weight as `A`. -/
theorem prodDFA_wordTrans_pow (A : FinLinAut V) (B : FinDFA V) (n : ℕ)
    (q r : Fin A.numStates) (s t : Fin B.numStates) (w : List V) :
    (((A.prodDFA B).wordTrans ^ n)
        ((finProdFinEquiv (q, s) : Fin (A.prodDFA B).numStates))
        ((finProdFinEquiv (r, t) : Fin (A.prodDFA B).numStates))).coeff
        (FreeMonoid.ofList w) =
      if B.dfa.evalFrom s w = t then
        ((A.wordTrans ^ n) q r).coeff (FreeMonoid.ofList w)
      else 0 := by
  classical
  let ep : Fin A.numStates × Fin B.numStates ≃ Fin (A.prodDFA B).numStates := finProdFinEquiv
  change (((A.prodDFA B).wordTrans ^ n) (ep (q, s)) (ep (r, t))).coeff (FreeMonoid.ofList w) = _
  induction n generalizing q r s t w with
  | zero =>
    by_cases hqr : q = r
    · subst hqr
      by_cases hst : s = t
      · subst hst
        simp only [pow_zero, Matrix.one_apply_eq, FPS.coeff_one]
        by_cases hw : w = []
        · subst hw; simp
        · have hne : FreeMonoid.ofList w ≠ 1 :=
            fun h => hw (by simpa using congrArg FreeMonoid.toList h)
          simp [hne]
      · have hne : ep (q, s) ≠ ep (q, t) :=
          fun h => hst (congrArg Prod.snd (ep.injective h))
        simp only [pow_zero, Matrix.one_apply_ne hne, Matrix.one_apply_eq, FPS.coeff_zero,
          FPS.coeff_one]
        by_cases hw : w = []
        · subst hw; simp [hst]
        · have hne' : FreeMonoid.ofList w ≠ 1 :=
            fun h => hw (by simpa using congrArg FreeMonoid.toList h)
          simp [hne']
    · have hne : ep (q, s) ≠ ep (r, t) :=
        fun h => hqr (congrArg Prod.fst (ep.injective h))
      rw [pow_zero, pow_zero, Matrix.one_apply_ne hne, Matrix.one_apply_ne hqr]
      simp
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, fps_coeff_finsetSum]
    rw [← Equiv.sum_comp ep, Fintype.sum_prod_type]
    have hsplit : ∀ (u : Fin A.numStates),
        (∑ m : Fin B.numStates,
          ((((A.prodDFA B).wordTrans ^ n) (ep (q, s)) (ep (u, m))) *
            (A.prodDFA B).wordTrans (ep (u, m)) (ep (r, t))).coeff
            (FreeMonoid.ofList w)) =
        if B.dfa.evalFrom s w = t then
          (((A.wordTrans ^ n) q u) * A.wordTrans u r).coeff (FreeMonoid.ofList w)
        else 0 := by
      intro u
      simp_rw [FPS.coeff_mul, infSum_ennreal]
      rw [show (∑ m : Fin B.numStates,
            ∑' p : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = FreeMonoid.ofList w},
              (((A.prodDFA B).wordTrans ^ n) (ep (q, s)) (ep (u, m))).coeff p.1.1 *
                ((A.prodDFA B).wordTrans (ep (u, m)) (ep (r, t))).coeff p.1.2) =
          ∑' p : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = FreeMonoid.ofList w},
            ∑ m : Fin B.numStates,
              (((A.prodDFA B).wordTrans ^ n) (ep (q, s)) (ep (u, m))).coeff p.1.1 *
                ((A.prodDFA B).wordTrans (ep (u, m)) (ep (r, t))).coeff p.1.2 from by
        simpa only [infSum_ennreal] using
          OmegaContinuousSemiring.finset_sum_infSum (S := ℝ≥0∞) Finset.univ
            (fun m (p : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = FreeMonoid.ofList w}) =>
              (((A.prodDFA B).wordTrans ^ n) (ep (q, s)) (ep (u, m))).coeff p.1.1 *
                ((A.prodDFA B).wordTrans (ep (u, m)) (ep (r, t))).coeff p.1.2)]
      have hterm : ∀ p : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = FreeMonoid.ofList w},
          (∑ m : Fin B.numStates,
            (((A.prodDFA B).wordTrans ^ n) (ep (q, s)) (ep (u, m))).coeff p.1.1 *
              ((A.prodDFA B).wordTrans (ep (u, m)) (ep (r, t))).coeff p.1.2) =
          if B.dfa.evalFrom s w = t then
            ((A.wordTrans ^ n) q u).coeff p.1.1 * (A.wordTrans u r).coeff p.1.2
          else 0 := by
        intro ⟨⟨w1, w2⟩, hw12⟩
        have hlist : FreeMonoid.toList w1 ++ FreeMonoid.toList w2 = w := by
          have := congrArg FreeMonoid.toList hw12
          simpa using this
        have hstep1 : ∀ m : Fin B.numStates,
            (((A.prodDFA B).wordTrans ^ n) (ep (q, s)) (ep (u, m))).coeff w1 =
            if B.dfa.evalFrom s (FreeMonoid.toList w1) = m then
              ((A.wordTrans ^ n) q u).coeff w1 else 0 := fun m => by
          simpa using ih q u s m (FreeMonoid.toList w1)
        have hstep2 : ∀ m : Fin B.numStates,
            ((A.prodDFA B).wordTrans (ep (u, m)) (ep (r, t))).coeff w2 =
            if B.dfa.evalFrom m (FreeMonoid.toList w2) = t then
              (A.wordTrans u r).coeff w2 else 0 := fun m => by
          have h2 := entryWordSeries_prodDFA_coeff A B u r m t (FreeMonoid.toList w2)
          rw [FreeMonoid.ofList_toList] at h2
          exact h2
        simp_rw [hstep1, hstep2]
        rw [Finset.sum_eq_single (B.dfa.evalFrom s (FreeMonoid.toList w1))]
        · simp only [ite_true, ← DFA.evalFrom_of_append, hlist]
          split_ifs <;> simp
        · intro m _ hm
          simp [Ne.symm hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      by_cases hev : B.dfa.evalFrom s w = t
      · simp [hev]
      · simp [hev]
    simp_rw [hsplit]
    split_ifs <;> simp

/-- Word-level filtering equation for `A.prodDFA B`: when `A` is normalized,
`‖𝒜̂ × ℬ‖(w) = ‖𝒜̂‖(w)` if `w ∈ L(ℬ)` and `0` otherwise. -/
theorem prodDFA_wordBehavior {A : FinLinAut V} (hA : A.IsNormalized) (B : FinDFA V)
    (w : List V) :
    (A.prodDFA B).wordBehavior w = by
      classical
      exact if w ∈ B.dfa.accepts then A.wordBehavior w else 0 := by
  classical
  have hnorm_word : ∀ {e : LinEntry V}, e.IsNormalized →
      ∀ (f : FPS ℝ≥0∞ (FreeMonoid V)) (x : FreeMonoid V),
        (entryWordSeries e * f).coeff x = (e.weight : ℝ≥0∞) * f.coeff x ∧
        (f * entryWordSeries e).coeff x = f.coeff x * (e.weight : ℝ≥0∞) := by
    intro e he f x
    have hent : ∀ y : FreeMonoid V,
        (entryWordSeries e).coeff y = if y = 1 then (e.weight : ℝ≥0∞) else 0 := by
      intro y
      rcases he with hw | hv
      · cases hv' : e.var with
        | none => rw [coeff_entryWordSeries_of_var_none hv']
        | some X => rw [coeff_entryWordSeries_of_var_some hv']; simp [hw]
      · simpa using coeff_entryWordSeries_of_var_none hv y
    constructor
    · rw [FPS.coeff_mul, infSum_ennreal]
      have hterm : ∀ p : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = x},
          (entryWordSeries e).coeff p.1.1 * f.coeff p.1.2 =
          if p = ⟨(1, x), one_mul x⟩ then (e.weight : ℝ≥0∞) * f.coeff x else 0 := by
        intro ⟨⟨a, b⟩, hab⟩
        rw [hent a]
        by_cases ha : a = 1
        · subst ha
          have hb : b = x := by simpa using hab
          subst hb; simp
        · have hne : (⟨(a, b), hab⟩ : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = x}) ≠
              ⟨(1, x), one_mul x⟩ := fun h => ha (congrArg (fun z => z.1.1) h)
          simp [ha, hne]
      simp_rw [hterm, tsum_ite_eq]
    · rw [FPS.coeff_mul, infSum_ennreal]
      have hterm : ∀ p : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = x},
          f.coeff p.1.1 * (entryWordSeries e).coeff p.1.2 =
          if p = ⟨(x, 1), mul_one x⟩ then f.coeff x * (e.weight : ℝ≥0∞) else 0 := by
        intro ⟨⟨a, b⟩, hab⟩
        rw [hent b]
        by_cases hb : b = 1
        · subst hb
          have ha : a = x := by simpa using hab
          subst ha; simp
        · have hne : (⟨(a, b), hab⟩ : {p : FreeMonoid V × FreeMonoid V // p.1 * p.2 = x}) ≠
              ⟨(x, 1), mul_one x⟩ := fun h => hb (congrArg (fun z => z.1.2) h)
          simp [hb, hne]
      simp_rw [hterm, tsum_ite_eq]
  simp only [wordBehavior_eq]
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum,
    fps_coeff_finsetSum, fps_coeff_finsetSum]
  simp_rw [fps_coeff_finsetSum]
  let ep : Fin A.numStates × Fin B.numStates ≃ Fin (A.prodDFA B).numStates := finProdFinEquiv
  rw [← Equiv.sum_comp ep]
  simp_rw [← Equiv.sum_comp ep, Fintype.sum_prod_type]
  have hini_ep : ∀ (q : Fin A.numStates) (s : Fin B.numStates),
      (A.prodDFA B).toWordAutomaton.init (ep (q, s)) =
        if s = B.dfa.start then entryWordSeries (A.init q) else entryWordSeries LinEntry.zero := by
    intro q s
    change entryWordSeries ((A.prodDFA B).init (ep (q, s))) = _
    have hs : (A.prodDFA B).init (ep (q, s)) =
        if s = B.dfa.start then A.init q else LinEntry.zero :=
      congrArg (fun p : Fin A.numStates × Fin B.numStates =>
          if p.2 = B.dfa.start then A.init p.1 else LinEntry.zero)
        (finProdFinEquiv.symm_apply_apply (q, s))
    rw [hs]
    split_ifs <;> rfl
  have hfin_ep : ∀ (r : Fin A.numStates) (t : Fin B.numStates),
      (A.prodDFA B).toWordAutomaton.final (ep (r, t)) =
        if t ∈ B.dfa.accept then entryWordSeries (A.final r)
        else entryWordSeries LinEntry.zero := by
    intro r t
    change entryWordSeries ((A.prodDFA B).final (ep (r, t))) = _
    have ht : (A.prodDFA B).final (ep (r, t)) =
        if t ∈ B.dfa.accept then A.final r else LinEntry.zero :=
      congrArg (fun p : Fin A.numStates × Fin B.numStates =>
          if p.2 ∈ B.dfa.accept then A.final p.1 else LinEntry.zero)
        (finProdFinEquiv.symm_apply_apply (r, t))
    rw [ht]
    split_ifs <;> rfl
  have houter : ∀ q : Fin A.numStates,
      (∑ s : Fin B.numStates, ∑ r : Fin A.numStates, ∑ t : Fin B.numStates,
        ((A.prodDFA B).toWordAutomaton.init (ep (q, s)) *
          matStar (A.prodDFA B).toWordAutomaton.trans (ep (q, s)) (ep (r, t)) *
          (A.prodDFA B).toWordAutomaton.final (ep (r, t))).coeff (FreeMonoid.ofList w)) =
      if w ∈ B.dfa.accepts then
        ∑ r : Fin A.numStates,
          (A.toWordAutomaton.init q * matStar A.toWordAutomaton.trans q r *
            A.toWordAutomaton.final r).coeff (FreeMonoid.ofList w)
      else 0 := by
    intro q
    rw [Finset.sum_eq_single B.dfa.start]
    · have hinner : ∀ r : Fin A.numStates,
          (∑ t : Fin B.numStates,
            ((A.prodDFA B).toWordAutomaton.init (ep (q, B.dfa.start)) *
              matStar (A.prodDFA B).toWordAutomaton.trans (ep (q, B.dfa.start))
                (ep (r, t)) *
              (A.prodDFA B).toWordAutomaton.final (ep (r, t))).coeff
                (FreeMonoid.ofList w)) =
          if w ∈ B.dfa.accepts then
            (A.toWordAutomaton.init q * matStar A.toWordAutomaton.trans q r *
              A.toWordAutomaton.final r).coeff (FreeMonoid.ofList w)
          else 0 := by
        intro r
        have hterm : ∀ t : Fin B.numStates,
            ((A.prodDFA B).toWordAutomaton.init (ep (q, B.dfa.start)) *
              matStar (A.prodDFA B).toWordAutomaton.trans (ep (q, B.dfa.start))
                (ep (r, t)) *
              (A.prodDFA B).toWordAutomaton.final (ep (r, t))).coeff
                (FreeMonoid.ofList w) =
            if t = B.dfa.eval w ∧ t ∈ B.dfa.accept then
              (A.toWordAutomaton.init q * matStar A.toWordAutomaton.trans q r *
                A.toWordAutomaton.final r).coeff (FreeMonoid.ofList w)
            else 0 := by
          intro t
          rw [hini_ep q B.dfa.start, hfin_ep r t]
          simp only [ite_true]
          by_cases ht_acc : t ∈ B.dfa.accept
          · simp only [ht_acc, ite_true, and_true]
            rw [(hnorm_word (hA.2 r) _ _).2, (hnorm_word (hA.1 q) _ _).1]
            have hstar_prod :
                (matStar (A.prodDFA B).toWordAutomaton.trans (ep (q, B.dfa.start))
                    (ep (r, t))).coeff (FreeMonoid.ofList w) =
                ∑' n : ℕ, if B.dfa.eval w = t then
                  ((A.wordTrans ^ n) q r).coeff (FreeMonoid.ofList w) else 0 := by
              rw [matStar_apply, FPS.coeff_natInfSum, natInfSum_ennreal]
              congr 1; funext n
              exact prodDFA_wordTrans_pow A B n q r B.dfa.start t w
            have hA_side : (A.toWordAutomaton.init q * matStar A.toWordAutomaton.trans q r *
                A.toWordAutomaton.final r).coeff (FreeMonoid.ofList w) =
                ((A.init q).weight : ℝ≥0∞) *
                  (∑' n : ℕ, ((A.wordTrans ^ n) q r).coeff (FreeMonoid.ofList w)) *
                  ((A.final r).weight : ℝ≥0∞) := by
              have hiniA : A.toWordAutomaton.init q = entryWordSeries (A.init q) := rfl
              have hfinA : A.toWordAutomaton.final r = entryWordSeries (A.final r) := rfl
              rw [hiniA, hfinA, (hnorm_word (hA.2 r) _ _).2, (hnorm_word (hA.1 q) _ _).1]
              congr 2
              rw [matStar_apply, FPS.coeff_natInfSum, natInfSum_ennreal]
              rfl
            rw [hstar_prod, hA_side]
            by_cases hte : t = B.dfa.eval w
            · subst hte; simp
            · simp [hte, Ne.symm hte]
          · simp only [ht_acc, ite_false, and_false]
            have h0 : entryWordSeries (LinEntry.zero : LinEntry V) = 0 := entryWordSeries_zero
            rw [h0, mul_zero, FPS.coeff_zero]
        simp_rw [hterm]
        rw [Finset.sum_eq_single (B.dfa.eval w)]
        · rw [DFA.mem_accepts]
          simp
        · intro t _ ht
          simp [ht]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      split_ifs <;> simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
      rw [hini_ep q s]
      simp only [hs, ite_false]
      have h0 : entryWordSeries (LinEntry.zero : LinEntry V) = 0 := entryWordSeries_zero
      rw [h0, zero_mul, zero_mul, FPS.coeff_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [houter]
  split_ifs <;> simp

/-- Lemma 4 (`thm:filter`, `main.tex:973-986`): for any normalized `ℝ₊V`-automaton `𝒜` and any
finite DFA `ℬ` whose language is closed under permutations, `‖𝒜 × ℬ‖(σ)` equals `‖𝒜‖(σ)` if `ℬ`
accepts some word `w` with Parikh image `Ψ(w) = σ`, and `0` otherwise. -/
theorem prodDFA_coeff_behavior {A : FinLinAut V} (hA : A.IsNormalized) (B : FinDFA V)
    (hperm : ∀ u v : List V, u.Perm v → (u ∈ B.dfa.accepts ↔ v ∈ B.dfa.accepts))
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (A.prodDFA B).behavior = by
      classical
      exact if ∃ w : List V, parikh w = σ ∧ w ∈ B.dfa.accepts then
        MvPowerSeries.coeff σ A.behavior
      else 0 := by
  classical
  rw [coeff_behavior_eq_tsum_wordBehavior, coeff_behavior_eq_tsum_wordBehavior]
  simp_rw [prodDFA_wordBehavior hA B]
  by_cases hex : ∃ w : List V, parikh w = σ ∧ w ∈ B.dfa.accepts
  · simp only [hex, ite_true]
    rcases hex with ⟨w₀, hw₀_parikh, hw₀_acc⟩
    congr 1; funext ⟨w, hw⟩
    have hacc : w ∈ B.dfa.accepts :=
      (hperm w₀ w ((parikh_eq_iff_perm w₀ w).mp (hw₀_parikh.trans hw.symm))).mp hw₀_acc
    simp [hacc]
  · simp only [hex, ite_false]
    refine tsum_eq_zero_iff.mpr fun ⟨w, hw⟩ => ?_
    have hnot : w ∉ B.dfa.accepts := fun hacc => hex ⟨w, hw, hacc⟩
    simp [hnot]

/-- Guard-filtering specialization of Lemma 4 (`thm:filter`): if `B` models guard `φ`, then
`‖𝒜 × ℬ‖(σ) = ‖𝒜‖(σ)` when `σ ⊨ φ` and `0` otherwise. -/
theorem prodDFA_guard_coeff_behavior {A : FinLinAut V} (hA : A.IsNormalized) {B : FinDFA V}
    {φ : Guard V} (hB : dfaModelsGuard B.dfa φ) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (A.prodDFA B).behavior = by
      classical
      exact if φ.eval σ then MvPowerSeries.coeff σ A.behavior else 0 := by
  classical
  rw [prodDFA_coeff_behavior hA B (fun u v huv => dfaModelsGuard_perm_closed hB huv) σ]
  have hiff : (∃ w : List V, parikh w = σ ∧ w ∈ B.dfa.accepts) ↔ φ.eval σ := by
    constructor
    · rintro ⟨w, rfl, hacc⟩
      exact (hB w).mp hacc
    · intro hφ
      -- Build an explicit word `w` with `parikh w = σ`.
      have hex_w : ∃ w : List V, parikh w = σ := by
        clear hφ
        induction σ using Finsupp.induction_linear with
        | zero => exact ⟨[], parikh_nil⟩
        | add f g ihf ihg =>
          rcases ihf with ⟨wf, hwf⟩
          rcases ihg with ⟨wg, hwg⟩
          exact ⟨wf ++ wg, by rw [parikh_append, hwf, hwg]⟩
        | single X n =>
          exact ⟨List.replicate n X, by
            induction n with
            | zero => simp [parikh_nil]
            | succ n ih =>
              rw [List.replicate_succ, parikh_cons, ih, ← Finsupp.single_add, add_comm]⟩
      rcases hex_w with ⟨w, hw⟩
      exact ⟨w, hw, (hB w).mpr (hw.symm ▸ hφ)⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

theorem prodDFA_mass_le {A : FinLinAut V} (hA : A.IsNormalized) (B : FinDFA V)
    (hperm : ∀ u v : List V, u.Perm v → (u ∈ B.dfa.accepts ↔ v ∈ B.dfa.accepts)) :
    (A.prodDFA B).mass ≤ A.mass := by
  classical
  simp only [mass_eq_tsum]
  refine tsum_le_tsum fun σ => ?_
  rw [prodDFA_coeff_behavior hA B hperm σ]
  split_ifs
  · exact le_rfl
  · exact bot_le

theorem prodDFA_guard_compl_mass [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized)
    (φ : Guard V) :
    (A.prodDFA (guardDFA φ)).mass + (A.prodDFA (guardDFA (.not φ))).mass = A.mass := by
  classical
  simp only [mass_eq_tsum]
  rw [← tsum_add]
  congr 1; funext σ
  rw [prodDFA_guard_coeff_behavior hA (guardDFA_modelsGuard φ) σ,
    prodDFA_guard_coeff_behavior hA (guardDFA_modelsGuard (.not φ)) σ]
  by_cases hφ : φ.eval σ
  · have hnot : ¬ (Guard.not φ).eval σ := by simp [hφ]
    simp [hφ, hnot]
  · have hnot : (Guard.not φ).eval σ := by simp [hφ]
    simp [hφ, hnot]

/-! ### Definition 7: Decrement Automaton `𝒜^{X--}` (`def:decr`, `main.tex:1001-1006`) -/

/-- The positive-branch automaton in Definition 7: obtained from `A.prodDFA (guardDFA (X > 0))` by
stripping the variable label `X` from every crossing transition `(q, 0) --(r·X)--> (u, 1)`
(`main.tex:1004-1005`). -/
@[expose] noncomputable def decrPos [DecidableEq V] (A : FinLinAut V) (X : V) : FinLinAut V :=
  let P := A.prodDFA (FinDFA.lt X 1).compl
  { numStates := P.numStates
    numStates_pos := P.numStates_pos
    trans := fun u v =>
      let qs := finProdFinEquiv.symm u
      let rt := finProdFinEquiv.symm v
      if qs.2.1 = 0 ∧ rt.2.1 = 1 ∧ (P.trans u v).var = some X then
        LinEntry.eps (P.trans u v).weight
      else P.trans u v
    init := P.init
    final := P.final }

/-- Definition 7 (`def:decr`, `main.tex:1001-1006`): monus-decrement automaton
`𝒜^{X--} = decrPos(𝒜, X) ⊕ 𝒜[X/0]`. -/
@[expose] noncomputable def decrAut [DecidableEq V] (A : FinLinAut V) (X : V) : FinLinAut V :=
  weightedUnion (A.decrPos X) (A.labelSubsZero X) 1 1

theorem decrPos_isNormalized [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized) (X : V) :
    (A.decrPos X).IsNormalized :=
  prodDFA_isNormalized hA _

theorem decrAut_isNormalized [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized) (X : V) :
    (A.decrAut X).IsNormalized :=
  weightedUnion_isNormalized (decrPos_isNormalized hA X) (labelSubsZero_isNormalized hA X) 1 1

@[simp] theorem decrAut_numStates [DecidableEq V] (A : FinLinAut V) (X : V) :
    (A.decrAut X).numStates = A.numStates * 2 + A.numStates := rfl

theorem decrAut_size_le [DecidableEq V] (A : FinLinAut V) (X : V) :
    (A.decrAut X).size ≤ 3 * A.size := by
  classical
  let P := A.prodDFA (FinDFA.lt X 1).compl
  have hpos_size : (A.decrPos X).size ≤ P.size := by
    unfold size
    change (Finset.univ.filter fun p : Fin P.numStates × Fin P.numStates =>
      ((A.decrPos X).trans p.1 p.2).weight ≠ 0).card ≤ _
    refine Finset.card_le_card fun ⟨u, v⟩ hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change (if (finProdFinEquiv.symm u).2.1 = 0 ∧ (finProdFinEquiv.symm v).2.1 = 1 ∧
        (P.trans u v).var = some X then LinEntry.eps (P.trans u v).weight
      else P.trans u v).weight ≠ 0 at hp
    split_ifs at hp <;> simpa using hp
  have hprod : P.size ≤ A.size * 2 := prodDFA_size_le A (FinDFA.lt X 1).compl
  have hzero : (A.labelSubsZero X).size ≤ A.size := labelSubsZero_size_le A X
  unfold decrAut
  rw [weightedUnion_size]
  omega

/-- Key algebraic identity for Definition 7: `X · ‖decrPos(𝒜, X)‖ = ‖𝒜 × ℬ_{X>0}‖`. -/
theorem X_mul_decrPos_behavior [DecidableEq V] (A : FinLinAut V) (X : V) :
    MvPowerSeries.X X * (A.decrPos X).behavior =
      (A.prodDFA (FinDFA.lt X 1).compl).behavior := by
  let B := (FinDFA.lt X 1).compl
  let s0 : Fin B.numStates := ⟨0, B.numStates_pos⟩
  let s1 : Fin B.numStates := ⟨1, show 1 < 2 by decide⟩
  have hstep_s0 : ∀ Y : V, B.dfa.step s0 Y = if Y = X then s1 else s0 := fun Y => by
    let s0' : Fin (FinDFA.lt X 1).numStates := ⟨0, show 0 < 2 by decide⟩
    ext
    change ((FinDFA.lt X 1).dfa.step s0' Y).val = _
    rw [FinDFA.lt_step_val]
    split_ifs <;> simp [s0', s0, s1]
  have hstep_s1 : ∀ Y : V, B.dfa.step s1 Y = s1 := fun Y => by
    let s1' : Fin (FinDFA.lt X 1).numStates := ⟨1, show 1 < 2 by decide⟩
    ext
    change ((FinDFA.lt X 1).dfa.step s1' Y).val = _
    rw [FinDFA.lt_step_val]
    split_ifs <;> simp [s1', s1]
  have hs0_ne_s1 : s0 ≠ s1 := by intro h; have := congrArg Fin.val h; simp [s0, s1] at this
  have hstart : B.dfa.start = s0 := rfl
  have hacc_s0 : s0 ∉ B.dfa.accept := by
    change ¬ (s0 ∉ (FinDFA.lt X 1).dfa.accept)
    exact not_not.mpr (show (0 : ℕ) < 1 by decide)
  have hacc_s1 : s1 ∈ B.dfa.accept := by
    change ¬ ((1 : ℕ) < 1)
    decide
  let eSum : Fin A.numStates ⊕ Fin A.numStates ≃ Fin A.numStates × Fin B.numStates :=
    { toFun := fun s => Sum.elim (fun q => (q, s0)) (fun q => (q, s1)) s
      invFun := fun ⟨q, i⟩ => if i.1 = 0 then Sum.inl q else Sum.inr q
      left_inv := fun s => by cases s <;> simp [s0, s1]
      right_inv := fun ⟨q, i⟩ => by
        rcases i with ⟨v, hv⟩
        change v < 2 at hv
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · simp [s0]
        · simp [s1] }
  let e : Fin A.numStates ⊕ Fin A.numStates ≃ Fin (A.prodDFA B).numStates :=
    eSum.trans finProdFinEquiv
  let ed : Fin A.numStates ⊕ Fin A.numStates ≃ Fin (A.decrPos X).numStates :=
    eSum.trans finProdFinEquiv
  let M₀ : Matrix (Fin A.numStates) (Fin A.numStates) (MvPowerSeries V ℝ≥0∞) :=
    fun q r => if (A.trans q r).var = some X then 0 else (A.trans q r).toSeries
  let M₁ : Matrix (Fin A.numStates) (Fin A.numStates) (MvPowerSeries V ℝ≥0∞) :=
    A.toWeightedAutomaton.trans
  let C_strip : Matrix (Fin A.numStates) (Fin A.numStates) (MvPowerSeries V ℝ≥0∞) :=
    fun q r => if (A.trans q r).var = some X then
      MvPowerSeries.C ((A.trans q r).weight : ℝ≥0∞) else 0
  let C_full : Matrix (Fin A.numStates) (Fin A.numStates) (MvPowerSeries V ℝ≥0∞) :=
    fun q r => MvPowerSeries.X X * C_strip q r
  let N_decr := Matrix.fromBlocks M₀ C_strip 0 M₁
  let N_prod := Matrix.fromBlocks M₀ C_full 0 M₁
  have he_symm : ∀ u : Fin (A.prodDFA B).numStates, e.symm u = eSum.symm (finProdFinEquiv.symm u) :=
    fun _ => rfl
  have hM_prod : (A.prodDFA B).toWeightedAutomaton.trans = N_prod.submatrix e.symm e.symm :=
    Matrix.ext fun u v => by
      rw [toWeightedAutomaton_trans, Matrix.submatrix_apply, he_symm, he_symm]
      dsimp only [N_prod]
      cases hu : eSum.symm (finProdFinEquiv.symm u) with
      | inl q =>
        have hu' : finProdFinEquiv.symm u = (q, s0) := by
          have := congrArg eSum hu; rw [Equiv.apply_symm_apply] at this; exact this
        cases hv : eSum.symm (finProdFinEquiv.symm v) with
        | inl r =>
          have hv' : finProdFinEquiv.symm v = (r, s0) := by
            have := congrArg eSum hv; rw [Equiv.apply_symm_apply] at this; exact this
          rw [Matrix.fromBlocks_apply₁₁]
          dsimp only [prodDFA, M₀]
          rw [hu', hv']
          dsimp only
          cases hvar : (A.trans q r).var with
          | none => simp
          | some Y =>
            dsimp only
            rw [hstep_s0]
            by_cases hYX : Y = X
            · subst hYX; simp [hs0_ne_s1]
            · simp [hYX]
        | inr r =>
          have hv' : finProdFinEquiv.symm v = (r, s1) := by
            have := congrArg eSum hv; rw [Equiv.apply_symm_apply] at this; exact this
          rw [Matrix.fromBlocks_apply₁₂]
          dsimp only [prodDFA, C_full, C_strip]
          rw [hu', hv']
          dsimp only
          cases hvar : (A.trans q r).var with
          | none => simp [hs0_ne_s1.symm]
          | some Y =>
            dsimp only
            rw [hstep_s0]
            by_cases hYX : Y = X
            · subst hYX; simp [LinEntry.toSeries_eq_of_var_some hvar, mul_comm]
            · simp [hYX, hs0_ne_s1.symm]
      | inr q =>
        have hu' : finProdFinEquiv.symm u = (q, s1) := by
          have := congrArg eSum hu; rw [Equiv.apply_symm_apply] at this; exact this
        cases hv : eSum.symm (finProdFinEquiv.symm v) with
        | inl r =>
          have hv' : finProdFinEquiv.symm v = (r, s0) := by
            have := congrArg eSum hv; rw [Equiv.apply_symm_apply] at this; exact this
          rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          dsimp only [prodDFA]
          rw [hu', hv']
          dsimp only
          cases hvar : (A.trans q r).var with
          | none => simp [hs0_ne_s1]
          | some Y => dsimp only; rw [hstep_s1]; simp [hs0_ne_s1]
        | inr r =>
          have hv' : finProdFinEquiv.symm v = (r, s1) := by
            have := congrArg eSum hv; rw [Equiv.apply_symm_apply] at this; exact this
          rw [Matrix.fromBlocks_apply₂₂]
          dsimp only [prodDFA, M₁]
          rw [toWeightedAutomaton_trans, hu', hv']
          dsimp only
          cases hvar : (A.trans q r).var with
          | none => simp
          | some Y => dsimp only; rw [hstep_s1]; simp
  have hval_inl : ∀ q : Fin A.numStates, (finProdFinEquiv.symm (e (Sum.inl q))).2.1 = 0 := fun q =>
    congrArg (fun p : Fin A.numStates × Fin B.numStates => p.2.1)
      (finProdFinEquiv.symm_apply_apply (q, s0))
  have hval_inr : ∀ q : Fin A.numStates, (finProdFinEquiv.symm (e (Sum.inr q))).2.1 = 1 := fun q =>
    congrArg (fun p : Fin A.numStates × Fin B.numStates => p.2.1)
      (finProdFinEquiv.symm_apply_apply (q, s1))
  have hP_eq : ∀ a b : Fin A.numStates ⊕ Fin A.numStates,
      ((A.prodDFA B).trans (e a) (e b)).toSeries = N_prod a b := fun a b => by
    have h := congrFun (congrFun hM_prod (e a)) (e b)
    rw [toWeightedAutomaton_trans, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at h
    exact h
  have hP_cross : ∀ q r : Fin A.numStates,
      (A.prodDFA B).trans (e (Sum.inl q)) (e (Sum.inr r)) =
        if (A.trans q r).var = some X then A.trans q r else LinEntry.zero := by
    intro q r
    have h1 : (A.prodDFA B).trans (e (Sum.inl q)) (e (Sum.inr r)) =
        match (A.trans q r).var with
        | none => if s1 = s0 then A.trans q r else LinEntry.zero
        | some Y => if s1 = B.dfa.step s0 Y then A.trans q r else LinEntry.zero := by
      have hp1 : finProdFinEquiv.symm (e (Sum.inl q)) = (q, s0) :=
        finProdFinEquiv.symm_apply_apply (q, s0)
      have hp2 : finProdFinEquiv.symm (e (Sum.inr r)) = (r, s1) :=
        finProdFinEquiv.symm_apply_apply (r, s1)
      exact congrArg₂
        (fun (p₁ p₂ : Fin A.numStates × Fin B.numStates) =>
          match (A.trans p₁.1 p₂.1).var with
          | none => if p₂.2 = p₁.2 then A.trans p₁.1 p₂.1 else LinEntry.zero
          | some Y => if p₂.2 = B.dfa.step p₁.2 Y then A.trans p₁.1 p₂.1 else LinEntry.zero)
        hp1 hp2
    rw [h1]
    cases hvar : (A.trans q r).var with
    | none => simp [hs0_ne_s1.symm]
    | some Y =>
      dsimp only
      rw [hstep_s0]
      by_cases hYX : Y = X
      · subst hYX; simp
      · simp [hYX, hs0_ne_s1.symm]
  have hM_decr_entry : ∀ a b : Fin A.numStates ⊕ Fin A.numStates,
      ((A.decrPos X).trans (ed a) (ed b)).toSeries = N_decr a b := by
    intro a b
    have hdef : (A.decrPos X).trans (ed a) (ed b) =
        if (finProdFinEquiv.symm (e a)).2.1 = 0 ∧ (finProdFinEquiv.symm (e b)).2.1 = 1 ∧
            ((A.prodDFA B).trans (e a) (e b)).var = some X then
          LinEntry.eps ((A.prodDFA B).trans (e a) (e b)).weight
        else (A.prodDFA B).trans (e a) (e b) := rfl
    rw [hdef]
    cases a with
    | inl q =>
      cases b with
      | inl r =>
        have hfalse : ¬ ((finProdFinEquiv.symm (e (Sum.inl q))).2.1 = 0 ∧
            (finProdFinEquiv.symm (e (Sum.inl r))).2.1 = 1 ∧
            ((A.prodDFA B).trans (e (Sum.inl q)) (e (Sum.inl r))).var = some X) := by
          rw [hval_inl q, hval_inl r]; omega
        simp only [hfalse, ite_false]
        exact (hP_eq (Sum.inl q) (Sum.inl r)).trans rfl
      | inr r =>
        rw [hval_inl q, hval_inr r, hP_cross q r]
        dsimp only [N_decr]
        rw [Matrix.fromBlocks_apply₁₂]
        dsimp only [C_strip]
        by_cases hvar : (A.trans q r).var = some X
        · simp [hvar]
        · simp [hvar]
    | inr q =>
      cases b with
      | inl r =>
        have hfalse : ¬ ((finProdFinEquiv.symm (e (Sum.inr q))).2.1 = 0 ∧
            (finProdFinEquiv.symm (e (Sum.inl r))).2.1 = 1 ∧
            ((A.prodDFA B).trans (e (Sum.inr q)) (e (Sum.inl r))).var = some X) := by
          rw [hval_inr q]; omega
        simp only [hfalse, ite_false]
        exact (hP_eq (Sum.inr q) (Sum.inl r)).trans rfl
      | inr r =>
        have hfalse : ¬ ((finProdFinEquiv.symm (e (Sum.inr q))).2.1 = 0 ∧
            (finProdFinEquiv.symm (e (Sum.inr r))).2.1 = 1 ∧
            ((A.prodDFA B).trans (e (Sum.inr q)) (e (Sum.inr r))).var = some X) := by
          rw [hval_inr q]; omega
        simp only [hfalse, ite_false]
        exact (hP_eq (Sum.inr q) (Sum.inr r)).trans rfl
  have hM_decr : (A.decrPos X).toWeightedAutomaton.trans = N_decr.submatrix ed.symm ed.symm :=
    Matrix.ext fun u v => by
      obtain ⟨a, rfl⟩ := ed.surjective u
      obtain ⟨b, rfl⟩ := ed.surjective v
      rw [toWeightedAutomaton_trans, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      exact hM_decr_entry a b
  have hstar_rel : ∀ q r : Fin A.numStates,
      MvPowerSeries.X X * matStar N_decr (Sum.inl q) (Sum.inr r) =
        matStar N_prod (Sum.inl q) (Sum.inr r) := by
    intro q r
    rw [matStar_blockUpperTriangular, matStar_blockUpperTriangular,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂]
    simp only [Matrix.mul_apply]
    simp only [C_full]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hsum_eq : ∀ {α β : Type} [Fintype α] [Fintype β] (eqv : α ≃ β)
      (F : β → β → MvPowerSeries V ℝ≥0∞),
      (∑ u : β, ∑ v : β, F u v) = ∑ a : α, ∑ b : α, F (eqv a) (eqv b) := by
    intro α β _ _ eqv F
    rw [← Equiv.sum_comp eqv]
    exact Finset.sum_congr rfl fun a _ => (Equiv.sum_comp eqv (F (eqv a))).symm
  simp only [behavior_eq_toWeightedAutomaton]
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum,
    hM_decr, hM_prod,
    hsum_eq ed (fun u v => (A.decrPos X).toWeightedAutomaton.init u *
      matStar (N_decr.submatrix ed.symm ed.symm) u v *
      (A.decrPos X).toWeightedAutomaton.final v),
    hsum_eq e (fun u v => (A.prodDFA B).toWeightedAutomaton.init u *
      matStar (N_prod.submatrix e.symm e.symm) u v *
      (A.prodDFA B).toWeightedAutomaton.final v)]
  simp_rw [Fintype.sum_sum_type]
  have hini_inr : ∀ q : Fin A.numStates,
      (A.prodDFA B).toWeightedAutomaton.init (e (Sum.inr q)) = 0 := fun q => by
    rw [toWeightedAutomaton_init]
    have h1 : (A.prodDFA B).init (e (Sum.inr q)) =
        if s1 = B.dfa.start then A.init q else LinEntry.zero :=
      congrArg (fun p : Fin A.numStates × Fin B.numStates =>
          if p.2 = B.dfa.start then A.init p.1 else LinEntry.zero)
        (finProdFinEquiv.symm_apply_apply (q, s1))
    rw [h1, hstart]
    simp [hs0_ne_s1.symm]
  have hfin_inl : ∀ r : Fin A.numStates,
      (A.prodDFA B).toWeightedAutomaton.final (e (Sum.inl r)) = 0 := fun r => by
    classical
    rw [toWeightedAutomaton_final]
    have h1 : (A.prodDFA B).final (e (Sum.inl r)) =
        if s0 ∈ B.dfa.accept then A.final r else LinEntry.zero :=
      congrArg (fun p : Fin A.numStates × Fin B.numStates =>
          if p.2 ∈ B.dfa.accept then A.final p.1 else LinEntry.zero)
        (finProdFinEquiv.symm_apply_apply (r, s0))
    rw [h1]
    simp [hacc_s0]
  have hini_eq : ∀ z : Fin A.numStates ⊕ Fin A.numStates,
      (A.decrPos X).toWeightedAutomaton.init (ed z) =
        (A.prodDFA B).toWeightedAutomaton.init (e z) := fun z => by
    have h1 := toWeightedAutomaton_init (A.decrPos X) (ed z)
    have h2 := toWeightedAutomaton_init (A.prodDFA B) (e z)
    rw [h1, h2]; rfl
  have hfin_eq : ∀ z : Fin A.numStates ⊕ Fin A.numStates,
      (A.decrPos X).toWeightedAutomaton.final (ed z) =
        (A.prodDFA B).toWeightedAutomaton.final (e z) := fun z => by
    have h1 := toWeightedAutomaton_final (A.decrPos X) (ed z)
    have h2 := toWeightedAutomaton_final (A.prodDFA B) (e z)
    rw [h1, h2]; rfl
  simp_rw [hini_eq, hfin_eq, hini_inr, hfin_inl, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  simp only [Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [matStar_reindex ed N_decr (Sum.inl q) (Sum.inr r),
    matStar_reindex e N_prod (Sum.inl q) (Sum.inr r), ← hstar_rel q r]
  ring

theorem decrPos_coeff_behavior [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized)
    (X : V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (A.decrPos X).behavior =
      MvPowerSeries.coeff (σ + Finsupp.single X 1) A.behavior := by
  classical
  have hX : MvPowerSeries.coeff (σ + Finsupp.single X 1)
      (MvPowerSeries.X X * (A.decrPos X).behavior) =
      MvPowerSeries.coeff σ (A.decrPos X).behavior := by
    rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single X 1, σ)]
    · simp
    · intro p hp hne
      rw [MvPowerSeries.coeff_X]
      have hp1 : p.1 ≠ Finsupp.single X 1 := by
        intro h1
        apply hne
        have hsum : p.1 + p.2 = σ + Finsupp.single X 1 := Finset.mem_antidiagonal.mp hp
        rw [h1, add_comm] at hsum
        exact Prod.ext h1 (add_right_cancel hsum)
      simp [hp1]
    · intro h
      have hmem : (Finsupp.single X 1, σ) ∈ Finset.antidiagonal (σ + Finsupp.single X 1) :=
        Finset.mem_antidiagonal.mpr (add_comm (Finsupp.single X 1) σ)
      exact absurd hmem h
  rw [← hX, X_mul_decrPos_behavior]
  have hmod : dfaModelsGuard (FinDFA.lt X 1).compl.dfa (.not (.lt X 1)) := by
    intro w
    change w ∈ (FinDFA.lt X 1).compl.dfa.accepts ↔ ¬ (Guard.lt X 1).eval (parikh w)
    rw [FinDFA.accepts_compl]
    exact not_congr (FinDFA.lt_modelsGuard X 1 w)
  rw [prodDFA_guard_coeff_behavior hA hmod]
  simp

/-- Exact monus-decrement semantics of Definition 7 (`def:decr`, `main.tex:1001-1006`):
for any normalized `A`, `‖𝒜^{X--}‖(σ)` equals `‖𝒜‖(σ) + ‖𝒜‖(σ + 1_X)` if `σ(X) = 0`, and
`‖𝒜‖(σ + 1_X)` if `σ(X) > 0`. -/
theorem decrAut_coeff_behavior [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized)
    (X : V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (A.decrAut X).behavior =
      if σ X = 0 then
        MvPowerSeries.coeff σ A.behavior + MvPowerSeries.coeff (σ + Finsupp.single X 1) A.behavior
      else
        MvPowerSeries.coeff (σ + Finsupp.single X 1) A.behavior := by
  unfold decrAut
  rw [weightedUnion_behavior, map_add, ENNReal.coe_one, map_one, one_mul, one_mul,
    decrPos_coeff_behavior hA X σ, labelSubsZero_behavior hA X, coeff_substVar_zero]
  split_ifs <;> simp [add_comm]

theorem decrAut_mass [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized) (X : V) :
    (A.decrAut X).mass = A.mass := by
  classical
  have hpos_mass : (A.decrPos X).mass = (A.prodDFA (FinDFA.lt X 1).compl).mass := by
    simp only [mass_eq_seriesMass]
    have hX : seriesMass (MvPowerSeries.X X : MvPowerSeries V ℝ≥0∞) = 1 := by
      have h1 := seriesMass_toSeries (LinEntry.ofVar 1 X)
      rw [LinEntry.toSeries_ofVar, ENNReal.coe_one, map_one, one_mul] at h1
      simpa using h1
    rw [← X_mul_decrPos_behavior, seriesMass_mul, hX, one_mul]
  have hzero_mass : (A.labelSubsZero X).mass = (A.prodDFA (FinDFA.lt X 1)).mass := by
    simp only [mass_eq_tsum]
    congr 1; funext σ
    rw [labelSubsZero_behavior hA X, coeff_substVar_zero,
      prodDFA_guard_coeff_behavior hA (FinDFA.lt_modelsGuard X 1) σ]
    simp
  unfold decrAut
  rw [weightedUnion_mass, ENNReal.coe_one, one_mul, one_mul, hpos_mass, hzero_mass, add_comm]
  exact prodDFA_guard_compl_mass hA (.lt X 1)

end FinLinAut

/-- Exact transition-size identity for `A.prodDFA B`: every nonzero transition of `A` induces
exactly `B.numStates` nonzero transitions in `A.prodDFA B` (one per DFA state `s`, stepping to
`s` on ε-transitions and to `B.dfa.step s X` on `X`-transitions). -/
theorem prodDFA_size_eq {V : Type} (A : FinLinAut V) (B : FinDFA V) :
    (A.prodDFA B).size = A.size * B.numStates := by
  classical
  let e := Equiv.prodCongr (finProdFinEquiv (m := A.numStates) (n := B.numStates))
    (finProdFinEquiv (m := A.numStates) (n := B.numStates))
  rw [FinLinAut.size_eq_card, FinLinAut.size_eq_card]
  change (Finset.univ.filter fun p : Fin (A.numStates * B.numStates) ×
      Fin (A.numStates * B.numStates) => ((A.prodDFA B).trans p.1 p.2).weight ≠ 0).card = _
  have hcard :
      (Finset.univ.filter fun p : Fin (A.numStates * B.numStates) ×
          Fin (A.numStates * B.numStates) => ((A.prodDFA B).trans p.1 p.2).weight ≠ 0).card =
      (Finset.univ.filter fun p : (Fin A.numStates × Fin B.numStates) ×
          (Fin A.numStates × Fin B.numStates) =>
        ((A.prodDFA B).trans (finProdFinEquiv p.1) (finProdFinEquiv p.2)).weight ≠ 0).card := by
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h1 : finProdFinEquiv (e.symm p).1 = p.1 := finProdFinEquiv.apply_symm_apply p.1
      have h2 : finProdFinEquiv (e.symm p).2 = p.2 := finProdFinEquiv.apply_symm_apply p.2
      rw [h1, h2]
      exact hp
    · intro p₁ _ p₂ _ h; exact e.symm.injective h
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hcard]
  let f : (Fin A.numStates × Fin A.numStates) × Fin B.numStates →
      (Fin A.numStates × Fin B.numStates) × (Fin A.numStates × Fin B.numStates) :=
    fun ⟨⟨q, r⟩, s⟩ =>
      match (A.trans q r).var with
      | none => ((q, s), (r, s))
      | some X => ((q, s), (r, B.dfa.step s X))
  let dom : Finset ((Fin A.numStates × Fin A.numStates) × Fin B.numStates) :=
    (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
      (A.trans p.1 p.2).weight ≠ 0) ×ˢ (Finset.univ : Finset (Fin B.numStates))
  have hbij : (Finset.univ.filter fun p : (Fin A.numStates × Fin B.numStates) ×
        (Fin A.numStates × Fin B.numStates) =>
      ((A.prodDFA B).trans (finProdFinEquiv p.1) (finProdFinEquiv p.2)).weight ≠ 0) =
      dom.image f := by
    ext ⟨⟨q, s⟩, ⟨r, t⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, dom,
      Finset.mem_product, and_true, FinLinAut.prodDFA_trans_apply]
    constructor
    · intro hp
      cases hv : (A.trans q r).var with
      | none =>
        rw [hv] at hp; dsimp only at hp
        have hts : t = s := by by_contra hne; simp [hne] at hp
        rw [hts] at hp ⊢
        simp only [ite_true] at hp
        exact ⟨((q, r), s), hp, by simp [f, hv]⟩
      | some X =>
        rw [hv] at hp; dsimp only at hp
        have hts : t = B.dfa.step s X := by by_contra hne; simp [hne] at hp
        rw [hts] at hp ⊢
        simp only [ite_true] at hp
        exact ⟨((q, r), s), hp, by simp [f, hv]⟩
    · rintro ⟨⟨⟨q', r'⟩, s'⟩, hne, hfeq⟩
      cases hv : (A.trans q' r').var with
      | none =>
        simp only [f, hv, Prod.mk.injEq] at hfeq
        rcases hfeq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        simp [hv, hne]
      | some X =>
        simp only [f, hv, Prod.mk.injEq] at hfeq
        rcases hfeq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        simp [hv, hne]
  have hinj : Function.Injective f := by
    intro ⟨⟨q₁, r₁⟩, s₁⟩ ⟨⟨q₂, r₂⟩, s₂⟩ h
    dsimp only [f] at h
    cases hv1 : (A.trans q₁ r₁).var <;> cases hv2 : (A.trans q₂ r₂).var <;>
      simp only [hv1, hv2, Prod.mk.injEq] at h <;>
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩ <;> rfl
  rw [hbij, Finset.card_image_of_injective _ hinj]
  simp [dom, Finset.card_product]

theorem FinLinAut.two_mul_le_decrAut_size {V : Type} [DecidableEq V] (A : FinLinAut V) (X : V) :
    2 * A.size ≤ (A.decrAut X).size := by
  classical
  have hpos : (A.decrPos X).size = (A.prodDFA (FinDFA.lt X 1).compl).size := by
    rw [FinLinAut.size_eq_card, FinLinAut.size_eq_card]
    change (Finset.univ.filter fun p : Fin (A.prodDFA (FinDFA.lt X 1).compl).numStates ×
        Fin (A.prodDFA (FinDFA.lt X 1).compl).numStates =>
      ((A.decrPos X).trans p.1 p.2).weight ≠ 0).card =
      (Finset.univ.filter fun p : Fin (A.prodDFA (FinDFA.lt X 1).compl).numStates ×
        Fin (A.prodDFA (FinDFA.lt X 1).compl).numStates =>
      ((A.prodDFA (FinDFA.lt X 1).compl).trans p.1 p.2).weight ≠ 0).card
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if _ then LinEntry.eps ((A.prodDFA (FinDFA.lt X 1).compl).trans u v).weight
      else (A.prodDFA (FinDFA.lt X 1).compl).trans u v).weight ≠ 0 ↔
      ((A.prodDFA (FinDFA.lt X 1).compl).trans u v).weight ≠ 0
    split_ifs <;> rfl
  have hprod := prodDFA_size_eq A (FinDFA.lt X 1).compl
  have hnum : (FinDFA.lt X 1).compl.numStates = 2 := rfl
  rw [hnum] at hprod
  unfold FinLinAut.decrAut
  rw [FinLinAut.weightedUnion_size, hpos, hprod]
  omega

end Papers.arxiv_2509_15074
