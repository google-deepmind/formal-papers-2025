module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04806.FrameworkAndRuns

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Balls and Lower Bounds for Deletions, Insertions, Transpositions, and Substitutions

This module formalizes the error balls, Equations (20)–(21), and Lemma VI.1
(`\label{lem_extensionlowerbound}`, lines 845–894) of Section VI (`\label{sec_boundextension}`)
of Zuo Ye and Gennian Ge, "On the Maximum Size of Codes Under the Damerau-Levenshtein Metric"
(`arXiv:2507.04806v1`), under standard Lean axioms.

## Main declarations

- **Insertions, substitutions, and the 4-parameter ball**:
  `insBall1`, `insBall`, `card_insBall` (Equation (20)), `subSphere1`, `subBall`,
  `card_subBall` (Equation (21)), `HasExtErrorSeq`, `extDelInsTransSubSphere`,
  `extDelInsTransSubBall`, `IsExtErrorCode`.
- **Ball-size lower bound (Lemma VI.1)**:
  `lem_extensionlowerbound`.

## Source correspondence

- Section VI (`\label{sec_boundextension}`, lines 845–894):
  - Equation (20) (`\label{eq_ballsizeinser}`, line 853): `card_insBall`.
  - Equation (21) (`\label{eq_ballsizesub}`, line 857): `card_subBall`.
  - Lemma VI.1 (`\label{lem_extensionlowerbound}`, lines 863–868): `lem_extensionlowerbound`.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: Insertions, Substitutions, Equations (20)–(21), and Error Balls -/

/-- Single-insertion ball $\mathcal{B}_{0,1,0,0}^{(q)}(\mathbf{x})$: all $q$-ary words of length
$|\mathbf{x}| + 1$ containing $\mathbf{x}$ as a subsequence. -/
def insBall1 (q : ℕ) (x : List (Fin q)) : Finset (List (Fin q)) :=
  (wordsOfLength q (x.length + 1)).filter (fun y ↦ x <+ y)

/-- Definitional unfolding of `insBall1`. -/
theorem insBall1_def (q : ℕ) (x : List (Fin q)) :
    insBall1 q x = (wordsOfLength q (x.length + 1)).filter (fun y ↦ x <+ y) := rfl

@[simp, grind =]
theorem mem_insBall1 {q : ℕ} {x y : List (Fin q)} :
    y ∈ insBall1 q x ↔ x <+ y ∧ y.length = x.length + 1 := by
  simp only [insBall1, Finset.mem_filter, mem_wordsOfLength]; tauto

/-- The $s_{\mathrm{I}}$-insertion ball $\mathcal{B}_{0, s_{\mathrm{I}}, 0, 0}^{(q)}(\mathbf{x})$
of all sequences obtained from $\mathbf{x}$ by inserting exactly $s_{\mathrm{I}}$ symbols from
$\Sigma_q$. -/
def insBall (q sI : ℕ) (x : List (Fin q)) : Finset (List (Fin q)) :=
  (wordsOfLength q (x.length + sI)).filter (fun y ↦ x <+ y)

/-- Definitional unfolding of `insBall`. -/
theorem insBall_def (q sI : ℕ) (x : List (Fin q)) :
    insBall q sI x = (wordsOfLength q (x.length + sI)).filter (fun y ↦ x <+ y) := rfl

@[simp, grind =]
theorem mem_insBall {q sI : ℕ} {x y : List (Fin q)} :
    y ∈ insBall q sI x ↔ x <+ y ∧ y.length = x.length + sI := by
  simp only [insBall, Finset.mem_filter, mem_wordsOfLength]; tauto

@[simp, grind =]
theorem insBall_zero (q : ℕ) (x : List (Fin q)) : insBall q 0 x = {x} := by
  ext y
  simp only [mem_insBall, Nat.add_zero, Finset.mem_singleton]
  exact ⟨fun ⟨hsub, hlen⟩ ↦ (hsub.eq_of_length hlen.symm).symm,
    fun h ↦ by subst h; exact ⟨List.Sublist.refl _, rfl⟩⟩

@[simp, grind =]
theorem insBall_one_eq (q : ℕ) (x : List (Fin q)) : insBall q 1 x = insBall1 q x := rfl

theorem insBall_succ (q sI : ℕ) (x : List (Fin q)) :
    insBall q (sI + 1) x = (insBall q sI x).biUnion (insBall1 q) := by
  ext y
  simp only [mem_insBall, Finset.mem_biUnion, mem_insBall1]
  constructor
  · rintro ⟨hsub, hlen⟩
    induction hsub generalizing sI with
    | slnil => simp at hlen
    | @cons ys xs a hsub _ =>
      simp only [List.length_cons] at hlen
      exact ⟨xs, ⟨hsub, by omega⟩, List.sublist_cons_self a xs, rfl⟩
    | @cons_cons ys xs a hsub ih =>
      simp only [List.length_cons] at hlen
      rcases ih sI (by omega) with ⟨z, ⟨hxz, hzlen⟩, hzy, hylen⟩
      exact ⟨a :: z, ⟨hxz.cons_cons a, by simp [hzlen]; omega⟩, hzy.cons_cons a, by simp [hylen]⟩
  · rintro ⟨z, ⟨hxz, hzlen⟩, hzy, hylen⟩
    exact ⟨hxz.trans hzy, by omega⟩

/-- Equation (20) (`\label{eq_ballsizeinser}`): for any $\mathbf{x} \in \Sigma_q^n$ ($q \ge 1$)
and $s_{\mathrm{I}} \ge 0$,
$|\mathcal{B}_{0, s_{\mathrm{I}}, 0, 0}^{(q)}(\mathbf{x})| =
\sum_{i=0}^{s_{\mathrm{I}}} \binom{n + s_{\mathrm{I}}}{i} (q - 1)^i$. -/
theorem card_insBall (q sI : ℕ) (hq : 1 ≤ q) (x : List (Fin q)) :
    #(insBall q sI x) =
      ∑ i ∈ Finset.range (sI + 1), Nat.choose (x.length + sI) i * (q - 1) ^ i := by
  induction hm : x.length + sI generalizing x sI with
  | zero =>
    have hx0 : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hs0 : sI = 0 := by omega
    subst hx0 hs0; simp
  | succ m ih =>
    cases x with
    | nil =>
      have hball_nil : insBall q sI [] = wordsOfLength q sI := by ext y; simp
      rw [hball_nil, card_wordsOfLength]
      have hbin := add_pow (q - 1) 1 sI
      simp only [Nat.sub_add_cancel hq, one_pow, mul_one] at hbin
      have hsI_eq : sI = m + 1 := by simpa using hm
      rw [hbin, hsI_eq]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _
    | cons a xs =>
      cases sI with
      | zero => simp
      | succ k =>
        simp only [List.length_cons] at hm
        let partSame := (insBall q (k + 1) xs).image (List.cons a)
        let partDiff :=
          ((Finset.univ.erase a) ×ˢ insBall q k (a :: xs)).image (fun p ↦ p.1 :: p.2)
        have hunion : insBall q (k + 1) (a :: xs) = partSame ∪ partDiff := by
          ext y
          simp only [mem_insBall, Finset.mem_union, partSame, partDiff, Finset.mem_image,
            Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Prod.exists]
          constructor
          · rintro ⟨hsub, hlen⟩
            cases y with
            | nil => simp at hlen
            | cons b ys =>
              simp only [List.length_cons] at hlen
              by_cases hba : b = a
              · subst hba; refine Or.inl ⟨ys, ⟨?_, by omega⟩, rfl⟩
                cases hsub with
                | cons _ h => exact (List.sublist_cons_self b xs).trans h
                | cons_cons _ h => exact h
              · refine Or.inr ⟨b, ys, ⟨hba, ?_, by simp; omega⟩, rfl⟩
                cases hsub with
                | cons _ h => exact h
                | cons_cons _ _ => exact False.elim (hba rfl)
          · rintro (⟨ys, ⟨hsub, hlen⟩, rfl⟩ | ⟨b, ys, ⟨_, hsub, hlen⟩, rfl⟩)
            · exact ⟨hsub.cons_cons a, by simp [hlen]; omega⟩
            · exact ⟨hsub.cons b, by simp [hlen]; omega⟩
        have hdisj : Disjoint partSame partDiff := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hy2 with ⟨⟨b, zs⟩, hb, hEq⟩
          exact (Finset.mem_erase.mp (Finset.mem_product.mp hb).1).1 (List.cons.inj hEq).1
        have hcardSame : #partSame = #(insBall q (k + 1) xs) :=
          Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
        have hcardDiff : #partDiff = (q - 1) * #(insBall q k (a :: xs)) := by
          rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
              have hc := List.cons.inj h; exact Prod.ext hc.1 hc.2),
            Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin]
        rw [hunion, Finset.card_union_of_disjoint hdisj, hcardSame, hcardDiff,
          ih (x := xs) (sI := k + 1) (by omega),
          ih (x := a :: xs) (sI := k) (by simp; omega)]
        rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
        simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_succ_succ,
          Nat.succ_eq_add_one, add_mul, Finset.sum_add_distrib]
        have hshift :
            ∑ i ∈ Finset.range (k + 1), Nat.choose m i * (q - 1) ^ (i + 1) =
              ∑ i ∈ Finset.range (k + 1), (q - 1) * (Nat.choose m i * (q - 1) ^ i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
        rw [hshift]; omega

/-- Single-substitution sphere $\mathcal{B}_{0,0,0,1}^{(q)}(\mathbf{x}) \setminus \{\mathbf{x}\}$:
all $q$-ary words of length $|\mathbf{x}|$ at Hamming distance $1$ from $\mathbf{x}$. -/
def subSphere1 (q : ℕ) (x : List (Fin q)) : Finset (List (Fin q)) :=
  (wordsOfLength q x.length).filter (fun y ↦ wordHammingDist x y = 1)

/-- Definitional unfolding of `subSphere1`. -/
theorem subSphere1_def (q : ℕ) (x : List (Fin q)) :
    subSphere1 q x = (wordsOfLength q x.length).filter (fun y ↦ wordHammingDist x y = 1) := rfl

@[simp, grind =]
theorem mem_subSphere1 {q : ℕ} {x y : List (Fin q)} :
    y ∈ subSphere1 q x ↔ y.length = x.length ∧ wordHammingDist x y = 1 := by
  simp [subSphere1]

/-- The $t_{\mathrm{S}}$-substitution ball $\mathcal{B}_{0, 0, 0, t_{\mathrm{S}}}^{(q)}(\mathbf{x})$
of all sequences obtained from $\mathbf{x}$ by at most $t_{\mathrm{S}}$ substitutions. -/
def subBall (q tS : ℕ) (x : List (Fin q)) : Finset (List (Fin q)) :=
  (wordsOfLength q x.length).filter (fun y ↦ wordHammingDist x y ≤ tS)

/-- Definitional unfolding of `subBall`. -/
theorem subBall_def (q tS : ℕ) (x : List (Fin q)) :
    subBall q tS x = (wordsOfLength q x.length).filter (fun y ↦ wordHammingDist x y ≤ tS) := rfl

@[simp, grind =]
theorem mem_subBall {q tS : ℕ} {x y : List (Fin q)} :
    y ∈ subBall q tS x ↔ y.length = x.length ∧ wordHammingDist x y ≤ tS := by
  simp [subBall]

@[simp, grind =]
theorem subBall_zero (q : ℕ) (x : List (Fin q)) : subBall q 0 x = {x} := by
  ext y
  simp only [mem_subBall, Nat.le_zero, Finset.mem_singleton]
  exact ⟨fun ⟨hlen, hd⟩ ↦ ((wordHammingDist_eq_zero_iff hlen.symm).mp hd).symm,
    fun h ↦ by subst h; exact ⟨rfl, wordHammingDist_self _⟩⟩

theorem subBall_succ (q tS : ℕ) (x : List (Fin q)) :
    subBall q (tS + 1) x = subBall q tS x ∪ (subBall q tS x).biUnion (subSphere1 q) := by
  ext y
  simp only [mem_subBall, Finset.mem_union, Finset.mem_biUnion, mem_subSphere1]
  constructor
  · rintro ⟨hlen, hd⟩
    by_cases hle : wordHammingDist x y ≤ tS
    · exact Or.inl ⟨hlen, hle⟩
    · right
      have hdeq : wordHammingDist x y = tS + 1 := by omega
      have hex : ∃ z : List (Fin q),
          (z.length = x.length ∧ wordHammingDist x z = tS) ∧
            y.length = z.length ∧ wordHammingDist z y = 1 := by
        clear hle hd
        induction x generalizing y tS with
        | nil => cases y <;> simp at hlen hdeq
        | cons a xs ih =>
          cases y with
          | nil => simp at hlen
          | cons b ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            rw [wordHammingDist_cons_cons] at hdeq
            by_cases hab : a = b
            · subst hab; simp only [↓reduceIte, zero_add] at hdeq
              rcases ih (y := ys) (tS := tS) hlen hdeq with ⟨z', ⟨hzlen, hzd⟩, hyd⟩
              exact ⟨a :: z', ⟨by simp [hzlen], by simp [hzd]⟩,
                by simp [hlen, hzlen], by simp [hyd]⟩
            · simp only [hab, ↓reduceIte] at hdeq
              refine ⟨a :: ys, ⟨by simp [hlen], ?_⟩, by simp [hlen], ?_⟩
              · rw [wordHammingDist_cons_cons]; simp; omega
              · rw [wordHammingDist_cons_cons]; simp [hab]
      rcases hex with ⟨z, ⟨hzlen, hzd⟩, hylen, hyd⟩
      exact ⟨z, ⟨hzlen, by omega⟩, hylen, hyd⟩
  · rintro (⟨hlen, hle⟩ | ⟨z, ⟨hzlen, hzd⟩, hylen, hyd⟩)
    · exact ⟨hlen, by omega⟩
    · have htri := wordHammingDist_triangle hzlen.symm hylen.symm
      exact ⟨by omega, by omega⟩

/-- Equation (21) (`\label{eq_ballsizesub}`): for any $\mathbf{x} \in \Sigma_q^n$ ($q \ge 1$)
and $t_{\mathrm{S}} \ge 0$,
$|\mathcal{B}_{0, 0, 0, t_{\mathrm{S}}}^{(q)}(\mathbf{x})| =
\sum_{i=0}^{t_{\mathrm{S}}} \binom{n}{i} (q - 1)^i$. -/
theorem card_subBall (q tS : ℕ) (x : List (Fin q)) :
    #(subBall q tS x) = ∑ i ∈ Finset.range (tS + 1), Nat.choose x.length i * (q - 1) ^ i := by
  induction x generalizing tS with
  | nil =>
    have hball_nil : subBall q tS [] = {[]} := by
      ext y; simp only [mem_subBall, List.length_nil, List.length_eq_zero_iff, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ by subst h; simp⟩
    rw [hball_nil, Finset.card_singleton, List.length_nil, Finset.sum_range_succ']; simp
  | cons a xs ih =>
    cases tS with
    | zero => simp
    | succ k =>
      let partSame := (subBall q (k + 1) xs).image (List.cons a)
      let partDiff := ((Finset.univ.erase a) ×ˢ subBall q k xs).image (fun p ↦ p.1 :: p.2)
      have hunion : subBall q (k + 1) (a :: xs) = partSame ∪ partDiff := by
        ext y
        simp only [mem_subBall, Finset.mem_union, partSame, partDiff, Finset.mem_image,
          Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Prod.exists]
        constructor
        · rintro ⟨hlen, hd⟩
          cases y with
          | nil => simp at hlen
          | cons b ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            rw [wordHammingDist_cons_cons] at hd
            by_cases hab : a = b
            · subst hab; simp only [↓reduceIte, zero_add] at hd
              exact Or.inl ⟨ys, ⟨hlen, hd⟩, rfl⟩
            · simp only [hab, ↓reduceIte] at hd
              exact Or.inr ⟨b, ys, ⟨Ne.symm hab, hlen, by omega⟩, rfl⟩
        · rintro (⟨ys, ⟨hlen, hd⟩, rfl⟩ | ⟨b, ys, ⟨hba, hlen, hd⟩, rfl⟩)
          · exact ⟨by simp [hlen], by simp [hd]⟩
          · exact ⟨by simp [hlen], by simp [Ne.symm hba]; omega⟩
      have hdisj : Disjoint partSame partDiff := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨⟨b, zs⟩, hb, hEq⟩
        exact (Finset.mem_erase.mp (Finset.mem_product.mp hb).1).1 (List.cons.inj hEq).1
      have hcardSame : #partSame = #(subBall q (k + 1) xs) :=
        Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
      have hcardDiff : #partDiff = (q - 1) * #(subBall q k xs) := by
        rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
            have hc := List.cons.inj h; exact Prod.ext hc.1 hc.2),
          Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcardSame, hcardDiff, ih (k + 1), ih k]
      simp only [List.length_cons]
      rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
      simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_succ_succ,
        Nat.succ_eq_add_one, add_mul, Finset.sum_add_distrib]
      have hshift :
          ∑ i ∈ Finset.range (k + 1), Nat.choose xs.length i * (q - 1) ^ (i + 1) =
            ∑ i ∈ Finset.range (k + 1), (q - 1) * (Nat.choose xs.length i * (q - 1) ^ i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
      rw [hshift]; omega

/-- `HasExtErrorSeq q sD sI tT tS x y` holds if $\mathbf{y}$ is obtained from $\mathbf{x}$ by an
arbitrary interleaved sequence of $s_{\mathrm{D}}$ deletions, $s_{\mathrm{I}}$ insertions,
$t_{\mathrm{T}}$ adjacent transpositions, and $t_{\mathrm{S}}$ single-symbol substitutions. -/
inductive HasExtErrorSeq (q : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List (Fin q) → List (Fin q) → Prop
  | refl (x : List (Fin q)) : HasExtErrorSeq q 0 0 0 0 x x
  | del {sD sI tT tS : ℕ} {x y z : List (Fin q)} :
      HasExtErrorSeq q sD sI tT tS x y → z ∈ delBall 1 y →
      HasExtErrorSeq q (sD + 1) sI tT tS x z
  | ins {sD sI tT tS : ℕ} {x y z : List (Fin q)} :
      HasExtErrorSeq q sD sI tT tS x y → z ∈ insBall1 q y →
      HasExtErrorSeq q sD (sI + 1) tT tS x z
  | trans {sD sI tT tS : ℕ} {x y z : List (Fin q)} :
      HasExtErrorSeq q sD sI tT tS x y → z ∈ transSphere1 y →
      HasExtErrorSeq q sD sI (tT + 1) tS x z
  | sub {sD sI tT tS : ℕ} {x y z : List (Fin q)} :
      HasExtErrorSeq q sD sI tT tS x y → z ∈ subSphere1 q y →
      HasExtErrorSeq q sD sI tT (tS + 1) x z

/-- The finset of $q$-ary words obtained from $\mathbf{x}$ by an arbitrary interleaved sequence of
$s_{\mathrm{D}}$ deletions, $s_{\mathrm{I}}$ insertions, $t_{\mathrm{T}}$ adjacent
transpositions, and $t_{\mathrm{S}}$ substitutions. -/
def extDelInsTransSubSphere (q : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List (Fin q) → Finset (List (Fin q))
  | 0, 0, 0, 0, x => {x}
  | sD + 1, 0, 0, 0, x => (extDelInsTransSubSphere q sD 0 0 0 x).biUnion (delBall 1)
  | 0, sI + 1, 0, 0, x => (extDelInsTransSubSphere q 0 sI 0 0 x).biUnion (insBall1 q)
  | 0, 0, tT + 1, 0, x => (extDelInsTransSubSphere q 0 0 tT 0 x).biUnion transSphere1
  | 0, 0, 0, tS + 1, x => (extDelInsTransSubSphere q 0 0 0 tS x).biUnion (subSphere1 q)
  | sD + 1, sI + 1, 0, 0, x =>
      (extDelInsTransSubSphere q sD (sI + 1) 0 0 x).biUnion (delBall 1) ∪
        (extDelInsTransSubSphere q (sD + 1) sI 0 0 x).biUnion (insBall1 q)
  | sD + 1, 0, tT + 1, 0, x =>
      (extDelInsTransSubSphere q sD 0 (tT + 1) 0 x).biUnion (delBall 1) ∪
        (extDelInsTransSubSphere q (sD + 1) 0 tT 0 x).biUnion transSphere1
  | sD + 1, 0, 0, tS + 1, x =>
      (extDelInsTransSubSphere q sD 0 0 (tS + 1) x).biUnion (delBall 1) ∪
        (extDelInsTransSubSphere q (sD + 1) 0 0 tS x).biUnion (subSphere1 q)
  | 0, sI + 1, tT + 1, 0, x =>
      (extDelInsTransSubSphere q 0 sI (tT + 1) 0 x).biUnion (insBall1 q) ∪
        (extDelInsTransSubSphere q 0 (sI + 1) tT 0 x).biUnion transSphere1
  | 0, sI + 1, 0, tS + 1, x =>
      (extDelInsTransSubSphere q 0 sI 0 (tS + 1) x).biUnion (insBall1 q) ∪
        (extDelInsTransSubSphere q 0 (sI + 1) 0 tS x).biUnion (subSphere1 q)
  | 0, 0, tT + 1, tS + 1, x =>
      (extDelInsTransSubSphere q 0 0 tT (tS + 1) x).biUnion transSphere1 ∪
        (extDelInsTransSubSphere q 0 0 (tT + 1) tS x).biUnion (subSphere1 q)
  | sD + 1, sI + 1, tT + 1, 0, x =>
      (extDelInsTransSubSphere q sD (sI + 1) (tT + 1) 0 x).biUnion (delBall 1) ∪
        (extDelInsTransSubSphere q (sD + 1) sI (tT + 1) 0 x).biUnion (insBall1 q) ∪
        (extDelInsTransSubSphere q (sD + 1) (sI + 1) tT 0 x).biUnion transSphere1
  | sD + 1, sI + 1, 0, tS + 1, x =>
      (extDelInsTransSubSphere q sD (sI + 1) 0 (tS + 1) x).biUnion (delBall 1) ∪
        (extDelInsTransSubSphere q (sD + 1) sI 0 (tS + 1) x).biUnion (insBall1 q) ∪
        (extDelInsTransSubSphere q (sD + 1) (sI + 1) 0 tS x).biUnion (subSphere1 q)
  | sD + 1, 0, tT + 1, tS + 1, x =>
      (extDelInsTransSubSphere q sD 0 (tT + 1) (tS + 1) x).biUnion (delBall 1) ∪
        (extDelInsTransSubSphere q (sD + 1) 0 tT (tS + 1) x).biUnion transSphere1 ∪
        (extDelInsTransSubSphere q (sD + 1) 0 (tT + 1) tS x).biUnion (subSphere1 q)
  | 0, sI + 1, tT + 1, tS + 1, x =>
      (extDelInsTransSubSphere q 0 sI (tT + 1) (tS + 1) x).biUnion (insBall1 q) ∪
        (extDelInsTransSubSphere q 0 (sI + 1) tT (tS + 1) x).biUnion transSphere1 ∪
        (extDelInsTransSubSphere q 0 (sI + 1) (tT + 1) tS x).biUnion (subSphere1 q)
  | sD + 1, sI + 1, tT + 1, tS + 1, x =>
      (extDelInsTransSubSphere q sD (sI + 1) (tT + 1) (tS + 1) x).biUnion (delBall 1) ∪
        (extDelInsTransSubSphere q (sD + 1) sI (tT + 1) (tS + 1) x).biUnion (insBall1 q) ∪
        (extDelInsTransSubSphere q (sD + 1) (sI + 1) tT (tS + 1) x).biUnion transSphere1 ∪
        (extDelInsTransSubSphere q (sD + 1) (sI + 1) (tT + 1) tS x).biUnion (subSphere1 q)

private theorem mem_extDelInsTransSubSphere_imp {q sD sI tT tS : ℕ} {x y : List (Fin q)}
    (h : y ∈ extDelInsTransSubSphere q sD sI tT tS x) :
    HasExtErrorSeq q sD sI tT tS x y := by
  induction hp : sD + sI + tT + tS generalizing sD sI tT tS y with
  | zero =>
    have h1 : sD = 0 := by omega
    have h2 : sI = 0 := by omega
    have h3 : tT = 0 := by omega
    have h4 : tS = 0 := by omega
    subst h1 h2 h3 h4; simp only [extDelInsTransSubSphere, Finset.mem_singleton] at h
    exact h ▸ HasExtErrorSeq.refl y
  | succ k ih =>
    have hdel : ∀ {sD' sI' tT' tS' : ℕ} {S : Finset (List (Fin q))},
        sD' + sI' + tT' + tS' = k →
        (∀ z ∈ S, z ∈ extDelInsTransSubSphere q sD' sI' tT' tS' x) →
        y ∈ S.biUnion (delBall 1) → HasExtErrorSeq q (sD' + 1) sI' tT' tS' x y := by
      intro sD' sI' tT' tS' S hk hS hy
      rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hzy⟩
      exact HasExtErrorSeq.del (ih (hS z hz) hk) hzy
    have hins : ∀ {sD' sI' tT' tS' : ℕ} {S : Finset (List (Fin q))},
        sD' + sI' + tT' + tS' = k →
        (∀ z ∈ S, z ∈ extDelInsTransSubSphere q sD' sI' tT' tS' x) →
        y ∈ S.biUnion (insBall1 q) → HasExtErrorSeq q sD' (sI' + 1) tT' tS' x y := by
      intro sD' sI' tT' tS' S hk hS hy
      rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hzy⟩
      exact HasExtErrorSeq.ins (ih (hS z hz) hk) hzy
    have htrans : ∀ {sD' sI' tT' tS' : ℕ} {S : Finset (List (Fin q))},
        sD' + sI' + tT' + tS' = k →
        (∀ z ∈ S, z ∈ extDelInsTransSubSphere q sD' sI' tT' tS' x) →
        y ∈ S.biUnion transSphere1 → HasExtErrorSeq q sD' sI' (tT' + 1) tS' x y := by
      intro sD' sI' tT' tS' S hk hS hy
      rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hzy⟩
      exact HasExtErrorSeq.trans (ih (hS z hz) hk) hzy
    have hsub : ∀ {sD' sI' tT' tS' : ℕ} {S : Finset (List (Fin q))},
        sD' + sI' + tT' + tS' = k →
        (∀ z ∈ S, z ∈ extDelInsTransSubSphere q sD' sI' tT' tS' x) →
        y ∈ S.biUnion (subSphere1 q) → HasExtErrorSeq q sD' sI' tT' (tS' + 1) x y := by
      intro sD' sI' tT' tS' S hk hS hy
      rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hzy⟩
      exact HasExtErrorSeq.sub (ih (hS z hz) hk) hzy
    rcases sD with _ | sD <;> rcases sI with _ | sI <;>
      rcases tT with _ | tT <;> rcases tS with _ | tS
    · omega
    · simp only [extDelInsTransSubSphere] at h; exact hsub (by omega) (fun _ hz ↦ hz) h
    · simp only [extDelInsTransSubSphere] at h; exact htrans (by omega) (fun _ hz ↦ hz) h
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with h1 | h2
      · exact htrans (by omega) (fun _ hz ↦ hz) h1
      · exact hsub (by omega) (fun _ hz ↦ hz) h2
    · simp only [extDelInsTransSubSphere] at h; exact hins (by omega) (fun _ hz ↦ hz) h
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with h1 | h2
      · exact hins (by omega) (fun _ hz ↦ hz) h1
      · exact hsub (by omega) (fun _ hz ↦ hz) h2
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with h1 | h2
      · exact hins (by omega) (fun _ hz ↦ hz) h1
      · exact htrans (by omega) (fun _ hz ↦ hz) h2
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with (h1 | h2) | h3
      · exact hins (by omega) (fun _ hz ↦ hz) h1
      · exact htrans (by omega) (fun _ hz ↦ hz) h2
      · exact hsub (by omega) (fun _ hz ↦ hz) h3
    · simp only [extDelInsTransSubSphere] at h; exact hdel (by omega) (fun _ hz ↦ hz) h
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with h1 | h2
      · exact hdel (by omega) (fun _ hz ↦ hz) h1
      · exact hsub (by omega) (fun _ hz ↦ hz) h2
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with h1 | h2
      · exact hdel (by omega) (fun _ hz ↦ hz) h1
      · exact htrans (by omega) (fun _ hz ↦ hz) h2
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with (h1 | h2) | h3
      · exact hdel (by omega) (fun _ hz ↦ hz) h1
      · exact htrans (by omega) (fun _ hz ↦ hz) h2
      · exact hsub (by omega) (fun _ hz ↦ hz) h3
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with h1 | h2
      · exact hdel (by omega) (fun _ hz ↦ hz) h1
      · exact hins (by omega) (fun _ hz ↦ hz) h2
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with (h1 | h2) | h3
      · exact hdel (by omega) (fun _ hz ↦ hz) h1
      · exact hins (by omega) (fun _ hz ↦ hz) h2
      · exact hsub (by omega) (fun _ hz ↦ hz) h3
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with (h1 | h2) | h3
      · exact hdel (by omega) (fun _ hz ↦ hz) h1
      · exact hins (by omega) (fun _ hz ↦ hz) h2
      · exact htrans (by omega) (fun _ hz ↦ hz) h3
    · simp only [extDelInsTransSubSphere, Finset.mem_union] at h
      rcases h with ((h1 | h2) | h3) | h4
      · exact hdel (by omega) (fun _ hz ↦ hz) h1
      · exact hins (by omega) (fun _ hz ↦ hz) h2
      · exact htrans (by omega) (fun _ hz ↦ hz) h3
      · exact hsub (by omega) (fun _ hz ↦ hz) h4

private theorem hasExtErrorSeq_imp_mem_sphere {q sD sI tT tS : ℕ} {x y : List (Fin q)}
    (h : HasExtErrorSeq q sD sI tT tS x y) :
    y ∈ extDelInsTransSubSphere q sD sI tT tS x := by
  induction h with
  | refl x => simp [extDelInsTransSubSphere]
  | @del sD sI tT tS x y z _ hzy ih =>
    rcases sI with _ | sI <;> rcases tT with _ | tT <;> rcases tS with _ | tS <;>
      simp only [extDelInsTransSubSphere, Finset.mem_union, Finset.mem_biUnion]
    · exact ⟨y, ih, hzy⟩
    · exact Or.inl ⟨y, ih, hzy⟩
    · exact Or.inl ⟨y, ih, hzy⟩
    · exact Or.inl (Or.inl ⟨y, ih, hzy⟩)
    · exact Or.inl ⟨y, ih, hzy⟩
    · exact Or.inl (Or.inl ⟨y, ih, hzy⟩)
    · exact Or.inl (Or.inl ⟨y, ih, hzy⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨y, ih, hzy⟩))
  | @ins sD sI tT tS x y z _ hzy ih =>
    rcases sD with _ | sD <;> rcases tT with _ | tT <;> rcases tS with _ | tS <;>
      simp only [extDelInsTransSubSphere, Finset.mem_union, Finset.mem_biUnion]
    · exact ⟨y, ih, hzy⟩
    · exact Or.inl ⟨y, ih, hzy⟩
    · exact Or.inl ⟨y, ih, hzy⟩
    · exact Or.inl (Or.inl ⟨y, ih, hzy⟩)
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inl (Or.inr ⟨y, ih, hzy⟩)
    · exact Or.inl (Or.inr ⟨y, ih, hzy⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨y, ih, hzy⟩))
  | @trans sD sI tT tS x y z _ hzy ih =>
    rcases sD with _ | sD <;> rcases sI with _ | sI <;> rcases tS with _ | tS <;>
      simp only [extDelInsTransSubSphere, Finset.mem_union, Finset.mem_biUnion]
    · exact ⟨y, ih, hzy⟩
    · exact Or.inl ⟨y, ih, hzy⟩
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inl (Or.inr ⟨y, ih, hzy⟩)
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inl (Or.inr ⟨y, ih, hzy⟩)
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inl (Or.inr ⟨y, ih, hzy⟩)
  | @sub sD sI tT tS x y z _ hzy ih =>
    rcases sD with _ | sD <;> rcases sI with _ | sI <;> rcases tT with _ | tT <;>
      simp only [extDelInsTransSubSphere, Finset.mem_union, Finset.mem_biUnion]
    · exact ⟨y, ih, hzy⟩
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inr ⟨y, ih, hzy⟩
    · exact Or.inr ⟨y, ih, hzy⟩

@[simp, grind =]
theorem mem_extDelInsTransSubSphere {q sD sI tT tS : ℕ} {x y : List (Fin q)} :
    y ∈ extDelInsTransSubSphere q sD sI tT tS x ↔ HasExtErrorSeq q sD sI tT tS x y :=
  ⟨mem_extDelInsTransSubSphere_imp, hasExtErrorSeq_imp_mem_sphere⟩

/-- The 4-parameter error ball $\mathcal{B}_{s_{\mathrm{D}}, s_{\mathrm{I}}, t_{\mathrm{T}},
t_{\mathrm{S}}}^{(q)}(\mathbf{x})$ of all $q$-ary sequences obtained from $\mathbf{x}$ by
exact $s_{\mathrm{D}}$ deletions, exact $s_{\mathrm{I}}$ insertions, at most $t_{\mathrm{T}}$
adjacent transpositions, and at most $t_{\mathrm{S}}$ substitutions. -/
def extDelInsTransSubBall (q sD sI tT tS : ℕ) (x : List (Fin q)) : Finset (List (Fin q)) :=
  ((Finset.range (tT + 1)) ×ˢ (Finset.range (tS + 1))).biUnion fun p ↦
    extDelInsTransSubSphere q sD sI p.1 p.2 x

/-- Definitional unfolding of `extDelInsTransSubBall`. -/
theorem extDelInsTransSubBall_def (q sD sI tT tS : ℕ) (x : List (Fin q)) :
    extDelInsTransSubBall q sD sI tT tS x =
      ((Finset.range (tT + 1)) ×ˢ (Finset.range (tS + 1))).biUnion fun p ↦
        extDelInsTransSubSphere q sD sI p.1 p.2 x := rfl

@[simp, grind =]
theorem mem_extDelInsTransSubBall {q sD sI tT tS : ℕ} {x y : List (Fin q)} :
    y ∈ extDelInsTransSubBall q sD sI tT tS x ↔
      ∃ tT' ≤ tT, ∃ tS' ≤ tS, HasExtErrorSeq q sD sI tT' tS' x y := by
  simp only [extDelInsTransSubBall, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, mem_extDelInsTransSubSphere, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- A code $\mathcal{C} \subseteq \Sigma_q^n$ is an $(s_{\mathrm{D}}, s_{\mathrm{I}},
t_{\mathrm{T}}, t_{\mathrm{S}})$-correcting code if the error balls
$\mathcal{B}_{s_{\mathrm{D}}, s_{\mathrm{I}}, t_{\mathrm{T}}, t_{\mathrm{S}}}^{(q)}(\mathbf{x})$
and $\mathcal{B}_{s_{\mathrm{D}}, s_{\mathrm{I}}, t_{\mathrm{T}}, t_{\mathrm{S}}}^{(q)}(\mathbf{y})$
are disjoint for all distinct $\mathbf{x}, \mathbf{y} \in \mathcal{C}$. -/
def IsExtErrorCode (q sD sI tT tS : ℕ) (C : Finset (List (Fin q))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    Disjoint (extDelInsTransSubBall q sD sI tT tS x) (extDelInsTransSubBall q sD sI tT tS y)

/-- Definitional unfolding of `IsExtErrorCode`. -/
theorem isExtErrorCode_def (q sD sI tT tS : ℕ) (C : Finset (List (Fin q))) :
    IsExtErrorCode q sD sI tT tS C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        Disjoint (extDelInsTransSubBall q sD sI tT tS x) (extDelInsTransSubBall q sD sI tT tS y) :=
  Iff.rfl

theorem isExtErrorCode_iff_isChannelCode (q sD sI tT tS : ℕ) (C : Finset (List (Fin q))) :
    IsExtErrorCode q sD sI tT tS C ↔ IsChannelCode (extDelInsTransSubBall q sD sI tT tS) C :=
  Iff.rfl

/-! #### Structural properties of `extDelInsTransSubBall` -/

private theorem insBall1_append_left {q : ℕ} (u : List (Fin q)) {v y : List (Fin q)}
    (hy : y ∈ insBall1 q v) : u ++ y ∈ insBall1 q (u ++ v) := by
  rcases mem_insBall1.mp hy with ⟨hsub, _⟩
  exact mem_insBall1.mpr ⟨(List.Sublist.refl u).append hsub, by simp; omega⟩

private theorem insBall1_append_right {q : ℕ} (v : List (Fin q)) {u y : List (Fin q)}
    (hy : y ∈ insBall1 q u) : y ++ v ∈ insBall1 q (u ++ v) := by
  rcases mem_insBall1.mp hy with ⟨hsub, _⟩
  exact mem_insBall1.mpr ⟨hsub.append (List.Sublist.refl v), by simp; omega⟩

private theorem subSphere1_append_left {q : ℕ} (u : List (Fin q)) {v y : List (Fin q)}
    (hy : y ∈ subSphere1 q v) : u ++ y ∈ subSphere1 q (u ++ v) := by
  rcases mem_subSphere1.mp hy with ⟨hlen, hd⟩
  exact mem_subSphere1.mpr ⟨by simp [hlen], by
    rw [wordHammingDist_append_add rfl, wordHammingDist_self, zero_add]; exact hd⟩

private theorem subSphere1_append_right {q : ℕ} (v : List (Fin q)) {u y : List (Fin q)}
    (hy : y ∈ subSphere1 q u) : y ++ v ∈ subSphere1 q (u ++ v) := by
  rcases mem_subSphere1.mp hy with ⟨hlen, hd⟩
  exact mem_subSphere1.mpr ⟨by simp [hlen], by
    rw [wordHammingDist_append_add hlen.symm, wordHammingDist_self, add_zero]; exact hd⟩

private theorem delBall1_append_left {α : Type*} [DecidableEq α] (u : List α) {v y : List α}
    (hy : y ∈ delBall 1 v) : u ++ y ∈ delBall 1 (u ++ v) := by
  rcases mem_delBall.mp hy with ⟨hsub, _⟩
  exact mem_delBall.mpr ⟨(List.Sublist.refl u).append hsub, by simp; omega⟩

private theorem delBall1_append_right {α : Type*} [DecidableEq α] (v : List α) {u y : List α}
    (hy : y ∈ delBall 1 u) : y ++ v ∈ delBall 1 (u ++ v) := by
  rcases mem_delBall.mp hy with ⟨hsub, _⟩
  exact mem_delBall.mpr ⟨hsub.append (List.Sublist.refl v), by simp; omega⟩

private theorem transSphere1_append_left {α : Type*} [DecidableEq α] (u : List α) {v y : List α}
    (hy : y ∈ transSphere1 v) : u ++ y ∈ transSphere1 (u ++ v) := by
  rcases mem_transSphere1_iff_append.mp hy with ⟨p, r, a, b, hne, rfl, rfl⟩
  exact mem_transSphere1_iff_append.mpr ⟨u ++ p, r, a, b, hne, by simp, by simp⟩

private theorem transSphere1_append_right {α : Type*} [DecidableEq α] (v : List α) {u y : List α}
    (hy : y ∈ transSphere1 u) : y ++ v ∈ transSphere1 (u ++ v) := by
  rcases mem_transSphere1_iff_append.mp hy with ⟨p, r, a, b, hne, rfl, rfl⟩
  exact mem_transSphere1_iff_append.mpr ⟨p, r ++ v, a, b, hne, by simp, by simp⟩

theorem append_mem_extDelInsTransSubBall {q sD₁ sI₁ tT₁ tS₁ sD₂ sI₂ tT₂ tS₂ : ℕ}
    {x₁ y₁ x₂ y₂ : List (Fin q)}
    (h₁ : y₁ ∈ extDelInsTransSubBall q sD₁ sI₁ tT₁ tS₁ x₁)
    (h₂ : y₂ ∈ extDelInsTransSubBall q sD₂ sI₂ tT₂ tS₂ x₂) :
    y₁ ++ y₂ ∈ extDelInsTransSubBall q (sD₁ + sD₂) (sI₁ + sI₂) (tT₁ + tT₂) (tS₁ + tS₂)
      (x₁ ++ x₂) := by
  rcases mem_extDelInsTransSubBall.mp h₁ with ⟨tT₁', htT₁, tS₁', htS₁, hseq₁⟩
  rcases mem_extDelInsTransSubBall.mp h₂ with ⟨tT₂', htT₂, tS₂', htS₂, hseq₂⟩
  rw [mem_extDelInsTransSubBall]
  refine ⟨tT₁' + tT₂', Nat.add_le_add htT₁ htT₂, tS₁' + tS₂', Nat.add_le_add htS₁ htS₂, ?_⟩
  clear h₁ h₂ htT₁ htS₁ htT₂ htS₂
  have hleft : HasExtErrorSeq q sD₁ sI₁ tT₁' tS₁' (x₁ ++ x₂) (y₁ ++ x₂) := by
    induction hseq₁ with
    | refl _ => exact HasExtErrorSeq.refl _
    | del _ hzy ih => exact HasExtErrorSeq.del ih (delBall1_append_right x₂ hzy)
    | ins _ hzy ih => exact HasExtErrorSeq.ins ih (insBall1_append_right x₂ hzy)
    | trans _ hzy ih => exact HasExtErrorSeq.trans ih (transSphere1_append_right x₂ hzy)
    | sub _ hzy ih => exact HasExtErrorSeq.sub ih (subSphere1_append_right x₂ hzy)
  induction hseq₂ with
  | refl _ => simpa using hleft
  | del _ hzy ih => exact HasExtErrorSeq.del (ih hleft) (delBall1_append_left y₁ hzy)
  | ins _ hzy ih => exact HasExtErrorSeq.ins (ih hleft) (insBall1_append_left y₁ hzy)
  | trans _ hzy ih => exact HasExtErrorSeq.trans (ih hleft) (transSphere1_append_left y₁ hzy)
  | sub _ hzy ih => exact HasExtErrorSeq.sub (ih hleft) (subSphere1_append_left y₁ hzy)

theorem insBall_subset_extDelInsTransSubBall (q sI : ℕ) (x : List (Fin q)) :
    insBall q sI x ⊆ extDelInsTransSubBall q 0 sI 0 0 x := by
  intro y hy; rw [mem_extDelInsTransSubBall]; refine ⟨0, le_rfl, 0, le_rfl, ?_⟩
  induction sI generalizing y with
  | zero =>
    simp only [insBall_zero, Finset.mem_singleton] at hy; subst hy; exact HasExtErrorSeq.refl _
  | succ sI ih =>
    rw [insBall_succ] at hy; rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hzy⟩
    exact HasExtErrorSeq.ins (ih hz) hzy

private theorem subBall_subset_extDelInsTransSubBall (q tS : ℕ) (x : List (Fin q)) :
    subBall q tS x ⊆ extDelInsTransSubBall q 0 0 0 tS x := by
  intro y hy; rw [mem_extDelInsTransSubBall]
  induction tS generalizing y with
  | zero =>
    simp only [subBall_zero, Finset.mem_singleton] at hy
    subst hy; exact ⟨0, le_rfl, 0, le_rfl, HasExtErrorSeq.refl _⟩
  | succ tS ih =>
    rw [subBall_succ] at hy; rcases Finset.mem_union.mp hy with (hy0 | hy1)
    · rcases ih hy0 with ⟨tT', htT', tS', htS', hseq⟩; exact ⟨tT', htT', tS', by omega, hseq⟩
    · rcases Finset.mem_biUnion.mp hy1 with ⟨z, hz, hzy⟩
      rcases ih hz with ⟨tT', htT', tS', htS', hseq⟩
      exact ⟨tT', htT', tS' + 1, Nat.add_le_add_right htS' 1, HasExtErrorSeq.sub hseq hzy⟩

theorem delBall_subset_extDelInsTransSubBall (q sD : ℕ) (x : List (Fin q)) :
    delBall sD x ⊆ extDelInsTransSubBall q sD 0 0 0 x := by
  intro y hy; rw [mem_extDelInsTransSubBall]; refine ⟨0, le_rfl, 0, le_rfl, ?_⟩
  induction sD generalizing y with
  | zero =>
    simp only [delBall_zero, Finset.mem_singleton] at hy; subst hy; exact HasExtErrorSeq.refl _
  | succ sD ih =>
    rw [delBall_add] at hy; rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hzy⟩
    exact HasExtErrorSeq.del (ih hz) hzy

private theorem transBall_subset_extDelInsTransSubBall (q tT : ℕ) (x : List (Fin q)) :
    transBall tT x ⊆ extDelInsTransSubBall q 0 0 tT 0 x := by
  intro y hy; rw [mem_extDelInsTransSubBall]
  rcases mem_transBall.mp hy with ⟨i, hi, hyi⟩; refine ⟨i, hi, 0, le_rfl, ?_⟩; clear hy hi
  induction i generalizing y with
  | zero =>
    simp only [transSphere_zero, Finset.mem_singleton] at hyi; subst hyi
    exact HasExtErrorSeq.refl _
  | succ i ih =>
    rw [transSphere_add] at hyi; rcases Finset.mem_biUnion.mp hyi with ⟨z, hz, hzy⟩
    rw [transSphere_one] at hzy
    exact HasExtErrorSeq.trans (ih hz) hzy

theorem length_eq_of_mem_extDelInsTransSubBall {q sD sI tT tS : ℕ} {x y : List (Fin q)}
    (h : y ∈ extDelInsTransSubBall q sD sI tT tS x) : y.length + sD = x.length + sI := by
  rcases mem_extDelInsTransSubBall.mp h with ⟨_, htT', _, htS', hseq⟩; clear h htT' htS'
  induction hseq with
  | refl _ => rfl
  | del _ hzy ih => have h1 := (mem_delBall.mp hzy).2; omega
  | ins _ hzy ih => have h1 := (mem_insBall1.mp hzy).2; omega
  | trans _ hzy ih => rw [length_eq_of_mem_transSphere1 hzy]; exact ih
  | sub _ hzy ih => rw [(mem_subSphere1.mp hzy).1]; exact ih

theorem extDelInsTransSubBall_subset_wordsOfLength {q sD sI tT tS n : ℕ} {x : List (Fin q)}
    (hx : x.length = n) (hsD : sD ≤ n) :
    extDelInsTransSubBall q sD sI tT tS x ⊆ wordsOfLength q (n - sD + sI) := by
  intro y hy; rw [mem_wordsOfLength]; have := length_eq_of_mem_extDelInsTransSubBall hy; omega

private theorem runCount_le_add_two_of_mem_insBall1 {q : ℕ} {x y : List (Fin q)}
    (hy : y ∈ insBall1 q x) : runCount y ≤ runCount x + 2 := by
  rcases mem_insBall1.mp hy with ⟨hsub, hlen⟩
  rcases mem_delBall_one_iff_insert.mp (mem_delBall.mpr ⟨hsub, hlen.symm⟩) with ⟨l, r, c, rfl, rfl⟩
  clear hsub hlen
  induction l using List.twoStepInduction with
  | nil => simp only [List.nil_append]; rw [runCount_cons c r]; split_ifs <;> omega
  | singleton a =>
    simp only [List.singleton_append]
    rw [runCount_cons a (c :: r), runCount_cons c r, runCount_cons a r]
    cases r with
    | nil => simp; split_ifs <;> omega
    | cons d ds => simp only [List.head?_cons, Option.some.injEq]; split_ifs <;> omega
  | cons_cons a b ls _ ih =>
    have hb_step := ih b (mem_insBall1.mpr
      ⟨((List.Sublist.refl ls).append (List.sublist_cons_self c r)).cons_cons b, by simp; omega⟩)
    simp only [List.cons_append] at hb_step ⊢
    rw [runCount_cons_cons a b (ls ++ c :: r), runCount_cons_cons a b (ls ++ r)]
    set r1 := runCount (b :: (ls ++ c :: r)); set r2 := runCount (b :: (ls ++ r))
    by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> omega

private theorem runCount_le_add_two_of_mem_subSphere1 {q : ℕ} {x y : List (Fin q)}
    (hy : y ∈ subSphere1 q x) : runCount y ≤ runCount x + 2 := by
  rcases mem_subSphere1.mp hy with ⟨hlen, hd⟩; clear hy
  suffices h : ∀ (x y : List (Fin q)), y.length = x.length → wordHammingDist x y = 1 →
      runCount y ≤ runCount x + 2 ∧ (y.head? ≠ x.head? → runCount y ≤ runCount x + 1) from
    (h x y hlen hd).1
  intro x
  induction x with
  | nil => intro y _ hd; cases y <;> simp at hd
  | cons a xs ih =>
    intro y hlen hd
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [wordHammingDist_cons_cons] at hd
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, zero_add] at hd
        rcases ih ys hlen hd with ⟨hrec1, hrec2⟩
        refine ⟨?_, fun hne ↦ absurd rfl hne⟩
        have h1 := runCount_cons a ys; have h2 := runCount_cons a xs
        by_cases hys_a : ys.head? = some a
        · simp only [hys_a, ↓reduceIte, add_zero] at h1
          split_ifs at h2 <;> omega
        · by_cases hxs_a : xs.head? = some a
          · have hne_head : ys.head? ≠ xs.head? := by rw [hxs_a]; exact hys_a
            have hrec2' := hrec2 hne_head
            simp only [hys_a, hxs_a, ↓reduceIte, add_zero] at h1 h2; omega
          · simp only [hys_a, hxs_a, ↓reduceIte] at h1 h2; omega
      · simp only [hab, ↓reduceIte] at hd
        have hys_eq : ys = xs := ((wordHammingDist_eq_zero_iff hlen.symm).mp (by omega)).symm
        subst hys_eq; have h1 := runCount_cons b ys; have h2 := runCount_cons a ys
        split_ifs at h1 h2 <;> exact ⟨by omega, fun _ ↦ by omega⟩

theorem runCount_le_of_mem_extDelInsTransSubBall {q sD sI tT tS : ℕ} {x y : List (Fin q)}
    (h : y ∈ extDelInsTransSubBall q sD sI tT tS x) :
    runCount y ≤ runCount x + 2 * sI + 2 * tT + 2 * tS := by
  rcases mem_extDelInsTransSubBall.mp h with ⟨tT', htT', tS', htS', hseq⟩
  have hrec : runCount y ≤ runCount x + 2 * sI + 2 * tT' + 2 * tS' := by
    clear h htT' htS'
    induction hseq with
    | refl _ => omega
    | del _ hzy ih => have h1 := runCount_le_of_mem_delBall_one hzy; omega
    | ins _ hzy ih => have h1 := runCount_le_add_two_of_mem_insBall1 hzy; omega
    | trans _ hzy ih => have h1 := runCount_le_add_two_of_mem_transSphere1 hzy; omega
    | sub _ hzy ih => have h1 := runCount_le_add_two_of_mem_subSphere1 hzy; omega
  omega

/-! #### Section 2: Lemma VI.1 (`\label{lem_extensionlowerbound}`) -/

private theorem choose_pow_le_real_ext {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose m k : ℝ) := by
  have hnat : m ^ k ≤ k ^ k * Nat.choose m k := by
    have hfact : k.factorial * m ^ k ≤ k.factorial * (k ^ k * Nat.choose m k) := by
      have hprod1 : k.factorial * m ^ k = ∏ j ∈ Finset.range k, ((k - j) * m) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]; congr 1
        have hrefl := Finset.prod_range_reflect (fun j ↦ j + 1) k
        rw [Finset.prod_range_add_one_eq_factorial] at hrefl; rw [← hrefl]
        exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
      have hprod2 : k ^ k * m.descFactorial k = ∏ j ∈ Finset.range k, (k * (m - j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          Nat.descFactorial_eq_prod_range]
      rw [hprod1, Nat.mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose, hprod2]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      have hkj : k * j ≤ j * m := by rw [Nat.mul_comm j m]; exact Nat.mul_le_mul_right j hkm
      calc (k - j) * m = k * m - j * m := Nat.sub_mul k j m
        _ ≤ k * m - k * j := Nat.sub_le_sub_left hkj (k * m)
        _ = k * (m - j) := (Nat.mul_sub k m j).symm
    exact Nat.le_of_mul_le_mul_left hfact (Nat.factorial_pos k)
  have hreal : (m : ℝ) ^ k ≤ (k : ℝ) ^ k * (Nat.choose m k : ℝ) := by exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  rw [div_pow, div_le_iff₀ hk_pos]; linarith

private theorem pow_sub_div_le_choose_ext {a b c k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hab : b + c * k ≤ a) (ham : a ≤ b + c * m) :
    (((a : ℝ) - (b : ℝ)) / ((c : ℝ) * (k : ℝ))) ^ k ≤ (Nat.choose m k : ℝ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · simp [zero_pow (by omega : k ≠ 0)]
  · have hab_r : (b : ℝ) + (c : ℝ) * (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    have ham_r : (a : ℝ) ≤ (b : ℝ) + (c : ℝ) * (m : ℝ) := by exact_mod_cast ham
    have hck_pos : (0 : ℝ) < (c : ℝ) * (k : ℝ) := mul_pos (Nat.cast_pos.mpr hc_pos) (by positivity)
    have hnn : 0 ≤ ((a : ℝ) - (b : ℝ)) / ((c : ℝ) * (k : ℝ)) :=
      div_nonneg (by linarith) (le_of_lt hck_pos)
    have hdiv : ((a : ℝ) - (b : ℝ)) / ((c : ℝ) * (k : ℝ)) ≤ (m : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hck_pos (by positivity)]; nlinarith
    exact (pow_le_pow_left₀ hnn hdiv k).trans (choose_pow_le_real_ext hk hkm)

private theorem runCount_append_le {α : Type*} [DecidableEq α] (u v : List α) :
    runCount (u ++ v) ≤ runCount u + runCount v := by
  induction u using List.twoStepInduction with
  | nil => simp
  | singleton a =>
    simp only [List.singleton_append, runCount_singleton]
    rw [runCount_cons a v]; split_ifs <;> omega
  | cons_cons a b t _ ih =>
    have hb := ih b; simp only [List.cons_append] at hb ⊢
    rw [runCount_cons_cons a b (t ++ v), runCount_cons_cons a b t]; split_ifs <;> omega

private theorem runs_ne_nil_mem_ext {α : Type*} [DecidableEq α] (x : List α) {r : List α}
    (hr : r ∈ runs x) : r ≠ [] := by
  induction x using List.twoStepInduction with
  | nil => simp at hr
  | singleton a => simp only [runs_singleton, List.mem_singleton] at hr; subst hr; simp
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · subst hab
      rcases List.exists_cons_of_ne_nil (by simp : runs (a :: t) ≠ []) with ⟨r₀, rs, hrs⟩
      have hruns : runs (a :: a :: t) = (a :: r₀) :: rs := by simp [hrs]
      rw [hruns, List.mem_cons] at hr; rcases hr with (rfl | hmem)
      · simp
      · exact ih a (hrs ▸ List.mem_cons_of_mem _ hmem)
    · have hruns : runs (a :: b :: t) = [a] :: runs (b :: t) := by simp [hab]
      rw [hruns, List.mem_cons] at hr; rcases hr with (rfl | hmem)
      · simp
      · exact ih b hmem

private theorem runCount_take_flatten_ext {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k ≤ runCount x) : runCount (((runs x).take k).flatten) = k := by
  induction x using List.twoStepInduction generalizing k with
  | nil => simp only [runCount_nil, Nat.le_zero] at hk; subst hk; rfl
  | singleton a => simp only [runCount_singleton] at hk; interval_cases k <;> rfl
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · subst hab; have hk' : k ≤ runCount (a :: t) := by simpa using hk
      rcases List.exists_cons_of_ne_nil (by simp : runs (a :: t) ≠ []) with ⟨r, rs, hrs⟩
      have hruns : runs (a :: a :: t) = (a :: r) :: rs := by simp [hrs]
      cases k with
      | zero => rfl
      | succ k =>
        rw [hruns, List.take_succ_cons, List.flatten_cons, List.cons_append]
        have hrec := ih a (k := k + 1) hk'; rw [hrs, List.take_succ_cons, List.flatten_cons] at hrec
        cases r with
        | nil => exact absurd rfl (runs_ne_nil_mem_ext (a :: t) (hrs ▸ List.mem_cons_self))
        | cons c cs =>
          have hflat : ((c :: cs) :: rs).flatten = a :: t := by rw [← hrs, flatten_runs]
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
          rcases hflat with ⟨rfl, _⟩
          simp only [List.cons_append, runCount_cons_cons, ↓reduceIte] at hrec ⊢; exact hrec
    · have hk' : k ≤ runCount (b :: t) + 1 := by simpa [hab] using hk
      have hruns : runs (a :: b :: t) = [a] :: runs (b :: t) := by simp [hab]
      cases k with
      | zero => rfl
      | succ k =>
        rw [hruns, List.take_succ_cons, List.flatten_cons, List.singleton_append]
        have hrec := ih b (k := k) (by omega)
        cases k with
        | zero => rfl
        | succ k =>
          rcases List.exists_cons_of_ne_nil (by simp : runs (b :: t) ≠ []) with ⟨r, rs, hrs⟩
          cases r with
          | nil => exact absurd rfl (runs_ne_nil_mem_ext (b :: t) (hrs ▸ List.mem_cons_self))
          | cons c cs =>
            have hflat : ((c :: cs) :: rs).flatten = b :: t := by rw [← hrs, flatten_runs]
            simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
            rcases hflat with ⟨rfl, _⟩
            rw [hrs, List.take_succ_cons, List.flatten_cons, List.cons_append] at hrec ⊢
            simp only [runCount_cons_cons, hab, ↓reduceIte, hrec]

private theorem runCount_drop_flatten_ext {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k ≤ runCount x) : runCount (((runs x).drop k).flatten) = runCount x - k := by
  induction x using List.twoStepInduction generalizing k with
  | nil => simp only [runCount_nil, Nat.le_zero] at hk; subst hk; rfl
  | singleton a => simp only [runCount_singleton] at hk; interval_cases k <;> rfl
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · subst hab; have hk' : k ≤ runCount (a :: t) := by simpa using hk
      rcases List.exists_cons_of_ne_nil (by simp : runs (a :: t) ≠ []) with ⟨r, rs, hrs⟩
      have hruns : runs (a :: a :: t) = (a :: r) :: rs := by simp [hrs]
      cases k with
      | zero => rw [List.drop_zero, flatten_runs]; simp
      | succ k =>
        rw [hruns, List.drop_succ_cons]; have hrec := ih a (k := k + 1) hk'
        rw [hrs, List.drop_succ_cons] at hrec; simpa using hrec
    · have hk' : k ≤ runCount (b :: t) + 1 := by simpa [hab] using hk
      have hruns : runs (a :: b :: t) = [a] :: runs (b :: t) := by simp [hab]
      cases k with
      | zero => rw [List.drop_zero, flatten_runs]; simp
      | succ k =>
        rw [hruns, List.drop_succ_cons]; have hrec := ih b (k := k) (by omega)
        have hrc : runCount (a :: b :: t) = runCount (b :: t) + 1 := by simp [hab]
        rw [hrc, hrec]; omega

private theorem card_delBall_ge_choose_sub_ext {α : Type*} [DecidableEq α] (u : List α) {s : ℕ}
    (hs : 2 * s ≤ runCount u) : Nat.choose (runCount u - s) s ≤ #(delBall s u) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u s with
  | ind n ih =>
    cases s with
    | zero => simp
    | succ s =>
      cases u with
      | nil => simp at hs
      | cons a l =>
        cases l with
        | nil => simp only [runCount_singleton] at hs; omega
        | cons b t =>
          by_cases hab : a = b
          · subst hab
            have hrc : runCount (a :: a :: t) = runCount (a :: t) := by simp
            rw [hrc] at hs ⊢
            have hsub : (delBall (s + 1) (a :: t)).image (List.cons a) ⊆
                delBall (s + 1) (a :: a :: t) := by
              intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
              rcases mem_delBall.mp hy with ⟨hsub_y, hlen_y⟩
              exact mem_delBall.mpr ⟨hsub_y.cons_cons a, by simp at hlen_y ⊢; omega⟩
            have hcard : #(delBall (s + 1) (a :: t)) ≤ #(delBall (s + 1) (a :: a :: t)) := by
              rw [← Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
              exact Finset.card_le_card hsub
            exact (ih (a :: t).length (by simp [← hn]) (a :: t) hs rfl).trans hcard
          · have hrc1 : runCount (a :: b :: t) = runCount (b :: t) + 1 := by simp [hab]
            have hrc2 : runCount (b :: t) ≤ runCount t + 1 := by
              rw [runCount_cons]; split_ifs <;> omega
            have hs_ab : 2 * s + 2 ≤ runCount (a :: b :: t) := by linarith
            let A := (delBall (s + 1) (b :: t)).image (List.cons a)
            let B := (delBall s t).image (List.cons b)
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]; intro z hzA hzB
              rcases Finset.mem_image.mp hzA with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hzB with ⟨_, _, hEq⟩
              exact hab (List.cons.inj hEq).1.symm
            have hsubAB : A ∪ B ⊆ delBall (s + 1) (a :: b :: t) := by
              intro z hz; rcases Finset.mem_union.mp hz with (hzA | hzB)
              · rcases Finset.mem_image.mp hzA with ⟨y, hy, rfl⟩
                rcases mem_delBall.mp hy with ⟨hsub_y, hlen_y⟩
                exact mem_delBall.mpr ⟨hsub_y.cons_cons a, by simp at hlen_y ⊢; omega⟩
              · rcases Finset.mem_image.mp hzB with ⟨y, hy, rfl⟩
                rcases mem_delBall.mp hy with ⟨hsub_y, hlen_y⟩
                exact mem_delBall.mpr ⟨(hsub_y.cons_cons b).cons a, by simp; omega⟩
            have hcard_union : #(delBall (s + 1) (b :: t)) + #(delBall s t) ≤
                #(delBall (s + 1) (a :: b :: t)) := by
              rw [← Finset.card_image_of_injective (delBall (s + 1) (b :: t))
                  (fun _ _ h ↦ (List.cons.inj h).2),
                ← Finset.card_image_of_injective (delBall s t)
                  (fun _ _ h ↦ (List.cons.inj h).2),
                ← Finset.card_union_of_disjoint hdisj]
              exact Finset.card_le_card hsubAB
            let M := (runCount (a :: b :: t) - (s + 1)) - 1
            have hM_succ : runCount (a :: b :: t) - (s + 1) = M + 1 := by
              dsimp only [M]; omega
            have ihB : Nat.choose M s ≤ #(delBall s t) := by
              have hle : M ≤ runCount t - s := by dsimp only [M]; omega
              exact (Nat.choose_le_choose s hle).trans
                (ih t.length (by simp [← hn]) t (by omega) rfl)
            have ihA : Nat.choose M (s + 1) ≤ #(delBall (s + 1) (b :: t)) := by
              by_cases h2s : 2 * (s + 1) ≤ runCount (b :: t)
              · have heqM : M = runCount (b :: t) - (s + 1) := by dsimp only [M]; omega
                rw [heqM]
                exact ih (b :: t).length (by simp [← hn]) (b :: t) h2s rfl
              · have h2s' : ¬ 2 * s + 2 ≤ runCount (b :: t) := by linarith
                have hlt : M < s + 1 := by dsimp only [M]; omega
                rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
            rw [hM_succ, Nat.choose_succ_succ]
            linarith

private theorem card_transBall_ge_choose_half_ext {α : Type*} [DecidableEq α] (v : List α) {t : ℕ}
    (ht : 2 * t ≤ runCount v) : Nat.choose (runCount v / 2) t ≤ #(transBall t v) := by
  induction hr_eq : runCount v using Nat.strong_induction_on generalizing v t with
  | ind m ih =>
    cases t with
    | zero => simp
    | succ t =>
      have hr₁_raw : runCount (((runs v).take 2).flatten) = 2 :=
        runCount_take_flatten_ext v (by omega)
      have hr₂_raw : runCount (((runs v).drop 2).flatten) = runCount v - 2 :=
        runCount_drop_flatten_ext v (by omega)
      have hsplit_raw : v = ((runs v).take 2).flatten ++ ((runs v).drop 2).flatten := by
        conv_lhs => rw [← flatten_runs v, ← List.take_append_drop 2 (runs v), List.flatten_append]
      generalize hv₁ : ((runs v).take 2).flatten = v₁ at hr₁_raw hsplit_raw
      generalize hv₂ : ((runs v).drop 2).flatten = v₂ at hr₂_raw hsplit_raw
      have htr₁ : #(transSphere1 v₁) = 1 := by
        have := card_transSphere1_add_one_eq_runCount ((runCount_pos_iff v₁).mp (by omega)); omega
      rcases Finset.card_eq_one.mp htr₁ with ⟨w₁, hw₁_eq⟩
      have hw₁_mem : w₁ ∈ transSphere1 v₁ := by simp [hw₁_eq]
      have hlen_w : w₁.length = v₁.length := length_eq_of_mem_transSphere1 hw₁_mem
      have hw₁_ne : w₁ ≠ v₁ := fun h ↦ self_notMem_transSphere1 v₁ (h ▸ hw₁_mem)
      have hdisj : Disjoint ((transBall t v₂).image (fun y₂ ↦ w₁ ++ y₂))
          ((transBall (t + 1) v₂).image (fun y₂ ↦ v₁ ++ y₂)) := by
        rw [Finset.disjoint_left]; intro z hz₁ hz₂
        rcases Finset.mem_image.mp hz₁ with ⟨y₂, _, rfl⟩
        rcases Finset.mem_image.mp hz₂ with ⟨y₂', _, hEq⟩
        exact hw₁_ne (List.append_inj_left hEq.symm hlen_w)
      have happend_ball : ∀ {k : ℕ} (u : List α) {y₂ : List α},
          y₂ ∈ transBall k v₂ → u ++ y₂ ∈ transBall k (u ++ v₂) := by
        intro k u y₂ hy₂; rcases mem_transBall.mp hy₂ with ⟨i, hi, hyi⟩
        refine mem_transBall.mpr ⟨i, hi, ?_⟩; clear hy₂ hi
        induction i generalizing y₂ with
        | zero => simp only [transSphere_zero, Finset.mem_singleton] at hyi ⊢; rw [hyi]
        | succ i ihi =>
          rw [transSphere_add] at hyi; rcases Finset.mem_biUnion.mp hyi with ⟨z₂, hz₂, hyz₂⟩
          rcases Finset.mem_biUnion.mp hyz₂ with ⟨w, hw, hyw⟩
          rw [transSphere_zero, Finset.mem_singleton] at hw; subst hw
          exact Finset.mem_biUnion.mpr ⟨u ++ w, ihi hz₂, transSphere1_append_left u hyw⟩
      have hsub_ball : ((transBall t v₂).image (fun y₂ ↦ w₁ ++ y₂)) ∪
          ((transBall (t + 1) v₂).image (fun y₂ ↦ v₁ ++ y₂)) ⊆ transBall (t + 1) v := by
        intro z hz; rcases Finset.mem_union.mp hz with (hz₁ | hz₂)
        · rcases Finset.mem_image.mp hz₁ with ⟨y₂, hy₂, rfl⟩
          rw [hsplit_raw, Nat.add_comm t 1, ← transBall_biUnion_transBall 1 t (v₁ ++ v₂)]
          refine Finset.mem_biUnion.mpr ⟨w₁ ++ v₂, ?_, happend_ball w₁ hy₂⟩
          rw [transBall_one_eq]
          exact Finset.mem_insert_of_mem (transSphere1_append_right v₂ hw₁_mem)
        · rcases Finset.mem_image.mp hz₂ with ⟨y₂, hy₂, rfl⟩
          rw [hsplit_raw]; exact happend_ball v₁ hy₂
      have hcard_union : #(transBall t v₂) + #(transBall (t + 1) v₂) ≤ #(transBall (t + 1) v) := by
        rw [← Finset.card_image_of_injective (transBall t v₂)
            (fun _ _ h ↦ (List.append_right_inj _).mp h),
          ← Finset.card_image_of_injective (transBall (t + 1) v₂)
            (fun _ _ h ↦ (List.append_right_inj _).mp h), ← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub_ball
      have ih₁ := ih (runCount v₂) (by omega) v₂ (t := t) (by omega) rfl
      have ih₂ : Nat.choose (runCount v₂ / 2) (t + 1) ≤ #(transBall (t + 1) v₂) := by
        by_cases h2t : 2 * (t + 1) ≤ runCount v₂
        · exact ih (runCount v₂) (by omega) v₂ (t := t + 1) h2t rfl
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      have heq : runCount v / 2 = runCount v₂ / 2 + 1 := by omega
      have hpascal : Nat.choose (m / 2) (t + 1) =
          Nat.choose (runCount v₂ / 2) t + Nat.choose (runCount v₂ / 2) (t + 1) := by
        rw [← hr_eq, heq, Nat.choose_succ_succ]
      linarith

theorem div_sub_pow_pos_ext {x b c k : ℕ} (hk : k = 0 ∨ b + c * k ≤ x) (hc : 1 ≤ c) :
    0 < (((x : ℝ) - (b : ℝ)) / ((c : ℝ) * (k : ℝ))) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos_nat
  · simp
  · rcases hk with rfl | hle
    · omega
    · have h1 : ((b + c * k : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hle
      simp only [Nat.cast_add, Nat.cast_mul] at h1
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
      have hck_pos : (0 : ℝ) < (c : ℝ) * (k : ℝ) := mul_pos hc_pos hk_pos
      have hnum : 0 < (x : ℝ) - (b : ℝ) := by nlinarith
      positivity

theorem div_sub_pow_mono_ext {y x shift b c k : ℕ} (hyx : y ≤ x + shift)
    (hy : k = 0 ∨ b + c * k + shift ≤ y) (hc : 1 ≤ c) :
    ((((y : ℝ) - (shift : ℝ)) - (b : ℝ)) / ((c : ℝ) * (k : ℝ))) ^ k ≤
      (((x : ℝ) - (b : ℝ)) / ((c : ℝ) * (k : ℝ))) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos_nat
  · simp
  · rcases hy with rfl | hle
    · omega
    · have h1 : ((b + c * k + shift : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hle
      have h2 : (y : ℝ) ≤ ((x + shift : ℕ) : ℝ) := Nat.cast_le.mpr hyx
      simp only [Nat.cast_add, Nat.cast_mul] at h1 h2
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
      have hck_pos : (0 : ℝ) < (c : ℝ) * (k : ℝ) := mul_pos hc_pos hk_pos
      have hnn : 0 ≤ (((y : ℝ) - (shift : ℝ)) - (b : ℝ)) / ((c : ℝ) * (k : ℝ)) :=
        div_nonneg (by nlinarith) (le_of_lt hck_pos)
      exact pow_le_pow_left₀ hnn (div_le_div_of_nonneg_right (by linarith) (le_of_lt hck_pos)) _

/-- Lemma VI.1 (`\label{lem_extensionlowerbound}`): for $q \ge 2$,
$s_{\mathrm{D}} + s_{\mathrm{I}} + t_{\mathrm{T}} + t_{\mathrm{S}} \ge 1$,
$r(\mathbf{x}) \ge \max\{8s_{\mathrm{D}} + 3, 8t_{\mathrm{T}} + 7\}$, and
$|\mathbf{x}| \ge \max\{8s_{\mathrm{I}} + 3, 4t_{\mathrm{S}} + 3\}$,
$|\mathcal{B}_{s_{\mathrm{D}}, s_{\mathrm{I}}, t_{\mathrm{T}},
t_{\mathrm{S}}}^{(q)}(\mathbf{x})| \ge
(q - 1)^{s_{\mathrm{I}} + t_{\mathrm{S}}}
\left(\frac{n - 3 - 4s_{\mathrm{I}}}{4s_{\mathrm{I}}}\right)^{s_{\mathrm{I}}}
\left(\frac{n - 3}{4t_{\mathrm{S}}}\right)^{t_{\mathrm{S}}}
\left(\frac{r - 3 - 4s_{\mathrm{D}}}{4s_{\mathrm{D}}}\right)^{s_{\mathrm{D}}}
\left(\frac{r - 7}{8t_{\mathrm{T}}}\right)^{t_{\mathrm{T}}}$. -/
theorem lem_extensionlowerbound {q sD sI tT tS : ℕ} (hq : 2 ≤ q) (x : List (Fin q))
    (hr : max (8 * sD + 3) (8 * tT + 7) ≤ runCount x)
    (hn : max (8 * sI + 3) (4 * tS + 3) ≤ x.length) :
    (((q : ℝ) - 1) ^ (sI + tS)) *
      (((x.length : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI *
      (((x.length : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS *
      (((runCount x : ℝ) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD *
      (((runCount x : ℝ) - 7) / (8 * (tT : ℝ))) ^ tT ≤
      (#(extDelInsTransSubBall q sD sI tT tS x) : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hr_D : 8 * sD + 3 ≤ runCount x := le_of_max_le_left hr
  have hr_T : 8 * tT + 7 ≤ runCount x := le_of_max_le_right hr
  have hn_I : 8 * sI + 3 ≤ x.length := le_of_max_le_left hn
  have hn_S : 4 * tS + 3 ≤ x.length := le_of_max_le_right hn
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
  let u := x.take (x.length / 2); let v := x.drop (x.length / 2)
  have hx_uv : x = u ++ v := (List.take_append_drop _ x).symm
  have hu_len : x.length / 2 ≤ u.length := by dsimp only [u]; rw [List.length_take]; omega
  have hv_len : x.length / 2 ≤ v.length := by dsimp only [v]; rw [List.length_drop]; omega
  have hrun_uv : runCount x ≤ runCount u + runCount v := hx_uv ▸ runCount_append_le u v
  have hex_quad : ∃ x₁ x₂ x₃ x₄ : List (Fin q),
      (x = x₁ ++ x₂ ++ x₃ ++ x₄ ∨ x = x₃ ++ x₄ ++ x₁ ++ x₂) ∧
      x.length / 4 ≤ x₁.length ∧ x.length / 4 ≤ x₂.length ∧
      runCount x / 4 ≤ runCount x₃ ∧ runCount x / 4 ≤ runCount x₄ := by
    by_cases hrv : runCount x / 2 ≤ runCount v
    · refine ⟨u.take (u.length / 2), u.drop (u.length / 2),
        ((runs v).take (runCount x / 4)).flatten, ((runs v).drop (runCount x / 4)).flatten,
        Or.inl ?_, ?_, ?_, by rw [runCount_take_flatten_ext v (by omega)], ?_⟩
      · conv_lhs => rw [hx_uv, ← List.take_append_drop (u.length / 2) u, ← flatten_runs v,
          ← List.take_append_drop (runCount x / 4) (runs v), List.flatten_append]
        simp [List.append_assoc]
      · rw [List.length_take]; omega
      · rw [List.length_drop]; omega
      · rw [runCount_drop_flatten_ext v (by omega)]; omega
    · refine ⟨v.take (v.length / 2), v.drop (v.length / 2),
        ((runs u).take (runCount x / 4)).flatten, ((runs u).drop (runCount x / 4)).flatten,
        Or.inr ?_, ?_, ?_, by rw [runCount_take_flatten_ext u (by omega)], ?_⟩
      · conv_lhs => rw [hx_uv, ← flatten_runs u, ← List.take_append_drop (runCount x / 4) (runs u),
          List.flatten_append, ← List.take_append_drop (v.length / 2) v]
        simp [List.append_assoc]
      · rw [List.length_take]; omega
      · rw [List.length_drop]; omega
      · rw [runCount_drop_flatten_ext u (by omega)]; omega
  rcases hex_quad with ⟨x₁, x₂, x₃, x₄, hdecomp, hx₁_len, hx₂_len, hx₃_run, hx₄_run⟩
  let S_prod := insBall q sI x₁ ×ˢ subBall q tS x₂ ×ˢ delBall sD x₃ ×ˢ transBall tT x₄
  have hprod_le_ball : #S_prod ≤ #(extDelInsTransSubBall q sD sI tT tS x) := by
    rcases hdecomp with (rfl | rfl)
    · let f : List (Fin q) × List (Fin q) × List (Fin q) × List (Fin q) → List (Fin q) :=
        fun p ↦ p.1 ++ p.2.1 ++ p.2.2.1 ++ p.2.2.2
      have hf_inj : Set.InjOn f (S_prod : Set _) := by
        rintro ⟨a₁, b₁, c₁, d₁⟩ hp₁ ⟨a₂, b₂, c₂, d₂⟩ hp₂ hEq
        simp only [S_prod, Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        rcases hp₁ with ⟨ha₁, hb₁, hc₁, _⟩; rcases hp₂ with ⟨ha₂, hb₂, hc₂, _⟩
        have hla : a₁.length = a₂.length := by rw [(mem_insBall.mp ha₁).2, (mem_insBall.mp ha₂).2]
        have hlb : b₁.length = b₂.length := by rw [(mem_subBall.mp hb₁).1, (mem_subBall.mp hb₂).1]
        have hlc : c₁.length = c₂.length := by
          have := (mem_delBall.mp hc₁).2; have := (mem_delBall.mp hc₂).2; omega
        dsimp only [f] at hEq; simp only [List.append_assoc] at hEq
        have hr1 := List.append_inj_right hEq hla; have hr2 := List.append_inj_right hr1 hlb
        exact Prod.ext (List.append_inj_left hEq hla) (Prod.ext (List.append_inj_left hr1 hlb)
          (Prod.ext (List.append_inj_left hr2 hlc) (List.append_inj_right hr2 hlc)))
      rw [← Finset.card_image_of_injOn hf_inj]; refine Finset.card_le_card fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨⟨a, b, c, d⟩, hp, rfl⟩
      simp only [S_prod, Finset.mem_product] at hp; rcases hp with ⟨ha, hb, hc, hd⟩
      simpa [f] using append_mem_extDelInsTransSubBall (append_mem_extDelInsTransSubBall
        (append_mem_extDelInsTransSubBall (insBall_subset_extDelInsTransSubBall q sI x₁ ha)
          (subBall_subset_extDelInsTransSubBall q tS x₂ hb))
        (delBall_subset_extDelInsTransSubBall q sD x₃ hc))
        (transBall_subset_extDelInsTransSubBall q tT x₄ hd)
    · let f : List (Fin q) × List (Fin q) × List (Fin q) × List (Fin q) → List (Fin q) :=
        fun p ↦ p.2.2.1 ++ p.2.2.2 ++ p.1 ++ p.2.1
      have hf_inj : Set.InjOn f (S_prod : Set _) := by
        rintro ⟨a₁, b₁, c₁, d₁⟩ hp₁ ⟨a₂, b₂, c₂, d₂⟩ hp₂ hEq
        simp only [S_prod, Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        rcases hp₁ with ⟨ha₁, _, hc₁, hd₁⟩; rcases hp₂ with ⟨ha₂, _, hc₂, hd₂⟩
        have hla : a₁.length = a₂.length := by rw [(mem_insBall.mp ha₁).2, (mem_insBall.mp ha₂).2]
        have hlc : c₁.length = c₂.length := by
          have := (mem_delBall.mp hc₁).2; have := (mem_delBall.mp hc₂).2; omega
        have hld : d₁.length = d₂.length := by
          rw [length_eq_of_mem_transBall hd₁, length_eq_of_mem_transBall hd₂]
        dsimp only [f] at hEq; simp only [List.append_assoc] at hEq
        have hr1 := List.append_inj_right hEq hlc; have hr2 := List.append_inj_right hr1 hld
        exact Prod.ext (List.append_inj_left hr2 hla) (Prod.ext (List.append_inj_right hr2 hla)
          (Prod.ext (List.append_inj_left hEq hlc) (List.append_inj_left hr1 hld)))
      rw [← Finset.card_image_of_injOn hf_inj]; refine Finset.card_le_card fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨⟨a, b, c, d⟩, hp, rfl⟩
      simp only [S_prod, Finset.mem_product] at hp; rcases hp with ⟨ha, hb, hc, hd⟩
      simpa [f, Nat.add_comm] using
        append_mem_extDelInsTransSubBall (append_mem_extDelInsTransSubBall
          (append_mem_extDelInsTransSubBall (delBall_subset_extDelInsTransSubBall q sD x₃ hc)
            (transBall_subset_extDelInsTransSubBall q tT x₄ hd))
          (insBall_subset_extDelInsTransSubBall q sI x₁ ha))
          (subBall_subset_extDelInsTransSubBall q tS x₂ hb)
  have hf1 : (((q : ℝ) - 1) ^ sI) *
      (((x.length : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI ≤
      (#(insBall q sI x₁) : ℝ) := by
    cases sI with
    | zero => simp
    | succ sI' =>
      set sI := sI' + 1
      have hterm : (Nat.choose (x₁.length + sI) sI : ℝ) * ((q : ℝ) - 1) ^ sI ≤
          (#(insBall q sI x₁) : ℝ) := by
        have h1 : Nat.choose (x₁.length + sI) sI * (q - 1) ^ sI ≤ #(insBall q sI x₁) := by
          rw [card_insBall q sI hq1 x₁]
          exact Finset.single_le_sum (f := fun i ↦ Nat.choose (x₁.length + sI) i * (q - 1) ^ i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self sI))
        have h2 : ((Nat.choose (x₁.length + sI) sI * (q - 1) ^ sI : ℕ) : ℝ) ≤
            (#(insBall q sI x₁) : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one] at h2
      have hpow := pow_sub_div_le_choose_ext (a := x.length) (b := 3 + 4 * sI) (c := 4)
        (k := sI) (m := x₁.length + sI) (by omega) (by omega) (by omega) (by omega)
      have hsub : ((x.length : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ)) =
          ((x.length : ℝ) - ((3 + 4 * sI : ℕ) : ℝ)) / ((4 : ℕ) * (sI : ℝ)) := by push_cast; ring
      rw [hsub]
      calc (((q : ℝ) - 1) ^ sI) *
            (((x.length : ℝ) - ((3 + 4 * sI : ℕ) : ℝ)) / ((4 : ℕ) * (sI : ℝ))) ^ sI
          ≤ (((q : ℝ) - 1) ^ sI) * (Nat.choose (x₁.length + sI) sI : ℝ) := by gcongr
        _ = (Nat.choose (x₁.length + sI) sI : ℝ) * ((q : ℝ) - 1) ^ sI := mul_comm _ _
        _ ≤ (#(insBall q sI x₁) : ℝ) := hterm
  have hf2 : (((q : ℝ) - 1) ^ tS) * (((x.length : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS ≤
      (#(subBall q tS x₂) : ℝ) := by
    cases tS with
    | zero => simp
    | succ tS' =>
      set tS := tS' + 1
      have hterm : (Nat.choose x₂.length tS : ℝ) * ((q : ℝ) - 1) ^ tS ≤
          (#(subBall q tS x₂) : ℝ) := by
        have h1 : Nat.choose x₂.length tS * (q - 1) ^ tS ≤ #(subBall q tS x₂) := by
          rw [card_subBall q tS x₂]
          exact Finset.single_le_sum (f := fun i ↦ Nat.choose x₂.length i * (q - 1) ^ i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self tS))
        have h2 : ((Nat.choose x₂.length tS * (q - 1) ^ tS : ℕ) : ℝ) ≤
            (#(subBall q tS x₂) : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one] at h2
      have hpow := pow_sub_div_le_choose_ext (a := x.length) (b := 3) (c := 4)
        (k := tS) (m := x₂.length) (by omega) (by omega) (by omega) (by omega)
      have hsub : ((x.length : ℝ) - 3) / (4 * (tS : ℝ)) =
          ((x.length : ℝ) - ((3 : ℕ) : ℝ)) / ((4 : ℕ) * (tS : ℝ)) := by push_cast; ring
      rw [hsub]
      calc (((q : ℝ) - 1) ^ tS) * (((x.length : ℝ) - ((3 : ℕ) : ℝ)) / ((4 : ℕ) * (tS : ℝ))) ^ tS
          ≤ (((q : ℝ) - 1) ^ tS) * (Nat.choose x₂.length tS : ℝ) := by gcongr
        _ = (Nat.choose x₂.length tS : ℝ) * ((q : ℝ) - 1) ^ tS := mul_comm _ _
        _ ≤ (#(subBall q tS x₂) : ℝ) := hterm
  have hf3 : (((runCount x : ℝ) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD ≤
      (#(delBall sD x₃) : ℝ) := by
    cases sD with
    | zero => simp
    | succ sD' =>
      set sD := sD' + 1
      have hcard_del : (Nat.choose (runCount x₃ - sD) sD : ℝ) ≤ (#(delBall sD x₃) : ℝ) := by
        exact_mod_cast card_delBall_ge_choose_sub_ext x₃ (by omega)
      have hpow := pow_sub_div_le_choose_ext (a := runCount x) (b := 3 + 4 * sD) (c := 4)
        (k := sD) (m := runCount x₃ - sD) (by omega) (by omega) (by omega) (by omega)
      have hsub : ((runCount x : ℝ) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ)) =
          ((runCount x : ℝ) - ((3 + 4 * sD : ℕ) : ℝ)) / ((4 : ℕ) * (sD : ℝ)) := by push_cast; ring
      rw [hsub]; exact hpow.trans hcard_del
  have hf4 : (((runCount x : ℝ) - 7) / (8 * (tT : ℝ))) ^ tT ≤ (#(transBall tT x₄) : ℝ) := by
    cases tT with
    | zero => simp
    | succ tT' =>
      set tT := tT' + 1
      have hcard_tr : (Nat.choose (runCount x₄ / 2) tT : ℝ) ≤ (#(transBall tT x₄) : ℝ) := by
        exact_mod_cast card_transBall_ge_choose_half_ext x₄ (by omega)
      have hpow := pow_sub_div_le_choose_ext (a := runCount x) (b := 7) (c := 8)
        (k := tT) (m := runCount x₄ / 2) (by omega) (by omega) (by omega) (by omega)
      have hsub : ((runCount x : ℝ) - 7) / (8 * (tT : ℝ)) =
          ((runCount x : ℝ) - ((7 : ℕ) : ℝ)) / ((8 : ℕ) * (tT : ℝ)) := by push_cast; ring
      rw [hsub]; exact hpow.trans hcard_tr
  have hnn_b : 0 ≤ ((q : ℝ) - 1) ^ tS * (((x.length : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS :=
    mul_nonneg (pow_nonneg hq1_nn _)
      (le_of_lt (div_sub_pow_pos_ext (x := x.length) (b := 3) (c := 4) (k := tS)
        (by omega) (by omega)))
  have hnn_3 : 0 ≤ (((runCount x : ℝ) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD :=
    le_of_lt (by
      have h := div_sub_pow_pos_ext (x := runCount x) (b := 3 + 4 * sD) (c := 4) (k := sD)
        (by omega) (by omega)
      have hsub : ((runCount x : ℝ) - ((3 + 4 * sD : ℕ) : ℝ)) =
          (runCount x : ℝ) - 3 - 4 * (sD : ℝ) := by push_cast; ring
      have hc4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      rwa [hsub, hc4] at h)
  have hnn_4 : 0 ≤ (((runCount x : ℝ) - 7) / (8 * (tT : ℝ))) ^ tT :=
    le_of_lt (div_sub_pow_pos_ext (x := runCount x) (b := 7) (c := 8) (k := tT)
      (by omega) (by omega))
  have h12 : (((q : ℝ) - 1) ^ (sI + tS)) *
      (((x.length : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI *
      (((x.length : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS ≤
      (#(insBall q sI x₁) : ℝ) * (#(subBall q tS x₂) : ℝ) := by
    rw [show (((q : ℝ) - 1) ^ (sI + tS)) *
        (((x.length : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI *
        (((x.length : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS =
      (((q : ℝ) - 1) ^ sI * (((x.length : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI) *
        (((q : ℝ) - 1) ^ tS * (((x.length : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS) by
      rw [pow_add _ sI tS]; ring]
    exact mul_le_mul hf1 hf2 hnn_b (Nat.cast_nonneg _)
  have h123 := mul_le_mul h12 hf3 hnn_3 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h1234 := mul_le_mul h123 hf4 hnn_4
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hreal_prod : (#(insBall q sI x₁) : ℝ) * (#(subBall q tS x₂) : ℝ) *
      (#(delBall sD x₃) : ℝ) * (#(transBall tT x₄) : ℝ) ≤
      (#(extDelInsTransSubBall q sD sI tT tS x) : ℝ) := by
    have hcast : (#S_prod : ℝ) ≤ (#(extDelInsTransSubBall q sD sI tT tS x) : ℝ) := by
      exact_mod_cast hprod_le_ball
    dsimp only [S_prod] at hcast
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hcast; linarith
  exact h1234.trans hreal_prod


end Papers.arxiv_2507_04806
